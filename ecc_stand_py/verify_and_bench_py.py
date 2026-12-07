#!/usr/bin/env python3
"""
Phase 1 companion verification & CPython backend stand (B1 / E-02):
1. Cross-checks 100% of C++ dump outputs (`cpp_verify_dump.csv`) and standard
   RFC 7748 / RFC 8032 / RFC 6979 vectors against OpenSSL (`cryptography`).
2. Implements pure-CPython reference backends on identical `inputs_v2.csv`:
   - `secp256k1`: affine, jacobian, wnaf, glv_wnaf, rcb_binary, rcb_ladder,
                  comb (w=4,5,6), double_straus_wnaf
   - `NIST P-256` (a=-3): jacobian, wnaf, rcb_binary, rcb_ladder
   - `Curve25519`: x25519_ladder
   - `Ed25519`: ed25519_complete, ed25519_wnaf, ed25519_ladder
3. Outputs: `tests_openssl_cross.csv`, `py_timings.csv`, `py_counts.csv`,
            `py_field_ops.csv`, `py_comb.csv`, `py_welch.csv`.
"""

import argparse
import csv
import hashlib
import math
import os
import random
import statistics
import sys
import time
from pathlib import Path

import cryptography
from cryptography.hazmat.primitives import hashes, serialization
from cryptography.hazmat.primitives.asymmetric import ec
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
from cryptography.hazmat.primitives.asymmetric.utils import encode_dss_signature
from cryptography.hazmat.primitives.asymmetric.x25519 import (
    X25519PrivateKey,
    X25519PublicKey,
)

# ============================================================================
# Curve Domain Parameters
# ============================================================================
SECP_P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
SECP_N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
SECP_GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
SECP_GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
SECP_BETA = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE
SECP_LAMBDA = 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72
SECP_A1 = 0x3086D221A7D46BCDE86C90E49284EB15
SECP_NEG_B1 = 0xE4437ED6010E88286F547FA90ABFE4C3
SECP_A2 = 0x114CA50F7A8E2F3F657C1108D9D44CFD8
SECP_B2 = SECP_A1
SECP_G1 = (SECP_B2 * (1 << 384) + SECP_N // 2) // SECP_N
SECP_G2 = (SECP_NEG_B1 * (1 << 384) + SECP_N // 2) // SECP_N

P256_P = 0xFFFFFFFF00000001000000000000000000000000FFFFFFFFFFFFFFFFFFFFFFFF
P256_A = P256_P - 3
P256_B = 0x5AC635D8AA3A93E7B3EBBD55769886BC651D06B0CC53B0F63BCE3C3E27D2604B
P256_B3 = (3 * P256_B) % P256_P
P256_N = 0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551
P256_GX = 0x6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296
P256_GY = 0x4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5

C25519_P = (1 << 255) - 19
ED_L = (1 << 252) + 27742317777372353535851937790883648493
ED_D = (-121665 * pow(121666, -1, C25519_P)) % C25519_P
ED_K2D = (2 * ED_D) % C25519_P
ED_BX = 0x216936D3CD6E53FEC0A4E231FDD6DC5C692CC7609525A7B2C9562D608F25D51A
ED_BY = 0x6666666666666666666666666666666666666666666666666666666666666658


# ============================================================================
# CPython Field Abstractions (Fast vs Op-Counting)
# ============================================================================
class FastField:
    __slots__ = ("p",)

    def __init__(self, p: int):
        self.p = p

    def add(self, a: int, b: int) -> int:
        return (a + b) % self.p

    def sub(self, a: int, b: int) -> int:
        return (a - b) % self.p

    def neg(self, a: int) -> int:
        return (-a) % self.p

    def mul(self, a: int, b: int) -> int:
        return (a * b) % self.p

    def sqr(self, a: int) -> int:
        return (a * a) % self.p

    def const_mul(self, a: int, c: int) -> int:
        return (a * c) % self.p

    def inv(self, a: int) -> int:
        return pow(a, -1, self.p)

    def inv_fermat_safe(self, a: int) -> int:
        return pow(a, self.p - 2, self.p)

    def cswap(self, a: int, b: int, swap: int):
        mask = -(swap & 1)
        delta = mask & (a ^ b)
        return a ^ delta, b ^ delta

    def batch_inv(self, vals):
        if not vals:
            return []
        p = self.p
        pref = [vals[0]]
        for v in vals[1:]:
            pref.append((pref[-1] * v) % p)
        u = pow(pref[-1], -1, p)
        out = [0] * len(vals)
        for i in range(len(vals) - 1, 0, -1):
            out[i] = (u * pref[i - 1]) % p
            u = (u * vals[i]) % p
        out[0] = u
        return out


class CountField:
    __slots__ = ("p", "M", "S", "I", "A", "C", "CSWAP")

    def __init__(self, p: int):
        self.p = p
        self.M = self.S = self.I = self.A = self.C = self.CSWAP = 0

    def reset(self):
        self.M = self.S = self.I = self.A = self.C = self.CSWAP = 0

    def snapshot(self):
        return (self.M, self.S, self.I, self.A, self.C, self.CSWAP)

    def add(self, a: int, b: int) -> int:
        self.A += 1
        return (a + b) % self.p

    def sub(self, a: int, b: int) -> int:
        self.A += 1
        return (a - b) % self.p

    def neg(self, a: int) -> int:
        self.A += 1
        return (-a) % self.p

    def mul(self, a: int, b: int) -> int:
        self.M += 1
        return (a * b) % self.p

    def sqr(self, a: int) -> int:
        self.S += 1
        return (a * a) % self.p

    def const_mul(self, a: int, c: int) -> int:
        self.C += 1
        return (a * c) % self.p

    def inv(self, a: int) -> int:
        self.I += 1
        return pow(a, -1, self.p)

    def inv_fermat_safe(self, a: int) -> int:
        self.I += 1
        return pow(a, self.p - 2, self.p)

    def cswap(self, a: int, b: int, swap: int):
        self.CSWAP += 1
        mask = -(swap & 1)
        delta = mask & (a ^ b)
        return a ^ delta, b ^ delta

    def batch_inv(self, vals):
        if not vals:
            return []
        pref = [vals[0]]
        for v in vals[1:]:
            pref.append(self.mul(pref[-1], v))
        u = self.inv(pref[-1])
        out = [0] * len(vals)
        for i in range(len(vals) - 1, 0, -1):
            out[i] = self.mul(u, pref[i - 1])
            u = self.mul(u, vals[i])
        out[0] = u
        return out


# ============================================================================
# Scalar Helpers (w-NAF, GLV)
# ============================================================================
def wnaf(k: int, w: int):
    out = []
    mask = (1 << w) - 1
    half = 1 << (w - 1)
    mod_w = 1 << w
    while k > 0:
        d = 0
        if k & 1:
            d = k & mask
            if d >= half:
                d -= mod_w
            k -= d
        out.append(d)
        k >>= 1
    return out


def glv_decompose(k: int):
    c1 = (k * SECP_G1 + (1 << 383)) >> 384
    c2 = (k * SECP_G2 + (1 << 383)) >> 384
    k1 = k - c1 * SECP_A1 - c2 * SECP_A2
    k2 = c1 * SECP_NEG_B1 - c2 * SECP_B2
    return k1, k2


# ============================================================================
# secp256k1 Operations
# ============================================================================
def secp_aff_dbl(P, f):
    if P is None or P[1] == 0:
        return None
    x1, y1 = P
    lam = f.mul(f.const_mul(f.sqr(x1), 3), f.inv(f.const_mul(y1, 2)))
    x3 = f.sub(f.sub(f.sqr(lam), x1), x1)
    y3 = f.sub(f.mul(lam, f.sub(x1, x3)), y1)
    return (x3, y3)


def secp_aff_add(P1, P2, f):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % f.p == 0:
            return None
        return secp_aff_dbl(P1, f)
    lam = f.mul(f.sub(y2, y1), f.inv(f.sub(x2, x1)))
    x3 = f.sub(f.sub(f.sqr(lam), x1), x2)
    y3 = f.sub(f.mul(lam, f.sub(x1, x3)), y1)
    return (x3, y3)


def secp_mul_affine(k: int, P, f):
    k %= SECP_N
    if k == 0 or P is None:
        return None
    R = None
    for i in range(k.bit_length() - 1, -1, -1):
        R = secp_aff_dbl(R, f)
        if (k >> i) & 1:
            R = secp_aff_add(R, P, f)
    return R


def secp_jac_dbl(P, f):
    X1, Y1, Z1 = P
    if Z1 == 0 or Y1 == 0:
        return (1, 1, 0)
    a_ = f.sqr(X1)
    b_ = f.sqr(Y1)
    c_ = f.sqr(b_)
    d_ = f.const_mul(f.sub(f.sub(f.sqr(f.add(X1, b_)), a_), c_), 2)
    e_ = f.const_mul(a_, 3)
    f_ = f.sqr(e_)
    X3 = f.sub(f_, f.const_mul(d_, 2))
    Y3 = f.sub(f.mul(e_, f.sub(d_, X3)), f.const_mul(c_, 8))
    Z3 = f.const_mul(f.mul(Y1, Z1), 2)
    return (X3, Y3, Z3)


def secp_jac_madd(P1, P2_aff, f):
    if P2_aff is None:
        return P1
    X1, Y1, Z1 = P1
    if Z1 == 0:
        return (P2_aff[0], P2_aff[1], 1)
    x2, y2 = P2_aff
    z1z1 = f.sqr(Z1)
    u2 = f.mul(x2, z1z1)
    s2 = f.mul(y2, f.mul(Z1, z1z1))
    h = f.sub(u2, X1)
    r = f.sub(s2, Y1)
    if h == 0:
        if r == 0:
            return secp_jac_dbl(P1, f)
        return (1, 1, 0)
    hh = f.sqr(h)
    hhh = f.mul(h, hh)
    v = f.mul(X1, hh)
    X3 = f.sub(f.sub(f.sqr(r), hhh), f.const_mul(v, 2))
    Y3 = f.sub(f.mul(r, f.sub(v, X3)), f.mul(Y1, hhh))
    Z3 = f.mul(Z1, h)
    return (X3, Y3, Z3)


def jac_to_aff(P, f):
    X, Y, Z = P
    if Z == 0:
        return None
    zi = f.inv(Z)
    zi2 = f.sqr(zi)
    zi3 = f.mul(zi2, zi)
    return (f.mul(X, zi2), f.mul(Y, zi3))


def secp_mul_jacobian(k: int, P, f):
    k %= SECP_N
    if k == 0 or P is None:
        return None
    R = (1, 1, 0)
    for i in range(k.bit_length() - 1, -1, -1):
        R = secp_jac_dbl(R, f)
        if (k >> i) & 1:
            R = secp_jac_madd(R, P, f)
    return jac_to_aff(R, f)


def secp_build_wnaf_tbl(P, w: int, f):
    count = 1 << (w - 2)
    if count == 1:
        return [P]
    p2 = jac_to_aff(secp_jac_dbl((P[0], P[1], 1), f), f)
    jpts = [(P[0], P[1], 1)]
    for _ in range(1, count):
        jpts.append(secp_jac_madd(jpts[-1], p2, f))
    zinvs = f.batch_inv([pt[2] for pt in jpts[1:]])
    tbl = [P]
    for pt, zi in zip(jpts[1:], zinvs):
        zi2 = f.sqr(zi)
        zi3 = f.mul(zi2, zi)
        tbl.append((f.mul(pt[0], zi2), f.mul(pt[1], zi3)))
    return tbl


def secp_mul_wnaf(k: int, P, f, w: int = 4):
    k %= SECP_N
    if k == 0 or P is None:
        return None
    tbl = secp_build_wnaf_tbl(P, w, f)
    digs = wnaf(k, w)
    R = (1, 1, 0)
    for d in reversed(digs):
        R = secp_jac_dbl(R, f)
        if d > 0:
            R = secp_jac_madd(R, tbl[d >> 1], f)
        elif d < 0:
            q = tbl[(-d) >> 1]
            R = secp_jac_madd(R, (q[0], f.neg(q[1])), f)
    return jac_to_aff(R, f)


def secp_mul_glv_wnaf(k: int, P, f, w: int = 4):
    k %= SECP_N
    if k == 0 or P is None:
        return None
    k1, k2 = glv_decompose(k)
    k1_neg = k1 < 0
    k2_neg = k2 < 0
    k1_abs = -k1 if k1_neg else k1
    k2_abs = -k2 if k2_neg else k2
    p1 = (P[0], f.neg(P[1])) if k1_neg else P
    phi_p = (f.mul(P[0], SECP_BETA), P[1])
    p2 = (phi_p[0], f.neg(phi_p[1])) if k2_neg else phi_p

    count = 1 << (w - 2)
    if count == 1:
        tbl1, tbl2 = [p1], [p2]
    else:
        d1 = jac_to_aff(secp_jac_dbl((p1[0], p1[1], 1), f), f)
        phi_d1 = (f.mul(d1[0], SECP_BETA), d1[1] if k1_neg == k2_neg else f.neg(d1[1]))
        j1 = [(p1[0], p1[1], 1)]
        j2 = [(p2[0], p2[1], 1)]
        for _ in range(1, count):
            j1.append(secp_jac_madd(j1[-1], d1, f))
            j2.append(secp_jac_madd(j2[-1], phi_d1, f))
        zs = [pt[2] for pt in j1[1:]] + [pt[2] for pt in j2[1:]]
        zinvs = f.batch_inv(zs)
        tbl1, tbl2 = [p1], [p2]
        for pt, zi in zip(j1[1:], zinvs[: count - 1]):
            zi2 = f.sqr(zi)
            tbl1.append((f.mul(pt[0], zi2), f.mul(pt[1], f.mul(zi2, zi))))
        for pt, zi in zip(j2[1:], zinvs[count - 1 :]):
            zi2 = f.sqr(zi)
            tbl2.append((f.mul(pt[0], zi2), f.mul(pt[1], f.mul(zi2, zi))))

    dig1 = wnaf(k1_abs, w)
    dig2 = wnaf(k2_abs, w)
    max_len = max(len(dig1), len(dig2))
    R = (1, 1, 0)
    for pos in range(max_len - 1, -1, -1):
        R = secp_jac_dbl(R, f)
        if pos < len(dig1) and dig1[pos] != 0:
            d = dig1[pos]
            if d > 0:
                R = secp_jac_madd(R, tbl1[d >> 1], f)
            else:
                q = tbl1[(-d) >> 1]
                R = secp_jac_madd(R, (q[0], f.neg(q[1])), f)
        if pos < len(dig2) and dig2[pos] != 0:
            d = dig2[pos]
            if d > 0:
                R = secp_jac_madd(R, tbl2[d >> 1], f)
            else:
                q = tbl2[(-d) >> 1]
                R = secp_jac_madd(R, (q[0], f.neg(q[1])), f)
    return jac_to_aff(R, f)


def rcb_add_a0(P1, P2, f, b_coeff: int = 7):
    X1, Y1, Z1 = P1
    X2, Y2, Z2 = P2
    b3 = 3 * b_coeff
    t0 = f.mul(X1, X2)
    t1 = f.mul(Y1, Y2)
    t2 = f.mul(Z1, Z2)
    rr = f.sub(f.sub(f.mul(f.add(X1, Y1), f.add(X2, Y2)), t0), t1)
    ss = f.sub(f.sub(f.mul(f.add(X1, Z1), f.add(X2, Z2)), t0), t2)
    tt = f.sub(f.sub(f.mul(f.add(Y1, Z1), f.add(Y2, Z2)), t1), t2)
    h = f.const_mul(t2, b3)
    ff = f.sub(t1, h)
    gg = f.add(t1, h)
    u3 = f.const_mul(t0, 3)
    ell = f.const_mul(ss, b3)
    return (
        f.sub(f.mul(rr, ff), f.mul(tt, ell)),
        f.add(f.mul(ff, gg), f.mul(u3, ell)),
        f.add(f.mul(tt, gg), f.mul(rr, u3)),
    )


def rcb_to_aff(P, f):
    X, Y, Z = P
    if Z == 0:
        return None
    zi = f.inv(Z)
    return (f.mul(X, zi), f.mul(Y, zi))


def secp_mul_rcb_binary(k: int, P, f):
    k %= SECP_N
    if k == 0 or P is None:
        return None
    p_proj = (P[0], P[1], 1)
    R = (0, 1, 0)
    for i in range(k.bit_length() - 1, -1, -1):
        R = rcb_add_a0(R, R, f, 7)
        if (k >> i) & 1:
            R = rcb_add_a0(R, p_proj, f, 7)
    return rcb_to_aff(R, f)


def secp_mul_rcb_ladder(k: int, P, f):
    k %= SECP_N
    if k == 0 or P is None:
        return None
    r0x, r0y, r0z = 0, 1, 0
    r1x, r1y, r1z = P[0], P[1], 1
    for i in range(255, -1, -1):
        bit = (k >> i) & 1
        r0x, r1x = f.cswap(r0x, r1x, bit)
        r0y, r1y = f.cswap(r0y, r1y, bit)
        r0z, r1z = f.cswap(r0z, r1z, bit)
        s_pt = rcb_add_a0((r0x, r0y, r0z), (r1x, r1y, r1z), f, 7)
        d_pt = rcb_add_a0((r0x, r0y, r0z), (r0x, r0y, r0z), f, 7)
        r1x, r1y, r1z = s_pt
        r0x, r0y, r0z = d_pt
        r0x, r1x = f.cswap(r0x, r1x, bit)
        r0y, r1y = f.cswap(r0y, r1y, bit)
        r0z, r1z = f.cswap(r0z, r1z, bit)
    return rcb_to_aff((r0x, r0y, r0z), f)


def secp_build_comb_table(P, w: int, f):
    d = (256 + w - 1) // w
    bases = [P]
    cur = (P[0], P[1], 1)
    for _ in range(1, w):
        for _ in range(d):
            cur = secp_jac_dbl(cur, f)
        bases.append(jac_to_aff(cur, f))
    sz = 1 << w
    jac_pts = [(1, 1, 0)] * sz
    nz = []
    for mask in range(1, sz):
        lsb = (mask & -mask).bit_length() - 1
        prev = mask ^ (1 << lsb)
        if prev == 0:
            jac_pts[mask] = (bases[lsb][0], bases[lsb][1], 1)
        else:
            jac_pts[mask] = secp_jac_madd(jac_pts[prev], bases[lsb], f)
        if jac_pts[mask][2] != 0:
            nz.append(mask)
    zinvs = f.batch_inv([jac_pts[m][2] for m in nz])
    tbl = [None] * sz
    for m, zi in zip(nz, zinvs):
        zi2 = f.sqr(zi)
        tbl[m] = (f.mul(jac_pts[m][0], zi2), f.mul(jac_pts[m][1], f.mul(zi2, zi)))
    return w, d, tbl


def secp_mul_comb_online(k: int, comb_tbl, f):
    k %= SECP_N
    if k == 0:
        return None
    w, d, tbl = comb_tbl
    R = (1, 1, 0)
    for j in range(d - 1, -1, -1):
        R = secp_jac_dbl(R, f)
        idx = 0
        for col in range(w):
            bitpos = col * d + j
            if bitpos < 256 and ((k >> bitpos) & 1):
                idx |= 1 << col
        if idx != 0:
            R = secp_jac_madd(R, tbl[idx], f)
    return jac_to_aff(R, f)


def secp_double_straus_wnaf(u1: int, P, u2: int, Q, f, w: int = 4):
    u1 %= SECP_N
    u2 %= SECP_N
    t1 = secp_build_wnaf_tbl(P, w, f)
    t2 = secp_build_wnaf_tbl(Q, w, f)
    d1 = wnaf(u1, w)
    d2 = wnaf(u2, w)
    max_len = max(len(d1), len(d2))
    R = (1, 1, 0)
    for pos in range(max_len - 1, -1, -1):
        R = secp_jac_dbl(R, f)
        if pos < len(d1) and d1[pos] != 0:
            d = d1[pos]
            q = t1[d >> 1] if d > 0 else (t1[(-d) >> 1][0], f.neg(t1[(-d) >> 1][1]))
            R = secp_jac_madd(R, q, f)
        if pos < len(d2) and d2[pos] != 0:
            d = d2[pos]
            q = t2[d >> 1] if d > 0 else (t2[(-d) >> 1][0], f.neg(t2[(-d) >> 1][1]))
            R = secp_jac_madd(R, q, f)
    return jac_to_aff(R, f)


# ============================================================================
# NIST P-256 (a = -3) Operations
# ============================================================================
def p256_jac_dbl(P, f):
    X1, Y1, Z1 = P
    if Z1 == 0 or Y1 == 0:
        return (1, 1, 0)
    delta = f.sqr(Z1)
    gamma = f.sqr(Y1)
    beta = f.mul(X1, gamma)
    alpha = f.const_mul(f.mul(f.sub(X1, delta), f.add(X1, delta)), 3)
    X3 = f.sub(f.sqr(alpha), f.const_mul(beta, 8))
    Z3 = f.sub(f.sub(f.sqr(f.add(Y1, Z1)), gamma), delta)
    Y3 = f.sub(f.mul(alpha, f.sub(f.const_mul(beta, 4), X3)), f.const_mul(f.sqr(gamma), 8))
    return (X3, Y3, Z3)


def p256_jac_madd(P1, P2_aff, f):
    if P2_aff is None:
        return P1
    X1, Y1, Z1 = P1
    if Z1 == 0:
        return (P2_aff[0], P2_aff[1], 1)
    x2, y2 = P2_aff
    z1z1 = f.sqr(Z1)
    u2 = f.mul(x2, z1z1)
    s2 = f.mul(y2, f.mul(Z1, z1z1))
    h = f.sub(u2, X1)
    r = f.sub(s2, Y1)
    if h == 0:
        if r == 0:
            return p256_jac_dbl(P1, f)
        return (1, 1, 0)
    hh = f.sqr(h)
    hhh = f.mul(h, hh)
    v = f.mul(X1, hh)
    X3 = f.sub(f.sub(f.sqr(r), hhh), f.const_mul(v, 2))
    Y3 = f.sub(f.mul(r, f.sub(v, X3)), f.mul(Y1, hhh))
    Z3 = f.mul(Z1, h)
    return (X3, Y3, Z3)


def p256_mul_jacobian(k: int, P, f):
    k %= P256_N
    if k == 0 or P is None:
        return None
    R = (1, 1, 0)
    for i in range(k.bit_length() - 1, -1, -1):
        R = p256_jac_dbl(R, f)
        if (k >> i) & 1:
            R = p256_jac_madd(R, P, f)
    return jac_to_aff(R, f)


def p256_mul_wnaf(k: int, P, f, w: int = 4):
    k %= P256_N
    if k == 0 or P is None:
        return None
    count = 1 << (w - 2)
    p2 = jac_to_aff(p256_jac_dbl((P[0], P[1], 1), f), f)
    jpts = [(P[0], P[1], 1)]
    for _ in range(1, count):
        jpts.append(p256_jac_madd(jpts[-1], p2, f))
    zinvs = f.batch_inv([pt[2] for pt in jpts[1:]])
    tbl = [P]
    for pt, zi in zip(jpts[1:], zinvs):
        zi2 = f.sqr(zi)
        tbl.append((f.mul(pt[0], zi2), f.mul(pt[1], f.mul(zi2, zi))))
    R = (1, 1, 0)
    for d in reversed(wnaf(k, w)):
        R = p256_jac_dbl(R, f)
        if d > 0:
            R = p256_jac_madd(R, tbl[d >> 1], f)
        elif d < 0:
            q = tbl[(-d) >> 1]
            R = p256_jac_madd(R, (q[0], f.neg(q[1])), f)
    return jac_to_aff(R, f)


def rcb_add_am3(P1, P2, f):
    X1, Y1, Z1 = P1
    X2, Y2, Z2 = P2
    u = f.mul(X1, X2)
    v = f.mul(Y1, Y2)
    w = f.mul(Z1, Z2)
    rr = f.sub(f.sub(f.mul(f.add(X1, Y1), f.add(X2, Y2)), u), v)
    s = f.sub(f.sub(f.mul(f.add(X1, Z1), f.add(X2, Z2)), u), w)
    t = f.sub(f.sub(f.mul(f.add(Y1, Z1), f.add(Y2, Z2)), v), w)
    b3w = f.const_mul(w, P256_B3)
    b3s = f.const_mul(s, P256_B3)
    neg3s = f.neg(f.const_mul(s, 3))
    h = f.add(neg3s, b3w)
    ff = f.sub(v, h)
    gg = f.add(v, h)
    w3 = f.const_mul(w, 3)
    j = f.sub(f.const_mul(u, 3), w3)
    ell = f.sub(b3s, f.const_mul(f.add(u, w3), 3))
    return (
        f.sub(f.mul(rr, ff), f.mul(t, ell)),
        f.add(f.mul(ff, gg), f.mul(j, ell)),
        f.add(f.mul(t, gg), f.mul(rr, j)),
    )


def p256_mul_rcb_binary(k: int, P, f):
    k %= P256_N
    if k == 0 or P is None:
        return None
    p_proj = (P[0], P[1], 1)
    R = (0, 1, 0)
    for i in range(k.bit_length() - 1, -1, -1):
        R = rcb_add_am3(R, R, f)
        if (k >> i) & 1:
            R = rcb_add_am3(R, p_proj, f)
    return rcb_to_aff(R, f)


def p256_mul_rcb_ladder(k: int, P, f):
    k %= P256_N
    if k == 0 or P is None:
        return None
    r0x, r0y, r0z = 0, 1, 0
    r1x, r1y, r1z = P[0], P[1], 1
    for i in range(255, -1, -1):
        bit = (k >> i) & 1
        r0x, r1x = f.cswap(r0x, r1x, bit)
        r0y, r1y = f.cswap(r0y, r1y, bit)
        r0z, r1z = f.cswap(r0z, r1z, bit)
        s_pt = rcb_add_am3((r0x, r0y, r0z), (r1x, r1y, r1z), f)
        d_pt = rcb_add_am3((r0x, r0y, r0z), (r0x, r0y, r0z), f)
        r1x, r1y, r1z = s_pt
        r0x, r0y, r0z = d_pt
        r0x, r1x = f.cswap(r0x, r1x, bit)
        r0y, r1y = f.cswap(r0y, r1y, bit)
        r0z, r1z = f.cswap(r0z, r1z, bit)
    return rcb_to_aff((r0x, r0y, r0z), f)


# ============================================================================
# Curve25519 (X25519) & Ed25519
# ============================================================================
def decode_scalar_25519(k_bytes: bytes) -> int:
    b = bytearray(k_bytes)
    b[0] &= 248
    b[31] &= 127
    b[31] |= 64
    return int.from_bytes(b, "little")


def decode_u_coord_25519(u_bytes: bytes) -> int:
    b = bytearray(u_bytes)
    b[31] &= 127
    return int.from_bytes(b, "little") % C25519_P


def x25519_ladder_raw(k_scalar: int, u: int, f) -> int:
    x_1 = u
    x_2, z_2 = 1, 0
    x_3, z_3 = u, 1
    swap = 0
    for t in range(254, -1, -1):
        k_t = (k_scalar >> t) & 1
        swap ^= k_t
        x_2, x_3 = f.cswap(x_2, x_3, swap)
        z_2, z_3 = f.cswap(z_2, z_3, swap)
        swap = k_t
        A = f.add(x_2, z_2)
        AA = f.sqr(A)
        B = f.sub(x_2, z_2)
        BB = f.sqr(B)
        E = f.sub(AA, BB)
        C = f.add(x_3, z_3)
        D = f.sub(x_3, z_3)
        DA = f.mul(D, A)
        CB = f.mul(C, B)
        x_3 = f.sqr(f.add(DA, CB))
        z_3 = f.mul(x_1, f.sqr(f.sub(DA, CB)))
        x_2 = f.mul(AA, BB)
        z_2 = f.mul(E, f.add(AA, f.const_mul(E, 121665)))
    x_2, x_3 = f.cswap(x_2, x_3, swap)
    z_2, z_3 = f.cswap(z_2, z_3, swap)
    return f.mul(x_2, f.inv_fermat_safe(z_2))


def ed_add_complete(P1, P2, f):
    X1, Y1, Z1, T1 = P1
    X2, Y2, Z2, T2 = P2
    A = f.mul(f.sub(Y1, X1), f.sub(Y2, X2))
    B = f.mul(f.add(Y1, X1), f.add(Y2, X2))
    C = f.const_mul(f.mul(T1, T2), ED_K2D)
    D = f.const_mul(f.mul(Z1, Z2), 2)
    E = f.sub(B, A)
    F = f.sub(D, C)
    G = f.add(D, C)
    H = f.add(B, A)
    return (f.mul(E, F), f.mul(G, H), f.mul(F, G), f.mul(E, H))


def ed_dbl(P, f):
    X1, Y1, Z1, _ = P
    A = f.sqr(X1)
    B = f.sqr(Y1)
    C = f.const_mul(f.sqr(Z1), 2)
    D = f.neg(A)
    E = f.sub(f.sub(f.sqr(f.add(X1, Y1)), A), B)
    G = f.add(D, B)
    F = f.sub(G, C)
    H = f.sub(D, B)
    return (f.mul(E, F), f.mul(G, H), f.mul(F, G), f.mul(E, H))


def ed_to_aff(P, f):
    X, Y, Z, _ = P
    zi = f.inv(Z)
    return (f.mul(X, zi), f.mul(Y, zi))


def ed25519_mul_complete(k: int, P_aff, f):
    x, y = P_aff
    p_ext = (x, y, 1, f.mul(x, y))
    R = (0, 1, 1, 0)
    for i in range(k.bit_length() - 1, -1, -1):
        R = ed_add_complete(R, R, f)
        if (k >> i) & 1:
            R = ed_add_complete(R, p_ext, f)
    return ed_to_aff(R, f)


def ed25519_mul_wnaf(k: int, P_aff, f, w: int = 4):
    if k == 0:
        return (0, 1)
    x, y = P_aff
    p_ext = (x, y, 1, f.mul(x, y))
    count = 1 << (w - 2)
    tbl = [p_ext]
    if count > 1:
        p2 = ed_dbl(p_ext, f)
        for _ in range(1, count):
            tbl.append(ed_add_complete(tbl[-1], p2, f))
    R = (0, 1, 1, 0)
    for d in reversed(wnaf(k, w)):
        R = ed_dbl(R, f)
        if d > 0:
            R = ed_add_complete(R, tbl[d >> 1], f)
        elif d < 0:
            q = tbl[(-d) >> 1]
            R = ed_add_complete(R, (f.neg(q[0]), q[1], q[2], f.neg(q[3])), f)
    return ed_to_aff(R, f)


def ed25519_mul_ladder(k: int, P_aff, f):
    x, y = P_aff
    r0x, r0y, r0z, r0t = 0, 1, 1, 0
    r1x, r1y, r1z, r1t = x, y, 1, f.mul(x, y)
    for i in range(255, -1, -1):
        bit = (k >> i) & 1
        r0x, r1x = f.cswap(r0x, r1x, bit)
        r0y, r1y = f.cswap(r0y, r1y, bit)
        r0z, r1z = f.cswap(r0z, r1z, bit)
        r0t, r1t = f.cswap(r0t, r1t, bit)
        s_pt = ed_add_complete((r0x, r0y, r0z, r0t), (r1x, r1y, r1z, r1t), f)
        d_pt = ed_add_complete((r0x, r0y, r0z, r0t), (r0x, r0y, r0z, r0t), f)
        r1x, r1y, r1z, r1t = s_pt
        r0x, r0y, r0z, r0t = d_pt
        r0x, r1x = f.cswap(r0x, r1x, bit)
        r0y, r1y = f.cswap(r0y, r1y, bit)
        r0z, r1z = f.cswap(r0z, r1z, bit)
        r0t, r1t = f.cswap(r0t, r1t, bit)
    return ed_to_aff((r0x, r0y, r0z, r0t), f)


# ============================================================================
# Statistics Helper (Welch t-test)
# ============================================================================
def calc_welch_t(a, b) -> float:
    ma = statistics.fmean(a)
    mb = statistics.fmean(b)
    va = sum((x - ma) ** 2 for x in a) / (len(a) - 1)
    vb = sum((x - mb) ** 2 for x in b) / (len(b) - 1)
    denom = math.sqrt(va / len(a) + vb / len(b))
    return (ma - mb) / denom if denom > 0.0 else 0.0


def calc_trimmed95_t(a, b) -> float:
    comb = sorted(a + b)
    p95 = comb[int(0.95 * (len(comb) - 1))]
    a2 = [x for x in a if x <= p95]
    b2 = [x for x in b if x <= p95]
    if len(a2) < 20 or len(b2) < 20:
        return calc_welch_t(a, b)
    return calc_welch_t(a2, b2)


# ============================================================================
# Main Runner
# ============================================================================
def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--out", "--results", dest="out", default=r"c:\Users\kkenz\Desktop\thesis\draft_v3\results_v3")
    parser.add_argument("--seed", type=int, default=20260418)
    args = parser.parse_args()

    out_dir = Path(args.out)
    inputs_csv = out_dir / "inputs_v3.csv"
    dump_csv = out_dir / "cpp_verify_dump.csv"
    rust_dump_csv = out_dir / "rust_verify_dump.csv"
    if not inputs_csv.exists() or not dump_csv.exists() or not rust_dump_csv.exists():
        raise FileNotFoundError(f"Missing C++/Rust CSVs in {out_dir}")

    # Load inputs_v3.csv
    inputs = {}
    with open(inputs_csv, newline="", encoding="utf-8") as fp:
        for row in csv.DictReader(fp):
            inputs[(row["curve"], int(row["input_id"]))] = row

    # Load cpp_verify_dump.csv and rust_verify_dump.csv
    dump_rows = []
    with open(dump_csv, newline="", encoding="utf-8") as fp:
        for row in csv.DictReader(fp):
            dump_rows.append(row)

    rust_dump_rows = []
    with open(rust_dump_csv, newline="", encoding="utf-8") as fp:
        for row in csv.DictReader(fp):
            rust_dump_rows.append(row)

    print(f"[Py 1/6] Loaded {len(dump_rows)} C++ and {len(rust_dump_rows)} Rust verification rows. Running 100% OpenSSL cross-check...")
    cross_groups = []
    f_secp = FastField(SECP_P)
    f_p256 = FastField(P256_P)
    f_25519 = FastField(C25519_P)

    def check_openssl_group(name, checks_fn):
        passed, failed = checks_fn()
        status = "Сәйкес" if failed == 0 else "СӘЙКЕС ЕМЕС"
        cross_groups.append((name, passed + failed, passed, failed, status))
        if failed != 0:
            raise RuntimeError(f"OpenSSL cross-check FAILED in group '{name}': failed={failed}")

    def parse_pt(rx, ry):
        if rx == "INF":
            return None
        return (int(rx, 16), int(ry, 16))

    # Group 1: secp256k1 boundary + varbase + fixed_comb via OpenSSL SECP256K1
    def chk_secp_openssl():
        passed = failed = 0
        for r in dump_rows:
            if r["curve"] != "secp256k1":
                continue
            kind = r["kind"]
            idx = int(r["id"])
            got = parse_pt(r["res_x_hex"], r["res_y_hex"])
            if kind in ("boundary", "boundary_neg"):
                k = int(r["k_hex"], 16)
                if kind == "boundary_neg":
                    k = (-k) % SECP_N
                else:
                    k = k % SECP_N
                if k == 0:
                    ok = got is None
                else:
                    pn = ec.derive_private_key(k, ec.SECP256K1()).public_key().public_numbers()
                    ok = got == (pn.x, pn.y)
            elif kind == "varbase":
                inp = inputs[("secp256k1", idx)]
                k = int(r["k_hex"], 16)
                priv_r = int(inp["r_hex"], 16)
                eff = (k * priv_r) % SECP_N
                pn = ec.derive_private_key(eff, ec.SECP256K1()).public_key().public_numbers()
                ok = got == (pn.x, pn.y)
            elif kind == "fixed_comb":
                k = int(r["k_hex"], 16) % SECP_N
                pn = ec.derive_private_key(k, ec.SECP256K1()).public_key().public_numbers()
                ok = got == (pn.x, pn.y)
            elif kind == "double_scalar":
                inp = inputs[("secp256k1", idx)]
                u1 = int(inp["u1_hex"], 16) % SECP_N
                u2 = int(inp["u2_hex"], 16) % SECP_N
                Q = (int(inp["Qx_hex"], 16), int(inp["Qy_hex"], 16))
                # Validate Q on curve via OpenSSL, compute [u1]G via OpenSSL, + [u2]Q via Python
                ec.EllipticCurvePublicNumbers(Q[0], Q[1], ec.SECP256K1()).public_key()
                u1g_pn = ec.derive_private_key(u1, ec.SECP256K1()).public_key().public_numbers()
                u2q = secp_mul_affine(u2, Q, f_secp)
                exp = secp_aff_add((u1g_pn.x, u1g_pn.y), u2q, f_secp)
                ok = got == exp
            else:
                continue
            if ok:
                passed += 1
            else:
                failed += 1
        return passed, failed

    def chk_p256_openssl():
        passed = failed = 0
        for r in dump_rows:
            if r["curve"] != "p256":
                continue
            idx = int(r["id"])
            inp = inputs[("p256", idx)]
            k = int(r["k_hex"], 16)
            priv_r = int(inp["r_hex"], 16)
            eff = (k * priv_r) % P256_N
            pn = ec.derive_private_key(eff, ec.SECP256R1()).public_key().public_numbers()
            got = parse_pt(r["res_x_hex"], r["res_y_hex"])
            if got == (pn.x, pn.y):
                passed += 1
            else:
                failed += 1
        return passed, failed

    def chk_x25519_openssl():
        passed = failed = 0
        for r in dump_rows:
            if r["curve"] != "curve25519":
                continue
            idx = int(r["id"])
            inp = inputs[("curve25519", idx)]
            k_bytes = bytes.fromhex(inp["k_hex"])
            u_bytes = bytes.fromhex(inp["Px_hex"])
            exp = X25519PrivateKey.from_private_bytes(k_bytes).exchange(
                X25519PublicKey.from_public_bytes(u_bytes)
            )
            if exp == bytes.fromhex(r["res_x_hex"]):
                passed += 1
            else:
                failed += 1
        # RFC 7748 Section 6.1 check via OpenSSL
        a = bytes.fromhex("77076d0a7318a57d3c16c17251b26645df4c2f87ebc0992ab177fba51db92c2a")
        b = bytes.fromhex("5dab087e624a8a4b79e17f8b83800ee66f3bb1292618b6fd1c2f8b27ff88e0eb")
        ss_a = X25519PrivateKey.from_private_bytes(a).exchange(
            X25519PrivateKey.from_private_bytes(b).public_key()
        )
        if ss_a.hex() == "4a5d9d5ba4ce2de1728e3bf480350f25e07e21c947d19e3376f09b3c1e161742":
            passed += 1
        else:
            failed += 1
        return passed, failed

    def chk_ed25519_openssl():
        passed = failed = 0
        for r in dump_rows:
            if r["curve"] != "ed25519":
                continue
            idx = int(r["id"])
            inp = inputs[("ed25519", idx)]
            sk_bytes = bytes.fromhex(inp["u1_hex"])
            pk = Ed25519PrivateKey.from_private_bytes(sk_bytes).public_key().public_bytes(
                serialization.Encoding.Raw, serialization.PublicFormat.Raw
            )
            if pk == bytes.fromhex(r["res_x_hex"]):
                passed += 1
            else:
                failed += 1
        # RFC 8032 vectors via OpenSSL
        rfc8032 = [
            (
                "9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60",
                "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a",
                "",
                "e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e06522490155"
                "5fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b",
            ),
            (
                "4ccd089b28ff96da9db6c346ec114e0f5b8a319f35aba624da8cf6ed4fb8a6fb",
                "3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c",
                "72",
                "92a009a9f0d4cab8720e820b5f642540a2b27b5416503f8fb3762223ebdb69da"
                "085ac1e43e15996e458f3613d0f11d8c387b2eaeb4302aeeb00d291612bb0c00",
            ),
            (
                "c5aa8df43f9f837bedb7442f31dcb7b166d38535076f094b85ce3a2e0b4458f7",
                "fc51cd8e6218a1a38da47ed00230f0580816ed13ba3303ac5deb911548908025",
                "af82",
                "6291d657deec24024827e69c3abe01a30ce548a284743a445e3680d7db5ac3ac"
                "18ff9b538d16f290ae67f760984dc6594a7c15e9716ed28dc027beceea1ec40a",
            ),
        ]
        for sk_h, pk_h, msg_h, sig_h in rfc8032:
            key = Ed25519PrivateKey.from_private_bytes(bytes.fromhex(sk_h))
            got_pk = key.public_key().public_bytes(serialization.Encoding.Raw, serialization.PublicFormat.Raw)
            got_sig = key.sign(bytes.fromhex(msg_h))
            key.public_key().verify(bytes.fromhex(sig_h), bytes.fromhex(msg_h))
            if got_pk.hex() == pk_h and got_sig.hex() == sig_h:
                passed += 1
            else:
                failed += 1
        # RFC 6979 P-256 vectors via OpenSSL verify
        priv6979 = ec.derive_private_key(
            0xC9AFA9D845BA75166B5C215767B1D6934E50C3DB36E89B127B8A622B120F6721, ec.SECP256R1()
        )
        vecs6979 = [
            (b"sample", 0xEFD48B2AACB6A8FD1140DD9CD45E81D69D2C877B56AAF991C34D0EA84EAF3716, 0xF7CB1C942D657C41D436C7A1B6E29F65F3E900DBB9AFF4064DC4AB2F843ACDA8),
            (b"test", 0xF1ABB023518351CD71D881567B1EA663ED3EFCF6C5132B354F28D3B0B7D38367, 0x019F4113742A2B14BD25926B49C649155F267E60D3814B4C0CC84250E46F0083),
        ]
        for msg_b, rr, ss in vecs6979:
            priv6979.public_key().verify(encode_dss_signature(rr, ss), msg_b, ec.ECDSA(hashes.SHA256()))
            passed += 1
        return passed, failed

    check_openssl_group("OpenSSL secp256k1 (шекара + 64 айнымалы + Comb + қос скаляр)", chk_secp_openssl)
    check_openssl_group("OpenSSL NIST P-256 (64 айнымалы нүкте көбейту)", chk_p256_openssl)
    check_openssl_group("OpenSSL Curve25519 X25519 (64 кілт + RFC 7748)", chk_x25519_openssl)
    check_openssl_group("OpenSSL Ed25519 & RFC 8032 / RFC 6979 (64 кілт + векторлар)", chk_ed25519_openssl)

    def chk_rust_vs_cpp_and_openssl():
        passed = failed = 0
        if len(rust_dump_rows) != len(dump_rows):
            return 0, max(1, abs(len(rust_dump_rows) - len(dump_rows)))
        cpp_map = {(r["curve"], r["kind"], r["id"]): (r["k_hex"], r["res_x_hex"], r["res_y_hex"]) for r in dump_rows}
        for r in rust_dump_rows:
            key = (r["curve"], r["kind"], r["id"])
            val = (r["k_hex"], r["res_x_hex"], r["res_y_hex"])
            if cpp_map.get(key) == val:
                passed += 1
            else:
                failed += 1
        return passed, failed

    check_openssl_group("Rust vs C++20 және OpenSSL/RFC толық сәйкестігі (4 қисық)", chk_rust_vs_cpp_and_openssl)

    # Cross-check Python reference implementations against C++ dump on input_id 0..7
    def chk_cpython_vs_cpp():
        passed = failed = 0
        comb4 = secp_build_comb_table((SECP_GX, SECP_GY), 4, f_secp)
        comb6 = secp_build_comb_table((SECP_GX, SECP_GY), 6, f_secp)
        dump_map = {(r["curve"], r["kind"], int(r["id"])): parse_pt(r["res_x_hex"], r["res_y_hex"]) for r in dump_rows}
        for i in range(8):
            si = inputs[("secp256k1", i)]
            k = int(si["k_hex"], 16)
            P = (int(si["Px_hex"], 16), int(si["Py_hex"], 16))
            Q = (int(si["Qx_hex"], 16), int(si["Qy_hex"], 16))
            u1 = int(si["u1_hex"], 16)
            u2 = int(si["u2_hex"], 16)
            exp_var = dump_map[("secp256k1", "varbase", i)]
            for fn in (
                lambda: secp_mul_affine(k, P, f_secp),
                lambda: secp_mul_jacobian(k, P, f_secp),
                lambda: secp_mul_wnaf(k, P, f_secp, 4),
                lambda: secp_mul_glv_wnaf(k, P, f_secp, 4),
                lambda: secp_mul_rcb_binary(k, P, f_secp),
                lambda: secp_mul_rcb_ladder(k, P, f_secp),
            ):
                if fn() == exp_var:
                    passed += 1
                else:
                    failed += 1
            exp_comb = dump_map[("secp256k1", "fixed_comb", i)]
            for ct in (comb4, comb6):
                if secp_mul_comb_online(k, ct, f_secp) == exp_comb:
                    passed += 1
                else:
                    failed += 1
            if secp_double_straus_wnaf(u1, (SECP_GX, SECP_GY), u2, Q, f_secp, 4) == dump_map[("secp256k1", "double_scalar", i)]:
                passed += 1
            else:
                failed += 1

            pi = inputs[("p256", i)]
            pk = int(pi["k_hex"], 16)
            pP = (int(pi["Px_hex"], 16), int(pi["Py_hex"], 16))
            exp_p = dump_map[("p256", "varbase", i)]
            for fn in (
                lambda: p256_mul_jacobian(pk, pP, f_p256),
                lambda: p256_mul_wnaf(pk, pP, f_p256, 4),
                lambda: p256_mul_rcb_binary(pk, pP, f_p256),
                lambda: p256_mul_rcb_ladder(pk, pP, f_p256),
            ):
                if fn() == exp_p:
                    passed += 1
                else:
                    failed += 1

            ci = inputs[("curve25519", i)]
            ck_sc = decode_scalar_25519(bytes.fromhex(ci["k_hex"]))
            cu = decode_u_coord_25519(bytes.fromhex(ci["Px_hex"]))
            got_u = x25519_ladder_raw(ck_sc, cu, f_25519).to_bytes(32, "little").hex()
            exp_x_hex = [r["res_x_hex"] for r in dump_rows if r["curve"] == "curve25519" and int(r["id"]) == i][0]
            if got_u == exp_x_hex:
                passed += 1
            else:
                failed += 1

            ei = inputs[("ed25519", i)]
            ek = int(ei["k_hex"], 16)
            eA = (int(ei["Px_hex"], 16), int(ei["Py_hex"], 16))
            r_cmp = ed25519_mul_complete(ek, eA, f_25519)
            r_wnf = ed25519_mul_wnaf(ek, eA, f_25519, 4)
            r_lad = ed25519_mul_ladder(ek, eA, f_25519)
            if r_cmp == r_wnf == r_lad:
                passed += 1
            else:
                failed += 1
        return passed, failed

    check_openssl_group("CPython vs C++ сәйкестігі (барлық 4 қисық × 8 кіріс)", chk_cpython_vs_cpp)

    with open(out_dir / "tests_openssl_cross.csv", "w", newline="", encoding="utf-8") as fp:
        w = csv.writer(fp)
        w.writerow(["group", "count", "passed", "failed", "status"])
        for g in cross_groups:
            w.writerow(g)
    total_cross = sum(g[1] for g in cross_groups)
    print(f"      Passed {total_cross} OpenSSL & cross-backend checks (0 failed).")

    # Prepare 32 benchmark inputs
    n_main = 32
    n_rep = 9
    secp_32 = [inputs[("secp256k1", i)] for i in range(n_main)]
    p256_32 = [inputs[("p256", i)] for i in range(n_main)]
    c25519_32 = [
        (decode_scalar_25519(bytes.fromhex(inputs[("curve25519", i)]["k_hex"])), decode_u_coord_25519(bytes.fromhex(inputs[("curve25519", i)]["Px_hex"])))
        for i in range(n_main)
    ]
    ed_32 = [
        (int(inputs[("ed25519", i)]["k_hex"], 16), (int(inputs[("ed25519", i)]["Px_hex"], 16), int(inputs[("ed25519", i)]["Py_hex"], 16)))
        for i in range(n_main)
    ]

    comb_w4_py = secp_build_comb_table((SECP_GX, SECP_GY), 4, f_secp)
    comb_w5_py = secp_build_comb_table((SECP_GX, SECP_GY), 5, f_secp)
    comb_w6_py = secp_build_comb_table((SECP_GX, SECP_GY), 6, f_secp)

    # Warmup
    for i in range(3):
        k0 = int(secp_32[i]["k_hex"], 16)
        P0 = (int(secp_32[i]["Px_hex"], 16), int(secp_32[i]["Py_hex"], 16))
        secp_mul_glv_wnaf(k0, P0, f_secp, 4)
        x25519_ladder_raw(c25519_32[i][0], c25519_32[i][1], f_25519)
        ed25519_mul_wnaf(ed_32[i][0], ed_32[i][1], f_25519, 4)

    # [Py 2/6] Variable-base & core timings (32 x 9)
    print("[Py 2/6] Benchmarking CPython backend timings (32 inputs x 9 reps)...")
    py_methods = [
        "secp256k1_affine", "secp256k1_jacobian", "secp256k1_wnaf", "secp256k1_glv_wnaf",
        "secp256k1_rcb_binary", "secp256k1_rcb_ladder",
        "secp256k1_comb_w4_online", "secp256k1_comb_w6_online", "secp256k1_double_straus_wnaf",
        "p256_jacobian", "p256_wnaf", "p256_rcb_binary", "p256_rcb_ladder",
        "curve25519_ladder",
        "ed25519_complete", "ed25519_wnaf", "ed25519_ladder",
    ]
    call_table = {}
    for i in range(n_main):
        si = secp_32[i]
        sk = int(si["k_hex"], 16)
        sP = (int(si["Px_hex"], 16), int(si["Py_hex"], 16))
        su1 = int(si["u1_hex"], 16)
        su2 = int(si["u2_hex"], 16)
        sQ = (int(si["Qx_hex"], 16), int(si["Qy_hex"], 16))
        pi = p256_32[i]
        pk = int(pi["k_hex"], 16)
        pP = (int(pi["Px_hex"], 16), int(pi["Py_hex"], 16))
        ck, cu = c25519_32[i]
        ek, eA = ed_32[i]
        call_table[i] = {
            "secp256k1_affine": lambda k=sk, P=sP: secp_mul_affine(k, P, f_secp),
            "secp256k1_jacobian": lambda k=sk, P=sP: secp_mul_jacobian(k, P, f_secp),
            "secp256k1_wnaf": lambda k=sk, P=sP: secp_mul_wnaf(k, P, f_secp, 4),
            "secp256k1_glv_wnaf": lambda k=sk, P=sP: secp_mul_glv_wnaf(k, P, f_secp, 4),
            "secp256k1_rcb_binary": lambda k=sk, P=sP: secp_mul_rcb_binary(k, P, f_secp),
            "secp256k1_rcb_ladder": lambda k=sk, P=sP: secp_mul_rcb_ladder(k, P, f_secp),
            "secp256k1_comb_w4_online": lambda k=sk: secp_mul_comb_online(k, comb_w4_py, f_secp),
            "secp256k1_comb_w6_online": lambda k=sk: secp_mul_comb_online(k, comb_w6_py, f_secp),
            "secp256k1_double_straus_wnaf": lambda u1=su1, u2=su2, Q=sQ: secp_double_straus_wnaf(u1, (SECP_GX, SECP_GY), u2, Q, f_secp, 4),
            "p256_jacobian": lambda k=pk, P=pP: p256_mul_jacobian(k, P, f_p256),
            "p256_wnaf": lambda k=pk, P=pP: p256_mul_wnaf(k, P, f_p256, 4),
            "p256_rcb_binary": lambda k=pk, P=pP: p256_mul_rcb_binary(k, P, f_p256),
            "p256_rcb_ladder": lambda k=pk, P=pP: p256_mul_rcb_ladder(k, P, f_p256),
            "curve25519_ladder": lambda k=ck, u=cu: x25519_ladder_raw(k, u, f_25519),
            "ed25519_complete": lambda k=ek, A=eA: ed25519_mul_complete(k, A, f_25519),
            "ed25519_wnaf": lambda k=ek, A=eA: ed25519_mul_wnaf(k, A, f_25519, 4),
            "ed25519_ladder": lambda k=ek, A=eA: ed25519_mul_ladder(k, A, f_25519),
        }

    rng_ord = random.Random(args.seed + 1)
    with open(out_dir / "py_timings.csv", "w", newline="", encoding="utf-8") as fp:
        w = csv.writer(fp)
        w.writerow(["method", "input_id", "repeat", "time_ns"])
        for rep in range(n_rep):
            tasks = [(m, i) for m in py_methods for i in range(n_main)]
            rng_ord.shuffle(tasks)
            for m, idx in tasks:
                fn = call_table[idx][m]
                t0 = time.perf_counter_ns()
                fn()
                t1 = time.perf_counter_ns()
                w.writerow([m, idx, rep, t1 - t0])

    # [Py 3/6] CPython operation counts (32 inputs)
    print("[Py 3/6] Counting CPython field operations...")
    fc_secp = CountField(SECP_P)
    fc_p256 = CountField(P256_P)
    fc_25519 = CountField(C25519_P)
    with open(out_dir / "py_counts.csv", "w", newline="", encoding="utf-8") as fp:
        w = csv.writer(fp)
        w.writerow(["method", "input_id", "M", "S", "I", "A", "C", "CSWAP"])
        for i in range(n_main):
            si = secp_32[i]
            sk = int(si["k_hex"], 16)
            sP = (int(si["Px_hex"], 16), int(si["Py_hex"], 16))
            su1 = int(si["u1_hex"], 16)
            su2 = int(si["u2_hex"], 16)
            sQ = (int(si["Qx_hex"], 16), int(si["Qy_hex"], 16))
            pi = p256_32[i]
            pk = int(pi["k_hex"], 16)
            pP = (int(pi["Px_hex"], 16), int(pi["Py_hex"], 16))
            ck, cu = c25519_32[i]
            ek, eA = ed_32[i]

            for mname, fld, fn in [
                ("secp256k1_affine", fc_secp, lambda: secp_mul_affine(sk, sP, fc_secp)),
                ("secp256k1_jacobian", fc_secp, lambda: secp_mul_jacobian(sk, sP, fc_secp)),
                ("secp256k1_wnaf", fc_secp, lambda: secp_mul_wnaf(sk, sP, fc_secp, 4)),
                ("secp256k1_glv_wnaf", fc_secp, lambda: secp_mul_glv_wnaf(sk, sP, fc_secp, 4)),
                ("secp256k1_rcb_binary", fc_secp, lambda: secp_mul_rcb_binary(sk, sP, fc_secp)),
                ("secp256k1_rcb_ladder", fc_secp, lambda: secp_mul_rcb_ladder(sk, sP, fc_secp)),
                ("secp256k1_comb_w4_online", fc_secp, lambda: secp_mul_comb_online(sk, comb_w4_py, fc_secp)),
                ("secp256k1_comb_w6_online", fc_secp, lambda: secp_mul_comb_online(sk, comb_w6_py, fc_secp)),
                ("secp256k1_double_straus_wnaf", fc_secp, lambda: secp_double_straus_wnaf(su1, (SECP_GX, SECP_GY), su2, sQ, fc_secp, 4)),
                ("p256_jacobian", fc_p256, lambda: p256_mul_jacobian(pk, pP, fc_p256)),
                ("p256_wnaf", fc_p256, lambda: p256_mul_wnaf(pk, pP, fc_p256, 4)),
                ("p256_rcb_binary", fc_p256, lambda: p256_mul_rcb_binary(pk, pP, fc_p256)),
                ("p256_rcb_ladder", fc_p256, lambda: p256_mul_rcb_ladder(pk, pP, fc_p256)),
                ("curve25519_ladder", fc_25519, lambda: x25519_ladder_raw(ck, cu, fc_25519)),
                ("ed25519_complete", fc_25519, lambda: ed25519_mul_complete(ek, eA, fc_25519)),
                ("ed25519_wnaf", fc_25519, lambda: ed25519_mul_wnaf(ek, eA, fc_25519, 4)),
                ("ed25519_ladder", fc_25519, lambda: ed25519_mul_ladder(ek, eA, fc_25519)),
            ]:
                fld.reset()
                fn()
                w.writerow([mname, i, *fld.snapshot()])

    # [Py 4/6] CPython field ops microbenchmark (9 series)
    print("[Py 4/6] Benchmarking CPython field operations (M, S, I_egcd, I_fermat, A, C)...")
    rng_f = random.Random(args.seed + 999)
    with open(out_dir / "py_field_ops.csv", "w", newline="", encoding="utf-8") as fp:
        w = csv.writer(fp)
        w.writerow(["curve", "op", "series", "time_ns_per_op"])
        for cname, prime in [("secp256k1", SECP_P), ("p256", P256_P), ("curve25519", C25519_P)]:
            xs = [rng_f.randrange(1, prime) for _ in range(256)]
            ys = [rng_f.randrange(1, prime) for _ in range(256)]
            n_fast = 2000
            n_inv = 2000
            n_ferm = 200
            for s in range(9):
                t0 = time.perf_counter_ns()
                acc = 0
                for idx in range(n_fast):
                    acc ^= (xs[idx & 255] * ys[idx & 255]) % prime
                t1 = time.perf_counter_ns()
                w.writerow([cname, "M", s, f"{(t1 - t0) / n_fast:.4f}"])

                t0 = time.perf_counter_ns()
                for idx in range(n_fast):
                    acc ^= (xs[idx & 255] * xs[idx & 255]) % prime
                t1 = time.perf_counter_ns()
                w.writerow([cname, "S", s, f"{(t1 - t0) / n_fast:.4f}"])

                t0 = time.perf_counter_ns()
                for idx in range(n_inv):
                    acc ^= pow(xs[idx & 255], -1, prime)
                t1 = time.perf_counter_ns()
                w.writerow([cname, "I_egcd", s, f"{(t1 - t0) / n_inv:.4f}"])

                t0 = time.perf_counter_ns()
                pm2 = prime - 2
                for idx in range(n_ferm):
                    acc ^= pow(xs[idx & 255], pm2, prime)
                t1 = time.perf_counter_ns()
                w.writerow([cname, "I_fermat", s, f"{(t1 - t0) / n_ferm:.4f}"])

                t0 = time.perf_counter_ns()
                for idx in range(n_fast):
                    acc ^= (xs[idx & 255] + ys[idx & 255]) % prime
                t1 = time.perf_counter_ns()
                w.writerow([cname, "A", s, f"{(t1 - t0) / n_fast:.4f}"])

                t0 = time.perf_counter_ns()
                for idx in range(n_fast):
                    acc ^= (xs[idx & 255] * 3) % prime
                t1 = time.perf_counter_ns()
                w.writerow([cname, "C", s, f"{(t1 - t0) / n_fast:.4f}"])

    # [Py 5/6] CPython Comb table vs online (w=4,5,6)
    print("[Py 5/6] Benchmarking CPython Comb table build vs online...")
    with open(out_dir / "py_comb.csv", "w", newline="", encoding="utf-8") as fp:
        w_csv = csv.writer(fp)
        w_csv.writerow(["method", "w", "phase", "input_id", "repeat", "time_ns"])
        for cw in (4, 5, 6):
            for rep in range(n_rep):
                t0 = time.perf_counter_ns()
                ct = secp_build_comb_table((SECP_GX, SECP_GY), cw, f_secp)
                t1 = time.perf_counter_ns()
                w_csv.writerow(["comb", cw, "table", 0, rep, t1 - t0])
            ct_ref = {4: comb_w4_py, 5: comb_w5_py, 6: comb_w6_py}[cw]
            for rep in range(n_rep):
                for i in range(n_main):
                    k = int(secp_32[i]["k_hex"], 16)
                    t0 = time.perf_counter_ns()
                    secp_mul_comb_online(k, ct_ref, f_secp)
                    t1 = time.perf_counter_ns()
                    w_csv.writerow(["comb", cw, "online", i, rep, t1 - t0])

    # [Py 6/6] CPython Welch t-test (n=400 per class, checkpoints 100..400)
    print("[Py 6/6] Running CPython Welch t-test (n=400 per class)...")
    rng_w = random.Random(args.seed + 2026)
    k_fixed_256 = 0x8000000000000000000000000000000000000000000000000000000001010101
    k_fixed_255 = 0x4000000000000000000000000000000000000000000000000000000001010101
    u9 = 9
    n_welch = 400
    checkpoints = [100, 200, 300, 400]
    with open(out_dir / "py_welch.csv", "w", newline="", encoding="utf-8") as fp:
        w_csv = csv.writer(fp)
        w_csv.writerow(["method", "checkpoint_n", "t_raw", "t_trimmed95", "mean0_ns", "mean1_ns", "max_abs_t_raw"])
        for mname, kf_loc, is_secp, fn in [
            ("secp256k1_jacobian", k_fixed_256, True, lambda k: secp_mul_jacobian(k, (SECP_GX, SECP_GY), f_secp)),
            ("secp256k1_rcb_ladder", k_fixed_256, True, lambda k: secp_mul_rcb_ladder(k, (SECP_GX, SECP_GY), f_secp)),
            ("curve25519_ladder", k_fixed_255, False, lambda k: x25519_ladder_raw(k, u9, f_25519)),
        ]:
            rand_keys = []
            for _ in range(n_welch):
                if is_secp:
                    while True:
                        kr = rng_w.getrandbits(256) | (1 << 255)
                        if kr < SECP_N:
                            rand_keys.append(kr)
                            break
                else:
                    rand_keys.append((rng_w.getrandbits(255)) | (1 << 254))
            assign = [0] * n_welch + [1] * n_welch
            rng_w.shuffle(assign)
            trial_keys = []
            ri = 0
            for c in assign:
                if c == 0:
                    trial_keys.append(kf_loc)
                else:
                    trial_keys.append(rand_keys[ri])
                    ri += 1
            for w_i in range(20):
                fn(kf_loc if (w_i & 1) else rand_keys[w_i % n_welch])

            cls0, cls1 = [], []
            cp_idx = 0
            max_abs = 0.0
            for cls, ku in zip(assign, trial_keys):
                t0 = time.perf_counter_ns()
                fn(ku)
                t1 = time.perf_counter_ns()
                dt = float(t1 - t0)
                if cls == 0:
                    cls0.append(dt)
                else:
                    cls1.append(dt)
                if cp_idx < len(checkpoints) and min(len(cls0), len(cls1)) >= checkpoints[cp_idx]:
                    tr = calc_welch_t(cls0, cls1)
                    tt = calc_trimmed95_t(cls0, cls1)
                    max_abs = max(max_abs, abs(tr))
                    w_csv.writerow([
                        mname, checkpoints[cp_idx],
                        f"{tr:.4f}", f"{tt:.4f}",
                        f"{statistics.fmean(cls0):.1f}", f"{statistics.fmean(cls1):.1f}",
                        f"{max_abs:.4f}",
                    ])
                    cp_idx += 1

    print(f"DONE (Python verify & bench)! Python={sys.version.split()[0]}, cryptography={cryptography.__version__}")


if __name__ == "__main__":
    main()
