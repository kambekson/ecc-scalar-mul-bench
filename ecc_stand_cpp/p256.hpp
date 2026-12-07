#pragma once

#include "hash.hpp"
#include "montgomery.hpp"
#include <algorithm>
#include <stdexcept>
#include <utility>
#include <vector>

namespace ecc::p256 {

struct AffPt {
    U256 x{};
    U256 y{};
    bool inf = true;
};

struct JacPt {
    U256 x{};
    U256 y{};
    U256 z{};
};

struct RcbPt {
    U256 x{};
    U256 y{};
    U256 z{};
};

struct Params {
    U256 P{};
    U256 A{};
    U256 B{};
    U256 N{};
    U256 GX{};
    U256 GY{};
    U256 B3_MONT{};
    AffPt G_norm{};

    Params() {
        P  = U256::from_hex("ffffffff00000001000000000000000000000000ffffffffffffffffffffffff");
        A  = U256::from_hex("ffffffff00000001000000000000000000000000fffffffffffffffffffffffc"); // P - 3
        B  = U256::from_hex("5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b");
        N  = U256::from_hex("ffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551");
        GX = U256::from_hex("6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296");
        GY = U256::from_hex("4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5");
        MontField<false> f(P, CurveTag::P256);
        U256 b3 = add_mod_u256(add_mod_u256(B, B, P), B, P);
        B3_MONT = f.to_mont(b3);
        G_norm = AffPt{GX, GY, false};
    }
};

inline const Params& params() {
    static const Params p;
    return p;
}

template <bool CountOps>
inline bool is_on_curve_norm(const AffPt& pt, const MontField<CountOps>& f) {
    if (pt.inf) return true;
    const auto& pr = params();
    if (pt.x >= f.p || pt.y >= f.p) return false;
    U256 x = f.to_mont(pt.x);
    U256 y = f.to_mont(pt.y);
    U256 a = f.to_mont(pr.A);
    U256 b = f.to_mont(pr.B);
    U256 y2 = f.mont_mul_raw(y, y);
    U256 x2 = f.mont_mul_raw(x, x);
    U256 x3 = f.mont_mul_raw(x2, x);
    U256 ax = f.mont_mul_raw(a, x);
    U256 rhs = add_mod_u256(add_mod_u256(f.to_normal(x3), f.to_normal(ax), f.p), f.to_normal(b), f.p);
    return f.to_normal(y2) == rhs;
}

template <bool CountOps>
inline AffPt to_mont_pt(const AffPt& pt, const MontField<CountOps>& f) {
    if (pt.inf) return pt;
    return AffPt{f.to_mont(pt.x), f.to_mont(pt.y), false};
}

template <bool CountOps>
inline AffPt to_normal_pt(const AffPt& pt, const MontField<CountOps>& f) {
    if (pt.inf) return pt;
    return AffPt{f.to_normal(pt.x), f.to_normal(pt.y), false};
}

template <bool CountOps>
inline AffPt affine_neg(const AffPt& pt, const MontField<CountOps>& f) {
    if (pt.inf) return pt;
    return AffPt{pt.x, f.neg(pt.y), false};
}

template <bool CountOps>
inline AffPt affine_add(const AffPt& p1, const AffPt& p2, const MontField<CountOps>& f) {
    if (p1.inf) return p2;
    if (p2.inf) return p1;
    const auto& pr = params();
    U256 a_m = f.to_mont(pr.A);
    if (p1.x == p2.x) {
        if (f.add(p1.y, p2.y).is_zero()) return AffPt{};
        if (p1.y.is_zero()) return AffPt{};
        U256 num = f.add(f.const_mul(f.sqr(p1.x), 3), a_m);
        U256 den = f.const_mul(p1.y, 2);
        U256 lam = f.mul(num, f.inv(den));
        U256 x3 = f.sub(f.sub(f.sqr(lam), p1.x), p1.x);
        U256 y3 = f.sub(f.mul(lam, f.sub(p1.x, x3)), p1.y);
        return AffPt{x3, y3, false};
    }
    U256 lam = f.mul(f.sub(p2.y, p1.y), f.inv(f.sub(p2.x, p1.x)));
    U256 x3 = f.sub(f.sub(f.sqr(lam), p1.x), p2.x);
    U256 y3 = f.sub(f.mul(lam, f.sub(p1.x, x3)), p1.y);
    return AffPt{x3, y3, false};
}

// ============================================================================
// Jacobian coordinates for a = -3 (EFD dbl-2001-b: 3M + 5S, madd-2007-bl: 8M + 3S)
// ============================================================================
template <bool CountOps>
inline JacPt jac_inf(const MontField<CountOps>& f) {
    return JacPt{f.one(), f.one(), f.zero()};
}

template <bool CountOps>
inline JacPt jac_from_affine(const AffPt& pt, const MontField<CountOps>& f) {
    if (pt.inf) return jac_inf(f);
    return JacPt{pt.x, pt.y, f.one()};
}

template <bool CountOps>
inline AffPt jac_to_affine(const JacPt& pt, const MontField<CountOps>& f) {
    if (pt.z.is_zero()) return AffPt{};
    U256 z_inv = f.inv(pt.z);
    U256 z2 = f.sqr(z_inv);
    U256 z3 = f.mul(z2, z_inv);
    return AffPt{f.mul(pt.x, z2), f.mul(pt.y, z3), false};
}

template <bool CountOps>
inline JacPt jac_dbl_am3(const JacPt& pt, const MontField<CountOps>& f) {
    if (pt.z.is_zero() || pt.y.is_zero()) return jac_inf(f);
    U256 delta = f.sqr(pt.z);
    U256 gamma = f.sqr(pt.y);
    U256 beta = f.mul(pt.x, gamma);
    U256 alpha = f.const_mul(f.mul(f.sub(pt.x, delta), f.add(pt.x, delta)), 3);
    U256 x3 = f.sub(f.sqr(alpha), f.const_mul(beta, 8));
    U256 z3 = f.sub(f.sub(f.sqr(f.add(pt.y, pt.z)), gamma), delta);
    U256 y3 = f.sub(f.mul(alpha, f.sub(f.const_mul(beta, 4), x3)), f.const_mul(f.sqr(gamma), 8));
    return JacPt{x3, y3, z3};
}

template <bool CountOps>
inline JacPt jac_madd(const JacPt& p1, const AffPt& p2_aff, const MontField<CountOps>& f) {
    if (p2_aff.inf) return p1;
    if (p1.z.is_zero()) return JacPt{p2_aff.x, p2_aff.y, f.one()};
    U256 z1z1 = f.sqr(p1.z);
    U256 u2 = f.mul(p2_aff.x, z1z1);
    U256 s2 = f.mul(p2_aff.y, f.mul(p1.z, z1z1));
    U256 h = f.sub(u2, p1.x);
    U256 r = f.sub(s2, p1.y);
    if (h.is_zero()) {
        if (r.is_zero()) return jac_dbl_am3(p1, f);
        return jac_inf(f);
    }
    U256 hh = f.sqr(h);
    U256 hhh = f.mul(h, hh);
    U256 v = f.mul(p1.x, hh);
    U256 x3 = f.sub(f.sub(f.sqr(r), hhh), f.const_mul(v, 2));
    U256 y3 = f.sub(f.mul(r, f.sub(v, x3)), f.mul(p1.y, hhh));
    U256 z3 = f.mul(p1.z, h);
    return JacPt{x3, y3, z3};
}

// ============================================================================
// Complete RCB addition for general a = -3 (formula 2.10)
// ============================================================================
template <bool CountOps>
inline RcbPt rcb_inf(const MontField<CountOps>& f) {
    return RcbPt{f.zero(), f.one(), f.zero()};
}

template <bool CountOps>
inline RcbPt rcb_from_affine(const AffPt& pt, const MontField<CountOps>& f) {
    if (pt.inf) return rcb_inf(f);
    return RcbPt{pt.x, pt.y, f.one()};
}

template <bool CountOps>
inline AffPt rcb_to_affine(const RcbPt& pt, const MontField<CountOps>& f) {
    if (pt.z.is_zero()) return AffPt{};
    U256 z_inv = f.inv(pt.z);
    return AffPt{f.mul(pt.x, z_inv), f.mul(pt.y, z_inv), false};
}

// Formula (2.10) specialized for a = -3
template <bool CountOps>
inline RcbPt rcb_add_am3(const RcbPt& q, const RcbPt& r, const U256& b3_m, const MontField<CountOps>& f) {
    U256 u = f.mul(q.x, r.x);
    U256 v = f.mul(q.y, r.y);
    U256 w = f.mul(q.z, r.z);
    U256 rr = f.sub(f.sub(f.mul(f.add(q.x, q.y), f.add(r.x, r.y)), u), v);
    U256 s  = f.sub(f.sub(f.mul(f.add(q.x, q.z), f.add(r.x, r.z)), u), w);
    U256 t  = f.sub(f.sub(f.mul(f.add(q.y, q.z), f.add(r.y, r.z)), v), w);
    U256 b3w = f.const_mul_mont(w, b3_m);
    U256 b3s = f.const_mul_mont(s, b3_m);
    U256 neg3s = f.neg(f.const_mul(s, 3));
    U256 h = f.add(neg3s, b3w);
    U256 ff = f.sub(v, h);
    U256 gg = f.add(v, h);
    U256 w3 = f.const_mul(w, 3);
    U256 j = f.sub(f.const_mul(u, 3), w3);               // 3*u - 3*w
    U256 ell = f.sub(b3s, f.const_mul(f.add(u, w3), 3)); // 3b*s - 3*(u + 3*w)
    return RcbPt{
        f.sub(f.mul(rr, ff), f.mul(t, ell)),
        f.add(f.mul(ff, gg), f.mul(j, ell)),
        f.add(f.mul(t, gg), f.mul(rr, j))
    };
}

inline std::vector<int8_t> wnaf(U256 k, int w) {
    std::vector<int8_t> out;
    out.reserve(258);
    int mask = (1 << w) - 1;
    int half = 1 << (w - 1);
    int mod_w = 1 << w;
    while (!k.is_zero()) {
        int8_t d = 0;
        if (k.is_odd()) {
            int rem = static_cast<int>(k.d[0] & static_cast<uint64_t>(mask));
            if (rem >= half) rem -= mod_w;
            d = static_cast<int8_t>(rem);
            if (d > 0) {
                U256 dv = U256::from_u64(static_cast<uint64_t>(d));
                U256 tmp{};
                sub256(k, dv, tmp);
                k = tmp;
            } else if (d < 0) {
                U256 dv = U256::from_u64(static_cast<uint64_t>(-d));
                U256 tmp{};
                add256(k, dv, tmp);
                k = tmp;
            }
        }
        out.push_back(d);
        k.shr1();
    }
    return out;
}

template <bool CountOps>
inline AffPt scalar_mul_jacobian(const U256& k_in, const AffPt& pt_norm, const MontField<CountOps>& f) {
    const auto& pr = params();
    U256 k = (k_in >= pr.N) ? mod_reduce_512(U512{{k_in.d[0], k_in.d[1], k_in.d[2], k_in.d[3], 0, 0, 0, 0}}, pr.N) : k_in;
    if (k.is_zero() || pt_norm.inf) return AffPt{};
    AffPt pt = to_mont_pt(pt_norm, f);
    JacPt res = jac_inf(f);
    int nbits = k.bit_length();
    for (int i = nbits - 1; i >= 0; --i) {
        res = jac_dbl_am3(res, f);
        if (k.get_bit(i)) res = jac_madd(res, pt, f);
    }
    return to_normal_pt(jac_to_affine(res, f), f);
}

template <bool CountOps>
inline AffPt scalar_mul_wnaf(const U256& k_in, const AffPt& pt_norm, const MontField<CountOps>& f, int w = 4) {
    const auto& pr = params();
    U256 k = (k_in >= pr.N) ? mod_reduce_512(U512{{k_in.d[0], k_in.d[1], k_in.d[2], k_in.d[3], 0, 0, 0, 0}}, pr.N) : k_in;
    if (k.is_zero() || pt_norm.inf) return AffPt{};
    AffPt pt = to_mont_pt(pt_norm, f);
    size_t count = static_cast<size_t>(1) << (w - 2);
    std::vector<AffPt> tbl;
    tbl.reserve(count);
    if (count == 1) {
        tbl.push_back(pt);
    } else {
        JacPt p2_j = jac_dbl_am3(jac_from_affine(pt, f), f);
        AffPt p2_a = jac_to_affine(p2_j, f);
        std::vector<JacPt> jpts;
        jpts.reserve(count);
        jpts.push_back(jac_from_affine(pt, f));
        for (size_t i = 1; i < count; ++i) jpts.push_back(jac_madd(jpts.back(), p2_a, f));
        std::vector<U256> zs;
        for (size_t i = 1; i < count; ++i) zs.push_back(jpts[i].z);
        auto zinvs = f.batch_inv(zs);
        tbl.push_back(pt);
        for (size_t i = 1; i < count; ++i) {
            U256 zi = zinvs[i - 1];
            U256 zi2 = f.sqr(zi);
            U256 zi3 = f.mul(zi2, zi);
            tbl.push_back(AffPt{f.mul(jpts[i].x, zi2), f.mul(jpts[i].y, zi3), false});
        }
    }
    auto digits = wnaf(k, w);
    JacPt res = jac_inf(f);
    for (size_t idx = digits.size(); idx > 0; --idx) {
        int8_t d = digits[idx - 1];
        res = jac_dbl_am3(res, f);
        if (d > 0) res = jac_madd(res, tbl[static_cast<size_t>(d >> 1)], f);
        else if (d < 0) {
            const AffPt& q = tbl[static_cast<size_t>((-d) >> 1)];
            res = jac_madd(res, AffPt{q.x, f.neg(q.y), false}, f);
        }
    }
    return to_normal_pt(jac_to_affine(res, f), f);
}

template <bool CountOps>
inline AffPt scalar_mul_rcb_binary(const U256& k_in, const AffPt& pt_norm, const MontField<CountOps>& f) {
    const auto& pr = params();
    U256 k = (k_in >= pr.N) ? mod_reduce_512(U512{{k_in.d[0], k_in.d[1], k_in.d[2], k_in.d[3], 0, 0, 0, 0}}, pr.N) : k_in;
    if (k.is_zero() || pt_norm.inf) return AffPt{};
    U256 b3_m = f.to_mont(add_mod_u256(add_mod_u256(pr.B, pr.B, f.p), pr.B, f.p));
    RcbPt p_proj = rcb_from_affine(to_mont_pt(pt_norm, f), f);
    RcbPt res = rcb_inf(f);
    int nbits = k.bit_length();
    for (int i = nbits - 1; i >= 0; --i) {
        res = rcb_add_am3(res, res, b3_m, f);
        if (k.get_bit(i)) res = rcb_add_am3(res, p_proj, b3_m, f);
    }
    return to_normal_pt(rcb_to_affine(res, f), f);
}

template <bool CountOps>
inline AffPt scalar_mul_rcb_ladder(const U256& k_in, const AffPt& pt_norm, const MontField<CountOps>& f) {
    const auto& pr = params();
    U256 k = (k_in >= pr.N) ? mod_reduce_512(U512{{k_in.d[0], k_in.d[1], k_in.d[2], k_in.d[3], 0, 0, 0, 0}}, pr.N) : k_in;
    if (k.is_zero() || pt_norm.inf) return AffPt{};
    U256 b3_m = f.to_mont(add_mod_u256(add_mod_u256(pr.B, pr.B, f.p), pr.B, f.p));
    RcbPt r0 = rcb_inf(f);
    RcbPt r1 = rcb_from_affine(to_mont_pt(pt_norm, f), f);
    for (int i = 255; i >= 0; --i) {
        uint64_t bit = k.get_bit(i);
        f.cswap(r0.x, r1.x, bit);
        f.cswap(r0.y, r1.y, bit);
        f.cswap(r0.z, r1.z, bit);
        RcbPt sum = rcb_add_am3(r0, r1, b3_m, f);
        RcbPt dbl = rcb_add_am3(r0, r0, b3_m, f);
        r1 = sum;
        r0 = dbl;
        f.cswap(r0.x, r1.x, bit);
        f.cswap(r0.y, r1.y, bit);
        f.cswap(r0.z, r1.z, bit);
    }
    return to_normal_pt(rcb_to_affine(r0, f), f);
}

template <bool CountOps>
inline AffPt double_mul_separate_wnaf(const U256& u1, const AffPt& p_norm,
                                      const U256& u2, const AffPt& q_norm,
                                      const MontField<CountOps>& f, int w = 4) {
    AffPt r1 = scalar_mul_wnaf(u1, p_norm, f, w);
    AffPt r2 = scalar_mul_wnaf(u2, q_norm, f, w);
    return to_normal_pt(affine_add(to_mont_pt(r1, f), to_mont_pt(r2, f), f), f);
}

template <bool CountOps>
inline AffPt double_mul_straus_wnaf(const U256& u1_in, const AffPt& p_norm,
                                    const U256& u2_in, const AffPt& q_norm,
                                    const MontField<CountOps>& f, int w = 4) {
    const auto& pr = params();
    U256 u1 = (u1_in >= pr.N) ? mod_reduce_512(U512{{u1_in.d[0], u1_in.d[1], u1_in.d[2], u1_in.d[3], 0, 0, 0, 0}}, pr.N) : u1_in;
    U256 u2 = (u2_in >= pr.N) ? mod_reduce_512(U512{{u2_in.d[0], u2_in.d[1], u2_in.d[2], u2_in.d[3], 0, 0, 0, 0}}, pr.N) : u2_in;
    AffPt pm = to_mont_pt(p_norm, f);
    AffPt qm = to_mont_pt(q_norm, f);
    if (u1.is_zero() || pm.inf) return scalar_mul_wnaf(u2, q_norm, f, w);
    if (u2.is_zero() || qm.inf) return scalar_mul_wnaf(u1, p_norm, f, w);

    size_t count = static_cast<size_t>(1) << (w - 2);
    std::vector<AffPt> tbl1(count), tbl2(count);
    if (count == 1) {
        tbl1[0] = pm;
        tbl2[0] = qm;
    } else {
        JacPt d1_j = jac_dbl_am3(jac_from_affine(pm, f), f);
        JacPt d2_j = jac_dbl_am3(jac_from_affine(qm, f), f);
        auto dinvs = f.batch_inv({d1_j.z, d2_j.z});
        auto finish_dbl = [&](const JacPt& dj, const U256& zi) {
            U256 zi2 = f.sqr(zi);
            U256 zi3 = f.mul(zi2, zi);
            return AffPt{f.mul(dj.x, zi2), f.mul(dj.y, zi3), false};
        };
        AffPt d1 = finish_dbl(d1_j, dinvs[0]);
        AffPt d2 = finish_dbl(d2_j, dinvs[1]);

        std::vector<JacPt> j1(count), j2(count);
        j1[0] = jac_from_affine(pm, f);
        j2[0] = jac_from_affine(qm, f);
        for (size_t i = 1; i < count; ++i) {
            j1[i] = jac_madd(j1[i - 1], d1, f);
            j2[i] = jac_madd(j2[i - 1], d2, f);
        }
        std::vector<U256> zs;
        zs.reserve(2 * (count - 1));
        for (size_t i = 1; i < count; ++i) zs.push_back(j1[i].z);
        for (size_t i = 1; i < count; ++i) zs.push_back(j2[i].z);
        auto zinvs = f.batch_inv(zs);
        tbl1[0] = pm;
        tbl2[0] = qm;
        for (size_t i = 1; i < count; ++i) {
            U256 zi = zinvs[i - 1];
            U256 zi2 = f.sqr(zi);
            U256 zi3 = f.mul(zi2, zi);
            tbl1[i] = AffPt{f.mul(j1[i].x, zi2), f.mul(j1[i].y, zi3), false};
        }
        for (size_t i = 1; i < count; ++i) {
            U256 zi = zinvs[(count - 1) + (i - 1)];
            U256 zi2 = f.sqr(zi);
            U256 zi3 = f.mul(zi2, zi);
            tbl2[i] = AffPt{f.mul(j2[i].x, zi2), f.mul(j2[i].y, zi3), false};
        }
    }

    auto dig1 = wnaf(u1, w);
    auto dig2 = wnaf(u2, w);
    size_t max_len = std::max(dig1.size(), dig2.size());
    JacPt res = jac_inf(f);
    for (size_t idx = max_len; idx > 0; --idx) {
        size_t pos = idx - 1;
        res = jac_dbl_am3(res, f);
        if (pos < dig1.size() && dig1[pos] != 0) {
            int8_t d = dig1[pos];
            if (d > 0) res = jac_madd(res, tbl1[static_cast<size_t>(d >> 1)], f);
            else {
                const AffPt& q = tbl1[static_cast<size_t>((-d) >> 1)];
                res = jac_madd(res, AffPt{q.x, f.neg(q.y), false}, f);
            }
        }
        if (pos < dig2.size() && dig2[pos] != 0) {
            int8_t d = dig2[pos];
            if (d > 0) res = jac_madd(res, tbl2[static_cast<size_t>(d >> 1)], f);
            else {
                const AffPt& q = tbl2[static_cast<size_t>((-d) >> 1)];
                res = jac_madd(res, AffPt{q.x, f.neg(q.y), false}, f);
            }
        }
    }
    return to_normal_pt(jac_to_affine(res, f), f);
}

struct ECDSASig {
    U256 r{};
    U256 s{};
    U256 k_used{};
};

template <bool CountOps>
inline ECDSASig ecdsa_sign_p256(const U256& priv_d, const uint8_t* msg, size_t msg_len,
                                 const MontField<CountOps>& f) {
    const auto& pr = params();
    auto h1 = sha256(msg, msg_len);
    U256 z = U256::from_be_bytes(h1.data());
    if (z >= pr.N) {
        U256 tmp{};
        sub256(z, pr.N, tmp);
        z = tmp;
    }
    U256 k = rfc6979_generate_k_sha256(priv_d, h1, pr.N);
    AffPt R = scalar_mul_wnaf(k, pr.G_norm, f, 4);
    U256 r = (R.x >= pr.N) ? sub_mod_u256(R.x, pr.N, pr.N) : R.x;
    U256 k_inv = inv_mod_prime_u256(k, pr.N);
    U256 rd = mul_mod_u256(r, priv_d, pr.N);
    U256 sum = add_mod_u256(z, rd, pr.N);
    U256 s = mul_mod_u256(k_inv, sum, pr.N);
    return ECDSASig{r, s, k};
}

template <bool CountOps>
inline bool ecdsa_verify_p256(const AffPt& pub_norm, const uint8_t* msg, size_t msg_len,
                              const ECDSASig& sig, const MontField<CountOps>& f, bool use_straus = true) {
    const auto& pr = params();
    if (pub_norm.inf || !is_on_curve_norm(pub_norm, f)) return false;
    if (sig.r.is_zero() || sig.r >= pr.N || sig.s.is_zero() || sig.s >= pr.N) return false;
    auto h1 = sha256(msg, msg_len);
    U256 z = U256::from_be_bytes(h1.data());
    if (z >= pr.N) {
        U256 tmp{};
        sub256(z, pr.N, tmp);
        z = tmp;
    }
    U256 w = inv_mod_prime_u256(sig.s, pr.N);
    U256 u1 = mul_mod_u256(z, w, pr.N);
    U256 u2 = mul_mod_u256(sig.r, w, pr.N);
    AffPt pt = use_straus
        ? double_mul_straus_wnaf(u1, pr.G_norm, u2, pub_norm, f, 4)
        : double_mul_separate_wnaf(u1, pr.G_norm, u2, pub_norm, f, 4);
    if (pt.inf) return false;
    U256 v = (pt.x >= pr.N) ? sub_mod_u256(pt.x, pr.N, pr.N) : pt.x;
    return v == sig.r;
}

} // namespace ecc::p256
