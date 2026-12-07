#pragma once

#include "hash.hpp"
#include "montgomery.hpp"
#include <algorithm>
#include <array>
#include <cstdint>
#include <stdexcept>
#include <utility>
#include <vector>

namespace ecc::curve25519 {

struct EdAffPt {
    U256 x{};
    U256 y{};
};

struct EdExtPt {
    U256 X{};
    U256 Y{};
    U256 Z{};
    U256 T{};
};

struct Params {
    U256 P{};
    U256 L{};
    U256 D{};
    U256 BX{};
    U256 BY{};
    U256 SQRT_M1{};
    U256 P_MINUS_5_DIV_8{};
    U256 A24_MONT{};
    U256 D_MONT{};
    U256 K2D_MONT{};
    EdAffPt B_norm{};
    EdExtPt B_ext_mont{};

    Params() {
        P       = U256::from_hex("7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffed");
        L       = U256::from_hex("1000000000000000000000000000000014def9dea2f79cd65812631a5cf5d3ed");
        D       = U256::from_hex("52036cee2b6ffe738cc740797779e89800700a4d4141d8ab75eb4dca135978a3");
        BX      = U256::from_hex("216936d3cd6e53fec0a4e231fdd6dc5c692cc7609525a7b2c9562d608f25d51a");
        BY      = U256::from_hex("6666666666666666666666666666666666666666666666666666666666666658");
        P_MINUS_5_DIV_8 = U256::from_hex("0ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd");
        // sqrt(-1) = 2^((p-1)/4) mod p
        U256 pm1_div4 = U256::from_hex("1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb");
        SQRT_M1 = pow_mod_u256(U256::from_u64(2), pm1_div4, P);

        MontField<false> f(P, CurveTag::CURVE25519);
        A24_MONT = f.to_mont(U256::from_u64(121665));
        D_MONT = f.to_mont(D);
        K2D_MONT = f.to_mont(add_mod_u256(D, D, P));
        B_norm = EdAffPt{BX, BY};
        U256 bxm = f.to_mont(BX);
        U256 bym = f.to_mont(BY);
        B_ext_mont = EdExtPt{bxm, bym, f.one(), f.mont_mul_raw(bxm, bym)};
    }
};

inline const Params& params() {
    static const Params p;
    return p;
}

// ============================================================================
// A2: X25519 Montgomery Ladder (RFC 7748)
// ============================================================================
inline U256 decode_u_coordinate(const uint8_t u_bytes[32], const U256& p) {
    uint8_t tmp[32];
    std::memcpy(tmp, u_bytes, 32);
    tmp[31] &= 0x7F;
    U256 u = U256::from_le_bytes(tmp);
    while (u >= p) {
        U256 diff{};
        sub256(u, p, diff);
        u = diff;
    }
    return u;
}

inline U256 decode_scalar_25519(const uint8_t k_bytes[32]) {
    uint8_t tmp[32];
    std::memcpy(tmp, k_bytes, 32);
    tmp[0] &= 248;
    tmp[31] &= 127;
    tmp[31] |= 64;
    return U256::from_le_bytes(tmp);
}

inline void encode_u256_le(const U256& u, uint8_t out[32]) {
    u.to_le_bytes(out);
}

template <bool CountOps>
inline U256 x25519_ladder_raw(const U256& k_scalar, const U256& u_norm, const MontField<CountOps>& f) {
    const auto& pr = params();
    U256 a24_m = f.to_mont(U256::from_u64(121665));
    (void)pr;
    U256 x_1 = f.to_mont(u_norm);
    U256 x_2 = f.one();
    U256 z_2 = f.zero();
    U256 x_3 = x_1;
    U256 z_3 = f.one();
    uint64_t swap = 0;

    for (int t = 254; t >= 0; --t) {
        uint64_t k_t = k_scalar.get_bit(t);
        swap ^= k_t;
        f.cswap(x_2, x_3, swap);
        f.cswap(z_2, z_3, swap);
        swap = k_t;

        U256 A = f.add(x_2, z_2);
        U256 AA = f.sqr(A);
        U256 B = f.sub(x_2, z_2);
        U256 BB = f.sqr(B);
        U256 E = f.sub(AA, BB);
        U256 C = f.add(x_3, z_3);
        U256 D = f.sub(x_3, z_3);
        U256 DA = f.mul(D, A);
        U256 CB = f.mul(C, B);
        x_3 = f.sqr(f.add(DA, CB));
        z_3 = f.mul(x_1, f.sqr(f.sub(DA, CB)));
        x_2 = f.mul(AA, BB);
        z_2 = f.mul(E, f.add(AA, f.const_mul_mont(E, a24_m)));
    }
    f.cswap(x_2, x_3, swap);
    f.cswap(z_2, z_3, swap);

    U256 res_m = f.mul(x_2, f.inv_ct_safe(z_2));
    return f.to_normal(res_m);
}

template <bool CountOps>
inline std::array<uint8_t, 32> x25519(const uint8_t k_bytes[32], const uint8_t u_bytes[32],
                                      const MontField<CountOps>& f) {
    U256 k = decode_scalar_25519(k_bytes);
    U256 u = decode_u_coordinate(u_bytes, f.p);
    U256 out_u = x25519_ladder_raw(k, u, f);
    std::array<uint8_t, 32> res{};
    out_u.to_le_bytes(res.data());
    return res;
}

// ============================================================================
// A3: Ed25519 Extended Twisted Edwards Coordinates (X:Y:Z:T), a = -1
// ============================================================================
template <bool CountOps>
inline EdExtPt ed_inf(const MontField<CountOps>& f) {
    return EdExtPt{f.zero(), f.one(), f.one(), f.zero()};
}

template <bool CountOps>
inline EdExtPt ed_from_affine(const EdAffPt& pt_norm, const MontField<CountOps>& f) {
    U256 xm = f.to_mont(pt_norm.x);
    U256 ym = f.to_mont(pt_norm.y);
    return EdExtPt{xm, ym, f.one(), f.mul(xm, ym)};
}

template <bool CountOps>
inline EdExtPt ed_neg(const EdExtPt& p, const MontField<CountOps>& f) {
    return EdExtPt{f.neg(p.X), p.Y, p.Z, f.neg(p.T)};
}

template <bool CountOps>
inline EdAffPt ed_to_affine(const EdExtPt& p, const MontField<CountOps>& f) {
    U256 zi = f.inv(p.Z);
    U256 xm = f.mul(p.X, zi);
    U256 ym = f.mul(p.Y, zi);
    return EdAffPt{f.to_normal(xm), f.to_normal(ym)};
}

// Complete addition formula (2.9): Hisil-Wong-Carter-Dawson 2008 (a = -1)
// 8M + 1*C(2d) + 1*C(2) + 8A
template <bool CountOps>
inline EdExtPt ed_add_complete(const EdExtPt& p1, const EdExtPt& p2,
                               const U256& k2d_m, const MontField<CountOps>& f) {
    U256 A = f.mul(f.sub(p1.Y, p1.X), f.sub(p2.Y, p2.X));
    U256 B = f.mul(f.add(p1.Y, p1.X), f.add(p2.Y, p2.X));
    U256 C = f.const_mul_mont(f.mul(p1.T, p2.T), k2d_m);
    U256 D = f.const_mul(f.mul(p1.Z, p2.Z), 2);
    U256 E = f.sub(B, A);
    U256 F = f.sub(D, C);
    U256 G = f.add(D, C);
    U256 H = f.add(B, A);
    return EdExtPt{
        f.mul(E, F),
        f.mul(G, H),
        f.mul(F, G),
        f.mul(E, H)
    };
}

// Dedicated doubling in Extended Twisted Edwards coordinates (a = -1): 4M + 4S
template <bool CountOps>
inline EdExtPt ed_dbl(const EdExtPt& p, const MontField<CountOps>& f) {
    U256 A = f.sqr(p.X);
    U256 B = f.sqr(p.Y);
    U256 C = f.const_mul(f.sqr(p.Z), 2);
    U256 D = f.neg(A);
    U256 E = f.sub(f.sub(f.sqr(f.add(p.X, p.Y)), A), B);
    U256 G = f.add(D, B);
    U256 F = f.sub(G, C);
    U256 H = f.sub(D, B);
    return EdExtPt{
        f.mul(E, F),
        f.mul(G, H),
        f.mul(F, G),
        f.mul(E, H)
    };
}

// Variant 1: Binary scalar mul using ONLY complete formula (2.9)
template <bool CountOps>
inline EdAffPt ed25519_scalar_mul_complete(const U256& k_in, const EdAffPt& pt_norm, const MontField<CountOps>& f) {
    const auto& pr = params();
    U256 k2d_m = f.to_mont(add_mod_u256(pr.D, pr.D, f.p));
    EdExtPt p_ext = ed_from_affine(pt_norm, f);
    EdExtPt res = ed_inf(f);
    int nbits = k_in.bit_length();
    for (int i = nbits - 1; i >= 0; --i) {
        res = ed_add_complete(res, res, k2d_m, f);
        if (k_in.get_bit(i)) {
            res = ed_add_complete(res, p_ext, k2d_m, f);
        }
    }
    return ed_to_affine(res, f);
}

// Variant 2: w-NAF on Ed25519 (ed_dbl + ed_add_complete)
inline std::vector<int8_t> ed_wnaf(U256 k, int w) {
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
inline EdAffPt ed25519_scalar_mul_wnaf(const U256& k_in, const EdAffPt& pt_norm, const MontField<CountOps>& f, int w = 4) {
    if (k_in.is_zero()) return EdAffPt{U256::zero(), U256::one()};
    const auto& pr = params();
    U256 k2d_m = f.to_mont(add_mod_u256(pr.D, pr.D, f.p));
    EdExtPt p_ext = ed_from_affine(pt_norm, f);
    size_t count = static_cast<size_t>(1) << (w - 2);
    std::vector<EdExtPt> tbl;
    tbl.reserve(count);
    tbl.push_back(p_ext);
    if (count > 1) {
        EdExtPt p2 = ed_dbl(p_ext, f);
        for (size_t i = 1; i < count; ++i) {
            tbl.push_back(ed_add_complete(tbl.back(), p2, k2d_m, f));
        }
    }
    auto digits = ed_wnaf(k_in, w);
    EdExtPt res = ed_inf(f);
    for (size_t idx = digits.size(); idx > 0; --idx) {
        int8_t d = digits[idx - 1];
        res = ed_dbl(res, f);
        if (d > 0) {
            res = ed_add_complete(res, tbl[static_cast<size_t>(d >> 1)], k2d_m, f);
        } else if (d < 0) {
            res = ed_add_complete(res, ed_neg(tbl[static_cast<size_t>((-d) >> 1)], f), k2d_m, f);
        }
    }
    return ed_to_affine(res, f);
}

// Variant 3: Branchless constant-schedule ladder on Ed25519 using complete (2.9) + CSWAP
template <bool CountOps>
inline EdAffPt ed25519_scalar_mul_ladder_ct(const U256& k_in, const EdAffPt& pt_norm, const MontField<CountOps>& f) {
    const auto& pr = params();
    U256 k2d_m = f.to_mont(add_mod_u256(pr.D, pr.D, f.p));
    EdExtPt r0 = ed_inf(f);
    EdExtPt r1 = ed_from_affine(pt_norm, f);
    for (int i = 255; i >= 0; --i) {
        uint64_t bit = k_in.get_bit(i);
        f.cswap(r0.X, r1.X, bit);
        f.cswap(r0.Y, r1.Y, bit);
        f.cswap(r0.Z, r1.Z, bit);
        f.cswap(r0.T, r1.T, bit);
        EdExtPt sum = ed_add_complete(r0, r1, k2d_m, f);
        EdExtPt dbl = ed_add_complete(r0, r0, k2d_m, f);
        r1 = sum;
        r0 = dbl;
        f.cswap(r0.X, r1.X, bit);
        f.cswap(r0.Y, r1.Y, bit);
        f.cswap(r0.Z, r1.Z, bit);
        f.cswap(r0.T, r1.T, bit);
    }
    return ed_to_affine(r0, f);
}

// ============================================================================
// RFC 8032 Ed25519 Encoding, Decoding, Sign & Verify (B2)
// ============================================================================
inline std::array<uint8_t, 32> ed25519_encode_point(const EdAffPt& pt) {
    std::array<uint8_t, 32> out{};
    pt.y.to_le_bytes(out.data());
    out[31] |= static_cast<uint8_t>((pt.x.d[0] & 1ULL) << 7);
    return out;
}

template <bool CountOps>
inline bool ed25519_decode_point(const uint8_t enc[32], const MontField<CountOps>& f, EdAffPt& out) {
    const auto& pr = params();
    uint8_t tmp[32];
    std::memcpy(tmp, enc, 32);
    uint8_t x_lsb = (tmp[31] >> 7) & 1;
    tmp[31] &= 0x7F;
    U256 y = U256::from_le_bytes(tmp);
    if (y >= f.p) return false;

    U256 ym = f.to_mont(y);
    U256 dm = f.to_mont(pr.D);
    U256 y2 = f.mont_mul_raw(ym, ym);
    U256 u = f.sub(y2, f.one());
    U256 v = f.add(f.mont_mul_raw(dm, y2), f.one());
    U256 v2 = f.mont_mul_raw(v, v);
    U256 v3 = f.mont_mul_raw(v2, v);
    U256 v6 = f.mont_mul_raw(v3, v3);
    U256 v7 = f.mont_mul_raw(v6, v);
    U256 uv3 = f.mont_mul_raw(u, v3);
    U256 uv7 = f.mont_mul_raw(u, v7);

    U256 pw = f.one();
    int nbits = pr.P_MINUS_5_DIV_8.bit_length();
    for (int i = nbits - 1; i >= 0; --i) {
        pw = f.mont_mul_raw(pw, pw);
        if (pr.P_MINUS_5_DIV_8.get_bit(i)) pw = f.mont_mul_raw(pw, uv7);
    }
    U256 xm = f.mont_mul_raw(uv3, pw);

    U256 vx2 = f.mont_mul_raw(v, f.mont_mul_raw(xm, xm));
    if (vx2 != u) {
        if (vx2 != f.neg(u)) return false;
        xm = f.mont_mul_raw(xm, f.to_mont(pr.SQRT_M1));
        vx2 = f.mont_mul_raw(v, f.mont_mul_raw(xm, xm));
        if (vx2 != u) return false;
    }
    U256 x = f.to_normal(xm);
    if (x.is_zero() && x_lsb == 1) return false;
    if ((x.d[0] & 1ULL) != x_lsb) x = neg_mod_u256(x, f.p);
    out = EdAffPt{x, y};
    return true;
}

inline U256 reduce_512_le_mod_l(const uint8_t bytes64[64]) {
    const auto& pr = params();
    U512 x{};
    for (int limb = 0; limb < 8; ++limb) {
        uint64_t v = 0;
        size_t off = static_cast<size_t>(limb * 8);
        for (int j = 7; j >= 0; --j) v = (v << 8) | bytes64[off + static_cast<size_t>(j)];
        x.d[limb] = v;
    }
    return mod_reduce_512(x, pr.L);
}

template <bool CountOps>
inline std::array<uint8_t, 32> ed25519_public_key(const uint8_t sk[32], const MontField<CountOps>& f) {
    const auto& pr = params();
    auto h = sha512(sk, 32);
    U256 a = decode_scalar_25519(h.data());
    EdAffPt A = ed25519_scalar_mul_wnaf(a, pr.B_norm, f, 4);
    return ed25519_encode_point(A);
}

template <bool CountOps>
inline std::array<uint8_t, 64> ed25519_sign(const uint8_t sk[32], const uint8_t* msg, size_t msg_len,
                                            const MontField<CountOps>& f) {
    const auto& pr = params();
    auto h = sha512(sk, 32);
    U256 a = decode_scalar_25519(h.data());
    EdAffPt A_pt = ed25519_scalar_mul_wnaf(a, pr.B_norm, f, 4);
    auto A_enc = ed25519_encode_point(A_pt);

    std::vector<uint8_t> buf;
    buf.reserve(32 + msg_len);
    buf.insert(buf.end(), h.begin() + 32, h.end());
    if (msg_len > 0) buf.insert(buf.end(), msg, msg + msg_len);
    auto r_hash = sha512(buf.data(), buf.size());
    U256 r = reduce_512_le_mod_l(r_hash.data());

    EdAffPt R_pt = ed25519_scalar_mul_wnaf(r, pr.B_norm, f, 4);
    auto R_enc = ed25519_encode_point(R_pt);

    buf.clear();
    buf.reserve(64 + msg_len);
    buf.insert(buf.end(), R_enc.begin(), R_enc.end());
    buf.insert(buf.end(), A_enc.begin(), A_enc.end());
    if (msg_len > 0) buf.insert(buf.end(), msg, msg + msg_len);
    auto k_hash = sha512(buf.data(), buf.size());
    U256 k = reduce_512_le_mod_l(k_hash.data());

    U256 S = add_mod_u256(r, mul_mod_u256(k, a, pr.L), pr.L);
    std::array<uint8_t, 64> sig{};
    std::memcpy(sig.data(), R_enc.data(), 32);
    S.to_le_bytes(sig.data() + 32);
    return sig;
}

template <bool CountOps>
inline bool ed25519_verify(const uint8_t pk[32], const uint8_t* msg, size_t msg_len,
                           const uint8_t sig[64], const MontField<CountOps>& f) {
    const auto& pr = params();
    EdAffPt A_pt{}, R_pt{};
    if (!ed25519_decode_point(pk, f, A_pt)) return false;
    if (!ed25519_decode_point(sig, f, R_pt)) return false;
    U256 S = U256::from_le_bytes(sig + 32);
    if (S >= pr.L) return false;

    std::vector<uint8_t> buf;
    buf.reserve(64 + msg_len);
    buf.insert(buf.end(), sig, sig + 32);
    buf.insert(buf.end(), pk, pk + 32);
    if (msg_len > 0) buf.insert(buf.end(), msg, msg + msg_len);
    auto k_hash = sha512(buf.data(), buf.size());
    U256 k = reduce_512_le_mod_l(k_hash.data());

    // Check [S]B == R + [k]A via joint Straus w-NAF or separate w-NAF
    // Compute [S]B - [k]A == R (reduces to checking [S]B == R + [k]A)
    U256 k2d_m = f.to_mont(add_mod_u256(pr.D, pr.D, f.p));
    EdAffPt lhs = ed25519_scalar_mul_wnaf(S, pr.B_norm, f, 4);
    EdAffPt kA = ed25519_scalar_mul_wnaf(k, A_pt, f, 4);
    EdExtPt rhs_ext = ed_add_complete(ed_from_affine(R_pt, f), ed_from_affine(kA, f), k2d_m, f);
    EdAffPt rhs = ed_to_affine(rhs_ext, f);
    return lhs.x == rhs.x && lhs.y == rhs.y;
}

} // namespace ecc::curve25519
