#pragma once

#include "hash.hpp"
#include "montgomery.hpp"
#include <algorithm>
#include <array>
#include <bit>
#include <cmath>
#include <stdexcept>
#include <utility>
#include <vector>

namespace ecc::secp256k1 {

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

struct GLVSplit {
    bool k1_neg = false;
    U256 k1_abs{};
    bool k2_neg = false;
    U256 k2_abs{};
};

struct Params {
    U256 P{};
    U256 N{};
    U256 GX{};
    U256 GY{};
    U256 BETA{};
    U256 LAMBDA{};
    U256 A1{};
    U256 NEG_B1{}; // -b1 > 0
    U256 A2{};
    U256 B2{};
    U256 G1{};     // round(B2 * 2^384 / N)
    U256 G2{};     // round((-B1) * 2^384 / N)
    U256 BETA_MONT{};
    U256 B_MONT{};
    AffPt G_norm{};
    AffPt G_mont{};

    Params() {
        P      = U256::from_hex("fffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2f");
        N      = U256::from_hex("fffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141");
        GX     = U256::from_hex("79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798");
        GY     = U256::from_hex("483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8");
        BETA   = U256::from_hex("7ae96a2b657c07106e64479eac3434e99cf0497512f58995c1396c28719501ee");
        LAMBDA = U256::from_hex("5363ad4cc05c30e0a5261c028812645a122e22ea20816678df02967c1b23bd72");
        A1     = U256::from_hex("3086d221a7d46bcde86c90e49284eb15");
        NEG_B1 = U256::from_hex("e4437ed6010e88286f547fa90abfe4c3");
        A2     = U256::from_hex("114ca50f7a8e2f3f657c1108d9d44cfd8");
        B2     = A1;

        // Compute G1 = round(B2 * 2^384 / N) and G2 = round(NEG_B1 * 2^384 / N)
        U256 half_n = N;
        half_n.shr1();
        U512 half_n512{};
        for (int i = 0; i < 4; ++i) half_n512.d[i] = half_n.d[i];

        auto compute_g = [&](const U256& v) -> U256 {
            U512 num{};
            num.d[6] = v.d[0];
            num.d[7] = v.d[1];
            U512 num_r{};
            add512(num, half_n512, num_r);
            U512 q{};
            U256 r{};
            div_u512_u256(num_r, N, q, r);
            return q.low256();
        };
        G1 = compute_g(B2);
        G2 = compute_g(NEG_B1);

        MontField<false> f(P, CurveTag::SECP256K1);
        BETA_MONT = f.to_mont(BETA);
        B_MONT = f.to_mont(U256::from_u64(7));
        G_norm = AffPt{GX, GY, false};
        G_mont = AffPt{f.to_mont(GX), f.to_mont(GY), false};
    }
};

inline const Params& params() {
    static const Params p;
    return p;
}

template <bool CountOps>
inline bool is_on_curve_norm(const AffPt& pt, const MontField<CountOps>& f, uint64_t b_val = 7) {
    if (pt.inf) return true;
    if (pt.x >= f.p || pt.y >= f.p) return false;
    U256 x = f.to_mont(pt.x);
    U256 y = f.to_mont(pt.y);
    U256 b = f.to_mont(U256::from_u64(b_val));
    U256 y2 = f.mont_mul_raw(y, y);
    U256 x2 = f.mont_mul_raw(x, x);
    U256 x3 = f.mont_mul_raw(x2, x);
    U256 rhs = add_mod_u256(x3, b, f.p);
    return f.to_normal(y2) == f.to_normal(rhs);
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

// ============================================================================
// Affine arithmetic (Montgomery field elements)
// ============================================================================
template <bool CountOps>
inline AffPt affine_neg(const AffPt& pt, const MontField<CountOps>& f) {
    if (pt.inf) return pt;
    return AffPt{pt.x, f.neg(pt.y), false};
}

template <bool CountOps>
inline AffPt affine_dbl(const AffPt& pt, const MontField<CountOps>& f) {
    if (pt.inf) return pt;
    if (pt.y.is_zero()) return AffPt{};
    U256 x1_sq = f.sqr(pt.x);
    U256 num = f.const_mul(x1_sq, 3);
    U256 den = f.const_mul(pt.y, 2);
    U256 lam = f.mul(num, f.inv(den));
    U256 x3 = f.sub(f.sub(f.sqr(lam), pt.x), pt.x);
    U256 y3 = f.sub(f.mul(lam, f.sub(pt.x, x3)), pt.y);
    return AffPt{x3, y3, false};
}

template <bool CountOps>
inline AffPt affine_add(const AffPt& p1, const AffPt& p2, const MontField<CountOps>& f) {
    if (p1.inf) return p2;
    if (p2.inf) return p1;
    if (p1.x == p2.x) {
        if (f.add(p1.y, p2.y).is_zero()) return AffPt{};
        return affine_dbl(p1, f);
    }
    U256 lam = f.mul(f.sub(p2.y, p1.y), f.inv(f.sub(p2.x, p1.x)));
    U256 x3 = f.sub(f.sub(f.sqr(lam), p1.x), p2.x);
    U256 y3 = f.sub(f.mul(lam, f.sub(p1.x, x3)), p1.y);
    return AffPt{x3, y3, false};
}

// ============================================================================
// Jacobian coordinates (a = 0, EFD dbl-2009-l + madd-2007-bl)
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
inline JacPt jac_dbl_a0(const JacPt& pt, const MontField<CountOps>& f) {
    if (pt.z.is_zero() || pt.y.is_zero()) return jac_inf(f);
    U256 a_ = f.sqr(pt.x);
    U256 b_ = f.sqr(pt.y);
    U256 c_ = f.sqr(b_);
    U256 d_ = f.const_mul(f.sub(f.sub(f.sqr(f.add(pt.x, b_)), a_), c_), 2);
    U256 e_ = f.const_mul(a_, 3);
    U256 f_ = f.sqr(e_);
    U256 x3 = f.sub(f_, f.const_mul(d_, 2));
    U256 y3 = f.sub(f.mul(e_, f.sub(d_, x3)), f.const_mul(c_, 8));
    U256 z3 = f.const_mul(f.mul(pt.y, pt.z), 2);
    return JacPt{x3, y3, z3};
}

template <bool CountOps>
inline JacPt jac_madd_a0(const JacPt& p1, const AffPt& p2_aff, const MontField<CountOps>& f) {
    if (p2_aff.inf) return p1;
    if (p1.z.is_zero()) return JacPt{p2_aff.x, p2_aff.y, f.one()};
    U256 z1z1 = f.sqr(p1.z);
    U256 u2 = f.mul(p2_aff.x, z1z1);
    U256 s2 = f.mul(p2_aff.y, f.mul(p1.z, z1z1));
    U256 h = f.sub(u2, p1.x);
    U256 r = f.sub(s2, p1.y);
    if (h.is_zero()) {
        if (r.is_zero()) return jac_dbl_a0(p1, f);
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
// Complete RCB addition (a = 0, standard projective coordinates)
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

template <bool CountOps>
inline RcbPt rcb_add_a0(const RcbPt& q, const RcbPt& r, const MontField<CountOps>& f, uint64_t b = 7) {
    U256 u = f.mul(q.x, r.x);
    U256 v = f.mul(q.y, r.y);
    U256 w = f.mul(q.z, r.z);
    U256 rr = f.sub(f.sub(f.mul(f.add(q.x, q.y), f.add(r.x, r.y)), u), v);
    U256 s  = f.sub(f.sub(f.mul(f.add(q.x, q.z), f.add(r.x, r.z)), u), w);
    U256 t  = f.sub(f.sub(f.mul(f.add(q.y, q.z), f.add(r.y, r.z)), v), w);
    uint64_t b3 = 3 * b;
    U256 h  = f.const_mul(w, b3);
    U256 ff = f.sub(v, h);
    U256 gg = f.add(v, h);
    U256 j  = f.const_mul(u, 3);
    U256 ell = f.const_mul(s, b3);
    return RcbPt{
        f.sub(f.mul(rr, ff), f.mul(t, ell)),
        f.add(f.mul(ff, gg), f.mul(j, ell)),
        f.add(f.mul(t, gg), f.mul(rr, j))
    };
}

// ============================================================================
// Scalar normalization, w-NAF encoding & GLV decomposition
// ============================================================================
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

// Fast Babai GLV decomposition: k = k1 + k2*LAMBDA (mod N)
inline GLVSplit glv_decompose(const U256& k_in) {
    const auto& pr = params();
    U256 k = (k_in >= pr.N) ? mod_reduce_512(U512{{k_in.d[0], k_in.d[1], k_in.d[2], k_in.d[3], 0, 0, 0, 0}}, pr.N) : k_in;
    auto approx_quot = [](const U256& scalar, const U256& g) -> U256 {
        U512 p = mul_u256(scalar, g);
        U256 c{{p.d[6], p.d[7], 0, 0}};
        uint64_t rnd = (p.d[5] >> 63) & 1ULL;
        if (rnd) {
            U256 tmp{};
            add256(c, U256::one(), tmp);
            c = tmp;
        }
        return c;
    };
    U256 c1 = approx_quot(k, pr.G1);
    U256 c2 = approx_quot(k, pr.G2);

    // k1 = k - c1*A1 - c2*A2 (in 512-bit signed arithmetic)
    U512 k_512{{k.d[0], k.d[1], k.d[2], k.d[3], 0, 0, 0, 0}};
    U512 t1 = mul_u256(c1, pr.A1);
    U512 t2 = mul_u256(c2, pr.A2);
    U512 t_sum{};
    add512(t1, t2, t_sum);

    GLVSplit res{};
    if (k_512.cmp(t_sum) >= 0) {
        U512 diff{};
        sub512(k_512, t_sum, diff);
        res.k1_neg = false;
        res.k1_abs = diff.low256();
    } else {
        U512 diff{};
        sub512(t_sum, k_512, diff);
        res.k1_neg = true;
        res.k1_abs = diff.low256();
    }

    // k2 = c1 * (-B1) - c2 * B2
    U512 u1 = mul_u256(c1, pr.NEG_B1);
    U512 u2 = mul_u256(c2, pr.B2);
    if (u1.cmp(u2) >= 0) {
        U512 diff{};
        sub512(u1, u2, diff);
        res.k2_neg = false;
        res.k2_abs = diff.low256();
    } else {
        U512 diff{};
        sub512(u2, u1, diff);
        res.k2_neg = true;
        res.k2_abs = diff.low256();
    }
    return res;
}

template <bool CountOps>
inline std::pair<U256, AffPt> normalize_scalar_pt(const U256& k_in, bool k_neg,
                                                  const AffPt& pt_mont, const MontField<CountOps>& f) {
    if (pt_mont.inf || k_in.is_zero()) return {U256::zero(), AffPt{}};
    const auto& pr = params();
    U256 k = (k_in >= pr.N) ? mod_reduce_512(U512{{k_in.d[0], k_in.d[1], k_in.d[2], k_in.d[3], 0, 0, 0, 0}}, pr.N) : k_in;
    if (k.is_zero()) return {U256::zero(), AffPt{}};
    if (k_neg) return {k, affine_neg(pt_mont, f)};
    return {k, pt_mont};
}

// ============================================================================
// Variable-base scalar multiplication methods (inputs & outputs in normal domain)
// ============================================================================
template <bool CountOps>
inline AffPt scalar_mul_affine(const U256& k_in, const AffPt& pt_norm, const MontField<CountOps>& f, bool k_neg = false) {
    auto [k, pt] = normalize_scalar_pt(k_in, k_neg, to_mont_pt(pt_norm, f), f);
    if (k.is_zero() || pt.inf) return AffPt{};
    AffPt res{};
    int nbits = k.bit_length();
    for (int i = nbits - 1; i >= 0; --i) {
        res = affine_dbl(res, f);
        if (k.get_bit(i)) res = affine_add(res, pt, f);
    }
    return to_normal_pt(res, f);
}

template <bool CountOps>
inline AffPt scalar_mul_jacobian(const U256& k_in, const AffPt& pt_norm, const MontField<CountOps>& f, bool k_neg = false) {
    auto [k, pt] = normalize_scalar_pt(k_in, k_neg, to_mont_pt(pt_norm, f), f);
    if (k.is_zero() || pt.inf) return AffPt{};
    JacPt res = jac_inf(f);
    int nbits = k.bit_length();
    for (int i = nbits - 1; i >= 0; --i) {
        res = jac_dbl_a0(res, f);
        if (k.get_bit(i)) res = jac_madd_a0(res, pt, f);
    }
    return to_normal_pt(jac_to_affine(res, f), f);
}

template <bool CountOps>
inline std::vector<AffPt> build_wnaf_table_mont(const AffPt& pt_mont, int w, const MontField<CountOps>& f) {
    size_t count = static_cast<size_t>(1) << (w - 2);
    if (count == 1) return {pt_mont};
    JacPt p2_jac = jac_dbl_a0(jac_from_affine(pt_mont, f), f);
    AffPt p2_aff = jac_to_affine(p2_jac, f);
    std::vector<JacPt> jac_pts;
    jac_pts.reserve(count);
    jac_pts.push_back(jac_from_affine(pt_mont, f));
    for (size_t i = 1; i < count; ++i) {
        jac_pts.push_back(jac_madd_a0(jac_pts.back(), p2_aff, f));
    }
    std::vector<U256> zs;
    zs.reserve(count - 1);
    for (size_t i = 1; i < count; ++i) zs.push_back(jac_pts[i].z);
    auto z_invs = f.batch_inv(zs);
    std::vector<AffPt> table;
    table.reserve(count);
    table.push_back(pt_mont);
    for (size_t i = 1; i < count; ++i) {
        U256 zi = z_invs[i - 1];
        U256 zi2 = f.sqr(zi);
        U256 zi3 = f.mul(zi2, zi);
        table.push_back(AffPt{f.mul(jac_pts[i].x, zi2), f.mul(jac_pts[i].y, zi3), false});
    }
    return table;
}

template <bool CountOps>
inline AffPt scalar_mul_wnaf_online_mont(const U256& k_in, const std::vector<AffPt>& table_mont,
                                         int w, const MontField<CountOps>& f) {
    if (k_in.is_zero()) return AffPt{};
    auto digits = wnaf(k_in, w);
    JacPt res = jac_inf(f);
    for (size_t idx = digits.size(); idx > 0; --idx) {
        int8_t d = digits[idx - 1];
        res = jac_dbl_a0(res, f);
        if (d > 0) {
            res = jac_madd_a0(res, table_mont[static_cast<size_t>(d >> 1)], f);
        } else if (d < 0) {
            const AffPt& q = table_mont[static_cast<size_t>((-d) >> 1)];
            res = jac_madd_a0(res, AffPt{q.x, f.neg(q.y), false}, f);
        }
    }
    return to_normal_pt(jac_to_affine(res, f), f);
}

template <bool CountOps>
inline AffPt scalar_mul_wnaf(const U256& k_in, const AffPt& pt_norm, const MontField<CountOps>& f,
                             int w = 4, bool k_neg = false) {
    auto [k, pt] = normalize_scalar_pt(k_in, k_neg, to_mont_pt(pt_norm, f), f);
    if (k.is_zero() || pt.inf) return AffPt{};
    auto table = build_wnaf_table_mont(pt, w, f);
    return scalar_mul_wnaf_online_mont(k, table, w, f);
}

// A1: GLV + w-NAF (shared 2*P1 inversion and shared batch_inv across both odd tables)
template <bool CountOps>
inline AffPt scalar_mul_glv_wnaf(const U256& k_in, const AffPt& pt_norm, const MontField<CountOps>& f,
                                 int w = 4, bool k_neg = false) {
    auto [k, pt] = normalize_scalar_pt(k_in, k_neg, to_mont_pt(pt_norm, f), f);
    if (k.is_zero() || pt.inf) return AffPt{};
    const auto& pr = params();
    U256 beta_m = f.to_mont(pr.BETA);

    GLVSplit sp = glv_decompose(k);
    AffPt p1 = sp.k1_neg ? affine_neg(pt, f) : pt;
    AffPt phi_p{f.mul(pt.x, beta_m), pt.y, false};
    AffPt p2 = sp.k2_neg ? affine_neg(phi_p, f) : phi_p;

    size_t count = static_cast<size_t>(1) << (w - 2);
    std::vector<AffPt> tbl1(count), tbl2(count);
    if (count == 1) {
        tbl1[0] = p1;
        tbl2[0] = p2;
    } else {
        JacPt d1_j = jac_dbl_a0(jac_from_affine(p1, f), f);
        AffPt d1 = jac_to_affine(d1_j, f);
        // phi(2*P1) = 2*phi(P1), adjust sign if k1_neg != k2_neg
        AffPt phi_d1{f.mul(d1.x, beta_m), (sp.k1_neg == sp.k2_neg) ? d1.y : f.neg(d1.y), false};

        std::vector<JacPt> j1(count), j2(count);
        j1[0] = jac_from_affine(p1, f);
        j2[0] = jac_from_affine(p2, f);
        for (size_t i = 1; i < count; ++i) {
            j1[i] = jac_madd_a0(j1[i - 1], d1, f);
            j2[i] = jac_madd_a0(j2[i - 1], phi_d1, f);
        }
        std::vector<U256> zs;
        zs.reserve(2 * (count - 1));
        for (size_t i = 1; i < count; ++i) zs.push_back(j1[i].z);
        for (size_t i = 1; i < count; ++i) zs.push_back(j2[i].z);
        auto zinvs = f.batch_inv(zs);
        tbl1[0] = p1;
        tbl2[0] = p2;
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

    auto dig1 = wnaf(sp.k1_abs, w);
    auto dig2 = wnaf(sp.k2_abs, w);
    size_t max_len = std::max(dig1.size(), dig2.size());
    JacPt res = jac_inf(f);
    for (size_t idx = max_len; idx > 0; --idx) {
        size_t pos = idx - 1;
        res = jac_dbl_a0(res, f);
        if (pos < dig1.size() && dig1[pos] != 0) {
            int8_t d = dig1[pos];
            if (d > 0) res = jac_madd_a0(res, tbl1[static_cast<size_t>(d >> 1)], f);
            else {
                const AffPt& q = tbl1[static_cast<size_t>((-d) >> 1)];
                res = jac_madd_a0(res, AffPt{q.x, f.neg(q.y), false}, f);
            }
        }
        if (pos < dig2.size() && dig2[pos] != 0) {
            int8_t d = dig2[pos];
            if (d > 0) res = jac_madd_a0(res, tbl2[static_cast<size_t>(d >> 1)], f);
            else {
                const AffPt& q = tbl2[static_cast<size_t>((-d) >> 1)];
                res = jac_madd_a0(res, AffPt{q.x, f.neg(q.y), false}, f);
            }
        }
    }
    return to_normal_pt(jac_to_affine(res, f), f);
}

template <bool CountOps>
inline AffPt scalar_mul_rcb_binary(const U256& k_in, const AffPt& pt_norm, const MontField<CountOps>& f, bool k_neg = false) {
    auto [k, pt] = normalize_scalar_pt(k_in, k_neg, to_mont_pt(pt_norm, f), f);
    if (k.is_zero() || pt.inf) return AffPt{};
    RcbPt p_proj = rcb_from_affine(pt, f);
    RcbPt res = rcb_inf(f);
    int nbits = k.bit_length();
    for (int i = nbits - 1; i >= 0; --i) {
        res = rcb_add_a0(res, res, f, 7);
        if (k.get_bit(i)) res = rcb_add_a0(res, p_proj, f, 7);
    }
    return to_normal_pt(rcb_to_affine(res, f), f);
}

// Branchless fixed-256-bit Montgomery ladder using complete RCB addition + CSWAP
template <bool CountOps>
inline AffPt scalar_mul_rcb_ladder_ct(const U256& k, const AffPt& pt_norm, const MontField<CountOps>& f) {
    AffPt pt = to_mont_pt(pt_norm, f);
    RcbPt r0 = rcb_inf(f);
    RcbPt r1 = rcb_from_affine(pt, f);
    for (int i = 255; i >= 0; --i) {
        uint64_t bit = k.get_bit(i);
        f.cswap(r0.x, r1.x, bit);
        f.cswap(r0.y, r1.y, bit);
        f.cswap(r0.z, r1.z, bit);
        RcbPt sum = rcb_add_a0(r0, r1, f, 7);
        RcbPt dbl = rcb_add_a0(r0, r0, f, 7);
        r1 = sum;
        r0 = dbl;
        f.cswap(r0.x, r1.x, bit);
        f.cswap(r0.y, r1.y, bit);
        f.cswap(r0.z, r1.z, bit);
    }
    return to_normal_pt(rcb_to_affine(r0, f), f);
}

template <bool CountOps>
inline AffPt scalar_mul_rcb_ladder(const U256& k_in, const AffPt& pt_norm, const MontField<CountOps>& f, bool k_neg = false) {
    auto [k, pt] = normalize_scalar_pt(k_in, k_neg, to_mont_pt(pt_norm, f), f);
    if (k.is_zero() || pt.inf) return AffPt{};
    RcbPt r0 = rcb_inf(f);
    RcbPt r1 = rcb_from_affine(pt, f);
    for (int i = 255; i >= 0; --i) {
        uint64_t bit = k.get_bit(i);
        f.cswap(r0.x, r1.x, bit);
        f.cswap(r0.y, r1.y, bit);
        f.cswap(r0.z, r1.z, bit);
        RcbPt sum = rcb_add_a0(r0, r1, f, 7);
        RcbPt dbl = rcb_add_a0(r0, r0, f, 7);
        r1 = sum;
        r0 = dbl;
        f.cswap(r0.x, r1.x, bit);
        f.cswap(r0.y, r1.y, bit);
        f.cswap(r0.z, r1.z, bit);
    }
    return to_normal_pt(rcb_to_affine(r0, f), f);
}

// ============================================================================
// A4: Fixed-base Comb method (Lim-Lee)
// ============================================================================
struct CombTable {
    int w = 4;
    int d = 64;
    std::vector<AffPt> table_mont; // size 2^w; index 0 is unused/inf
};

template <bool CountOps>
inline CombTable build_comb_table(const AffPt& pt_norm, int w, const MontField<CountOps>& f) {
    CombTable ct;
    ct.w = w;
    ct.d = (256 + w - 1) / w;
    size_t sz = static_cast<size_t>(1) << w;
    ct.table_mont.resize(sz);

    AffPt p_mont = to_mont_pt(pt_norm, f);
    std::vector<AffPt> basis(static_cast<size_t>(w));
    std::vector<JacPt> basis_jac(static_cast<size_t>(w));
    basis_jac[0] = jac_from_affine(p_mont, f);
    for (int j = 1; j < w; ++j) {
        JacPt cur = basis_jac[static_cast<size_t>(j - 1)];
        for (int s = 0; s < ct.d; ++s) cur = jac_dbl_a0(cur, f);
        basis_jac[static_cast<size_t>(j)] = cur;
    }
    if (w > 1) {
        std::vector<U256> bzs;
        for (int j = 1; j < w; ++j) bzs.push_back(basis_jac[static_cast<size_t>(j)].z);
        auto binvs = f.batch_inv(bzs);
        basis[0] = p_mont;
        for (int j = 1; j < w; ++j) {
            U256 zi = binvs[static_cast<size_t>(j - 1)];
            U256 zi2 = f.sqr(zi);
            U256 zi3 = f.mul(zi2, zi);
            basis[static_cast<size_t>(j)] = AffPt{
                f.mul(basis_jac[static_cast<size_t>(j)].x, zi2),
                f.mul(basis_jac[static_cast<size_t>(j)].y, zi3),
                false
            };
        }
    } else {
        basis[0] = p_mont;
    }

    std::vector<JacPt> tbl_jac(sz, jac_inf(f));
    for (int j = 0; j < w; ++j) {
        size_t pow2 = static_cast<size_t>(1) << j;
        tbl_jac[pow2] = jac_from_affine(basis[static_cast<size_t>(j)], f);
    }
    for (size_t mask = 1; mask < sz; ++mask) {
        if ((mask & (mask - 1)) == 0) continue; // power of 2 already set
        int lsb_idx = std::countr_zero(mask);
        size_t prev = mask ^ (static_cast<size_t>(1) << lsb_idx);
        tbl_jac[mask] = jac_madd_a0(tbl_jac[prev], basis[static_cast<size_t>(lsb_idx)], f);
    }

    std::vector<U256> zs;
    std::vector<size_t> idxs;
    zs.reserve(sz - 1);
    idxs.reserve(sz - 1);
    for (size_t mask = 1; mask < sz; ++mask) {
        if ((mask & (mask - 1)) == 0) {
            int j = std::countr_zero(mask);
            ct.table_mont[mask] = basis[static_cast<size_t>(j)];
        } else if (!tbl_jac[mask].z.is_zero()) {
            zs.push_back(tbl_jac[mask].z);
            idxs.push_back(mask);
        }
    }
    if (!zs.empty()) {
        auto zinvs = f.batch_inv(zs);
        for (size_t i = 0; i < idxs.size(); ++i) {
            size_t m = idxs[i];
            U256 zi = zinvs[i];
            U256 zi2 = f.sqr(zi);
            U256 zi3 = f.mul(zi2, zi);
            ct.table_mont[m] = AffPt{f.mul(tbl_jac[m].x, zi2), f.mul(tbl_jac[m].y, zi3), false};
        }
    }
    return ct;
}

template <bool CountOps>
inline AffPt scalar_mul_comb_online(const U256& k_in, const CombTable& ct, const MontField<CountOps>& f) {
    const auto& pr = params();
    U256 k = (k_in >= pr.N) ? mod_reduce_512(U512{{k_in.d[0], k_in.d[1], k_in.d[2], k_in.d[3], 0, 0, 0, 0}}, pr.N) : k_in;
    if (k.is_zero()) return AffPt{};
    JacPt res = jac_inf(f);
    for (int i = ct.d - 1; i >= 0; --i) {
        res = jac_dbl_a0(res, f);
        size_t mask = 0;
        for (int j = 0; j < ct.w; ++j) {
            int bit_pos = j * ct.d + i;
            if (bit_pos < 256) {
                mask |= static_cast<size_t>(k.get_bit(bit_pos)) << j;
            }
        }
        if (mask != 0) {
            res = jac_madd_a0(res, ct.table_mont[mask], f);
        }
    }
    return to_normal_pt(jac_to_affine(res, f), f);
}

// ============================================================================
// A5: Double-scalar multiplication [u1]P + [u2]Q
// ============================================================================
template <bool CountOps>
inline AffPt double_mul_separate_jac(const U256& u1, const AffPt& p_norm,
                                     const U256& u2, const AffPt& q_norm,
                                     const MontField<CountOps>& f) {
    AffPt r1 = scalar_mul_jacobian(u1, p_norm, f);
    AffPt r2 = scalar_mul_jacobian(u2, q_norm, f);
    return to_normal_pt(affine_add(to_mont_pt(r1, f), to_mont_pt(r2, f), f), f);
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
inline AffPt double_mul_shamir_basic(const U256& u1_in, const AffPt& p_norm,
                                     const U256& u2_in, const AffPt& q_norm,
                                     const MontField<CountOps>& f) {
    const auto& pr = params();
    U256 u1 = (u1_in >= pr.N) ? mod_reduce_512(U512{{u1_in.d[0], u1_in.d[1], u1_in.d[2], u1_in.d[3], 0, 0, 0, 0}}, pr.N) : u1_in;
    U256 u2 = (u2_in >= pr.N) ? mod_reduce_512(U512{{u2_in.d[0], u2_in.d[1], u2_in.d[2], u2_in.d[3], 0, 0, 0, 0}}, pr.N) : u2_in;
    AffPt pm = to_mont_pt(p_norm, f);
    AffPt qm = to_mont_pt(q_norm, f);
    if (u1.is_zero() || pm.inf) return scalar_mul_jacobian(u2, q_norm, f);
    if (u2.is_zero() || qm.inf) return scalar_mul_jacobian(u1, p_norm, f);

    JacPt sum_pq_j = jac_madd_a0(jac_from_affine(pm, f), qm, f);
    AffPt sum_pq = jac_to_affine(sum_pq_j, f);

    int max_bits = std::max(u1.bit_length(), u2.bit_length());
    JacPt res = jac_inf(f);
    for (int i = max_bits - 1; i >= 0; --i) {
        res = jac_dbl_a0(res, f);
        uint64_t b1 = u1.get_bit(i);
        uint64_t b2 = u2.get_bit(i);
        if (b1 && b2) res = jac_madd_a0(res, sum_pq, f);
        else if (b1)  res = jac_madd_a0(res, pm, f);
        else if (b2)  res = jac_madd_a0(res, qm, f);
    }
    return to_normal_pt(jac_to_affine(res, f), f);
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
        JacPt d1_j = jac_dbl_a0(jac_from_affine(pm, f), f);
        JacPt d2_j = jac_dbl_a0(jac_from_affine(qm, f), f);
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
            j1[i] = jac_madd_a0(j1[i - 1], d1, f);
            j2[i] = jac_madd_a0(j2[i - 1], d2, f);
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
        res = jac_dbl_a0(res, f);
        if (pos < dig1.size() && dig1[pos] != 0) {
            int8_t d = dig1[pos];
            if (d > 0) res = jac_madd_a0(res, tbl1[static_cast<size_t>(d >> 1)], f);
            else {
                const AffPt& q = tbl1[static_cast<size_t>((-d) >> 1)];
                res = jac_madd_a0(res, AffPt{q.x, f.neg(q.y), false}, f);
            }
        }
        if (pos < dig2.size() && dig2[pos] != 0) {
            int8_t d = dig2[pos];
            if (d > 0) res = jac_madd_a0(res, tbl2[static_cast<size_t>(d >> 1)], f);
            else {
                const AffPt& q = tbl2[static_cast<size_t>((-d) >> 1)];
                res = jac_madd_a0(res, AffPt{q.x, f.neg(q.y), false}, f);
            }
        }
    }
    return to_normal_pt(jac_to_affine(res, f), f);
}

// ============================================================================
// B2: Protocol layer on secp256k1 (ECDH + ECDSA RFC 6979 Sign & Verify)
// ============================================================================
struct ECDSASig {
    U256 r{};
    U256 s{};
};

template <bool CountOps>
inline U256 ecdh_secp256k1(const U256& priv_d, const AffPt& peer_pub_norm, const MontField<CountOps>& f) {
    if (peer_pub_norm.inf || !is_on_curve_norm(peer_pub_norm, f, 7)) {
        throw std::invalid_argument("ECDH secp256k1: invalid curve point");
    }
    AffPt shared = scalar_mul_rcb_ladder(priv_d, peer_pub_norm, f);
    if (shared.inf) throw std::runtime_error("ECDH secp256k1: point at infinity");
    return shared.x;
}

template <bool CountOps>
inline ECDSASig ecdsa_sign_secp256k1(const U256& priv_d, const uint8_t* msg, size_t msg_len,
                                      const CombTable& g_comb, const MontField<CountOps>& f) {
    const auto& pr = params();
    auto h1 = sha256(msg, msg_len);
    U256 z = U256::from_be_bytes(h1.data());
    if (z >= pr.N) {
        U256 tmp{};
        sub256(z, pr.N, tmp);
        z = tmp;
    }
    U256 k = rfc6979_generate_k_sha256(priv_d, h1, pr.N);
    AffPt R = scalar_mul_comb_online(k, g_comb, f);
    U256 r = (R.x >= pr.N) ? sub_mod_u256(R.x, pr.N, pr.N) : R.x;
    U256 k_inv = inv_mod_prime_u256(k, pr.N);
    U256 rd = mul_mod_u256(r, priv_d, pr.N);
    U256 sum = add_mod_u256(z, rd, pr.N);
    U256 s = mul_mod_u256(k_inv, sum, pr.N);
    return ECDSASig{r, s};
}

template <bool CountOps>
inline bool ecdsa_verify_secp256k1(const AffPt& pub_norm, const uint8_t* msg, size_t msg_len,
                                   const ECDSASig& sig, const MontField<CountOps>& f, bool use_straus = true) {
    const auto& pr = params();
    if (pub_norm.inf || !is_on_curve_norm(pub_norm, f, 7)) return false;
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

} // namespace ecc::secp256k1
