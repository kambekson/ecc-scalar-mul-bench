#pragma once

#include "u256.hpp"
#include <stdexcept>
#include <vector>

namespace ecc {

struct OpCounters {
    uint64_t M = 0;
    uint64_t S = 0;
    uint64_t I = 0;
    uint64_t A = 0;
    uint64_t C = 0;
    uint64_t CSWAP = 0;

    void reset() { M = S = I = A = C = CSWAP = 0; }
};

enum class CurveTag { GENERIC, SECP256K1, P256, CURVE25519 };

template <bool CountOps = false>
class MontField {
public:
    U256 p{};
    U256 R_mont{};     // 2^256 mod p
    U256 R2_mont{};    // 2^512 mod p
    U256 p_minus_2{};
    uint64_t n0_prime = 0; // -p^{-1} mod 2^64
    CurveTag tag = CurveTag::GENERIC;
    mutable OpCounters cnt{};

    MontField() = default;

    MontField(const U256& modulus, CurveTag curve_tag = CurveTag::GENERIC)
        : p(modulus), tag(curve_tag) {
        if (!p.is_odd() || p < U256::from_u64(3)) {
            throw std::invalid_argument("Modulus must be odd >= 3");
        }
        sub256(p, U256::from_u64(2), p_minus_2);

        // Compute -p^{-1} mod 2^64 via Newton-Raphson
        uint64_t inv = 1ULL;
        for (int i = 0; i < 6; ++i) {
            inv = inv * (2ULL - p.d[0] * inv);
        }
        n0_prime = 0ULL - inv;

        // Compute R = 2^256 mod p and R2 = 2^512 mod p
        U256 cur = U256::one();
        for (int i = 0; i < 256; ++i) {
            cur = add_mod_u256(cur, cur, p);
        }
        R_mont = cur;
        for (int i = 0; i < 256; ++i) {
            cur = add_mod_u256(cur, cur, p);
        }
        R2_mont = cur;
    }

    void reset() const { cnt.reset(); }
    OpCounters snapshot() const { return cnt; }

    // Raw 4-limb CIOS Montgomery multiplication: (a * b * 2^-256) mod p
    // Safe for all odd moduli p < 2^256 (including p > 2^255).
    U256 mont_mul_raw(const U256& a, const U256& b) const {
        uint64_t t[5] = {0, 0, 0, 0, 0};
        for (int i = 0; i < 4; ++i) {
            u128 c = 0;
            uint64_t bi = b.d[i];
            for (int j = 0; j < 4; ++j) {
                u128 prod = static_cast<u128>(t[j]) +
                            static_cast<u128>(a.d[j]) * bi + c;
                t[j] = static_cast<uint64_t>(prod);
                c = prod >> 64;
            }
            u128 sum_t4 = static_cast<u128>(t[4]) + c;
            t[4] = static_cast<uint64_t>(sum_t4);
            uint64_t t5 = static_cast<uint64_t>(sum_t4 >> 64);

            uint64_t m = t[0] * n0_prime;
            u128 p0 = static_cast<u128>(t[0]) + static_cast<u128>(m) * p.d[0];
            c = p0 >> 64;
            for (int j = 1; j < 4; ++j) {
                u128 prod = static_cast<u128>(t[j]) +
                            static_cast<u128>(m) * p.d[j] + c;
                t[j - 1] = static_cast<uint64_t>(prod);
                c = prod >> 64;
            }
            u128 sum_hi = static_cast<u128>(t[4]) + c;
            t[3] = static_cast<uint64_t>(sum_hi);
            t[4] = t5 + static_cast<uint64_t>(sum_hi >> 64);
        }
        U256 lo{{t[0], t[1], t[2], t[3]}};
        U256 diff{};
        uint64_t br = sub256(lo, p, diff);
        uint64_t pick_diff = t[4] | (1ULL - br);
        return ct_select(lo, diff, pick_diff);
    }

    // Conversion between normal domain [0, p-1] and Montgomery domain
    U256 to_mont(const U256& a_norm) const {
        return mont_mul_raw(a_norm, R2_mont);
    }

    U256 to_normal(const U256& a_mont) const {
        return mont_mul_raw(a_mont, U256::one());
    }

    U256 zero() const { return U256::zero(); }
    U256 one() const { return R_mont; }

    // Branchless field addition, subtraction, negation
    U256 add(const U256& a, const U256& b) const {
        if constexpr (CountOps) cnt.A++;
        U256 sum{};
        uint64_t c = add256(a, b, sum);
        U256 diff{};
        uint64_t br = sub256(sum, p, diff);
        return ct_select(sum, diff, c | (1ULL - br));
    }

    U256 sub(const U256& a, const U256& b) const {
        if constexpr (CountOps) cnt.A++;
        U256 diff{};
        uint64_t br = sub256(a, b, diff);
        U256 sum{};
        add256(diff, p, sum);
        return ct_select(diff, sum, br);
    }

    U256 neg(const U256& a) const {
        if constexpr (CountOps) cnt.A++;
        U256 diff{};
        uint64_t br = sub256(U256::zero(), a, diff);
        U256 sum{};
        add256(diff, p, sum);
        return ct_select(diff, sum, br);
    }

    // Montgomery multiplication & squaring
    U256 mul(const U256& a, const U256& b) const {
        if constexpr (CountOps) cnt.M++;
        return mont_mul_raw(a, b);
    }

    U256 sqr(const U256& a) const {
        if constexpr (CountOps) cnt.S++;
        return mont_mul_raw(a, a);
    }

    // Multiply by a small constant c (counts as C, without inflating M)
    U256 const_mul(const U256& a, uint64_t c) const {
        if constexpr (CountOps) cnt.C++;
        if (c == 0) return U256::zero();
        if (c == 1) return a;
        if (c == 2) return add_raw(a, a);
        if (c == 3) return add_raw(add_raw(a, a), a);
        if (c == 4) { U256 t = add_raw(a, a); return add_raw(t, t); }
        if (c == 8) {
            U256 t = add_raw(a, a);
            t = add_raw(t, t);
            return add_raw(t, t);
        }
        if (c <= 64) {
            U256 res = U256::zero();
            U256 base = a;
            uint64_t k = c;
            while (k) {
                if (k & 1ULL) res = add_raw(res, base);
                k >>= 1;
                if (k) base = add_raw(base, base);
            }
            return res;
        }
        return mont_mul_raw(a, to_mont(U256::from_u64(c)));
    }

    // Multiply by pre-converted constant in Montgomery domain (counted as C)
    U256 const_mul_mont(const U256& a, const U256& c_mont) const {
        if constexpr (CountOps) cnt.C++;
        return mont_mul_raw(a, c_mont);
    }

    void cswap(U256& a, U256& b, uint64_t swap) const {
        if constexpr (CountOps) cnt.CSWAP++;
        ct_cswap(a, b, swap);
    }

    // Constant-time Fermat inversion in Montgomery domain (uses raw muls internally)
    U256 inv(const U256& a) const {
        if constexpr (CountOps) cnt.I++;
        if (a.is_zero()) throw std::runtime_error("Modular inverse of zero");
        return inv_raw_dispatch(a);
    }

    // Zero-safe constant-time Fermat inversion (returns 0 on 0, per RFC 7748)
    U256 inv_ct_safe(const U256& a) const {
        if constexpr (CountOps) cnt.I++;
        return inv_raw_dispatch(a);
    }

    U256 inv_raw_dispatch(const U256& a) const {
        if (tag == CurveTag::SECP256K1) return inv_secp256k1_raw(a);
        if (tag == CurveTag::CURVE25519) return inv_25519_raw(a);
        if (tag == CurveTag::P256) return inv_p256_raw(a);
        // Generic constant-time / binary exponentiation for small primes (e.g., F_7)
        U256 res = R_mont;
        int bits = p_minus_2.bit_length();
        for (int i = bits - 1; i >= 0; --i) {
            res = mont_mul_raw(res, res);
            U256 prod = mont_mul_raw(res, a);
            res = ct_select(res, prod, p_minus_2.get_bit(i));
        }
        return ct_select(res, U256::zero(), ct_is_zero_u256(a));
    }

    // Variable-time Binary Extended GCD in normal domain (for microbenchmark comparison)
    U256 inv_egcd_normal(const U256& a_norm) const {
        if constexpr (CountOps) cnt.I++;
        if (a_norm.is_zero()) throw std::runtime_error("Modular inverse of zero");
        U256 u = a_norm;
        U256 v = p;
        U256 x1 = U256::one();
        U256 x2 = U256::zero();
        U256 p_plus_1_half{};
        {
            U256 p1{};
            add256(p, U256::one(), p1);
            p1.shr1();
            p_plus_1_half = p1;
        }
        auto half_mod_p = [&](const U256& x) -> U256 {
            U256 h = x;
            bool odd = h.is_odd();
            h.shr1();
            if (odd) {
                // Note: since p is odd, (x + p)/2 = (x-1)/2 + (p+1)/2, avoids overflow!
                U256 res{};
                add256(h, p_plus_1_half, res);
                return res;
            }
            return h;
        };
        while (u != U256::one() && v != U256::one()) {
            while (!u.is_odd()) {
                u.shr1();
                x1 = half_mod_p(x1);
            }
            while (!v.is_odd()) {
                v.shr1();
                x2 = half_mod_p(x2);
            }
            if (u >= v) {
                U256 d{};
                sub256(u, v, d);
                u = d;
                x1 = sub_mod_u256(x1, x2, p);
            } else {
                U256 d{};
                sub256(v, u, d);
                v = d;
                x2 = sub_mod_u256(x2, x1, p);
            }
        }
        return (u == U256::one()) ? x1 : x2;
    }

    // Montgomery batch inversion: 1 I + 3(m-1) M
    std::vector<U256> batch_inv(const std::vector<U256>& values) const {
        if (values.empty()) return {};
        for (const auto& v : values) {
            if (v.is_zero()) throw std::invalid_argument("zero in inversion batch");
        }
        std::vector<U256> prefix(values.size());
        prefix[0] = values[0];
        for (size_t i = 1; i < values.size(); ++i) {
            prefix[i] = mul(prefix[i - 1], values[i]);
        }
        U256 u = inv(prefix.back());
        std::vector<U256> out(values.size());
        for (size_t i = values.size() - 1; i > 0; --i) {
            out[i] = mul(u, prefix[i - 1]);
            u = mul(u, values[i]);
        }
        out[0] = u;
        return out;
    }

private:
    U256 add_raw(const U256& a, const U256& b) const {
        U256 sum{};
        uint64_t c = add256(a, b, sum);
        U256 diff{};
        uint64_t br = sub256(sum, p, diff);
        return ct_select(sum, diff, c | (1ULL - br));
    }

    U256 sqr_n_raw(U256 x, int n) const {
        for (int i = 0; i < n; ++i) x = mont_mul_raw(x, x);
        return x;
    }

    U256 inv_secp256k1_raw(const U256& a) const {
        U256 x2 = mont_mul_raw(mont_mul_raw(a, a), a);
        U256 x3 = mont_mul_raw(mont_mul_raw(x2, x2), a);
        U256 x6 = mont_mul_raw(sqr_n_raw(x3, 3), x3);
        U256 x9 = mont_mul_raw(sqr_n_raw(x6, 3), x3);
        U256 x11 = mont_mul_raw(sqr_n_raw(x9, 2), x2);
        U256 x22 = mont_mul_raw(sqr_n_raw(x11, 11), x11);
        U256 x44 = mont_mul_raw(sqr_n_raw(x22, 22), x22);
        U256 x88 = mont_mul_raw(sqr_n_raw(x44, 44), x44);
        U256 x176 = mont_mul_raw(sqr_n_raw(x88, 88), x88);
        U256 x220 = mont_mul_raw(sqr_n_raw(x176, 44), x44);
        U256 x223 = mont_mul_raw(sqr_n_raw(x220, 3), x3);
        U256 t1 = mont_mul_raw(sqr_n_raw(x223, 23), x22);
        U256 t2 = mont_mul_raw(sqr_n_raw(t1, 5), a);
        U256 t3 = mont_mul_raw(sqr_n_raw(t2, 3), x2);
        return mont_mul_raw(sqr_n_raw(t3, 2), a);
    }

    U256 inv_25519_raw(const U256& a) const {
        U256 z2 = mont_mul_raw(a, a);
        U256 z9 = mont_mul_raw(sqr_n_raw(z2, 2), a);
        U256 z11 = mont_mul_raw(z9, z2);
        U256 z2_5_0 = mont_mul_raw(mont_mul_raw(z11, z11), z9);
        U256 t1 = mont_mul_raw(sqr_n_raw(z2_5_0, 5), z2_5_0);
        U256 t2 = mont_mul_raw(sqr_n_raw(t1, 10), t1);
        U256 t3 = mont_mul_raw(sqr_n_raw(t2, 20), t2);
        U256 t4 = mont_mul_raw(sqr_n_raw(t3, 10), t1);
        U256 t5 = mont_mul_raw(sqr_n_raw(t4, 50), t4);
        U256 t6 = mont_mul_raw(sqr_n_raw(t5, 100), t5);
        U256 t7 = mont_mul_raw(sqr_n_raw(t6, 50), t4);
        return mont_mul_raw(sqr_n_raw(t7, 5), z11);
    }

    U256 inv_p256_raw(const U256& a) const {
        U256 e2 = mont_mul_raw(mont_mul_raw(a, a), a);
        U256 e4 = mont_mul_raw(sqr_n_raw(e2, 2), e2);
        U256 e8 = mont_mul_raw(sqr_n_raw(e4, 4), e4);
        U256 e16 = mont_mul_raw(sqr_n_raw(e8, 8), e8);
        U256 e32 = mont_mul_raw(sqr_n_raw(e16, 16), e16);
        U256 r = mont_mul_raw(sqr_n_raw(e32, 32), a);
        r = mont_mul_raw(sqr_n_raw(r, 128), e32);
        r = mont_mul_raw(sqr_n_raw(r, 32), e32);
        r = mont_mul_raw(sqr_n_raw(r, 16), e16);
        r = mont_mul_raw(sqr_n_raw(r, 8), e8);
        r = mont_mul_raw(sqr_n_raw(r, 4), e4);
        r = mont_mul_raw(sqr_n_raw(r, 2), e2);
        return mont_mul_raw(sqr_n_raw(r, 2), a);
    }
};

} // namespace ecc
