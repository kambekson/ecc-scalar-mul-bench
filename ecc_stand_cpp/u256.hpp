#pragma once

#include <array>
#include <bit>
#include <cstdint>
#include <iomanip>
#include <sstream>
#include <stdexcept>
#include <string>
#include <x86intrin.h>

namespace ecc {

struct U256 {
    uint64_t d[4]{0, 0, 0, 0};

    static constexpr U256 zero() { return U256{{0, 0, 0, 0}}; }
    static constexpr U256 one() { return U256{{1, 0, 0, 0}}; }
    static constexpr U256 from_u64(uint64_t v) { return U256{{v, 0, 0, 0}}; }

    static U256 from_hex(const std::string& raw) {
        std::string s = raw;
        if (s.size() >= 2 && s[0] == '0' && (s[1] == 'x' || s[1] == 'X')) {
            s = s.substr(2);
        }
        if (s.empty()) return zero();
        if (s.size() > 64) {
            throw std::invalid_argument("Hex string too long for U256: " + raw);
        }
        std::string padded(64 - s.size(), '0');
        padded += s;
        U256 out{};
        for (int limb = 0; limb < 4; ++limb) {
            size_t pos = 64 - static_cast<size_t>((limb + 1) * 16);
            uint64_t val = 0;
            for (int i = 0; i < 16; ++i) {
                char c = padded[pos + static_cast<size_t>(i)];
                uint64_t nib = 0;
                if (c >= '0' && c <= '9') nib = static_cast<uint64_t>(c - '0');
                else if (c >= 'a' && c <= 'f') nib = static_cast<uint64_t>(c - 'a' + 10);
                else if (c >= 'A' && c <= 'F') nib = static_cast<uint64_t>(c - 'A' + 10);
                else throw std::invalid_argument("Invalid hex char in U256");
                val = (val << 4) | nib;
            }
            out.d[limb] = val;
        }
        return out;
    }

    static U256 from_be_bytes(const uint8_t* bytes32) {
        U256 out{};
        for (int limb = 0; limb < 4; ++limb) {
            size_t off = static_cast<size_t>((3 - limb) * 8);
            uint64_t v = 0;
            for (int j = 0; j < 8; ++j) {
                v = (v << 8) | bytes32[off + static_cast<size_t>(j)];
            }
            out.d[limb] = v;
        }
        return out;
    }

    static U256 from_le_bytes(const uint8_t* bytes32) {
        U256 out{};
        for (int limb = 0; limb < 4; ++limb) {
            size_t off = static_cast<size_t>(limb * 8);
            uint64_t v = 0;
            for (int j = 7; j >= 0; --j) {
                v = (v << 8) | bytes32[off + static_cast<size_t>(j)];
            }
            out.d[limb] = v;
        }
        return out;
    }

    void to_be_bytes(uint8_t* out32) const {
        for (int limb = 0; limb < 4; ++limb) {
            size_t off = static_cast<size_t>((3 - limb) * 8);
            uint64_t v = d[limb];
            for (int j = 7; j >= 0; --j) {
                out32[off + static_cast<size_t>(j)] = static_cast<uint8_t>(v & 0xFF);
                v >>= 8;
            }
        }
    }

    void to_le_bytes(uint8_t* out32) const {
        for (int limb = 0; limb < 4; ++limb) {
            size_t off = static_cast<size_t>(limb * 8);
            uint64_t v = d[limb];
            for (int j = 0; j < 8; ++j) {
                out32[off + static_cast<size_t>(j)] = static_cast<uint8_t>(v & 0xFF);
                v >>= 8;
            }
        }
    }

    std::string to_hex() const {
        std::ostringstream oss;
        oss << "0x";
        bool started = false;
        for (int limb = 3; limb >= 0; --limb) {
            if (!started) {
                if (d[limb] == 0 && limb > 0) continue;
                oss << std::hex << d[limb];
                started = true;
            } else {
                oss << std::hex << std::setw(16) << std::setfill('0') << d[limb];
            }
        }
        return oss.str();
    }

    std::string to_hex_64() const {
        std::ostringstream oss;
        oss << std::hex << std::setfill('0');
        for (int limb = 3; limb >= 0; --limb) {
            oss << std::setw(16) << d[limb];
        }
        return oss.str();
    }

    constexpr bool is_zero() const {
        return (d[0] | d[1] | d[2] | d[3]) == 0;
    }

    constexpr bool is_odd() const {
        return (d[0] & 1ULL) != 0;
    }

    constexpr bool operator==(const U256& o) const {
        return d[0] == o.d[0] && d[1] == o.d[1] && d[2] == o.d[2] && d[3] == o.d[3];
    }

    constexpr bool operator!=(const U256& o) const {
        return !(*this == o);
    }

    constexpr int cmp(const U256& o) const {
        for (int i = 3; i >= 0; --i) {
            if (d[i] < o.d[i]) return -1;
            if (d[i] > o.d[i]) return 1;
        }
        return 0;
    }

    constexpr bool operator<(const U256& o) const { return cmp(o) < 0; }
    constexpr bool operator<=(const U256& o) const { return cmp(o) <= 0; }
    constexpr bool operator>(const U256& o) const { return cmp(o) > 0; }
    constexpr bool operator>=(const U256& o) const { return cmp(o) >= 0; }

    constexpr uint64_t get_bit(int i) const {
        if (i < 0 || i >= 256) return 0;
        return (d[i >> 6] >> (i & 63)) & 1ULL;
    }

    constexpr int bit_length() const {
        for (int i = 3; i >= 0; --i) {
            if (d[i] != 0) {
                return i * 64 + (64 - std::countl_zero(d[i]));
            }
        }
        return 0;
    }

    constexpr int popcount() const {
        return std::popcount(d[0]) + std::popcount(d[1]) +
               std::popcount(d[2]) + std::popcount(d[3]);
    }

    constexpr void shr1() {
        d[0] = (d[0] >> 1) | (d[1] << 63);
        d[1] = (d[1] >> 1) | (d[2] << 63);
        d[2] = (d[2] >> 1) | (d[3] << 63);
        d[3] = (d[3] >> 1);
    }
};

// Branchless constant-time primitives (compiler barrier prevents branch lowering)
inline uint64_t ct_value_barrier(uint64_t v) {
    asm volatile("" : "+r"(v) : : );
    return v;
}

inline uint64_t ct_is_zero_u256(const U256& a) {
    uint64_t v = a.d[0] | a.d[1] | a.d[2] | a.d[3];
    // top bit is 1 iff v == 0
    return ct_value_barrier(((~v & (v - 1ULL)) >> 63) & 1ULL);
}

inline uint64_t ct_eq_u256(const U256& a, const U256& b) {
    uint64_t diff = (a.d[0] ^ b.d[0]) | (a.d[1] ^ b.d[1]) |
                    (a.d[2] ^ b.d[2]) | (a.d[3] ^ b.d[3]);
    return ct_value_barrier(((~diff & (diff - 1ULL)) >> 63) & 1ULL);
}

inline U256 ct_select(const U256& a, const U256& b, uint64_t pick_b) {
    uint64_t mask = ct_value_barrier(0ULL - ct_value_barrier(pick_b & 1ULL));
    U256 out;
    out.d[0] = a.d[0] ^ (mask & (a.d[0] ^ b.d[0]));
    out.d[1] = a.d[1] ^ (mask & (a.d[1] ^ b.d[1]));
    out.d[2] = a.d[2] ^ (mask & (a.d[2] ^ b.d[2]));
    out.d[3] = a.d[3] ^ (mask & (a.d[3] ^ b.d[3]));
    return out;
}

inline void ct_cswap(U256& a, U256& b, uint64_t swap) {
    uint64_t mask = ct_value_barrier(0ULL - ct_value_barrier(swap & 1ULL));
    for (int i = 0; i < 4; ++i) {
        uint64_t delta = mask & (a.d[i] ^ b.d[i]);
        a.d[i] ^= delta;
        b.d[i] ^= delta;
    }
}

using u128 = __uint128_t;

inline uint64_t add256(const U256& a, const U256& b, U256& out) {
    unsigned long long r0, r1, r2, r3;
    unsigned char c = _addcarry_u64(0, a.d[0], b.d[0], &r0);
    c = _addcarry_u64(c, a.d[1], b.d[1], &r1);
    c = _addcarry_u64(c, a.d[2], b.d[2], &r2);
    c = _addcarry_u64(c, a.d[3], b.d[3], &r3);
    out.d[0] = r0; out.d[1] = r1; out.d[2] = r2; out.d[3] = r3;
    return static_cast<uint64_t>(c);
}

inline uint64_t sub256(const U256& a, const U256& b, U256& out) {
    unsigned long long r0, r1, r2, r3;
    unsigned char br = _subborrow_u64(0, a.d[0], b.d[0], &r0);
    br = _subborrow_u64(br, a.d[1], b.d[1], &r1);
    br = _subborrow_u64(br, a.d[2], b.d[2], &r2);
    br = _subborrow_u64(br, a.d[3], b.d[3], &r3);
    out.d[0] = r0; out.d[1] = r1; out.d[2] = r2; out.d[3] = r3;
    return static_cast<uint64_t>(br);
}

struct U512 {
    uint64_t d[8]{0, 0, 0, 0, 0, 0, 0, 0};

    constexpr bool is_zero() const {
        uint64_t x = 0;
        for (int i = 0; i < 8; ++i) x |= d[i];
        return x == 0;
    }

    constexpr uint64_t get_bit(int i) const {
        if (i < 0 || i >= 512) return 0;
        return (d[i >> 6] >> (i & 63)) & 1ULL;
    }

    constexpr void set_bit(int i) {
        d[i >> 6] |= (1ULL << (i & 63));
    }

    constexpr int cmp(const U512& o) const {
        for (int i = 7; i >= 0; --i) {
            if (d[i] < o.d[i]) return -1;
            if (d[i] > o.d[i]) return 1;
        }
        return 0;
    }

    constexpr void shl1() {
        uint64_t c = 0;
        for (int i = 0; i < 8; ++i) {
            uint64_t nc = d[i] >> 63;
            d[i] = (d[i] << 1) | c;
            c = nc;
        }
    }

    U256 low256() const { return U256{{d[0], d[1], d[2], d[3]}}; }
};

inline U512 mul_u256(const U256& a, const U256& b) {
    U512 out{};
    for (int i = 0; i < 4; ++i) {
        u128 carry = 0;
        for (int j = 0; j < 4; ++j) {
            u128 p = static_cast<u128>(out.d[i + j]) +
                     static_cast<u128>(a.d[i]) * b.d[j] + carry;
            out.d[i + j] = static_cast<uint64_t>(p);
            carry = p >> 64;
        }
        out.d[i + 4] += static_cast<uint64_t>(carry);
    }
    return out;
}

inline uint64_t add512(const U512& a, const U512& b, U512& out) {
    u128 carry = 0;
    for (int i = 0; i < 8; ++i) {
        u128 s = static_cast<u128>(a.d[i]) + b.d[i] + carry;
        out.d[i] = static_cast<uint64_t>(s);
        carry = s >> 64;
    }
    return static_cast<uint64_t>(carry);
}

inline uint64_t sub512(const U512& a, const U512& b, U512& out) {
    uint64_t borrow = 0;
    for (int i = 0; i < 8; ++i) {
        uint64_t ai = a.d[i];
        uint64_t bi = b.d[i];
        uint64_t tmp = ai - bi;
        uint64_t b1 = (ai < bi) ? 1ULL : 0ULL;
        uint64_t res = tmp - borrow;
        uint64_t b2 = (tmp < borrow) ? 1ULL : 0ULL;
        out.d[i] = res;
        borrow = b1 | b2;
    }
    return borrow;
}

// Generic integer division: num (up to 512 bits) / den (non-zero U256)
inline void div_u512_u256(const U512& num, const U256& den, U512& q, U256& r) {
    if (den.is_zero()) throw std::invalid_argument("Division by zero");
    q = U512{};
    U512 rem{};
    U512 den512{};
    for (int i = 0; i < 4; ++i) den512.d[i] = den.d[i];
    int top_bit = 511;
    while (top_bit >= 0 && num.get_bit(top_bit) == 0) --top_bit;
    for (int i = top_bit; i >= 0; --i) {
        rem.shl1();
        rem.d[0] |= num.get_bit(i);
        if (rem.cmp(den512) >= 0) {
            U512 tmp{};
            sub512(rem, den512, tmp);
            rem = tmp;
            q.set_bit(i);
        }
    }
    r = rem.low256();
}

// Compute (a * b) mod m using U512 reduction (for scalar arithmetic mod n)
inline U256 mul_mod_u256(const U256& a, const U256& b, const U256& m) {
    U512 prod = mul_u256(a, b);
    U512 q{};
    U256 r{};
    div_u512_u256(prod, m, q, r);
    return r;
}

inline U256 add_mod_u256(const U256& a, const U256& b, const U256& m) {
    U256 s{};
    uint64_t c = add256(a, b, s);
    U256 d{};
    uint64_t br = sub256(s, m, d);
    return ct_select(s, d, c | (1ULL - br));
}

inline U256 sub_mod_u256(const U256& a, const U256& b, const U256& m) {
    U256 d{};
    uint64_t br = sub256(a, b, d);
    U256 s{};
    add256(d, m, s);
    return ct_select(d, s, br);
}

inline U256 neg_mod_u256(const U256& a, const U256& m) {
    return sub_mod_u256(U256::zero(), a, m);
}

inline U256 pow_mod_u256(U256 base, const U256& exp, const U256& m) {
    U256 res = U256::one();
    int nbits = exp.bit_length();
    for (int i = nbits - 1; i >= 0; --i) {
        res = mul_mod_u256(res, res, m);
        if (exp.get_bit(i)) {
            res = mul_mod_u256(res, base, m);
        }
    }
    return res;
}

inline U256 mod_reduce_512(const U512& x, const U256& m) {
    U512 q{};
    U256 r{};
    div_u512_u256(x, m, q, r);
    return r;
}

inline U256 inv_mod_prime_u256(const U256& a, const U256& p) {
    if (!p.is_odd() || p < U256::from_u64(3)) throw std::invalid_argument("Modulus must be odd >= 3");
    U256 u = (a >= p) ? mod_reduce_512(U512{{a.d[0], a.d[1], a.d[2], a.d[3], 0, 0, 0, 0}}, p) : a;
    if (u.is_zero()) throw std::invalid_argument("Zero has no modular inverse");
    U256 v = p;
    U256 x1 = U256::one();
    U256 x2 = U256::zero();
    U256 p_plus_1_half = p;
    p_plus_1_half.shr1();
    add256(p_plus_1_half, U256::one(), p_plus_1_half);

    auto half_mod_p = [&](const U256& x) -> U256 {
        U256 h = x;
        bool odd = h.is_odd();
        h.shr1();
        if (odd) {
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

} // namespace ecc
