#include "curve25519_ed25519.hpp"
#include "hash.hpp"
#include "montgomery.hpp"
#include "p256.hpp"
#include "secp256k1.hpp"

#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <random>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
#include <x86intrin.h>

namespace fs = std::filesystem;
using namespace ecc;

template <typename T>
inline void do_not_optimize(const T& val) {
    asm volatile("" : : "r,m"(val) : "memory");
}

static uint64_t g_sink = 0;

static std::vector<uint8_t> hex_to_bytes(const std::string& hex) {
    if (hex.size() % 2 != 0) throw std::invalid_argument("Odd hex length");
    std::vector<uint8_t> out(hex.size() / 2);
    for (size_t i = 0; i < out.size(); ++i) {
        auto nib = [](char c) -> uint8_t {
            if (c >= '0' && c <= '9') return static_cast<uint8_t>(c - '0');
            if (c >= 'a' && c <= 'f') return static_cast<uint8_t>(c - 'a' + 10);
            if (c >= 'A' && c <= 'F') return static_cast<uint8_t>(c - 'A' + 10);
            throw std::invalid_argument("Invalid hex");
        };
        out[i] = static_cast<uint8_t>((nib(hex[2 * i]) << 4) | nib(hex[2 * i + 1]));
    }
    return out;
}

template <size_t N>
static std::string bytes_to_hex(const std::array<uint8_t, N>& arr) {
    std::ostringstream oss;
    oss << std::hex << std::setfill('0');
    for (uint8_t b : arr) oss << std::setw(2) << static_cast<unsigned>(b);
    return oss.str();
}

static U256 rng_u256(std::mt19937_64& rng) {
    return U256{{rng(), rng(), rng(), rng()}};
}

static U256 rng_scalar_256_below(std::mt19937_64& rng, const U256& order_n) {
    for (;;) {
        U256 v = rng_u256(rng);
        v.d[3] |= (1ULL << 63); // exact 256-bit scalar
        if (v < order_n) return v;
    }
}

static U256 rng_scalar_below(std::mt19937_64& rng, const U256& order_n) {
    for (;;) {
        U256 v = rng_u256(rng);
        if (!v.is_zero() && v < order_n) return v;
    }
}

struct TestResult {
    std::string group;
    uint64_t count = 0;
    std::string status;
};

static void check_cond(bool cond, const std::string& msg) {
    if (!cond) {
        std::cerr << "[FAIL] " << msg << "\n";
        throw std::runtime_error(msg);
    }
}

static uint64_t now_ns() {
    return static_cast<uint64_t>(
        std::chrono::duration_cast<std::chrono::nanoseconds>(
            std::chrono::steady_clock::now().time_since_epoch())
            .count());
}

static uint64_t rdtsc_begin() {
    _mm_lfence();
    return __rdtsc();
}

static uint64_t rdtsc_end() {
    _mm_lfence();
    return __rdtsc();
}

int main(int argc, char** argv) {
    std::string out_dir = "results_v3";
    uint64_t seed = 20260418ULL;
    bool quick = false;

    for (int i = 1; i < argc; ++i) {
        std::string a = argv[i];
        if (a == "--out" && i + 1 < argc) out_dir = argv[++i];
        else if (a == "--seed" && i + 1 < argc) seed = std::stoull(argv[++i]);
        else if (a == "--quick") quick = true;
    }

    fs::create_directories(out_dir);

    const auto& s_pr = secp256k1::params();
    const auto& c_pr = curve25519::params();
    const auto& p_pr = p256::params();

    MontField<false> f_secp(s_pr.P, CurveTag::SECP256K1);
    MontField<true>  fc_secp(s_pr.P, CurveTag::SECP256K1);

    MontField<false> f_25519(c_pr.P, CurveTag::CURVE25519);
    MontField<true>  fc_25519(c_pr.P, CurveTag::CURVE25519);

    MontField<false> f_p256(p_pr.P, CurveTag::P256);
    MontField<true>  fc_p256(p_pr.P, CurveTag::P256);

    std::vector<TestResult> test_results;

    std::cout << "[1/9] Running SHA-256 / SHA-512 / RFC / GLV / Curve unit tests...\n";

    // Group 1: Hash & Field arithmetic invariants
    {
        uint64_t cnt = 0;
        check_cond(bytes_to_hex(sha256(nullptr, 0)) ==
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855", "SHA256 empty");
        cnt++;
        const uint8_t abc[] = {'a', 'b', 'c'};
        check_cond(bytes_to_hex(sha256(abc, 3)) ==
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad", "SHA256 abc");
        cnt++;
        check_cond(bytes_to_hex(sha512(nullptr, 0)) ==
            "cf83e1357eefb8bdf1542850d66d8007d620e4050b5715dc83f4a921d36ce9ce"
            "47d0d13c5d85f2b0ff8318d2877eec2f63b931bd47417a81a538327af927da3e", "SHA512 empty");
        cnt++;
        check_cond(bytes_to_hex(sha512(abc, 3)) ==
            "ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a"
            "2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f", "SHA512 abc");
        cnt++;

        // Field inversion sanity across all 3 fields (Fermat & EGCD)
        std::mt19937_64 rng_f(seed + 11);
        for (int i = 0; i < 32; ++i) {
            U256 x1 = rng_scalar_below(rng_f, s_pr.P);
            U256 xm = f_secp.to_mont(x1);
            check_cond(f_secp.to_normal(f_secp.mul(xm, f_secp.inv(xm))) == U256::one(), "secp Fermat inv");
            check_cond(mul_mod_u256(x1, f_secp.inv_egcd_normal(x1), s_pr.P) == U256::one(), "secp EGCD inv");

            U256 x2 = rng_scalar_below(rng_f, c_pr.P);
            U256 xm2 = f_25519.to_mont(x2);
            check_cond(f_25519.to_normal(f_25519.mul(xm2, f_25519.inv(xm2))) == U256::one(), "25519 Fermat inv");
            check_cond(mul_mod_u256(x2, f_25519.inv_egcd_normal(x2), c_pr.P) == U256::one(), "25519 EGCD inv");

            U256 x3 = rng_scalar_below(rng_f, p_pr.P);
            U256 xm3 = f_p256.to_mont(x3);
            check_cond(f_p256.to_normal(f_p256.mul(xm3, f_p256.inv(xm3))) == U256::one(), "p256 Fermat inv");
            check_cond(mul_mod_u256(x3, f_p256.inv_egcd_normal(x3), p_pr.P) == U256::one(), "p256 EGCD inv");
            cnt += 6;
        }
        test_results.push_back({"Hash және өріс инверсиялары (Fermat & EGCD)", cnt, "Сәйкес"});
    }

    // Group 2: secp256k1 GLV algebraic & decomposition invariants
    {
        uint64_t cnt = 0;
        check_cond(pow_mod_u256(s_pr.BETA, U256::from_u64(3), s_pr.P) == U256::one(), "BETA^3 == 1 mod P");
        check_cond(s_pr.BETA != U256::one(), "BETA != 1");
        U256 lam2 = mul_mod_u256(s_pr.LAMBDA, s_pr.LAMBDA, s_pr.N);
        U256 lam_eq = add_mod_u256(add_mod_u256(lam2, s_pr.LAMBDA, s_pr.N), U256::one(), s_pr.N);
        check_cond(lam_eq.is_zero(), "LAMBDA^2 + LAMBDA + 1 == 0 mod N");
        cnt += 3;

        // Check phi(G) == [LAMBDA]G
        secp256k1::AffPt phi_g{mul_mod_u256(s_pr.BETA, s_pr.GX, s_pr.P), s_pr.GY, false};
        auto lam_g = secp256k1::scalar_mul_wnaf(s_pr.LAMBDA, s_pr.G_norm, f_secp, 4);
        check_cond(phi_g.x == lam_g.x && phi_g.y == lam_g.y, "phi(G) == [LAMBDA]G");
        cnt++;

        std::mt19937_64 rng_g(seed + 22);
        std::vector<U256> test_scalars = {
            U256::one(), U256::from_u64(2), U256::from_u64(3),
            sub_mod_u256(s_pr.N, U256::one(), s_pr.N),
            sub_mod_u256(s_pr.N, U256::from_u64(2), s_pr.N),
            s_pr.LAMBDA
        };
        for (int i = 0; i < 200; ++i) test_scalars.push_back(rng_scalar_below(rng_g, s_pr.N));

        for (const auto& k : test_scalars) {
            auto sp = secp256k1::glv_decompose(k);
            check_cond(sp.k1_abs.bit_length() <= 128 && sp.k2_abs.bit_length() <= 128,
                       "GLV split exceeds 128 bits");
            U256 k1_mod = sp.k1_neg ? neg_mod_u256(sp.k1_abs, s_pr.N) : sp.k1_abs;
            U256 k2_mod = sp.k2_neg ? neg_mod_u256(sp.k2_abs, s_pr.N) : sp.k2_abs;
            U256 rec = add_mod_u256(k1_mod, mul_mod_u256(k2_mod, s_pr.LAMBDA, s_pr.N), s_pr.N);
            check_cond(rec == k, "k1 + k2*LAMBDA != k mod N");
            cnt++;
        }
        test_results.push_back({"GLV константалары және скаляр жіктеуі", cnt, "Сәйкес"});
    }

    // Group 3: Deterministic 64 inputs + secp256k1 all methods cross-check
    std::mt19937_64 rng_inp(seed);
    struct SecpInput {
        int id;
        U256 k, r, u1, u2;
        secp256k1::AffPt P, Q;
        int hw;
    };
    struct P256Input {
        int id;
        U256 k, r, u1, u2;
        p256::AffPt P, Q;
    };
    struct C25519Input {
        int id;
        std::array<uint8_t, 32> k_bytes;
        std::array<uint8_t, 32> r_bytes;
        std::array<uint8_t, 32> u_bytes;
        U256 k_scalar;
        U256 u_norm;
    };
    struct EdInput {
        int id;
        U256 k, r;
        curve25519::EdAffPt A;
        std::array<uint8_t, 32> sk;
    };

    std::vector<SecpInput> secp_inputs(64);
    std::vector<P256Input> p256_inputs(64);
    std::vector<C25519Input> c25519_inputs(64);
    std::vector<EdInput> ed_inputs(64);

    std::array<uint8_t, 32> base_u_bytes{};
    base_u_bytes[0] = 9;

    for (int i = 0; i < 64; ++i) {
        {
            U256 k = rng_scalar_256_below(rng_inp, s_pr.N);
            U256 r = rng_scalar_below(rng_inp, s_pr.N);
            U256 u1 = rng_scalar_256_below(rng_inp, s_pr.N);
            U256 u2 = rng_scalar_256_below(rng_inp, s_pr.N);
            auto P = secp256k1::scalar_mul_wnaf(r, s_pr.G_norm, f_secp, 4);
            U256 rq = rng_scalar_below(rng_inp, s_pr.N);
            auto Q = secp256k1::scalar_mul_wnaf(rq, s_pr.G_norm, f_secp, 4);
            secp_inputs[static_cast<size_t>(i)] = {i, k, r, u1, u2, P, Q, k.popcount()};
        }
        {
            U256 k = rng_scalar_256_below(rng_inp, p_pr.N);
            U256 r = rng_scalar_below(rng_inp, p_pr.N);
            U256 u1 = rng_scalar_256_below(rng_inp, p_pr.N);
            U256 u2 = rng_scalar_256_below(rng_inp, p_pr.N);
            auto P = p256::scalar_mul_wnaf(r, p_pr.G_norm, f_p256, 4);
            U256 rq = rng_scalar_below(rng_inp, p_pr.N);
            auto Q = p256::scalar_mul_wnaf(rq, p_pr.G_norm, f_p256, 4);
            p256_inputs[static_cast<size_t>(i)] = {i, k, r, u1, u2, P, Q};
        }
        {
            C25519Input ci{};
            ci.id = i;
            for (int b = 0; b < 32; ++b) {
                ci.k_bytes[static_cast<size_t>(b)] = static_cast<uint8_t>(rng_inp() & 0xFF);
                ci.r_bytes[static_cast<size_t>(b)] = static_cast<uint8_t>(rng_inp() & 0xFF);
            }
            ci.u_bytes = curve25519::x25519(ci.r_bytes.data(), base_u_bytes.data(), f_25519);
            ci.k_scalar = curve25519::decode_scalar_25519(ci.k_bytes.data());
            ci.u_norm = curve25519::decode_u_coordinate(ci.u_bytes.data(), c_pr.P);
            c25519_inputs[static_cast<size_t>(i)] = ci;
        }
        {
            EdInput ei{};
            ei.id = i;
            ei.k = rng_scalar_below(rng_inp, c_pr.L);
            ei.r = rng_scalar_below(rng_inp, c_pr.L);
            ei.A = curve25519::ed25519_scalar_mul_wnaf(ei.r, c_pr.B_norm, f_25519, 4);
            for (int b = 0; b < 32; ++b) ei.sk[static_cast<size_t>(b)] = static_cast<uint8_t>(rng_inp() & 0xFF);
            ed_inputs[static_cast<size_t>(i)] = ei;
        }
    }

    // Write inputs_v3.csv
    {
        std::ofstream fp(out_dir + "/inputs_v3.csv");
        fp << "curve,input_id,k_hex,r_hex,Px_hex,Py_hex,u1_hex,u2_hex,Qx_hex,Qy_hex,hw\n";
        for (const auto& x : secp_inputs) {
            fp << "secp256k1," << x.id << "," << x.k.to_hex() << "," << x.r.to_hex() << ","
               << x.P.x.to_hex() << "," << x.P.y.to_hex() << "," << x.u1.to_hex() << ","
               << x.u2.to_hex() << "," << x.Q.x.to_hex() << "," << x.Q.y.to_hex() << "," << x.hw << "\n";
        }
        for (const auto& x : p256_inputs) {
            fp << "p256," << x.id << "," << x.k.to_hex() << "," << x.r.to_hex() << ","
               << x.P.x.to_hex() << "," << x.P.y.to_hex() << "," << x.u1.to_hex() << ","
               << x.u2.to_hex() << "," << x.Q.x.to_hex() << "," << x.Q.y.to_hex() << "," << x.k.popcount() << "\n";
        }
        for (const auto& x : c25519_inputs) {
            fp << "curve25519," << x.id << "," << bytes_to_hex(x.k_bytes) << ","
               << bytes_to_hex(x.r_bytes) << "," << bytes_to_hex(x.u_bytes) << ",0x0,0x0,0x0,0x0,0x0,"
               << x.k_scalar.popcount() << "\n";
        }
        for (const auto& x : ed_inputs) {
            fp << "ed25519," << x.id << "," << x.k.to_hex() << "," << x.r.to_hex() << ","
               << x.A.x.to_hex() << "," << x.A.y.to_hex() << "," << bytes_to_hex(x.sk)
               << ",0x0,0x0,0x0," << x.k.popcount() << "\n";
        }
    }

    // Prepare comb tables on G (secp256k1)
    auto comb_w4 = secp256k1::build_comb_table(s_pr.G_norm, 4, f_secp);
    auto comb_w5 = secp256k1::build_comb_table(s_pr.G_norm, 5, f_secp);
    auto comb_w6 = secp256k1::build_comb_table(s_pr.G_norm, 6, f_secp);
    auto comb_w8 = secp256k1::build_comb_table(s_pr.G_norm, 8, f_secp);

    // Group 4: secp256k1 boundary + 64 random cross-method + comb + double-scalar checks
    std::ofstream dump_fp(out_dir + "/cpp_verify_dump.csv");
    dump_fp << "curve,kind,id,k_hex,res_x_hex,res_y_hex\n";

    {
        uint64_t cnt = 0;
        std::vector<std::pair<U256, bool>> boundaries = {
            {U256::zero(), false},
            {U256::one(), false},
            {U256::from_u64(2), false},
            {U256::from_u64(3), false},
            {sub_mod_u256(s_pr.N, U256::one(), s_pr.N), false},
            {s_pr.N, false},
            {U256{{s_pr.N.d[0] + 1, s_pr.N.d[1], s_pr.N.d[2], s_pr.N.d[3]}}, false},
            {U256{{0, 0, 0, 1ULL << 63}}, false},
            {U256{{~0ULL, ~0ULL, ~0ULL, ~0ULL}}, false},
            {U256::one(), true} // -1
        };
        for (int bidx = 0; bidx < static_cast<int>(boundaries.size()); ++bidx) {
            auto [k, neg] = boundaries[static_cast<size_t>(bidx)];
            auto r_aff = secp256k1::scalar_mul_affine(k, s_pr.G_norm, f_secp, neg);
            auto r_jac = secp256k1::scalar_mul_jacobian(k, s_pr.G_norm, f_secp, neg);
            auto r_wnf = secp256k1::scalar_mul_wnaf(k, s_pr.G_norm, f_secp, 4, neg);
            auto r_glv = secp256k1::scalar_mul_glv_wnaf(k, s_pr.G_norm, f_secp, 4, neg);
            auto r_rcb = secp256k1::scalar_mul_rcb_binary(k, s_pr.G_norm, f_secp, neg);
            auto r_lad = secp256k1::scalar_mul_rcb_ladder(k, s_pr.G_norm, f_secp, neg);
            auto eq_pt = [](const secp256k1::AffPt& a, const secp256k1::AffPt& b) {
                if (a.inf != b.inf) return false;
                return a.inf || (a.x == b.x && a.y == b.y);
            };
            check_cond(eq_pt(r_aff, r_jac) && eq_pt(r_aff, r_wnf) && eq_pt(r_aff, r_glv) &&
                       eq_pt(r_aff, r_rcb) && eq_pt(r_aff, r_lad), "secp256k1 boundary mismatch");
            cnt += 6;
            if (!neg) {
                auto r_c4 = secp256k1::scalar_mul_comb_online(k, comb_w4, f_secp);
                auto r_c5 = secp256k1::scalar_mul_comb_online(k, comb_w5, f_secp);
                auto r_c6 = secp256k1::scalar_mul_comb_online(k, comb_w6, f_secp);
                auto r_c8 = secp256k1::scalar_mul_comb_online(k, comb_w8, f_secp);
                check_cond(eq_pt(r_aff, r_c4) && eq_pt(r_aff, r_c5) &&
                           eq_pt(r_aff, r_c6) && eq_pt(r_aff, r_c8), "secp256k1 comb boundary mismatch");
                cnt += 4;
            }
            dump_fp << "secp256k1," << (neg ? "boundary_neg" : "boundary") << "," << bidx << ","
                    << k.to_hex() << "," << (r_glv.inf ? "INF" : r_glv.x.to_hex()) << ","
                    << (r_glv.inf ? "INF" : r_glv.y.to_hex()) << "\n";
        }
        test_results.push_back({"secp256k1 шекаралық скалярлар (барлық әдістер)", cnt, "Сәйкес"});
    }

    {
        uint64_t cnt = 0;
        for (const auto& inp : secp_inputs) {
            auto r_aff = secp256k1::scalar_mul_affine(inp.k, inp.P, f_secp);
            auto r_jac = secp256k1::scalar_mul_jacobian(inp.k, inp.P, f_secp);
            auto r_wnf = secp256k1::scalar_mul_wnaf(inp.k, inp.P, f_secp, 4);
            auto r_glv = secp256k1::scalar_mul_glv_wnaf(inp.k, inp.P, f_secp, 4);
            auto r_rcb = secp256k1::scalar_mul_rcb_binary(inp.k, inp.P, f_secp);
            auto r_lad = secp256k1::scalar_mul_rcb_ladder(inp.k, inp.P, f_secp);
            check_cond(!r_aff.inf && r_aff.x == r_jac.x && r_aff.y == r_jac.y, "jac mismatch");
            check_cond(r_aff.x == r_wnf.x && r_aff.y == r_wnf.y, "wnaf mismatch");
            check_cond(r_aff.x == r_glv.x && r_aff.y == r_glv.y, "glv mismatch");
            check_cond(r_aff.x == r_rcb.x && r_aff.y == r_rcb.y, "rcb mismatch");
            check_cond(r_aff.x == r_lad.x && r_aff.y == r_lad.y, "lad mismatch");
            cnt += 6;

            // Fixed-base comb on G
            auto g_ref = secp256k1::scalar_mul_wnaf(inp.k, s_pr.G_norm, f_secp, 4);
            auto g_c4  = secp256k1::scalar_mul_comb_online(inp.k, comb_w4, f_secp);
            auto g_c5  = secp256k1::scalar_mul_comb_online(inp.k, comb_w5, f_secp);
            auto g_c6  = secp256k1::scalar_mul_comb_online(inp.k, comb_w6, f_secp);
            auto g_c8  = secp256k1::scalar_mul_comb_online(inp.k, comb_w8, f_secp);
            check_cond(g_ref.x == g_c4.x && g_ref.y == g_c4.y, "comb w4 mismatch");
            check_cond(g_ref.x == g_c5.x && g_ref.y == g_c5.y, "comb w5 mismatch");
            check_cond(g_ref.x == g_c6.x && g_ref.y == g_c6.y, "comb w6 mismatch");
            check_cond(g_ref.x == g_c8.x && g_ref.y == g_c8.y, "comb w8 mismatch");
            cnt += 4;

            // Double-scalar [u1]G + [u2]Q
            auto d_sep = secp256k1::double_mul_separate_wnaf(inp.u1, s_pr.G_norm, inp.u2, inp.Q, f_secp, 4);
            auto d_sha = secp256k1::double_mul_shamir_basic(inp.u1, s_pr.G_norm, inp.u2, inp.Q, f_secp);
            auto d_str = secp256k1::double_mul_straus_wnaf(inp.u1, s_pr.G_norm, inp.u2, inp.Q, f_secp, 4);
            check_cond(d_sep.x == d_sha.x && d_sep.y == d_sha.y, "shamir basic mismatch");
            check_cond(d_sep.x == d_str.x && d_sep.y == d_str.y, "straus wnaf mismatch");
            cnt += 3;

            dump_fp << "secp256k1,varbase," << inp.id << "," << inp.k.to_hex() << ","
                    << r_glv.x.to_hex() << "," << r_glv.y.to_hex() << "\n";
            dump_fp << "secp256k1,fixed_comb," << inp.id << "," << inp.k.to_hex() << ","
                    << g_c6.x.to_hex() << "," << g_c6.y.to_hex() << "\n";
            dump_fp << "secp256k1,double_scalar," << inp.id << "," << inp.u1.to_hex() << ","
                    << d_str.x.to_hex() << "," << d_str.y.to_hex() << "\n";
        }
        test_results.push_back({"secp256k1 64 кездейсоқ кіріс (айнымалы, comb, қос скаляр)", cnt, "Сәйкес"});
    }

    // Group 5: F_7 exhaustive RCB test (169 pairs * 3 scales = 507)
    {
        U256 p7 = U256::from_u64(7);
        MontField<false> f7(p7, CurveTag::GENERIC);
        std::vector<secp256k1::AffPt> pts7;
        pts7.push_back(secp256k1::AffPt{});
        for (uint64_t x = 0; x < 7; ++x) {
            uint64_t rhs = (x * x * x + 3) % 7;
            for (uint64_t y = 0; y < 7; ++y) {
                if ((y * y) % 7 == rhs) {
                    pts7.push_back(secp256k1::AffPt{U256::from_u64(x), U256::from_u64(y), false});
                }
            }
        }
        check_cond(pts7.size() == 13, "F7 point count != 13");
        uint64_t cnt = 0;
        const uint64_t scales[3] = {1, 2, 5};
        for (const auto& p1 : pts7) {
            for (const auto& p2 : pts7) {
                auto p1m = secp256k1::to_mont_pt(p1, f7);
                auto p2m = secp256k1::to_mont_pt(p2, f7);
                auto exp_m = secp256k1::affine_add(p1m, p2m, f7);
                auto exp = secp256k1::to_normal_pt(exp_m, f7);
                auto q1 = secp256k1::rcb_from_affine(p1m, f7);
                auto q2 = secp256k1::rcb_from_affine(p2m, f7);
                for (uint64_t lam : scales) {
                    U256 l1 = f7.to_mont(U256::from_u64(lam));
                    U256 l2 = f7.to_mont(U256::from_u64(7 - lam));
                    secp256k1::RcbPt s1{f7.mul(q1.x, l1), f7.mul(q1.y, l1), f7.mul(q1.z, l1)};
                    secp256k1::RcbPt s2{f7.mul(q2.x, l2), f7.mul(q2.y, l2), f7.mul(q2.z, l2)};
                    auto got = secp256k1::to_normal_pt(secp256k1::rcb_to_affine(secp256k1::rcb_add_a0(s1, s2, f7, 3), f7), f7);
                    check_cond(got.inf == exp.inf && (got.inf || (got.x == exp.x && got.y == exp.y)), "F7 RCB fail");
                    cnt++;
                }
            }
        }
        test_results.push_back({"F₇ үстіндегі RCB (169 жұп × 3 масштаб)", cnt, "Сәйкес"});
    }

    // Group 6: Batch inversion checks (255 + 2)
    {
        std::mt19937_64 rng_b(seed + 33);
        uint64_t cnt = 0;
        for (int m : {1, 2, 4, 8, 16, 32, 64, 128}) {
            std::vector<U256> vals;
            for (int i = 0; i < m; ++i) vals.push_back(f_secp.to_mont(rng_scalar_below(rng_b, s_pr.P)));
            auto invs = f_secp.batch_inv(vals);
            for (int i = 0; i < m; ++i) {
                check_cond(f_secp.to_normal(f_secp.mul(vals[static_cast<size_t>(i)], invs[static_cast<size_t>(i)])) == U256::one(),
                           "batch_inv mismatch");
                cnt++;
            }
        }
        check_cond(f_secp.batch_inv({}).empty(), "empty batch_inv");
        cnt++;
        bool threw = false;
        try { f_secp.batch_inv({f_secp.one(), U256::zero(), f_secp.one()}); }
        catch (const std::invalid_argument&) { threw = true; }
        check_cond(threw, "zero batch_inv must throw");
        cnt++;
        test_results.push_back({"Топтық инверсия элементтері және шекаралық тексеру", cnt, "Сәйкес"});
    }

    // Group 7: Curve25519 (RFC 7748) & Ed25519 (RFC 8032) vectors + 64 inputs
    {
        uint64_t cnt = 0;
        // RFC 7748 Section 5.2 TV1
        {
            auto k = hex_to_bytes("a546e36bf0527c9d3b16154b82465edd62144c0ac1fc5a18506a2244ba449ac4");
            auto u = hex_to_bytes("e6db6867583030db3594c1a424b15f7c726624ec26b3353b10a903a6d0ab1c4c");
            auto exp = hex_to_bytes("c3da55379de9c6908e94ea4df28d084f32eccf03491c71f754b4075577a28552");
            auto got = curve25519::x25519(k.data(), u.data(), f_25519);
            check_cond(std::equal(got.begin(), got.end(), exp.begin()), "RFC 7748 TV1 fail");
            cnt++;
        }
        // RFC 7748 Section 5.2 TV2
        {
            auto k = hex_to_bytes("4b66e9d4d1b4673c5ad22691957d6af5c11b6421e0ea01d42ca4169e7918ba0d");
            auto u = hex_to_bytes("e5210f12786811d3f4b7959d0538ae2c31dbe7106fc03c3efc4cd549c715a493");
            auto exp = hex_to_bytes("95cbde9476e8907d7aade45cb4b873f88b595a68799fa152e6f8f7647aac7957");
            auto got = curve25519::x25519(k.data(), u.data(), f_25519);
            check_cond(std::equal(got.begin(), got.end(), exp.begin()), "RFC 7748 TV2 fail");
            cnt++;
        }
        // RFC 7748 Section 6.1 DH exchange
        {
            auto a = hex_to_bytes("77076d0a7318a57d3c16c17251b26645df4c2f87ebc0992ab177fba51db92c2a");
            auto b = hex_to_bytes("5dab087e624a8a4b79e17f8b83800ee66f3bb1292618b6fd1c2f8b27ff88e0eb");
            auto exp_pa = hex_to_bytes("8520f0098930a754748b7ddcb43ef75a0dbf3a0d26381af4eba4a98eaa9b4e6a");
            auto exp_pb = hex_to_bytes("de9edb7d7b7dc1b4d35b61c2ece435373f8343c85b78674dadfc7e146f882b4f");
            auto exp_ss = hex_to_bytes("4a5d9d5ba4ce2de1728e3bf480350f25e07e21c947d19e3376f09b3c1e161742");
            auto pa = curve25519::x25519(a.data(), base_u_bytes.data(), f_25519);
            auto pb = curve25519::x25519(b.data(), base_u_bytes.data(), f_25519);
            auto ssa = curve25519::x25519(a.data(), pb.data(), f_25519);
            auto ssb = curve25519::x25519(b.data(), pa.data(), f_25519);
            check_cond(std::equal(pa.begin(), pa.end(), exp_pa.begin()), "RFC 7748 Alice pub");
            check_cond(std::equal(pb.begin(), pb.end(), exp_pb.begin()), "RFC 7748 Bob pub");
            check_cond(std::equal(ssa.begin(), ssa.end(), exp_ss.begin()), "RFC 7748 SS_A");
            check_cond(std::equal(ssb.begin(), ssb.end(), exp_ss.begin()), "RFC 7748 SS_B");
            cnt += 4;
        }
        // RFC 8032 Section 7.1 TEST 1, 2, 3
        struct EdVec { std::string sk, pk, msg, sig; };
        std::vector<EdVec> ed_vecs = {
            {
                "9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60",
                "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a",
                "",
                "e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e06522490155"
                "5fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b"
            },
            {
                "4ccd089b28ff96da9db6c346ec114e0f5b8a319f35aba624da8cf6ed4fb8a6fb",
                "3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c",
                "72",
                "92a009a9f0d4cab8720e820b5f642540a2b27b5416503f8fb3762223ebdb69da"
                "085ac1e43e15996e458f3613d0f11d8c387b2eaeb4302aeeb00d291612bb0c00"
            },
            {
                "c5aa8df43f9f837bedb7442f31dcb7b166d38535076f094b85ce3a2e0b4458f7",
                "fc51cd8e6218a1a38da47ed00230f0580816ed13ba3303ac5deb911548908025",
                "af82",
                "6291d657deec24024827e69c3abe01a30ce548a284743a445e3680d7db5ac3ac"
                "18ff9b538d16f290ae67f760984dc6594a7c15e9716ed28dc027beceea1ec40a"
            }
        };
        for (const auto& tv : ed_vecs) {
            auto skb = hex_to_bytes(tv.sk);
            auto pkb = hex_to_bytes(tv.pk);
            auto msgb = hex_to_bytes(tv.msg);
            auto sigb = hex_to_bytes(tv.sig);
            auto got_pk = curve25519::ed25519_public_key(skb.data(), f_25519);
            check_cond(std::equal(got_pk.begin(), got_pk.end(), pkb.begin()), "RFC 8032 pubkey fail");
            auto got_sig = curve25519::ed25519_sign(skb.data(), msgb.data(), msgb.size(), f_25519);
            check_cond(std::equal(got_sig.begin(), got_sig.end(), sigb.begin()), "RFC 8032 sign fail");
            check_cond(curve25519::ed25519_verify(got_pk.data(), msgb.data(), msgb.size(), got_sig.data(), f_25519),
                       "RFC 8032 verify fail");
            cnt += 3;
        }
        // Check Ed25519 3 scalar-mul variants agree on 64 inputs + dump X25519/Ed25519 outputs for OpenSSL check
        for (int i = 0; i < 64; ++i) {
            const auto& ci = c25519_inputs[static_cast<size_t>(i)];
            auto x_out = curve25519::x25519(ci.k_bytes.data(), ci.u_bytes.data(), f_25519);
            dump_fp << "curve25519,x25519," << ci.id << "," << bytes_to_hex(ci.k_bytes) << ","
                    << bytes_to_hex(x_out) << ",0x0\n";
            cnt++;

            const auto& ei = ed_inputs[static_cast<size_t>(i)];
            auto r_cmp = curve25519::ed25519_scalar_mul_complete(ei.k, ei.A, f_25519);
            auto r_wnf = curve25519::ed25519_scalar_mul_wnaf(ei.k, ei.A, f_25519, 4);
            auto r_lad = curve25519::ed25519_scalar_mul_ladder_ct(ei.k, ei.A, f_25519);
            check_cond(r_cmp.x == r_wnf.x && r_cmp.y == r_wnf.y, "Ed25519 complete vs wnaf");
            check_cond(r_cmp.x == r_lad.x && r_cmp.y == r_lad.y, "Ed25519 complete vs ladder");
            auto ed_pk = curve25519::ed25519_public_key(ei.sk.data(), f_25519);
            dump_fp << "ed25519,pubkey," << ei.id << "," << bytes_to_hex(ei.sk) << ","
                    << bytes_to_hex(ed_pk) << ",0x0\n";
            cnt += 3;
        }
        test_results.push_back({"Curve25519 (RFC 7748) және Ed25519 (RFC 8032)", cnt, "Сәйкес"});
    }

    // Group 8: NIST P-256 (a=-3) + RFC 6979 Appendix A.2.5 + secp256k1 ECDSA/ECDH protocols
    {
        uint64_t cnt = 0;
        // RFC 6979 Appendix A.2.5 test vectors ("sample" and "test")
        U256 priv = U256::from_hex("C9AFA9D845BA75166B5C215767B1D6934E50C3DB36E89B127B8A622B120F6721");
        auto pub = p256::scalar_mul_wnaf(priv, p_pr.G_norm, f_p256, 4);
        check_cond(pub.x == U256::from_hex("60FED4BA255A9D31C961EB74C6356D68C049B8923B61FA6CE669622E60F29FB6") &&
                   pub.y == U256::from_hex("7903FE1008B8BC99A41AE9E95628BC64F2F1B20C2D7E9F5177A3C294D4462299"),
                   "RFC 6979 P-256 pubkey fail");
        cnt++;

        const std::string m1 = "sample";
        auto sig1 = p256::ecdsa_sign_p256(priv, reinterpret_cast<const uint8_t*>(m1.data()), m1.size(), f_p256);
        check_cond(sig1.k_used == U256::from_hex("A6E3C57DD01ABE90086538398355DD4C3B17AA873382B0F24D6129493D8AAD60"), "RFC 6979 sample k");
        check_cond(sig1.r == U256::from_hex("EFD48B2AACB6A8FD1140DD9CD45E81D69D2C877B56AAF991C34D0EA84EAF3716"), "RFC 6979 sample r");
        check_cond(sig1.s == U256::from_hex("F7CB1C942D657C41D436C7A1B6E29F65F3E900DBB9AFF4064DC4AB2F843ACDA8"), "RFC 6979 sample s");
        check_cond(p256::ecdsa_verify_p256(pub, reinterpret_cast<const uint8_t*>(m1.data()), m1.size(), sig1, f_p256, true),
                   "RFC 6979 sample verify");
        cnt += 4;

        const std::string m2 = "test";
        auto sig2 = p256::ecdsa_sign_p256(priv, reinterpret_cast<const uint8_t*>(m2.data()), m2.size(), f_p256);
        check_cond(sig2.k_used == U256::from_hex("D16B6AE827F17175E040871A1C7EC3500192C4C92677336EC2537ACAEE0008E0"), "RFC 6979 test k");
        check_cond(sig2.r == U256::from_hex("F1ABB023518351CD71D881567B1EA663ED3EFCF6C5132B354F28D3B0B7D38367"), "RFC 6979 test r");
        check_cond(sig2.s == U256::from_hex("019F4113742A2B14BD25926B49C649155F267E60D3814B4C0CC84250E46F0083"), "RFC 6979 test s");
        check_cond(p256::ecdsa_verify_p256(pub, reinterpret_cast<const uint8_t*>(m2.data()), m2.size(), sig2, f_p256, true),
                   "RFC 6979 test verify");
        cnt += 4;

        for (const auto& inp : p256_inputs) {
            auto r_jac = p256::scalar_mul_jacobian(inp.k, inp.P, f_p256);
            auto r_wnf = p256::scalar_mul_wnaf(inp.k, inp.P, f_p256, 4);
            auto r_rcb = p256::scalar_mul_rcb_binary(inp.k, inp.P, f_p256);
            auto r_lad = p256::scalar_mul_rcb_ladder(inp.k, inp.P, f_p256);
            check_cond(!r_jac.inf && r_jac.x == r_wnf.x && r_jac.y == r_wnf.y, "P-256 jac vs wnaf");
            check_cond(r_jac.x == r_rcb.x && r_jac.y == r_rcb.y, "P-256 jac vs rcb");
            check_cond(r_jac.x == r_lad.x && r_jac.y == r_lad.y, "P-256 jac vs ladder");
            auto d_sep = p256::double_mul_separate_wnaf(inp.u1, p_pr.G_norm, inp.u2, inp.Q, f_p256, 4);
            auto d_str = p256::double_mul_straus_wnaf(inp.u1, p_pr.G_norm, inp.u2, inp.Q, f_p256, 4);
            check_cond(d_sep.x == d_str.x && d_sep.y == d_str.y, "P-256 double_mul");
            dump_fp << "p256,varbase," << inp.id << "," << inp.k.to_hex() << ","
                    << r_jac.x.to_hex() << "," << r_jac.y.to_hex() << "\n";
            cnt += 4;
        }

        // secp256k1 ECDSA + ECDH protocol checks
        for (int i = 0; i < 32; ++i) {
            const auto& inp = secp_inputs[static_cast<size_t>(i)];
            uint8_t msg[32];
            inp.k.to_be_bytes(msg);
            auto sig = secp256k1::ecdsa_sign_secp256k1(inp.r, msg, 32, comb_w6, f_secp);
            check_cond(secp256k1::ecdsa_verify_secp256k1(inp.P, msg, 32, sig, f_secp, true), "secp ECDSA verify straus");
            check_cond(secp256k1::ecdsa_verify_secp256k1(inp.P, msg, 32, sig, f_secp, false), "secp ECDSA verify sep");
            auto sh1 = secp256k1::ecdh_secp256k1(inp.r, inp.Q, f_secp);
            // Invalid-curve rejection test
            secp256k1::AffPt bad_pt{inp.Q.x, add_mod_u256(inp.Q.y, U256::one(), s_pr.P), false};
            bool rejected = false;
            try { secp256k1::ecdh_secp256k1(inp.r, bad_pt, f_secp); }
            catch (const std::invalid_argument&) { rejected = true; }
            check_cond(rejected && !sh1.is_zero(), "secp ECDH invalid-curve check");
            cnt += 4;
        }
        test_results.push_back({"NIST P-256 (a=-3), RFC 6979 және ECDSA/ECDH хаттамалары", cnt, "Сәйкес"});
    }
    dump_fp.close();

    uint64_t total_tests = 0;
    {
        std::ofstream tfp(out_dir + "/tests_cpp.csv");
        tfp << "group,count,status\n";
        for (const auto& tr : test_results) {
            tfp << "\"" << tr.group << "\"," << tr.count << "," << tr.status << "\n";
            total_tests += tr.count;
        }
    }
    std::cout << "      Passed " << total_tests << " C++ checks!\n";

    const int n_main = quick ? 8 : 32;
    const int n_rep  = quick ? 3 : 9;
    const int n_win_inp = quick ? 4 : 16;
    const int n_win_rep = quick ? 2 : 7;
    const int n_hw_inp = quick ? 2 : 8;
    const int n_hw_rep = quick ? 2 : 5;
    const int n_batch_rep = quick ? 5 : 15;
    const int n_tbl_rep = quick ? 5 : 25;
    const int n_welch = quick ? 400 : 5000;

    // Warmup
    for (int i = 0; i < 3; ++i) {
        const auto& si = secp_inputs[static_cast<size_t>(i)];
        auto p1 = secp256k1::scalar_mul_glv_wnaf(si.k, si.P, f_secp, 4);
        auto p2 = p256::scalar_mul_wnaf(p256_inputs[static_cast<size_t>(i)].k, p256_inputs[static_cast<size_t>(i)].P, f_p256, 4);
        auto p3 = curve25519::x25519(c25519_inputs[static_cast<size_t>(i)].k_bytes.data(),
                                     c25519_inputs[static_cast<size_t>(i)].u_bytes.data(), f_25519);
        auto p4 = curve25519::ed25519_scalar_mul_wnaf(ed_inputs[static_cast<size_t>(i)].k,
                                                      ed_inputs[static_cast<size_t>(i)].A, f_25519, 4);
        g_sink ^= p1.x.d[0] ^ p2.x.d[0] ^ p3[0] ^ p4.x.d[0];
    }

    // [2/9] Main variable-base timings across all 4 curves
    std::cout << "[2/9] Variable-base timings (" << n_main << " inputs x " << n_rep << " reps)...\n";
    {
        struct Task { std::string method; int id; };
        std::vector<std::string> methods = {
            "secp256k1_affine", "secp256k1_jacobian", "secp256k1_wnaf", "secp256k1_glv_wnaf",
            "secp256k1_rcb_binary", "secp256k1_rcb_ladder",
            "p256_jacobian", "p256_wnaf", "p256_rcb_binary", "p256_rcb_ladder",
            "curve25519_ladder",
            "ed25519_complete", "ed25519_wnaf", "ed25519_ladder"
        };
        std::mt19937_64 rng_ord(seed + 1);
        std::ofstream fp(out_dir + "/cpp_timings.csv");
        fp << "method,input_id,repeat,time_ns\n";

        for (int rep = 0; rep < n_rep; ++rep) {
            std::vector<Task> tasks;
            tasks.reserve(methods.size() * static_cast<size_t>(n_main));
            for (const auto& m : methods) {
                for (int id = 0; id < n_main; ++id) tasks.push_back({m, id});
            }
            std::shuffle(tasks.begin(), tasks.end(), rng_ord);
            for (const auto& t : tasks) {
                size_t id = static_cast<size_t>(t.id);
                uint64_t t0 = 0, t1 = 0;
                if (t.method == "secp256k1_affine") {
                    t0 = now_ns(); auto r = secp256k1::scalar_mul_affine(secp_inputs[id].k, secp_inputs[id].P, f_secp); t1 = now_ns();
                    do_not_optimize(r); g_sink ^= r.x.d[0];
                } else if (t.method == "secp256k1_jacobian") {
                    t0 = now_ns(); auto r = secp256k1::scalar_mul_jacobian(secp_inputs[id].k, secp_inputs[id].P, f_secp); t1 = now_ns();
                    do_not_optimize(r); g_sink ^= r.x.d[0];
                } else if (t.method == "secp256k1_wnaf") {
                    t0 = now_ns(); auto r = secp256k1::scalar_mul_wnaf(secp_inputs[id].k, secp_inputs[id].P, f_secp, 4); t1 = now_ns();
                    do_not_optimize(r); g_sink ^= r.x.d[0];
                } else if (t.method == "secp256k1_glv_wnaf") {
                    t0 = now_ns(); auto r = secp256k1::scalar_mul_glv_wnaf(secp_inputs[id].k, secp_inputs[id].P, f_secp, 4); t1 = now_ns();
                    do_not_optimize(r); g_sink ^= r.x.d[0];
                } else if (t.method == "secp256k1_rcb_binary") {
                    t0 = now_ns(); auto r = secp256k1::scalar_mul_rcb_binary(secp_inputs[id].k, secp_inputs[id].P, f_secp); t1 = now_ns();
                    do_not_optimize(r); g_sink ^= r.x.d[0];
                } else if (t.method == "secp256k1_rcb_ladder") {
                    t0 = now_ns(); auto r = secp256k1::scalar_mul_rcb_ladder(secp_inputs[id].k, secp_inputs[id].P, f_secp); t1 = now_ns();
                    do_not_optimize(r); g_sink ^= r.x.d[0];
                } else if (t.method == "p256_jacobian") {
                    t0 = now_ns(); auto r = p256::scalar_mul_jacobian(p256_inputs[id].k, p256_inputs[id].P, f_p256); t1 = now_ns();
                    do_not_optimize(r); g_sink ^= r.x.d[0];
                } else if (t.method == "p256_wnaf") {
                    t0 = now_ns(); auto r = p256::scalar_mul_wnaf(p256_inputs[id].k, p256_inputs[id].P, f_p256, 4); t1 = now_ns();
                    do_not_optimize(r); g_sink ^= r.x.d[0];
                } else if (t.method == "p256_rcb_binary") {
                    t0 = now_ns(); auto r = p256::scalar_mul_rcb_binary(p256_inputs[id].k, p256_inputs[id].P, f_p256); t1 = now_ns();
                    do_not_optimize(r); g_sink ^= r.x.d[0];
                } else if (t.method == "p256_rcb_ladder") {
                    t0 = now_ns(); auto r = p256::scalar_mul_rcb_ladder(p256_inputs[id].k, p256_inputs[id].P, f_p256); t1 = now_ns();
                    do_not_optimize(r); g_sink ^= r.x.d[0];
                } else if (t.method == "curve25519_ladder") {
                    t0 = now_ns(); auto r = curve25519::x25519(c25519_inputs[id].k_bytes.data(), c25519_inputs[id].u_bytes.data(), f_25519); t1 = now_ns();
                    do_not_optimize(r); g_sink ^= r[0];
                } else if (t.method == "ed25519_complete") {
                    t0 = now_ns(); auto r = curve25519::ed25519_scalar_mul_complete(ed_inputs[id].k, ed_inputs[id].A, f_25519); t1 = now_ns();
                    do_not_optimize(r); g_sink ^= r.x.d[0];
                } else if (t.method == "ed25519_wnaf") {
                    t0 = now_ns(); auto r = curve25519::ed25519_scalar_mul_wnaf(ed_inputs[id].k, ed_inputs[id].A, f_25519, 4); t1 = now_ns();
                    do_not_optimize(r); g_sink ^= r.x.d[0];
                } else if (t.method == "ed25519_ladder") {
                    t0 = now_ns(); auto r = curve25519::ed25519_scalar_mul_ladder_ct(ed_inputs[id].k, ed_inputs[id].A, f_25519); t1 = now_ns();
                    do_not_optimize(r); g_sink ^= r.x.d[0];
                }
                fp << t.method << "," << t.id << "," << rep << "," << (t1 - t0) << "\n";
            }
        }
    }

    // [3/9] Instrumented operation counts across all methods
    std::cout << "[3/9] Counting field operations M, S, I, A, C, CSWAP...\n";
    {
        std::ofstream fp(out_dir + "/cpp_counts.csv");
        fp << "method,input_id,M,S,I,A,C,CSWAP\n";
        auto log_cnt = [&](const std::string& m, int id, const OpCounters& c) {
            fp << m << "," << id << "," << c.M << "," << c.S << "," << c.I << ","
               << c.A << "," << c.C << "," << c.CSWAP << "\n";
        };
        auto comb_c_w4 = secp256k1::build_comb_table(s_pr.G_norm, 4, f_secp);
        auto comb_c_w6 = secp256k1::build_comb_table(s_pr.G_norm, 6, f_secp);
        for (int id = 0; id < n_main; ++id) {
            size_t sid = static_cast<size_t>(id);
            fc_secp.reset(); secp256k1::scalar_mul_affine(secp_inputs[sid].k, secp_inputs[sid].P, fc_secp); log_cnt("secp256k1_affine", id, fc_secp.snapshot());
            fc_secp.reset(); secp256k1::scalar_mul_jacobian(secp_inputs[sid].k, secp_inputs[sid].P, fc_secp); log_cnt("secp256k1_jacobian", id, fc_secp.snapshot());
            fc_secp.reset(); secp256k1::scalar_mul_wnaf(secp_inputs[sid].k, secp_inputs[sid].P, fc_secp, 4); log_cnt("secp256k1_wnaf", id, fc_secp.snapshot());
            fc_secp.reset(); secp256k1::scalar_mul_glv_wnaf(secp_inputs[sid].k, secp_inputs[sid].P, fc_secp, 4); log_cnt("secp256k1_glv_wnaf", id, fc_secp.snapshot());
            fc_secp.reset(); secp256k1::scalar_mul_rcb_binary(secp_inputs[sid].k, secp_inputs[sid].P, fc_secp); log_cnt("secp256k1_rcb_binary", id, fc_secp.snapshot());
            fc_secp.reset(); secp256k1::scalar_mul_rcb_ladder(secp_inputs[sid].k, secp_inputs[sid].P, fc_secp); log_cnt("secp256k1_rcb_ladder", id, fc_secp.snapshot());
            fc_secp.reset(); secp256k1::scalar_mul_comb_online(secp_inputs[sid].k, comb_c_w4, fc_secp); log_cnt("secp256k1_comb_w4_online", id, fc_secp.snapshot());
            fc_secp.reset(); secp256k1::scalar_mul_comb_online(secp_inputs[sid].k, comb_c_w6, fc_secp); log_cnt("secp256k1_comb_w6_online", id, fc_secp.snapshot());
            fc_secp.reset(); secp256k1::double_mul_separate_wnaf(secp_inputs[sid].u1, s_pr.G_norm, secp_inputs[sid].u2, secp_inputs[sid].Q, fc_secp, 4); log_cnt("secp256k1_double_sep_wnaf", id, fc_secp.snapshot());
            fc_secp.reset(); secp256k1::double_mul_shamir_basic(secp_inputs[sid].u1, s_pr.G_norm, secp_inputs[sid].u2, secp_inputs[sid].Q, fc_secp); log_cnt("secp256k1_double_shamir", id, fc_secp.snapshot());
            fc_secp.reset(); secp256k1::double_mul_straus_wnaf(secp_inputs[sid].u1, s_pr.G_norm, secp_inputs[sid].u2, secp_inputs[sid].Q, fc_secp, 4); log_cnt("secp256k1_double_straus_wnaf", id, fc_secp.snapshot());

            fc_p256.reset(); p256::scalar_mul_jacobian(p256_inputs[sid].k, p256_inputs[sid].P, fc_p256); log_cnt("p256_jacobian", id, fc_p256.snapshot());
            fc_p256.reset(); p256::scalar_mul_wnaf(p256_inputs[sid].k, p256_inputs[sid].P, fc_p256, 4); log_cnt("p256_wnaf", id, fc_p256.snapshot());
            fc_p256.reset(); p256::scalar_mul_rcb_binary(p256_inputs[sid].k, p256_inputs[sid].P, fc_p256); log_cnt("p256_rcb_binary", id, fc_p256.snapshot());
            fc_p256.reset(); p256::scalar_mul_rcb_ladder(p256_inputs[sid].k, p256_inputs[sid].P, fc_p256); log_cnt("p256_rcb_ladder", id, fc_p256.snapshot());

            fc_25519.reset(); curve25519::x25519(c25519_inputs[sid].k_bytes.data(), c25519_inputs[sid].u_bytes.data(), fc_25519); log_cnt("curve25519_ladder", id, fc_25519.snapshot());
            fc_25519.reset(); curve25519::ed25519_scalar_mul_complete(ed_inputs[sid].k, ed_inputs[sid].A, fc_25519); log_cnt("ed25519_complete", id, fc_25519.snapshot());
            fc_25519.reset(); curve25519::ed25519_scalar_mul_wnaf(ed_inputs[sid].k, ed_inputs[sid].A, fc_25519, 4); log_cnt("ed25519_wnaf", id, fc_25519.snapshot());
            fc_25519.reset(); curve25519::ed25519_scalar_mul_ladder_ct(ed_inputs[sid].k, ed_inputs[sid].A, fc_25519); log_cnt("ed25519_ladder", id, fc_25519.snapshot());
        }
        for (int w : {4, 5, 6, 8}) {
            fc_secp.reset();
            auto tbl = secp256k1::build_comb_table(s_pr.G_norm, w, fc_secp);
            do_not_optimize(tbl);
            log_cnt("secp256k1_comb_w" + std::to_string(w) + "_table", 0, fc_secp.snapshot());
        }
    }

    // [4/9] GLV decomposition separate cost (batched 500x per sample for exact ns resolution)
    std::cout << "[4/9] GLV decomposition separate microbenchmark...\n";
    {
        std::ofstream fp(out_dir + "/cpp_glv_decomp.csv");
        fp << "input_id,repeat,time_ns\n";
        const int batch = 500;
        for (int rep = 0; rep < n_tbl_rep; ++rep) {
            for (int id = 0; id < n_main; ++id) {
                U256 k = secp_inputs[static_cast<size_t>(id)].k;
                uint64_t t0 = now_ns();
                for (int b = 0; b < batch; ++b) {
                    U256 kb = k;
                    kb.d[0] ^= static_cast<uint64_t>(b);
                    auto sp = secp256k1::glv_decompose(kb);
                    do_not_optimize(sp);
                    g_sink ^= sp.k1_abs.d[0];
                }
                uint64_t t1 = now_ns();
                fp << id << "," << rep << "," << std::fixed << std::setprecision(2)
                   << (static_cast<double>(t1 - t0) / batch) << "\n";
            }
        }
    }

    // [5/9] Fixed-base Comb & w-NAF table build vs online timing (A4)
    std::cout << "[5/9] Fixed-base Comb & w-NAF table vs online...\n";
    {
        std::ofstream fp(out_dir + "/cpp_comb.csv");
        fp << "method,w,phase,input_id,repeat,time_ns\n";
        for (int w : {4, 5, 6, 8}) {
            for (int rep = 0; rep < n_tbl_rep; ++rep) {
                uint64_t t0 = now_ns();
                auto ct = secp256k1::build_comb_table(s_pr.G_norm, w, f_secp);
                uint64_t t1 = now_ns();
                do_not_optimize(ct);
                g_sink ^= ct.table_mont[1].x.d[0];
                fp << "comb," << w << ",table,0," << rep << "," << (t1 - t0) << "\n";
            }
            const auto& ct = (w == 4) ? comb_w4 : (w == 5) ? comb_w5 : (w == 6) ? comb_w6 : comb_w8;
            for (int rep = 0; rep < n_rep; ++rep) {
                for (int id = 0; id < n_main; ++id) {
                    uint64_t t0 = now_ns();
                    auto r = secp256k1::scalar_mul_comb_online(secp_inputs[static_cast<size_t>(id)].k, ct, f_secp);
                    uint64_t t1 = now_ns();
                    do_not_optimize(r); g_sink ^= r.x.d[0];
                    fp << "comb," << w << ",online," << id << "," << rep << "," << (t1 - t0) << "\n";
                }
            }
        }
        // Also measure w-NAF table build separately for w=2..6
        for (int w : {2, 3, 4, 5, 6}) {
            for (int rep = 0; rep < n_tbl_rep; ++rep) {
                uint64_t t0 = now_ns();
                auto tbl = secp256k1::build_wnaf_table_mont(s_pr.G_mont, w, f_secp);
                uint64_t t1 = now_ns();
                do_not_optimize(tbl);
                g_sink ^= tbl[0].x.d[0];
                fp << "wnaf," << w << ",table,0," << rep << "," << (t1 - t0) << "\n";
            }
        }
    }

    // [6/9] Double-scalar & Protocols (A5 + B2)
    std::cout << "[6/9] Double-scalar (Straus-Shamir vs naive) & Protocols (ECDH, ECDSA, EdDSA)...\n";
    {
        std::ofstream fp(out_dir + "/cpp_double_scalar.csv");
        fp << "curve,method,input_id,repeat,time_ns\n";
        for (int rep = 0; rep < n_rep; ++rep) {
            for (int id = 0; id < n_main; ++id) {
                const auto& si = secp_inputs[static_cast<size_t>(id)];
                const auto& pi = p256_inputs[static_cast<size_t>(id)];
                uint64_t t0, t1;

                t0 = now_ns(); auto r1 = secp256k1::double_mul_separate_jac(si.u1, s_pr.G_norm, si.u2, si.Q, f_secp); t1 = now_ns();
                do_not_optimize(r1); g_sink ^= r1.x.d[0];
                fp << "secp256k1,separate_jac," << id << "," << rep << "," << (t1 - t0) << "\n";

                t0 = now_ns(); auto r2 = secp256k1::double_mul_separate_wnaf(si.u1, s_pr.G_norm, si.u2, si.Q, f_secp, 4); t1 = now_ns();
                do_not_optimize(r2); g_sink ^= r2.x.d[0];
                fp << "secp256k1,separate_wnaf," << id << "," << rep << "," << (t1 - t0) << "\n";

                t0 = now_ns(); auto r3 = secp256k1::double_mul_shamir_basic(si.u1, s_pr.G_norm, si.u2, si.Q, f_secp); t1 = now_ns();
                do_not_optimize(r3); g_sink ^= r3.x.d[0];
                fp << "secp256k1,shamir_basic," << id << "," << rep << "," << (t1 - t0) << "\n";

                t0 = now_ns(); auto r4 = secp256k1::double_mul_straus_wnaf(si.u1, s_pr.G_norm, si.u2, si.Q, f_secp, 4); t1 = now_ns();
                do_not_optimize(r4); g_sink ^= r4.x.d[0];
                fp << "secp256k1,straus_wnaf," << id << "," << rep << "," << (t1 - t0) << "\n";

                t0 = now_ns(); auto r5 = p256::double_mul_separate_wnaf(pi.u1, p_pr.G_norm, pi.u2, pi.Q, f_p256, 4); t1 = now_ns();
                do_not_optimize(r5); g_sink ^= r5.x.d[0];
                fp << "p256,separate_wnaf," << id << "," << rep << "," << (t1 - t0) << "\n";

                t0 = now_ns(); auto r6 = p256::double_mul_straus_wnaf(pi.u1, p_pr.G_norm, pi.u2, pi.Q, f_p256, 4); t1 = now_ns();
                do_not_optimize(r6); g_sink ^= r6.x.d[0];
                fp << "p256,straus_wnaf," << id << "," << rep << "," << (t1 - t0) << "\n";
            }
        }
    }
    {
        std::ofstream fp(out_dir + "/cpp_protocols.csv");
        fp << "protocol,input_id,repeat,time_ns\n";
        std::vector<secp256k1::ECDSASig> s_sigs(static_cast<size_t>(n_main));
        std::vector<p256::ECDSASig> p_sigs(static_cast<size_t>(n_main));
        std::vector<std::array<uint8_t, 32>> ed_pks(static_cast<size_t>(n_main));
        std::vector<std::array<uint8_t, 64>> ed_sigs(static_cast<size_t>(n_main));
        for (int id = 0; id < n_main; ++id) {
            size_t sid = static_cast<size_t>(id);
            uint8_t msg[32]; secp_inputs[sid].k.to_be_bytes(msg);
            s_sigs[sid] = secp256k1::ecdsa_sign_secp256k1(secp_inputs[sid].r, msg, 32, comb_w6, f_secp);
            p_sigs[sid] = p256::ecdsa_sign_p256(p256_inputs[sid].r, msg, 32, f_p256);
            ed_pks[sid] = curve25519::ed25519_public_key(ed_inputs[sid].sk.data(), f_25519);
            ed_sigs[sid] = curve25519::ed25519_sign(ed_inputs[sid].sk.data(), msg, 32, f_25519);
        }
        for (int rep = 0; rep < n_rep; ++rep) {
            for (int id = 0; id < n_main; ++id) {
                size_t sid = static_cast<size_t>(id);
                uint8_t msg[32]; secp_inputs[sid].k.to_be_bytes(msg);
                uint64_t t0, t1;

                t0 = now_ns(); auto ss_x = curve25519::x25519(c25519_inputs[sid].k_bytes.data(), c25519_inputs[sid].u_bytes.data(), f_25519); t1 = now_ns();
                do_not_optimize(ss_x); g_sink ^= ss_x[0];
                fp << "ecdh_x25519," << id << "," << rep << "," << (t1 - t0) << "\n";

                t0 = now_ns(); auto ss_s = secp256k1::ecdh_secp256k1(secp_inputs[sid].r, secp_inputs[sid].Q, f_secp); t1 = now_ns();
                do_not_optimize(ss_s); g_sink ^= ss_s.d[0];
                fp << "ecdh_secp256k1," << id << "," << rep << "," << (t1 - t0) << "\n";

                t0 = now_ns(); auto sg1 = secp256k1::ecdsa_sign_secp256k1(secp_inputs[sid].r, msg, 32, comb_w6, f_secp); t1 = now_ns();
                do_not_optimize(sg1); g_sink ^= sg1.r.d[0];
                fp << "ecdsa_sign_secp256k1," << id << "," << rep << "," << (t1 - t0) << "\n";

                t0 = now_ns(); bool ok1 = secp256k1::ecdsa_verify_secp256k1(secp_inputs[sid].P, msg, 32, s_sigs[sid], f_secp, false); t1 = now_ns();
                do_not_optimize(ok1); g_sink ^= ok1;
                fp << "ecdsa_verify_secp256k1_naive," << id << "," << rep << "," << (t1 - t0) << "\n";

                t0 = now_ns(); bool ok2 = secp256k1::ecdsa_verify_secp256k1(secp_inputs[sid].P, msg, 32, s_sigs[sid], f_secp, true); t1 = now_ns();
                do_not_optimize(ok2); g_sink ^= ok2;
                fp << "ecdsa_verify_secp256k1_straus," << id << "," << rep << "," << (t1 - t0) << "\n";

                t0 = now_ns(); auto sg2 = p256::ecdsa_sign_p256(p256_inputs[sid].r, msg, 32, f_p256); t1 = now_ns();
                do_not_optimize(sg2); g_sink ^= sg2.r.d[0];
                fp << "ecdsa_sign_p256," << id << "," << rep << "," << (t1 - t0) << "\n";

                t0 = now_ns(); bool ok3 = p256::ecdsa_verify_p256(p256_inputs[sid].P, msg, 32, p_sigs[sid], f_p256, true); t1 = now_ns();
                do_not_optimize(ok3); g_sink ^= ok3;
                fp << "ecdsa_verify_p256_straus," << id << "," << rep << "," << (t1 - t0) << "\n";

                t0 = now_ns(); auto sg3 = curve25519::ed25519_sign(ed_inputs[sid].sk.data(), msg, 32, f_25519); t1 = now_ns();
                do_not_optimize(sg3); g_sink ^= sg3[0];
                fp << "eddsa_sign_ed25519," << id << "," << rep << "," << (t1 - t0) << "\n";

                t0 = now_ns(); bool ok4 = curve25519::ed25519_verify(ed_pks[sid].data(), msg, 32, ed_sigs[sid].data(), f_25519); t1 = now_ns();
                do_not_optimize(ok4); g_sink ^= ok4;
                fp << "eddsa_verify_ed25519," << id << "," << rep << "," << (t1 - t0) << "\n";
            }
        }
    }

    // [7/9] w-NAF window width (w=2..6) & batch_inv (m=1..128)
    std::cout << "[7/9] w-NAF windows & batch inversion...\n";
    {
        std::ofstream fp(out_dir + "/cpp_windows.csv");
        fp << "w,mode,input_id,repeat,time_ns\n";
        std::vector<std::vector<secp256k1::AffPt>> fixed_tbls;
        for (int w : {2, 3, 4, 5, 6}) fixed_tbls.push_back(secp256k1::build_wnaf_table_mont(s_pr.G_mont, w, f_secp));
        for (int wi = 0; wi < 5; ++wi) {
            int w = wi + 2;
            for (int id = 0; id < n_win_inp; ++id) {
                const auto& si = secp_inputs[static_cast<size_t>(id)];
                for (int rep = 0; rep < n_win_rep; ++rep) {
                    uint64_t t0 = now_ns();
                    auto rf = secp256k1::scalar_mul_wnaf(si.k, si.P, f_secp, w);
                    uint64_t t1 = now_ns();
                    do_not_optimize(rf); g_sink ^= rf.x.d[0];
                    fp << w << ",full," << id << "," << rep << "," << (t1 - t0) << "\n";

                    t0 = now_ns();
                    auto ro = secp256k1::scalar_mul_wnaf_online_mont(si.k, fixed_tbls[static_cast<size_t>(wi)], w, f_secp);
                    t1 = now_ns();
                    do_not_optimize(ro); g_sink ^= ro.x.d[0];
                    fp << w << ",online," << id << "," << rep << "," << (t1 - t0) << "\n";
                }
            }
        }
    }
    {
        std::ofstream fp(out_dir + "/cpp_batch.csv");
        fp << "m,mode,repeat,time_ns\n";
        std::mt19937_64 rng_bat(seed + 555);
        for (int m : {1, 2, 4, 8, 16, 32, 64, 128}) {
            std::vector<U256> vals;
            for (int i = 0; i < m; ++i) vals.push_back(f_secp.to_mont(rng_scalar_below(rng_bat, s_pr.P)));
            const int iters = (m <= 8) ? 50 : 10;
            for (int rep = 0; rep < n_batch_rep; ++rep) {
                uint64_t t0 = now_ns();
                for (int it = 0; it < iters; ++it) {
                    for (int i = 0; i < m; ++i) {
                        U256 iv = f_secp.inv(vals[static_cast<size_t>(i)]);
                        do_not_optimize(iv); g_sink ^= iv.d[0];
                    }
                }
                uint64_t t1 = now_ns();
                fp << m << ",individual," << rep << "," << std::fixed << std::setprecision(2)
                   << (static_cast<double>(t1 - t0) / iters) << "\n";

                t0 = now_ns();
                for (int it = 0; it < iters; ++it) {
                    auto out = f_secp.batch_inv(vals);
                    do_not_optimize(out); g_sink ^= out[0].d[0];
                }
                t1 = now_ns();
                fp << m << ",batch," << rep << "," << std::fixed << std::setprecision(2)
                   << (static_cast<double>(t1 - t0) / iters) << "\n";
            }
        }
    }

    // [8/9] Hamming weight invariance (Jacobian, RCB ladder, Curve25519 ladder) + Field ops microbenchmark
    std::cout << "[8/9] Hamming weight & Field operation microbenchmarks...\n";
    {
        std::mt19937_64 rng_hw(seed + 777);
        std::vector<int> weights = {2, 32, 64, 128, 192, 255};
        std::ofstream fp(out_dir + "/cpp_hamming.csv");
        fp << "hw,method,input_id,repeat,time_ns\n";

        std::array<uint8_t, 32> c_u9{}; c_u9[0] = 9;
        U256 u9_norm = curve25519::decode_u_coordinate(c_u9.data(), c_pr.P);

        for (int hw : weights) {
            std::vector<U256> scalars;
            while (static_cast<int>(scalars.size()) < n_hw_inp) {
                std::vector<int> pos(255);
                for (int i = 0; i < 255; ++i) pos[static_cast<size_t>(i)] = i;
                std::shuffle(pos.begin(), pos.end(), rng_hw);
                U256 k = U256::zero();
                k.d[3] = 1ULL << 63; // bit 255 = 1
                for (int j = 0; j < hw - 1; ++j) {
                    int bit = pos[static_cast<size_t>(j)];
                    k.d[bit >> 6] |= (1ULL << (bit & 63));
                }
                if (k < s_pr.N) scalars.push_back(k);
            }
            for (int id = 0; id < n_hw_inp; ++id) {
                U256 k = scalars[static_cast<size_t>(id)];
                for (int rep = 0; rep < n_hw_rep; ++rep) {
                    uint64_t t0 = now_ns();
                    auto r1 = secp256k1::scalar_mul_jacobian(k, s_pr.G_norm, f_secp);
                    uint64_t t1 = now_ns();
                    do_not_optimize(r1); g_sink ^= r1.x.d[0];
                    fp << hw << ",jacobian," << id << "," << rep << "," << (t1 - t0) << "\n";

                    t0 = now_ns();
                    auto r2 = secp256k1::scalar_mul_rcb_ladder_ct(k, s_pr.G_norm, f_secp);
                    t1 = now_ns();
                    do_not_optimize(r2); g_sink ^= r2.x.d[0];
                    fp << hw << ",rcb_ladder," << id << "," << rep << "," << (t1 - t0) << "\n";

                    t0 = now_ns();
                    auto r3 = curve25519::x25519_ladder_raw(k, u9_norm, f_25519);
                    t1 = now_ns();
                    do_not_optimize(r3); g_sink ^= r3.d[0];
                    fp << hw << ",curve25519_ladder," << id << "," << rep << "," << (t1 - t0) << "\n";
                }
            }
        }
    }
    {
        std::ofstream fp(out_dir + "/cpp_field_ops.csv");
        fp << "curve,op,series,time_ns_per_op\n";
        std::mt19937_64 rng_op(seed + 999);
        auto bench_field = [&](const std::string& cname, const auto& fld) {
            std::vector<U256> xs(512), ys(512), xn(512);
            for (int i = 0; i < 512; ++i) {
                U256 a = rng_scalar_below(rng_op, fld.p);
                U256 b = rng_scalar_below(rng_op, fld.p);
                xn[static_cast<size_t>(i)] = a;
                xs[static_cast<size_t>(i)] = fld.to_mont(a);
                ys[static_cast<size_t>(i)] = fld.to_mont(b);
            }
            for (int s = 0; s < 9; ++s) {
                const int mult_fast = 200;
                {
                    uint64_t t0 = now_ns();
                    for (int r = 0; r < mult_fast; ++r) {
                        for (int i = 0; i < 512; ++i) {
                            U256 z = fld.mul(xs[static_cast<size_t>(i)], ys[static_cast<size_t>(i)]);
                            do_not_optimize(z); g_sink ^= z.d[0];
                        }
                    }
                    uint64_t t1 = now_ns();
                    fp << cname << ",M," << s << "," << std::fixed << std::setprecision(4)
                       << (static_cast<double>(t1 - t0) / (512.0 * mult_fast)) << "\n";
                }
                {
                    uint64_t t0 = now_ns();
                    for (int r = 0; r < mult_fast; ++r) {
                        for (int i = 0; i < 512; ++i) {
                            U256 z = fld.sqr(xs[static_cast<size_t>(i)]);
                            do_not_optimize(z); g_sink ^= z.d[0];
                        }
                    }
                    uint64_t t1 = now_ns();
                    fp << cname << ",S," << s << "," << std::fixed << std::setprecision(4)
                       << (static_cast<double>(t1 - t0) / (512.0 * mult_fast)) << "\n";
                }
                {
                    uint64_t t0 = now_ns();
                    for (int r = 0; r < 5; ++r) {
                        for (int i = 0; i < 512; ++i) {
                            U256 z = fld.inv(xs[static_cast<size_t>(i)]);
                            do_not_optimize(z); g_sink ^= z.d[0];
                        }
                    }
                    uint64_t t1 = now_ns();
                    fp << cname << ",I_fermat," << s << "," << std::fixed << std::setprecision(4)
                       << (static_cast<double>(t1 - t0) / (512.0 * 5.0)) << "\n";
                }
                {
                    uint64_t t0 = now_ns();
                    for (int r = 0; r < 5; ++r) {
                        for (int i = 0; i < 512; ++i) {
                            U256 z = fld.inv_egcd_normal(xn[static_cast<size_t>(i)]);
                            do_not_optimize(z); g_sink ^= z.d[0];
                        }
                    }
                    uint64_t t1 = now_ns();
                    fp << cname << ",I_egcd," << s << "," << std::fixed << std::setprecision(4)
                       << (static_cast<double>(t1 - t0) / (512.0 * 5.0)) << "\n";
                }
                {
                    uint64_t t0 = now_ns();
                    for (int r = 0; r < mult_fast; ++r) {
                        for (int i = 0; i < 512; ++i) {
                            U256 z = fld.add(xs[static_cast<size_t>(i)], ys[static_cast<size_t>(i)]);
                            do_not_optimize(z); g_sink ^= z.d[0];
                        }
                    }
                    uint64_t t1 = now_ns();
                    fp << cname << ",A," << s << "," << std::fixed << std::setprecision(4)
                       << (static_cast<double>(t1 - t0) / (512.0 * mult_fast)) << "\n";
                }
                {
                    uint64_t t0 = now_ns();
                    for (int r = 0; r < mult_fast; ++r) {
                        for (int i = 0; i < 512; ++i) {
                            U256 z = fld.const_mul(xs[static_cast<size_t>(i)], 3);
                            do_not_optimize(z); g_sink ^= z.d[0];
                        }
                    }
                    uint64_t t1 = now_ns();
                    fp << cname << ",C," << s << "," << std::fixed << std::setprecision(4)
                       << (static_cast<double>(t1 - t0) / (512.0 * mult_fast)) << "\n";
                }
            }
        };
        bench_field("secp256k1", f_secp);
        bench_field("p256", f_p256);
        bench_field("curve25519", f_25519);
    }

    // [9/9] Welch's t-test (fixed-vs-random, dudect style, RDTSC cycles) (B3)
    std::cout << "[9/9] Welch t-test (fixed vs random, n=" << n_welch << " per class)...\n";
    {
        std::ofstream fp(out_dir + "/cpp_welch.csv");
        fp << "method,checkpoint_n,t_raw,t_trimmed95,mean0_cyc,mean1_cyc,max_abs_t_raw\n";

        std::mt19937_64 rng_w(seed + 2026);
        // Fixed 256-bit low-HW key (valid scalar in [2^255, N-1]) vs uniform random 256-bit keys
        U256 k_fixed = U256::from_hex("8000000000000000000000000000000000000000000000000000000001010101");
        std::array<uint8_t, 32> c_u9{}; c_u9[0] = 9;
        U256 u9_norm = curve25519::decode_u_coordinate(c_u9.data(), c_pr.P);

        auto calc_t = [](const std::vector<double>& a, const std::vector<double>& b) -> double {
            auto stats = [](const std::vector<double>& v) -> std::pair<double, double> {
                double m = 0.0;
                for (double x : v) m += x;
                m /= static_cast<double>(v.size());
                double s2 = 0.0;
                for (double x : v) { double d = x - m; s2 += d * d; }
                s2 /= static_cast<double>(v.size() - 1);
                return {m, s2};
            };
            auto [m0, v0] = stats(a);
            auto [m1, v1] = stats(b);
            double denom = std::sqrt(v0 / static_cast<double>(a.size()) + v1 / static_cast<double>(b.size()));
            return (denom > 0.0) ? ((m0 - m1) / denom) : 0.0;
        };

        auto calc_trimmed95_t = [&](std::vector<double> a, std::vector<double> b) -> double {
            std::vector<double> all;
            all.reserve(a.size() + b.size());
            all.insert(all.end(), a.begin(), a.end());
            all.insert(all.end(), b.begin(), b.end());
            std::sort(all.begin(), all.end());
            double p95 = all[static_cast<size_t>(0.95 * static_cast<double>(all.size() - 1))];
            std::vector<double> a2, b2;
            for (double x : a) if (x <= p95) a2.push_back(x);
            for (double x : b) if (x <= p95) b2.push_back(x);
            if (a2.size() < 20 || b2.size() < 20) return calc_t(a, b);
            return calc_t(a2, b2);
        };

        std::vector<int> checkpoints = quick
            ? std::vector<int>{100, 200, 300, 400}
            : std::vector<int>{100, 250, 500, 1000, 2000, 3500, 5000};

        auto run_welch = [&](const std::string& mname, auto fn) {
            std::vector<double> cls0, cls1;
            cls0.reserve(static_cast<size_t>(n_welch));
            cls1.reserve(static_cast<size_t>(n_welch));

            // Match bit-length of k_fixed when curve uses bit_length (for Curve25519/Ed25519 fixed 255-bit vs secp256k1 256-bit)
            const bool is_secp = (mname == "secp256k1_jacobian" || mname == "secp256k1_rcb_ladder");
            U256 kf_local = is_secp
                ? k_fixed
                : U256::from_hex("4000000000000000000000000000000000000000000000000000000001010101");

            std::vector<U256> rand_keys(static_cast<size_t>(n_welch));
            for (int i = 0; i < n_welch; ++i) {
                if (is_secp) {
                    rand_keys[static_cast<size_t>(i)] = rng_scalar_256_below(rng_w, s_pr.N);
                } else {
                    U256 kr = rng_u256(rng_w);
                    kr.d[3] = (kr.d[3] & 0x7FFFFFFFFFFFFFFFULL) | (1ULL << 62); // 255-bit scalar
                    rand_keys[static_cast<size_t>(i)] = kr;
                }
            }

            // Warmup
            for (int w = 0; w < 30; ++w) {
                g_sink ^= fn((w & 1) ? kf_local : rand_keys[static_cast<size_t>(w % n_welch)]);
            }

            // Interleaved random assignment of 2*n_welch trials
            std::vector<uint8_t> assign;
            assign.reserve(static_cast<size_t>(2 * n_welch));
            for (int i = 0; i < n_welch; ++i) { assign.push_back(0); assign.push_back(1); }
            std::shuffle(assign.begin(), assign.end(), rng_w);

            std::vector<U256> trial_keys(assign.size());
            {
                size_t r_idx = 0;
                for (size_t step = 0; step < assign.size(); ++step) {
                    trial_keys[step] = (assign[step] == 0) ? kf_local : rand_keys[r_idx++];
                }
            }

            size_t cp_idx = 0;
            double max_abs_t = 0.0;
            for (size_t step = 0; step < assign.size(); ++step) {
                uint8_t cls = assign[step];
                const U256& k_use = trial_keys[step];
                uint64_t t0 = rdtsc_begin();
                uint64_t res = fn(k_use);
                uint64_t t1 = rdtsc_end();
                g_sink ^= res;
                double cyc = static_cast<double>(t1 - t0);
                if (cls == 0) cls0.push_back(cyc);
                else cls1.push_back(cyc);

                size_t min_sz = std::min(cls0.size(), cls1.size());
                if (cp_idx < checkpoints.size() && min_sz >= static_cast<size_t>(checkpoints[cp_idx])) {
                    double tr = calc_t(cls0, cls1);
                    double tt = calc_trimmed95_t(cls0, cls1);
                    max_abs_t = std::max(max_abs_t, std::abs(tr));
                    double m0 = 0, m1 = 0;
                    for (double x : cls0) m0 += x;
                    for (double x : cls1) m1 += x;
                    m0 /= static_cast<double>(cls0.size());
                    m1 /= static_cast<double>(cls1.size());
                    fp << mname << "," << checkpoints[cp_idx] << "," << std::fixed << std::setprecision(4)
                       << tr << "," << tt << "," << std::setprecision(1) << m0 << "," << m1 << ","
                       << std::setprecision(4) << max_abs_t << "\n";
                    cp_idx++;
                }
            }
        };

        run_welch("secp256k1_jacobian", [&](const U256& k) {
            auto r = secp256k1::scalar_mul_jacobian(k, s_pr.G_norm, f_secp);
            do_not_optimize(r); return r.x.d[0];
        });
        run_welch("secp256k1_rcb_ladder", [&](const U256& k) {
            auto r = secp256k1::scalar_mul_rcb_ladder_ct(k, s_pr.G_norm, f_secp);
            do_not_optimize(r); return r.x.d[0];
        });
        run_welch("curve25519_ladder", [&](const U256& k) {
            auto r = curve25519::x25519_ladder_raw(k, u9_norm, f_25519);
            do_not_optimize(r); return r.d[0];
        });
        run_welch("ed25519_ladder", [&](const U256& k) {
            auto r = curve25519::ed25519_scalar_mul_ladder_ct(k, c_pr.B_norm, f_25519);
            do_not_optimize(r); return r.x.d[0];
        });
    }

    std::cout << "DONE! Output written to '" << out_dir << "'. Sink=" << g_sink << "\n";
    return 0;
}
