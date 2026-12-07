mod curve25519_ed25519;
mod hash;
mod montgomery;
mod p256;
mod secp256k1;
mod u256;

use core::arch::x86_64::{_mm_lfence, _rdtsc};
use core::hint::black_box;
use std::collections::HashMap;
use std::fs::{self, File};
use std::io::{BufRead, BufReader, BufWriter, Write};
use std::path::PathBuf;
use std::time::Instant;

use curve25519_ed25519 as c25519;
use hash::{sha256, sha512};
use montgomery::{CurveTag, MontField, OpCounters};
use u256::{add_mod_u256, mul_mod_u256, pow_mod_u256, sub_mod_u256, U256};

// Exact std::mt19937_64 implementation for bit-identical RNG parity with C++20
struct Mt19937_64 {
    mt: [u64; 312],
    mti: usize,
}

impl Mt19937_64 {
    fn new(seed: u64) -> Self {
        let mut mt = [0u64; 312];
        mt[0] = seed;
        for i in 1..312 {
            mt[i] = 6364136223846793005u64
                .wrapping_mul(mt[i - 1] ^ (mt[i - 1] >> 62))
                .wrapping_add(i as u64);
        }
        Self { mt, mti: 312 }
    }

    fn next_u64(&mut self) -> u64 {
        const NN: usize = 312;
        const MM: usize = 156;
        const MATRIX_A: u64 = 0xB5026F5AA96619E9;
        const UM: u64 = 0xFFFFFFFF80000000;
        const LM: u64 = 0x7FFFFFFF;
        if self.mti >= NN {
            for i in 0..(NN - MM) {
                let x = (self.mt[i] & UM) | (self.mt[i + 1] & LM);
                self.mt[i] = self.mt[i + MM] ^ (x >> 1) ^ if (x & 1) != 0 { MATRIX_A } else { 0 };
            }
            for i in (NN - MM)..(NN - 1) {
                let x = (self.mt[i] & UM) | (self.mt[i + 1] & LM);
                self.mt[i] =
                    self.mt[i + MM - NN] ^ (x >> 1) ^ if (x & 1) != 0 { MATRIX_A } else { 0 };
            }
            let x = (self.mt[NN - 1] & UM) | (self.mt[0] & LM);
            self.mt[NN - 1] =
                self.mt[MM - 1] ^ (x >> 1) ^ if (x & 1) != 0 { MATRIX_A } else { 0 };
            self.mti = 0;
        }
        let mut x = self.mt[self.mti];
        self.mti += 1;
        x ^= (x >> 29) & 0x5555555555555555;
        x ^= (x << 17) & 0x71D67FFFEDA60000;
        x ^= (x << 37) & 0xFFF7EEE000000000;
        x ^= x >> 43;
        x
    }

    fn shuffle<T>(&mut self, slice: &mut [T]) {
        if slice.len() <= 1 {
            return;
        }
        for i in (1..slice.len()).rev() {
            let j = (self.next_u64() % ((i + 1) as u64)) as usize;
            slice.swap(i, j);
        }
    }
}

fn rng_u256(rng: &mut Mt19937_64) -> U256 {
    U256::new([
        rng.next_u64(),
        rng.next_u64(),
        rng.next_u64(),
        rng.next_u64(),
    ])
}

fn rng_scalar_256_below(rng: &mut Mt19937_64, order_n: &U256) -> U256 {
    loop {
        let mut v = rng_u256(rng);
        v.d[3] |= 1u64 << 63;
        if v < *order_n {
            return v;
        }
    }
}

fn rng_scalar_below(rng: &mut Mt19937_64, order_n: &U256) -> U256 {
    loop {
        let v = rng_u256(rng);
        if !v.is_zero() && v < *order_n {
            return v;
        }
    }
}

fn hex_to_bytes(hex: &str) -> Vec<u8> {
    assert!(hex.len() % 2 == 0, "Odd hex length");
    let b = hex.as_bytes();
    let mut out = Vec::with_capacity(hex.len() / 2);
    let nib = |c: u8| -> u8 {
        match c {
            b'0'..=b'9' => c - b'0',
            b'a'..=b'f' => c - b'a' + 10,
            b'A'..=b'F' => c - b'A' + 10,
            _ => panic!("Invalid hex char"),
        }
    };
    for i in 0..out.capacity() {
        out.push((nib(b[2 * i]) << 4) | nib(b[2 * i + 1]));
    }
    out
}

fn bytes_to_hex(arr: &[u8]) -> String {
    use core::fmt::Write;
    let mut s = String::with_capacity(arr.len() * 2);
    for &b in arr {
        let _ = write!(&mut s, "{:02x}", b);
    }
    s
}

#[inline(always)]
fn rdtsc_begin() -> u64 {
    unsafe {
        _mm_lfence();
        _rdtsc()
    }
}

#[inline(always)]
fn rdtsc_end() -> u64 {
    unsafe {
        _mm_lfence();
        _rdtsc()
    }
}

struct TestResult {
    group: String,
    count: u64,
    status: &'static str,
}

#[derive(Clone)]
struct SecpInput {
    id: usize,
    k: U256,
    r: U256,
    u1: U256,
    u2: U256,
    p: secp256k1::AffPt,
    q: secp256k1::AffPt,
}

#[derive(Clone)]
struct P256Input {
    id: usize,
    k: U256,
    r: U256,
    u1: U256,
    u2: U256,
    p: p256::AffPt,
    q: p256::AffPt,
}

#[derive(Clone)]
struct C25519Input {
    id: usize,
    k_bytes: [u8; 32],
    u_bytes: [u8; 32],
}

#[derive(Clone)]
struct EdInput {
    id: usize,
    k: U256,
    a: c25519::EdAffPt,
    sk: [u8; 32],
}

fn load_inputs_csv(
    path: &PathBuf,
) -> (
    Vec<SecpInput>,
    Vec<P256Input>,
    Vec<C25519Input>,
    Vec<EdInput>,
) {
    let file = File::open(path).expect("Missing inputs_v3.csv; run C++ stand first");
    let reader = BufReader::new(file);
    let mut secp_map: HashMap<usize, SecpInput> = HashMap::new();
    let mut p256_map: HashMap<usize, P256Input> = HashMap::new();
    let mut c25519_map: HashMap<usize, C25519Input> = HashMap::new();
    let mut ed_map: HashMap<usize, EdInput> = HashMap::new();

    for (line_idx, line_res) in reader.lines().enumerate() {
        let line = line_res.unwrap();
        if line_idx == 0 || line.trim().is_empty() {
            continue;
        }
        let cols: Vec<&str> = line.trim().split(',').collect();
        let curve = cols[0];
        let id: usize = cols[1].parse().unwrap();
        match curve {
            "secp256k1" => {
                secp_map.insert(
                    id,
                    SecpInput {
                        id,
                        k: U256::from_hex(cols[2]),
                        r: U256::from_hex(cols[3]),
                        p: secp256k1::AffPt {
                            x: U256::from_hex(cols[4]),
                            y: U256::from_hex(cols[5]),
                            inf: false,
                        },
                        u1: U256::from_hex(cols[6]),
                        u2: U256::from_hex(cols[7]),
                        q: secp256k1::AffPt {
                            x: U256::from_hex(cols[8]),
                            y: U256::from_hex(cols[9]),
                            inf: false,
                        },
                    },
                );
            }
            "p256" => {
                p256_map.insert(
                    id,
                    P256Input {
                        id,
                        k: U256::from_hex(cols[2]),
                        r: U256::from_hex(cols[3]),
                        p: p256::AffPt {
                            x: U256::from_hex(cols[4]),
                            y: U256::from_hex(cols[5]),
                            inf: false,
                        },
                        u1: U256::from_hex(cols[6]),
                        u2: U256::from_hex(cols[7]),
                        q: p256::AffPt {
                            x: U256::from_hex(cols[8]),
                            y: U256::from_hex(cols[9]),
                            inf: false,
                        },
                    },
                );
            }
            "curve25519" => {
                let kb: [u8; 32] = hex_to_bytes(cols[2]).try_into().unwrap();
                let ub: [u8; 32] = hex_to_bytes(cols[4]).try_into().unwrap();
                c25519_map.insert(
                    id,
                    C25519Input {
                        id,
                        k_bytes: kb,
                        u_bytes: ub,
                    },
                );
            }
            "ed25519" => {
                let sk: [u8; 32] = hex_to_bytes(cols[6]).try_into().unwrap();
                ed_map.insert(
                    id,
                    EdInput {
                        id,
                        k: U256::from_hex(cols[2]),
                        a: c25519::EdAffPt {
                            x: U256::from_hex(cols[4]),
                            y: U256::from_hex(cols[5]),
                        },
                        sk,
                    },
                );
            }
            _ => {}
        }
    }

    let secp_inputs = (0..64).map(|i| secp_map.remove(&i).unwrap()).collect();
    let p256_inputs = (0..64).map(|i| p256_map.remove(&i).unwrap()).collect();
    let c25519_inputs = (0..64).map(|i| c25519_map.remove(&i).unwrap()).collect();
    let ed_inputs = (0..64).map(|i| ed_map.remove(&i).unwrap()).collect();
    (secp_inputs, p256_inputs, c25519_inputs, ed_inputs)
}

fn calc_t(a: &[f64], b: &[f64]) -> f64 {
    let stats = |v: &[f64]| -> (f64, f64) {
        let n = v.len() as f64;
        let m = v.iter().sum::<f64>() / n;
        let s2 = v.iter().map(|&x| (x - m) * (x - m)).sum::<f64>() / (n - 1.0);
        (m, s2)
    };
    let (m0, v0) = stats(a);
    let (m1, v1) = stats(b);
    let denom = (v0 / (a.len() as f64) + v1 / (b.len() as f64)).sqrt();
    if denom > 0.0 {
        (m0 - m1) / denom
    } else {
        0.0
    }
}

fn calc_trimmed95_t(a: &[f64], b: &[f64]) -> f64 {
    let mut all = Vec::with_capacity(a.len() + b.len());
    all.extend_from_slice(a);
    all.extend_from_slice(b);
    all.sort_by(|x, y| x.partial_cmp(y).unwrap());
    let p95 = all[(0.95 * ((all.len() - 1) as f64)) as usize];
    let a2: Vec<f64> = a.iter().copied().filter(|&x| x <= p95).collect();
    let b2: Vec<f64> = b.iter().copied().filter(|&x| x <= p95).collect();
    if a2.len() < 20 || b2.len() < 20 {
        calc_t(a, b)
    } else {
        calc_t(&a2, &b2)
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let mut out_dir = PathBuf::from("results_v3");
    let mut seed: u64 = 20260418;
    let mut quick = false;

    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--out" if i + 1 < args.len() => {
                i += 1;
                out_dir = PathBuf::from(&args[i]);
            }
            "--seed" if i + 1 < args.len() => {
                i += 1;
                seed = args[i].parse().unwrap();
            }
            "--quick" => quick = true,
            _ => {}
        }
        i += 1;
    }

    fs::create_dir_all(&out_dir).unwrap();

    let s_pr = secp256k1::params();
    let c_pr = c25519::params();
    let p_pr = p256::params();

    let f_secp = MontField::<false>::new(s_pr.p, CurveTag::Secp256k1);
    let fc_secp = MontField::<true>::new(s_pr.p, CurveTag::Secp256k1);

    let f_25519 = MontField::<false>::new(c_pr.p, CurveTag::Curve25519);
    let fc_25519 = MontField::<true>::new(c_pr.p, CurveTag::Curve25519);

    let f_p256 = MontField::<false>::new(p_pr.p, CurveTag::P256);
    let fc_p256 = MontField::<true>::new(p_pr.p, CurveTag::P256);

    let (secp_inputs, p256_inputs, c25519_inputs, ed_inputs) =
        load_inputs_csv(&out_dir.join("inputs_v3.csv"));

    let mut g_sink: u64 = 0;
    let mut test_results: Vec<TestResult> = Vec::new();
    println!("[Rust 1/9] Running SHA-256 / SHA-512 / RFC / GLV / Curve unit tests...");

    // Group 1: Hash & Field arithmetic invariants
    {
        let mut cnt = 0u64;
        assert_eq!(
            bytes_to_hex(&sha256(b"")),
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        );
        cnt += 1;
        assert_eq!(
            bytes_to_hex(&sha256(b"abc")),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
        cnt += 1;
        assert_eq!(
            bytes_to_hex(&sha512(b"")),
            "cf83e1357eefb8bdf1542850d66d8007d620e4050b5715dc83f4a921d36ce9ce\
             47d0d13c5d85f2b0ff8318d2877eec2f63b931bd47417a81a538327af927da3e"
        );
        cnt += 1;
        assert_eq!(
            bytes_to_hex(&sha512(b"abc")),
            "ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a\
             2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f"
        );
        cnt += 1;

        let mut rng_f = Mt19937_64::new(seed + 11);
        for _ in 0..32 {
            let x1 = rng_scalar_below(&mut rng_f, &s_pr.p);
            let xm = f_secp.to_mont(&x1);
            assert_eq!(f_secp.to_normal(&f_secp.mul(&xm, &f_secp.inv(&xm))), U256::ONE);
            assert_eq!(mul_mod_u256(&x1, &f_secp.inv_egcd_normal(&x1), &s_pr.p), U256::ONE);

            let x2 = rng_scalar_below(&mut rng_f, &c_pr.p);
            let xm2 = f_25519.to_mont(&x2);
            assert_eq!(f_25519.to_normal(&f_25519.mul(&xm2, &f_25519.inv(&xm2))), U256::ONE);
            assert_eq!(mul_mod_u256(&x2, &f_25519.inv_egcd_normal(&x2), &c_pr.p), U256::ONE);

            let x3 = rng_scalar_below(&mut rng_f, &p_pr.p);
            let xm3 = f_p256.to_mont(&x3);
            assert_eq!(f_p256.to_normal(&f_p256.mul(&xm3, &f_p256.inv(&xm3))), U256::ONE);
            assert_eq!(mul_mod_u256(&x3, &f_p256.inv_egcd_normal(&x3), &p_pr.p), U256::ONE);
            cnt += 6;
        }
        test_results.push(TestResult {
            group: "Hash және өріс инверсиялары (Fermat & EGCD)".to_string(),
            count: cnt,
            status: "Сәйкес",
        });
    }

    // Group 2: secp256k1 GLV invariants
    {
        let mut cnt = 0u64;
        assert_eq!(pow_mod_u256(&s_pr.beta, &U256::from_u64(3), &s_pr.p), U256::ONE);
        assert_ne!(s_pr.beta, U256::ONE);
        let lam2 = mul_mod_u256(&s_pr.lambda, &s_pr.lambda, &s_pr.n);
        let lam_eq = add_mod_u256(&add_mod_u256(&lam2, &s_pr.lambda, &s_pr.n), &U256::ONE, &s_pr.n);
        assert!(lam_eq.is_zero());
        cnt += 3;

        let phi_g = secp256k1::AffPt {
            x: mul_mod_u256(&s_pr.beta, &s_pr.gx, &s_pr.p),
            y: s_pr.gy,
            inf: false,
        };
        let lam_g = secp256k1::scalar_mul_wnaf(&s_pr.lambda, &s_pr.g_norm, &f_secp, 4, false);
        assert_eq!(phi_g, lam_g);
        cnt += 1;

        let mut rng_g = Mt19937_64::new(seed + 22);
        let mut test_scalars = vec![
            U256::ONE,
            U256::from_u64(2),
            U256::from_u64(3),
            sub_mod_u256(&s_pr.n, &U256::ONE, &s_pr.n),
            sub_mod_u256(&s_pr.n, &U256::from_u64(2), &s_pr.n),
            s_pr.lambda,
        ];
        for _ in 0..200 {
            test_scalars.push(rng_scalar_below(&mut rng_g, &s_pr.n));
        }
        for k in test_scalars {
            let sp = secp256k1::glv_decompose(&k);
            assert!(sp.k1_abs.bit_length() <= 128 && sp.k2_abs.bit_length() <= 128);
            let k1_mod = if sp.k1_neg {
                u256::neg_mod_u256(&sp.k1_abs, &s_pr.n)
            } else {
                sp.k1_abs
            };
            let k2_mod = if sp.k2_neg {
                u256::neg_mod_u256(&sp.k2_abs, &s_pr.n)
            } else {
                sp.k2_abs
            };
            let rec = add_mod_u256(&k1_mod, &mul_mod_u256(&k2_mod, &s_pr.lambda, &s_pr.n), &s_pr.n);
            assert_eq!(rec, k);
            cnt += 1;
        }
        test_results.push(TestResult {
            group: "GLV константалары және скаляр жіктеуі".to_string(),
            count: cnt,
            status: "Сәйкес",
        });
    }

    let comb_w4 = secp256k1::build_comb_table(&s_pr.g_norm, 4, &f_secp);
    let comb_w5 = secp256k1::build_comb_table(&s_pr.g_norm, 5, &f_secp);
    let comb_w6 = secp256k1::build_comb_table(&s_pr.g_norm, 6, &f_secp);
    let comb_w8 = secp256k1::build_comb_table(&s_pr.g_norm, 8, &f_secp);

    let mut dump_fp = BufWriter::new(File::create(out_dir.join("rust_verify_dump.csv")).unwrap());
    writeln!(dump_fp, "curve,kind,id,k_hex,res_x_hex,res_y_hex").unwrap();

    // Group 4: secp256k1 boundary + comb boundary
    {
        let mut cnt = 0u64;
        let boundaries = [
            (U256::ZERO, false),
            (U256::ONE, false),
            (U256::from_u64(2), false),
            (U256::from_u64(3), false),
            (sub_mod_u256(&s_pr.n, &U256::ONE, &s_pr.n), false),
            (s_pr.n, false),
            (U256::new([s_pr.n.d[0] + 1, s_pr.n.d[1], s_pr.n.d[2], s_pr.n.d[3]]), false),
            (U256::new([0, 0, 0, 1u64 << 63]), false),
            (U256::new([!0u64, !0u64, !0u64, !0u64]), false),
            (U256::ONE, true),
        ];
        for (bidx, &(k, neg)) in boundaries.iter().enumerate() {
            let r_aff = secp256k1::scalar_mul_affine(&k, &s_pr.g_norm, &f_secp, neg);
            let r_jac = secp256k1::scalar_mul_jacobian(&k, &s_pr.g_norm, &f_secp, neg);
            let r_wnf = secp256k1::scalar_mul_wnaf(&k, &s_pr.g_norm, &f_secp, 4, neg);
            let r_glv = secp256k1::scalar_mul_glv_wnaf(&k, &s_pr.g_norm, &f_secp, 4, neg);
            let r_rcb = secp256k1::scalar_mul_rcb_binary(&k, &s_pr.g_norm, &f_secp, neg);
            let r_lad = secp256k1::scalar_mul_rcb_ladder(&k, &s_pr.g_norm, &f_secp, neg);
            assert!(r_aff == r_jac && r_aff == r_wnf && r_aff == r_glv && r_aff == r_rcb && r_aff == r_lad);
            cnt += 6;
            if !neg {
                let r_c4 = secp256k1::scalar_mul_comb_online(&k, &comb_w4, &f_secp);
                let r_c5 = secp256k1::scalar_mul_comb_online(&k, &comb_w5, &f_secp);
                let r_c6 = secp256k1::scalar_mul_comb_online(&k, &comb_w6, &f_secp);
                let r_c8 = secp256k1::scalar_mul_comb_online(&k, &comb_w8, &f_secp);
                assert!(r_aff == r_c4 && r_aff == r_c5 && r_aff == r_c6 && r_aff == r_c8);
                cnt += 4;
            }
            writeln!(
                dump_fp,
                "secp256k1,{},{},{},{},{}",
                if neg { "boundary_neg" } else { "boundary" },
                bidx,
                k.to_hex(),
                if r_glv.inf { "INF".to_string() } else { r_glv.x.to_hex() },
                if r_glv.inf { "INF".to_string() } else { r_glv.y.to_hex() }
            )
            .unwrap();
        }
        test_results.push(TestResult {
            group: "secp256k1 шекаралық скалярлар (барлық әдістер)".to_string(),
            count: cnt,
            status: "Сәйкес",
        });
    }

    // secp256k1 64 random inputs
    {
        let mut cnt = 0u64;
        for inp in &secp_inputs {
            let r_aff = secp256k1::scalar_mul_affine(&inp.k, &inp.p, &f_secp, false);
            let r_jac = secp256k1::scalar_mul_jacobian(&inp.k, &inp.p, &f_secp, false);
            let r_wnf = secp256k1::scalar_mul_wnaf(&inp.k, &inp.p, &f_secp, 4, false);
            let r_glv = secp256k1::scalar_mul_glv_wnaf(&inp.k, &inp.p, &f_secp, 4, false);
            let r_rcb = secp256k1::scalar_mul_rcb_binary(&inp.k, &inp.p, &f_secp, false);
            let r_lad = secp256k1::scalar_mul_rcb_ladder(&inp.k, &inp.p, &f_secp, false);
            assert!(!r_aff.inf && r_aff == r_jac && r_aff == r_wnf && r_aff == r_glv && r_aff == r_rcb && r_aff == r_lad);
            cnt += 6;

            let g_ref = secp256k1::scalar_mul_wnaf(&inp.k, &s_pr.g_norm, &f_secp, 4, false);
            let g_c4 = secp256k1::scalar_mul_comb_online(&inp.k, &comb_w4, &f_secp);
            let g_c5 = secp256k1::scalar_mul_comb_online(&inp.k, &comb_w5, &f_secp);
            let g_c6 = secp256k1::scalar_mul_comb_online(&inp.k, &comb_w6, &f_secp);
            let g_c8 = secp256k1::scalar_mul_comb_online(&inp.k, &comb_w8, &f_secp);
            assert!(g_ref == g_c4 && g_ref == g_c5 && g_ref == g_c6 && g_ref == g_c8);
            cnt += 4;

            let d_sep = secp256k1::double_mul_separate_wnaf(&inp.u1, &s_pr.g_norm, &inp.u2, &inp.q, &f_secp, 4);
            let d_sha = secp256k1::double_mul_shamir_basic(&inp.u1, &s_pr.g_norm, &inp.u2, &inp.q, &f_secp);
            let d_str = secp256k1::double_mul_straus_wnaf(&inp.u1, &s_pr.g_norm, &inp.u2, &inp.q, &f_secp, 4);
            assert!(d_sep == d_sha && d_sep == d_str);
            cnt += 3;

            writeln!(dump_fp, "secp256k1,varbase,{},{},{},{}", inp.id, inp.k.to_hex(), r_glv.x.to_hex(), r_glv.y.to_hex()).unwrap();
            writeln!(dump_fp, "secp256k1,fixed_comb,{},{},{},{}", inp.id, inp.k.to_hex(), g_c6.x.to_hex(), g_c6.y.to_hex()).unwrap();
            writeln!(dump_fp, "secp256k1,double_scalar,{},{},{},{}", inp.id, inp.u1.to_hex(), d_str.x.to_hex(), d_str.y.to_hex()).unwrap();
        }
        test_results.push(TestResult {
            group: "secp256k1 64 кездейсоқ кіріс (айнымалы, comb, қос скаляр)".to_string(),
            count: cnt,
            status: "Сәйкес",
        });
    }

    // Group 5: F_7 exhaustive RCB test (507 checks)
    {
        let p7 = U256::from_u64(7);
        let f7 = MontField::<false>::new(p7, CurveTag::Generic);
        let mut pts7 = vec![secp256k1::AffPt::default()];
        for x in 0..7u64 {
            let rhs = (x * x * x + 3) % 7;
            for y in 0..7u64 {
                if (y * y) % 7 == rhs {
                    pts7.push(secp256k1::AffPt {
                        x: U256::from_u64(x),
                        y: U256::from_u64(y),
                        inf: false,
                    });
                }
            }
        }
        assert_eq!(pts7.len(), 13);
        let mut cnt = 0u64;
        for p1 in &pts7 {
            for p2 in &pts7 {
                let p1m = secp256k1::to_mont_pt(p1, &f7);
                let p2m = secp256k1::to_mont_pt(p2, &f7);
                let exp = secp256k1::to_normal_pt(&secp256k1::affine_add(&p1m, &p2m, &f7), &f7);
                let q1 = secp256k1::rcb_from_affine(&p1m, &f7);
                let q2 = secp256k1::rcb_from_affine(&p2m, &f7);
                for lam in [1u64, 2, 5] {
                    let l1 = f7.to_mont(&U256::from_u64(lam));
                    let l2 = f7.to_mont(&U256::from_u64(7 - lam));
                    let s1 = secp256k1::RcbPt {
                        x: f7.mul(&q1.x, &l1),
                        y: f7.mul(&q1.y, &l1),
                        z: f7.mul(&q1.z, &l1),
                    };
                    let s2 = secp256k1::RcbPt {
                        x: f7.mul(&q2.x, &l2),
                        y: f7.mul(&q2.y, &l2),
                        z: f7.mul(&q2.z, &l2),
                    };
                    let got = secp256k1::to_normal_pt(
                        &secp256k1::rcb_to_affine(&secp256k1::rcb_add_a0(&s1, &s2, &f7, 3), &f7),
                        &f7,
                    );
                    assert_eq!(got, exp);
                    cnt += 1;
                }
            }
        }
        test_results.push(TestResult {
            group: "F₇ үстіндегі RCB (169 жұп × 3 масштаб)".to_string(),
            count: cnt,
            status: "Сәйкес",
        });
    }

    // Group 6: Batch inversion checks
    {
        let mut rng_b = Mt19937_64::new(seed + 33);
        let mut cnt = 0u64;
        for m in [1, 2, 4, 8, 16, 32, 64, 128] {
            let vals: Vec<U256> = (0..m)
                .map(|_| f_secp.to_mont(&rng_scalar_below(&mut rng_b, &s_pr.p)))
                .collect();
            let invs = f_secp.batch_inv(&vals).unwrap();
            for i in 0..m {
                assert_eq!(f_secp.to_normal(&f_secp.mul(&vals[i], &invs[i])), U256::ONE);
                cnt += 1;
            }
        }
        assert!(f_secp.batch_inv(&[]).unwrap().is_empty());
        cnt += 1;
        assert!(f_secp.batch_inv(&[f_secp.one(), U256::ZERO, f_secp.one()]).is_err());
        cnt += 1;
        test_results.push(TestResult {
            group: "Топтық инверсия элементтері және шекаралық тексеру".to_string(),
            count: cnt,
            status: "Сәйкес",
        });
    }

    // Group 7: Curve25519 (RFC 7748) & Ed25519 (RFC 8032)
    let mut base_u_bytes = [0u8; 32];
    base_u_bytes[0] = 9;
    {
        let mut cnt = 0u64;
        {
            let k: [u8; 32] = hex_to_bytes("a546e36bf0527c9d3b16154b82465edd62144c0ac1fc5a18506a2244ba449ac4").try_into().unwrap();
            let u: [u8; 32] = hex_to_bytes("e6db6867583030db3594c1a424b15f7c726624ec26b3353b10a903a6d0ab1c4c").try_into().unwrap();
            let exp: [u8; 32] = hex_to_bytes("c3da55379de9c6908e94ea4df28d084f32eccf03491c71f754b4075577a28552").try_into().unwrap();
            assert_eq!(c25519::x25519(&k, &u, &f_25519), exp);
            cnt += 1;
        }
        {
            let k: [u8; 32] = hex_to_bytes("4b66e9d4d1b4673c5ad22691957d6af5c11b6421e0ea01d42ca4169e7918ba0d").try_into().unwrap();
            let u: [u8; 32] = hex_to_bytes("e5210f12786811d3f4b7959d0538ae2c31dbe7106fc03c3efc4cd549c715a493").try_into().unwrap();
            let exp: [u8; 32] = hex_to_bytes("95cbde9476e8907d7aade45cb4b873f88b595a68799fa152e6f8f7647aac7957").try_into().unwrap();
            assert_eq!(c25519::x25519(&k, &u, &f_25519), exp);
            cnt += 1;
        }
        {
            let a: [u8; 32] = hex_to_bytes("77076d0a7318a57d3c16c17251b26645df4c2f87ebc0992ab177fba51db92c2a").try_into().unwrap();
            let b: [u8; 32] = hex_to_bytes("5dab087e624a8a4b79e17f8b83800ee66f3bb1292618b6fd1c2f8b27ff88e0eb").try_into().unwrap();
            let exp_pa: [u8; 32] = hex_to_bytes("8520f0098930a754748b7ddcb43ef75a0dbf3a0d26381af4eba4a98eaa9b4e6a").try_into().unwrap();
            let exp_pb: [u8; 32] = hex_to_bytes("de9edb7d7b7dc1b4d35b61c2ece435373f8343c85b78674dadfc7e146f882b4f").try_into().unwrap();
            let exp_ss: [u8; 32] = hex_to_bytes("4a5d9d5ba4ce2de1728e3bf480350f25e07e21c947d19e3376f09b3c1e161742").try_into().unwrap();
            let pa = c25519::x25519(&a, &base_u_bytes, &f_25519);
            let pb = c25519::x25519(&b, &base_u_bytes, &f_25519);
            let ssa = c25519::x25519(&a, &pb, &f_25519);
            let ssb = c25519::x25519(&b, &pa, &f_25519);
            assert_eq!(pa, exp_pa);
            assert_eq!(pb, exp_pb);
            assert_eq!(ssa, exp_ss);
            assert_eq!(ssb, exp_ss);
            cnt += 4;
        }
        let ed_vecs = [
            (
                "9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60",
                "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a",
                "",
                "e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e06522490155\
                 5fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b",
            ),
            (
                "4ccd089b28ff96da9db6c346ec114e0f5b8a319f35aba624da8cf6ed4fb8a6fb",
                "3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c",
                "72",
                "92a009a9f0d4cab8720e820b5f642540a2b27b5416503f8fb3762223ebdb69da\
                 085ac1e43e15996e458f3613d0f11d8c387b2eaeb4302aeeb00d291612bb0c00",
            ),
            (
                "c5aa8df43f9f837bedb7442f31dcb7b166d38535076f094b85ce3a2e0b4458f7",
                "fc51cd8e6218a1a38da47ed00230f0580816ed13ba3303ac5deb911548908025",
                "af82",
                "6291d657deec24024827e69c3abe01a30ce548a284743a445e3680d7db5ac3ac\
                 18ff9b538d16f290ae67f760984dc6594a7c15e9716ed28dc027beceea1ec40a",
            ),
        ];
        for (sk_h, pk_h, msg_h, sig_h) in ed_vecs {
            let skb: [u8; 32] = hex_to_bytes(sk_h).try_into().unwrap();
            let pkb: [u8; 32] = hex_to_bytes(pk_h).try_into().unwrap();
            let msgb = hex_to_bytes(msg_h);
            let sigb: [u8; 64] = hex_to_bytes(sig_h).try_into().unwrap();
            let got_pk = c25519::ed25519_public_key(&skb, &f_25519);
            assert_eq!(got_pk, pkb);
            let got_sig = c25519::ed25519_sign(&skb, &msgb, &f_25519);
            assert_eq!(got_sig, sigb);
            assert!(c25519::ed25519_verify(&got_pk, &msgb, &got_sig, &f_25519));
            cnt += 3;
        }
        for i in 0..64 {
            let ci = &c25519_inputs[i];
            let x_out = c25519::x25519(&ci.k_bytes, &ci.u_bytes, &f_25519);
            writeln!(dump_fp, "curve25519,x25519,{},{},{},0x0", ci.id, bytes_to_hex(&ci.k_bytes), bytes_to_hex(&x_out)).unwrap();
            cnt += 1;

            let ei = &ed_inputs[i];
            let r_cmp = c25519::ed25519_scalar_mul_complete(&ei.k, &ei.a, &f_25519);
            let r_wnf = c25519::ed25519_scalar_mul_wnaf(&ei.k, &ei.a, &f_25519, 4);
            let r_lad = c25519::ed25519_scalar_mul_ladder_ct(&ei.k, &ei.a, &f_25519);
            assert!(r_cmp == r_wnf && r_cmp == r_lad);
            let ed_pk = c25519::ed25519_public_key(&ei.sk, &f_25519);
            writeln!(dump_fp, "ed25519,pubkey,{},{},{},0x0", ei.id, bytes_to_hex(&ei.sk), bytes_to_hex(&ed_pk)).unwrap();
            cnt += 3;
        }
        test_results.push(TestResult {
            group: "Curve25519 (RFC 7748) және Ed25519 (RFC 8032)".to_string(),
            count: cnt,
            status: "Сәйкес",
        });
    }

    // Group 8: NIST P-256 + RFC 6979 + secp256k1 ECDSA/ECDH
    {
        let mut cnt = 0u64;
        let priv_k = U256::from_hex("C9AFA9D845BA75166B5C215767B1D6934E50C3DB36E89B127B8A622B120F6721");
        let pub_k = p256::scalar_mul_wnaf(&priv_k, &p_pr.g_norm, &f_p256, 4);
        assert_eq!(pub_k.x, U256::from_hex("60FED4BA255A9D31C961EB74C6356D68C049B8923B61FA6CE669622E60F29FB6"));
        assert_eq!(pub_k.y, U256::from_hex("7903FE1008B8BC99A41AE9E95628BC64F2F1B20C2D7E9F5177A3C294D4462299"));
        cnt += 1;

        let sig1 = p256::ecdsa_sign_p256(&priv_k, b"sample", &f_p256);
        assert_eq!(sig1.k_used, U256::from_hex("A6E3C57DD01ABE90086538398355DD4C3B17AA873382B0F24D6129493D8AAD60"));
        assert_eq!(sig1.r, U256::from_hex("EFD48B2AACB6A8FD1140DD9CD45E81D69D2C877B56AAF991C34D0EA84EAF3716"));
        assert_eq!(sig1.s, U256::from_hex("F7CB1C942D657C41D436C7A1B6E29F65F3E900DBB9AFF4064DC4AB2F843ACDA8"));
        assert!(p256::ecdsa_verify_p256(&pub_k, b"sample", &sig1, &f_p256, true));
        cnt += 4;

        let sig2 = p256::ecdsa_sign_p256(&priv_k, b"test", &f_p256);
        assert_eq!(sig2.k_used, U256::from_hex("D16B6AE827F17175E040871A1C7EC3500192C4C92677336EC2537ACAEE0008E0"));
        assert_eq!(sig2.r, U256::from_hex("F1ABB023518351CD71D881567B1EA663ED3EFCF6C5132B354F28D3B0B7D38367"));
        assert_eq!(sig2.s, U256::from_hex("019F4113742A2B14BD25926B49C649155F267E60D3814B4C0CC84250E46F0083"));
        assert!(p256::ecdsa_verify_p256(&pub_k, b"test", &sig2, &f_p256, true));
        cnt += 4;

        for inp in &p256_inputs {
            let r_jac = p256::scalar_mul_jacobian(&inp.k, &inp.p, &f_p256);
            let r_wnf = p256::scalar_mul_wnaf(&inp.k, &inp.p, &f_p256, 4);
            let r_rcb = p256::scalar_mul_rcb_binary(&inp.k, &inp.p, &f_p256);
            let r_lad = p256::scalar_mul_rcb_ladder(&inp.k, &inp.p, &f_p256);
            assert!(!r_jac.inf && r_jac == r_wnf && r_jac == r_rcb && r_jac == r_lad);
            let d_sep = p256::double_mul_separate_wnaf(&inp.u1, &p_pr.g_norm, &inp.u2, &inp.q, &f_p256, 4);
            let d_str = p256::double_mul_straus_wnaf(&inp.u1, &p_pr.g_norm, &inp.u2, &inp.q, &f_p256, 4);
            assert_eq!(d_sep, d_str);
            writeln!(dump_fp, "p256,varbase,{},{},{},{}", inp.id, inp.k.to_hex(), r_jac.x.to_hex(), r_jac.y.to_hex()).unwrap();
            cnt += 4;
        }

        for i in 0..32 {
            let inp = &secp_inputs[i];
            let mut msg = [0u8; 32];
            inp.k.to_be_bytes(&mut msg);
            let sig = secp256k1::ecdsa_sign_secp256k1(&inp.r, &msg, &comb_w6, &f_secp);
            assert!(secp256k1::ecdsa_verify_secp256k1(&inp.p, &msg, &sig, &f_secp, true));
            assert!(secp256k1::ecdsa_verify_secp256k1(&inp.p, &msg, &sig, &f_secp, false));
            let sh1 = secp256k1::ecdh_secp256k1(&inp.r, &inp.q, &f_secp).unwrap();
            let bad_pt = secp256k1::AffPt {
                x: inp.q.x,
                y: add_mod_u256(&inp.q.y, &U256::ONE, &s_pr.p),
                inf: false,
            };
            assert!(secp256k1::ecdh_secp256k1(&inp.r, &bad_pt, &f_secp).is_err());
            assert!(!sh1.is_zero());
            cnt += 4;
        }
        test_results.push(TestResult {
            group: "NIST P-256 (a=-3), RFC 6979 және ECDSA/ECDH хаттамалары".to_string(),
            count: cnt,
            status: "Сәйкес",
        });
    }
    dump_fp.flush().unwrap();
    drop(dump_fp);

    let mut total_tests = 0u64;
    {
        let mut tfp = BufWriter::new(File::create(out_dir.join("tests_rust.csv")).unwrap());
        writeln!(tfp, "group,count,status").unwrap();
        for tr in &test_results {
            writeln!(tfp, "\"{}\",{},{}", tr.group, tr.count, tr.status).unwrap();
            total_tests += tr.count;
        }
    }
    println!("      Passed {total_tests} Rust checks!");

    let n_main = if quick { 8 } else { 32 };
    let n_rep = if quick { 3 } else { 9 };
    let n_win_inp = if quick { 4 } else { 16 };
    let n_win_rep = if quick { 2 } else { 7 };
    let n_hw_inp = if quick { 2 } else { 8 };
    let n_hw_rep = if quick { 2 } else { 5 };
    let n_batch_rep = if quick { 5 } else { 15 };
    let n_tbl_rep = if quick { 5 } else { 25 };
    let n_welch = if quick { 400 } else { 5000 };

    // Warmup
    for i in 0..3 {
        let si = &secp_inputs[i];
        let p1 = secp256k1::scalar_mul_glv_wnaf(&si.k, &si.p, &f_secp, 4, false);
        let p2 = p256::scalar_mul_wnaf(&p256_inputs[i].k, &p256_inputs[i].p, &f_p256, 4);
        let p3 = c25519::x25519(&c25519_inputs[i].k_bytes, &c25519_inputs[i].u_bytes, &f_25519);
        let p4 = c25519::ed25519_scalar_mul_wnaf(&ed_inputs[i].k, &ed_inputs[i].a, &f_25519, 4);
        g_sink ^= p1.x.d[0] ^ p2.x.d[0] ^ (p3[0] as u64) ^ p4.x.d[0];
    }

    // [2/9] Variable-base timings
    println!("[Rust 2/9] Variable-base timings ({n_main} inputs x {n_rep} reps)...");
    {
        let methods = [
            "secp256k1_affine", "secp256k1_jacobian", "secp256k1_wnaf", "secp256k1_glv_wnaf",
            "secp256k1_rcb_binary", "secp256k1_rcb_ladder",
            "p256_jacobian", "p256_wnaf", "p256_rcb_binary", "p256_rcb_ladder",
            "curve25519_ladder",
            "ed25519_complete", "ed25519_wnaf", "ed25519_ladder",
        ];
        let mut rng_ord = Mt19937_64::new(seed + 1);
        let mut fp = BufWriter::new(File::create(out_dir.join("rust_timings.csv")).unwrap());
        writeln!(fp, "method,input_id,repeat,time_ns").unwrap();
        for rep in 0..n_rep {
            let mut tasks: Vec<(&str, usize)> = Vec::with_capacity(methods.len() * n_main);
            for &m in &methods {
                for id in 0..n_main {
                    tasks.push((m, id));
                }
            }
            rng_ord.shuffle(&mut tasks);
            for (m, id) in tasks {
                let dt: u128 = match m {
                    "secp256k1_affine" => {
                        let t0 = Instant::now();
                        let r = black_box(secp256k1::scalar_mul_affine(&secp_inputs[id].k, &secp_inputs[id].p, &f_secp, false));
                        let el = t0.elapsed().as_nanos();
                        g_sink ^= r.x.d[0]; el
                    }
                    "secp256k1_jacobian" => {
                        let t0 = Instant::now();
                        let r = black_box(secp256k1::scalar_mul_jacobian(&secp_inputs[id].k, &secp_inputs[id].p, &f_secp, false));
                        let el = t0.elapsed().as_nanos();
                        g_sink ^= r.x.d[0]; el
                    }
                    "secp256k1_wnaf" => {
                        let t0 = Instant::now();
                        let r = black_box(secp256k1::scalar_mul_wnaf(&secp_inputs[id].k, &secp_inputs[id].p, &f_secp, 4, false));
                        let el = t0.elapsed().as_nanos();
                        g_sink ^= r.x.d[0]; el
                    }
                    "secp256k1_glv_wnaf" => {
                        let t0 = Instant::now();
                        let r = black_box(secp256k1::scalar_mul_glv_wnaf(&secp_inputs[id].k, &secp_inputs[id].p, &f_secp, 4, false));
                        let el = t0.elapsed().as_nanos();
                        g_sink ^= r.x.d[0]; el
                    }
                    "secp256k1_rcb_binary" => {
                        let t0 = Instant::now();
                        let r = black_box(secp256k1::scalar_mul_rcb_binary(&secp_inputs[id].k, &secp_inputs[id].p, &f_secp, false));
                        let el = t0.elapsed().as_nanos();
                        g_sink ^= r.x.d[0]; el
                    }
                    "secp256k1_rcb_ladder" => {
                        let t0 = Instant::now();
                        let r = black_box(secp256k1::scalar_mul_rcb_ladder(&secp_inputs[id].k, &secp_inputs[id].p, &f_secp, false));
                        let el = t0.elapsed().as_nanos();
                        g_sink ^= r.x.d[0]; el
                    }
                    "p256_jacobian" => {
                        let t0 = Instant::now();
                        let r = black_box(p256::scalar_mul_jacobian(&p256_inputs[id].k, &p256_inputs[id].p, &f_p256));
                        let el = t0.elapsed().as_nanos();
                        g_sink ^= r.x.d[0]; el
                    }
                    "p256_wnaf" => {
                        let t0 = Instant::now();
                        let r = black_box(p256::scalar_mul_wnaf(&p256_inputs[id].k, &p256_inputs[id].p, &f_p256, 4));
                        let el = t0.elapsed().as_nanos();
                        g_sink ^= r.x.d[0]; el
                    }
                    "p256_rcb_binary" => {
                        let t0 = Instant::now();
                        let r = black_box(p256::scalar_mul_rcb_binary(&p256_inputs[id].k, &p256_inputs[id].p, &f_p256));
                        let el = t0.elapsed().as_nanos();
                        g_sink ^= r.x.d[0]; el
                    }
                    "p256_rcb_ladder" => {
                        let t0 = Instant::now();
                        let r = black_box(p256::scalar_mul_rcb_ladder(&p256_inputs[id].k, &p256_inputs[id].p, &f_p256));
                        let el = t0.elapsed().as_nanos();
                        g_sink ^= r.x.d[0]; el
                    }
                    "curve25519_ladder" => {
                        let t0 = Instant::now();
                        let r = black_box(c25519::x25519(&c25519_inputs[id].k_bytes, &c25519_inputs[id].u_bytes, &f_25519));
                        let el = t0.elapsed().as_nanos();
                        g_sink ^= r[0] as u64; el
                    }
                    "ed25519_complete" => {
                        let t0 = Instant::now();
                        let r = black_box(c25519::ed25519_scalar_mul_complete(&ed_inputs[id].k, &ed_inputs[id].a, &f_25519));
                        let el = t0.elapsed().as_nanos();
                        g_sink ^= r.x.d[0]; el
                    }
                    "ed25519_wnaf" => {
                        let t0 = Instant::now();
                        let r = black_box(c25519::ed25519_scalar_mul_wnaf(&ed_inputs[id].k, &ed_inputs[id].a, &f_25519, 4));
                        let el = t0.elapsed().as_nanos();
                        g_sink ^= r.x.d[0]; el
                    }
                    "ed25519_ladder" => {
                        let t0 = Instant::now();
                        let r = black_box(c25519::ed25519_scalar_mul_ladder_ct(&ed_inputs[id].k, &ed_inputs[id].a, &f_25519));
                        let el = t0.elapsed().as_nanos();
                        g_sink ^= r.x.d[0]; el
                    }
                    _ => unreachable!(),
                };
                writeln!(fp, "{m},{id},{rep},{dt}").unwrap();
            }
        }
    }

    // [3/9] Instrumented operation counts
    println!("[Rust 3/9] Counting field operations M, S, I, A, C, CSWAP...");
    {
        let mut fp = BufWriter::new(File::create(out_dir.join("rust_counts.csv")).unwrap());
        writeln!(fp, "method,input_id,M,S,I,A,C,CSWAP").unwrap();
        let mut log_cnt = |m: &str, id: usize, c: OpCounters| {
            writeln!(fp, "{m},{id},{},{},{},{},{},{}", c.m, c.s, c.i, c.a, c.c, c.cswap).unwrap();
        };
        let comb_c_w4 = secp256k1::build_comb_table(&s_pr.g_norm, 4, &f_secp);
        let comb_c_w6 = secp256k1::build_comb_table(&s_pr.g_norm, 6, &f_secp);
        for id in 0..n_main {
            fc_secp.reset(); secp256k1::scalar_mul_affine(&secp_inputs[id].k, &secp_inputs[id].p, &fc_secp, false); log_cnt("secp256k1_affine", id, fc_secp.snapshot());
            fc_secp.reset(); secp256k1::scalar_mul_jacobian(&secp_inputs[id].k, &secp_inputs[id].p, &fc_secp, false); log_cnt("secp256k1_jacobian", id, fc_secp.snapshot());
            fc_secp.reset(); secp256k1::scalar_mul_wnaf(&secp_inputs[id].k, &secp_inputs[id].p, &fc_secp, 4, false); log_cnt("secp256k1_wnaf", id, fc_secp.snapshot());
            fc_secp.reset(); secp256k1::scalar_mul_glv_wnaf(&secp_inputs[id].k, &secp_inputs[id].p, &fc_secp, 4, false); log_cnt("secp256k1_glv_wnaf", id, fc_secp.snapshot());
            fc_secp.reset(); secp256k1::scalar_mul_rcb_binary(&secp_inputs[id].k, &secp_inputs[id].p, &fc_secp, false); log_cnt("secp256k1_rcb_binary", id, fc_secp.snapshot());
            fc_secp.reset(); secp256k1::scalar_mul_rcb_ladder(&secp_inputs[id].k, &secp_inputs[id].p, &fc_secp, false); log_cnt("secp256k1_rcb_ladder", id, fc_secp.snapshot());
            fc_secp.reset(); secp256k1::scalar_mul_comb_online(&secp_inputs[id].k, &comb_c_w4, &fc_secp); log_cnt("secp256k1_comb_w4_online", id, fc_secp.snapshot());
            fc_secp.reset(); secp256k1::scalar_mul_comb_online(&secp_inputs[id].k, &comb_c_w6, &fc_secp); log_cnt("secp256k1_comb_w6_online", id, fc_secp.snapshot());
            fc_secp.reset(); secp256k1::double_mul_separate_wnaf(&secp_inputs[id].u1, &s_pr.g_norm, &secp_inputs[id].u2, &secp_inputs[id].q, &fc_secp, 4); log_cnt("secp256k1_double_sep_wnaf", id, fc_secp.snapshot());
            fc_secp.reset(); secp256k1::double_mul_shamir_basic(&secp_inputs[id].u1, &s_pr.g_norm, &secp_inputs[id].u2, &secp_inputs[id].q, &fc_secp); log_cnt("secp256k1_double_shamir", id, fc_secp.snapshot());
            fc_secp.reset(); secp256k1::double_mul_straus_wnaf(&secp_inputs[id].u1, &s_pr.g_norm, &secp_inputs[id].u2, &secp_inputs[id].q, &fc_secp, 4); log_cnt("secp256k1_double_straus_wnaf", id, fc_secp.snapshot());

            fc_p256.reset(); p256::scalar_mul_jacobian(&p256_inputs[id].k, &p256_inputs[id].p, &fc_p256); log_cnt("p256_jacobian", id, fc_p256.snapshot());
            fc_p256.reset(); p256::scalar_mul_wnaf(&p256_inputs[id].k, &p256_inputs[id].p, &fc_p256, 4); log_cnt("p256_wnaf", id, fc_p256.snapshot());
            fc_p256.reset(); p256::scalar_mul_rcb_binary(&p256_inputs[id].k, &p256_inputs[id].p, &fc_p256); log_cnt("p256_rcb_binary", id, fc_p256.snapshot());
            fc_p256.reset(); p256::scalar_mul_rcb_ladder(&p256_inputs[id].k, &p256_inputs[id].p, &fc_p256); log_cnt("p256_rcb_ladder", id, fc_p256.snapshot());

            fc_25519.reset(); c25519::x25519(&c25519_inputs[id].k_bytes, &c25519_inputs[id].u_bytes, &fc_25519); log_cnt("curve25519_ladder", id, fc_25519.snapshot());
            fc_25519.reset(); c25519::ed25519_scalar_mul_complete(&ed_inputs[id].k, &ed_inputs[id].a, &fc_25519); log_cnt("ed25519_complete", id, fc_25519.snapshot());
            fc_25519.reset(); c25519::ed25519_scalar_mul_wnaf(&ed_inputs[id].k, &ed_inputs[id].a, &fc_25519, 4); log_cnt("ed25519_wnaf", id, fc_25519.snapshot());
            fc_25519.reset(); c25519::ed25519_scalar_mul_ladder_ct(&ed_inputs[id].k, &ed_inputs[id].a, &fc_25519); log_cnt("ed25519_ladder", id, fc_25519.snapshot());
        }
        for w in [4, 5, 6, 8] {
            fc_secp.reset();
            let tbl = black_box(secp256k1::build_comb_table(&s_pr.g_norm, w, &fc_secp));
            g_sink ^= tbl.table_mont[1].x.d[0];
            log_cnt(&format!("secp256k1_comb_w{w}_table"), 0, fc_secp.snapshot());
        }
    }

    // [4/9] GLV decomposition separate cost
    println!("[Rust 4/9] GLV decomposition separate microbenchmark...");
    {
        let mut fp = BufWriter::new(File::create(out_dir.join("rust_glv_decomp.csv")).unwrap());
        writeln!(fp, "input_id,repeat,time_ns").unwrap();
        let batch = 500u64;
        for rep in 0..n_tbl_rep {
            for id in 0..n_main {
                let k = secp_inputs[id].k;
                let t0 = Instant::now();
                for b in 0..batch {
                    let mut kb = k;
                    kb.d[0] ^= b;
                    let sp = black_box(secp256k1::glv_decompose(black_box(&kb)));
                    g_sink ^= sp.k1_abs.d[0];
                }
                let el = t0.elapsed().as_nanos() as f64;
                writeln!(fp, "{id},{rep},{:.2}", el / (batch as f64)).unwrap();
            }
        }
    }

    // [5/9] Fixed-base Comb & w-NAF table vs online
    println!("[Rust 5/9] Fixed-base Comb & w-NAF table vs online...");
    {
        let mut fp = BufWriter::new(File::create(out_dir.join("rust_comb.csv")).unwrap());
        writeln!(fp, "method,w,phase,input_id,repeat,time_ns").unwrap();
        for w in [4, 5, 6, 8] {
            for rep in 0..n_tbl_rep {
                let t0 = Instant::now();
                let ct = black_box(secp256k1::build_comb_table(&s_pr.g_norm, w, &f_secp));
                let el = t0.elapsed().as_nanos();
                g_sink ^= ct.table_mont[1].x.d[0];
                writeln!(fp, "comb,{w},table,0,{rep},{el}").unwrap();
            }
            let ct = match w {
                4 => &comb_w4,
                5 => &comb_w5,
                6 => &comb_w6,
                _ => &comb_w8,
            };
            for rep in 0..n_rep {
                for id in 0..n_main {
                    let t0 = Instant::now();
                    let r = black_box(secp256k1::scalar_mul_comb_online(&secp_inputs[id].k, ct, &f_secp));
                    let el = t0.elapsed().as_nanos();
                    g_sink ^= r.x.d[0];
                    writeln!(fp, "comb,{w},online,{id},{rep},{el}").unwrap();
                }
            }
        }
        for w in [2, 3, 4, 5, 6] {
            for rep in 0..n_tbl_rep {
                let t0 = Instant::now();
                let tbl = black_box(secp256k1::build_wnaf_table_mont(&s_pr.g_mont, w, &f_secp));
                let el = t0.elapsed().as_nanos();
                g_sink ^= tbl[0].x.d[0];
                writeln!(fp, "wnaf,{w},table,0,{rep},{el}").unwrap();
            }
        }
    }

    // [6/9] Double-scalar & Protocols
    println!("[Rust 6/9] Double-scalar & Protocols (ECDH, ECDSA, EdDSA)...");
    {
        let mut fp = BufWriter::new(File::create(out_dir.join("rust_double_scalar.csv")).unwrap());
        writeln!(fp, "curve,method,input_id,repeat,time_ns").unwrap();
        for rep in 0..n_rep {
            for id in 0..n_main {
                let si = &secp_inputs[id];
                let pi = &p256_inputs[id];

                let t0 = Instant::now();
                let r1 = black_box(secp256k1::double_mul_separate_jac(&si.u1, &s_pr.g_norm, &si.u2, &si.q, &f_secp));
                writeln!(fp, "secp256k1,separate_jac,{id},{rep},{}", t0.elapsed().as_nanos()).unwrap();
                g_sink ^= r1.x.d[0];

                let t0 = Instant::now();
                let r2 = black_box(secp256k1::double_mul_separate_wnaf(&si.u1, &s_pr.g_norm, &si.u2, &si.q, &f_secp, 4));
                writeln!(fp, "secp256k1,separate_wnaf,{id},{rep},{}", t0.elapsed().as_nanos()).unwrap();
                g_sink ^= r2.x.d[0];

                let t0 = Instant::now();
                let r3 = black_box(secp256k1::double_mul_shamir_basic(&si.u1, &s_pr.g_norm, &si.u2, &si.q, &f_secp));
                writeln!(fp, "secp256k1,shamir_basic,{id},{rep},{}", t0.elapsed().as_nanos()).unwrap();
                g_sink ^= r3.x.d[0];

                let t0 = Instant::now();
                let r4 = black_box(secp256k1::double_mul_straus_wnaf(&si.u1, &s_pr.g_norm, &si.u2, &si.q, &f_secp, 4));
                writeln!(fp, "secp256k1,straus_wnaf,{id},{rep},{}", t0.elapsed().as_nanos()).unwrap();
                g_sink ^= r4.x.d[0];

                let t0 = Instant::now();
                let r5 = black_box(p256::double_mul_separate_wnaf(&pi.u1, &p_pr.g_norm, &pi.u2, &pi.q, &f_p256, 4));
                writeln!(fp, "p256,separate_wnaf,{id},{rep},{}", t0.elapsed().as_nanos()).unwrap();
                g_sink ^= r5.x.d[0];

                let t0 = Instant::now();
                let r6 = black_box(p256::double_mul_straus_wnaf(&pi.u1, &p_pr.g_norm, &pi.u2, &pi.q, &f_p256, 4));
                writeln!(fp, "p256,straus_wnaf,{id},{rep},{}", t0.elapsed().as_nanos()).unwrap();
                g_sink ^= r6.x.d[0];
            }
        }
    }
    {
        let mut fp = BufWriter::new(File::create(out_dir.join("rust_protocols.csv")).unwrap());
        writeln!(fp, "protocol,input_id,repeat,time_ns").unwrap();
        let mut s_sigs = Vec::with_capacity(n_main);
        let mut p_sigs = Vec::with_capacity(n_main);
        let mut ed_pks = Vec::with_capacity(n_main);
        let mut ed_sigs = Vec::with_capacity(n_main);
        for id in 0..n_main {
            let mut msg = [0u8; 32];
            secp_inputs[id].k.to_be_bytes(&mut msg);
            s_sigs.push(secp256k1::ecdsa_sign_secp256k1(&secp_inputs[id].r, &msg, &comb_w6, &f_secp));
            p_sigs.push(p256::ecdsa_sign_p256(&p256_inputs[id].r, &msg, &f_p256));
            ed_pks.push(c25519::ed25519_public_key(&ed_inputs[id].sk, &f_25519));
            ed_sigs.push(c25519::ed25519_sign(&ed_inputs[id].sk, &msg, &f_25519));
        }
        for rep in 0..n_rep {
            for id in 0..n_main {
                let mut msg = [0u8; 32];
                secp_inputs[id].k.to_be_bytes(&mut msg);

                let t0 = Instant::now();
                let ss_x = black_box(c25519::x25519(&c25519_inputs[id].k_bytes, &c25519_inputs[id].u_bytes, &f_25519));
                writeln!(fp, "ecdh_x25519,{id},{rep},{}", t0.elapsed().as_nanos()).unwrap();
                g_sink ^= ss_x[0] as u64;

                let t0 = Instant::now();
                let ss_s = black_box(secp256k1::ecdh_secp256k1(&secp_inputs[id].r, &secp_inputs[id].q, &f_secp).unwrap());
                writeln!(fp, "ecdh_secp256k1,{id},{rep},{}", t0.elapsed().as_nanos()).unwrap();
                g_sink ^= ss_s.d[0];

                let t0 = Instant::now();
                let sg1 = black_box(secp256k1::ecdsa_sign_secp256k1(&secp_inputs[id].r, &msg, &comb_w6, &f_secp));
                writeln!(fp, "ecdsa_sign_secp256k1,{id},{rep},{}", t0.elapsed().as_nanos()).unwrap();
                g_sink ^= sg1.r.d[0];

                let t0 = Instant::now();
                let ok1 = black_box(secp256k1::ecdsa_verify_secp256k1(&secp_inputs[id].p, &msg, &s_sigs[id], &f_secp, false));
                writeln!(fp, "ecdsa_verify_secp256k1_naive,{id},{rep},{}", t0.elapsed().as_nanos()).unwrap();
                g_sink ^= ok1 as u64;

                let t0 = Instant::now();
                let ok2 = black_box(secp256k1::ecdsa_verify_secp256k1(&secp_inputs[id].p, &msg, &s_sigs[id], &f_secp, true));
                writeln!(fp, "ecdsa_verify_secp256k1_straus,{id},{rep},{}", t0.elapsed().as_nanos()).unwrap();
                g_sink ^= ok2 as u64;

                let t0 = Instant::now();
                let sg2 = black_box(p256::ecdsa_sign_p256(&p256_inputs[id].r, &msg, &f_p256));
                writeln!(fp, "ecdsa_sign_p256,{id},{rep},{}", t0.elapsed().as_nanos()).unwrap();
                g_sink ^= sg2.r.d[0];

                let t0 = Instant::now();
                let ok3 = black_box(p256::ecdsa_verify_p256(&p256_inputs[id].p, &msg, &p_sigs[id], &f_p256, true));
                writeln!(fp, "ecdsa_verify_p256_straus,{id},{rep},{}", t0.elapsed().as_nanos()).unwrap();
                g_sink ^= ok3 as u64;

                let t0 = Instant::now();
                let sg3 = black_box(c25519::ed25519_sign(&ed_inputs[id].sk, &msg, &f_25519));
                writeln!(fp, "eddsa_sign_ed25519,{id},{rep},{}", t0.elapsed().as_nanos()).unwrap();
                g_sink ^= sg3[0] as u64;

                let t0 = Instant::now();
                let ok4 = black_box(c25519::ed25519_verify(&ed_pks[id], &msg, &ed_sigs[id], &f_25519));
                writeln!(fp, "eddsa_verify_ed25519,{id},{rep},{}", t0.elapsed().as_nanos()).unwrap();
                g_sink ^= ok4 as u64;
            }
        }
    }

    // [7/9] w-NAF windows & batch_inv
    println!("[Rust 7/9] w-NAF windows & batch inversion...");
    {
        let mut fp = BufWriter::new(File::create(out_dir.join("rust_windows.csv")).unwrap());
        writeln!(fp, "w,mode,input_id,repeat,time_ns").unwrap();
        let fixed_tbls: Vec<Vec<secp256k1::AffPt>> = [2, 3, 4, 5, 6]
            .iter()
            .map(|&w| secp256k1::build_wnaf_table_mont(&s_pr.g_mont, w, &f_secp))
            .collect();
        for wi in 0..5usize {
            let w = (wi + 2) as i32;
            for id in 0..n_win_inp {
                let si = &secp_inputs[id];
                for rep in 0..n_win_rep {
                    let t0 = Instant::now();
                    let rf = black_box(secp256k1::scalar_mul_wnaf(&si.k, &si.p, &f_secp, w, false));
                    writeln!(fp, "{w},full,{id},{rep},{}", t0.elapsed().as_nanos()).unwrap();
                    g_sink ^= rf.x.d[0];

                    let t0 = Instant::now();
                    let ro = black_box(secp256k1::scalar_mul_wnaf_online_mont(&si.k, &fixed_tbls[wi], w, &f_secp));
                    writeln!(fp, "{w},online,{id},{rep},{}", t0.elapsed().as_nanos()).unwrap();
                    g_sink ^= ro.x.d[0];
                }
            }
        }
    }
    {
        let mut fp = BufWriter::new(File::create(out_dir.join("rust_batch.csv")).unwrap());
        writeln!(fp, "m,mode,repeat,time_ns").unwrap();
        let mut rng_bat = Mt19937_64::new(seed + 555);
        for m in [1usize, 2, 4, 8, 16, 32, 64, 128] {
            let vals: Vec<U256> = (0..m)
                .map(|_| f_secp.to_mont(&rng_scalar_below(&mut rng_bat, &s_pr.p)))
                .collect();
            let iters = if m <= 8 { 50 } else { 10 };
            for rep in 0..n_batch_rep {
                let t0 = Instant::now();
                for _ in 0..iters {
                    for v in &vals {
                        let iv = black_box(f_secp.inv(v));
                        g_sink ^= iv.d[0];
                    }
                }
                let el = t0.elapsed().as_nanos() as f64;
                writeln!(fp, "{m},individual,{rep},{:.2}", el / (iters as f64)).unwrap();

                let t0 = Instant::now();
                for _ in 0..iters {
                    let out = black_box(f_secp.batch_inv(&vals).unwrap());
                    g_sink ^= out[0].d[0];
                }
                let el = t0.elapsed().as_nanos() as f64;
                writeln!(fp, "{m},batch,{rep},{:.2}", el / (iters as f64)).unwrap();
            }
        }
    }

    // [8/9] Hamming weight & Field ops microbenchmark
    println!("[Rust 8/9] Hamming weight & Field operation microbenchmarks...");
    {
        let mut rng_hw = Mt19937_64::new(seed + 777);
        let weights = [2usize, 32, 64, 128, 192, 255];
        let mut fp = BufWriter::new(File::create(out_dir.join("rust_hamming.csv")).unwrap());
        writeln!(fp, "hw,method,input_id,repeat,time_ns").unwrap();

        let mut c_u9 = [0u8; 32];
        c_u9[0] = 9;
        let u9_norm = c25519::decode_u_coordinate(&c_u9, &c_pr.p);

        for hw in weights {
            let mut scalars = Vec::new();
            while scalars.len() < n_hw_inp {
                let mut pos: Vec<usize> = (0..255).collect();
                rng_hw.shuffle(&mut pos);
                let mut k = U256::ZERO;
                k.d[3] = 1u64 << 63;
                for &bit in &pos[..(hw - 1)] {
                    k.d[bit >> 6] |= 1u64 << (bit & 63);
                }
                if k < s_pr.n {
                    scalars.push(k);
                }
            }
            for id in 0..n_hw_inp {
                let k = &scalars[id];
                for rep in 0..n_hw_rep {
                    let t0 = Instant::now();
                    let r1 = black_box(secp256k1::scalar_mul_jacobian(k, &s_pr.g_norm, &f_secp, false));
                    writeln!(fp, "{hw},jacobian,{id},{rep},{}", t0.elapsed().as_nanos()).unwrap();
                    g_sink ^= r1.x.d[0];

                    let t0 = Instant::now();
                    let r2 = black_box(secp256k1::scalar_mul_rcb_ladder_ct(k, &s_pr.g_norm, &f_secp));
                    writeln!(fp, "{hw},rcb_ladder,{id},{rep},{}", t0.elapsed().as_nanos()).unwrap();
                    g_sink ^= r2.x.d[0];

                    let t0 = Instant::now();
                    let r3 = black_box(c25519::x25519_ladder_raw(k, &u9_norm, &f_25519));
                    writeln!(fp, "{hw},curve25519_ladder,{id},{rep},{}", t0.elapsed().as_nanos()).unwrap();
                    g_sink ^= r3.d[0];
                }
            }
        }
    }
    {
        let mut fp = BufWriter::new(File::create(out_dir.join("rust_field_ops.csv")).unwrap());
        writeln!(fp, "curve,op,series,time_ns_per_op").unwrap();
        let mut rng_op = Mt19937_64::new(seed + 999);
        let mut bench_field = |cname: &str, fld: &MontField<false>| {
            let mut xs = Vec::with_capacity(512);
            let mut ys = Vec::with_capacity(512);
            let mut xn = Vec::with_capacity(512);
            for _ in 0..512 {
                let a = rng_scalar_below(&mut rng_op, &fld.p);
                let b = rng_scalar_below(&mut rng_op, &fld.p);
                xn.push(a);
                xs.push(fld.to_mont(&a));
                ys.push(fld.to_mont(&b));
            }
            for s in 0..9 {
                let mult_fast = 200usize;
                let t0 = Instant::now();
                for _ in 0..mult_fast {
                    for i in 0..512 {
                        let z = black_box(fld.mul(black_box(&xs[i]), black_box(&ys[i])));
                        g_sink ^= z.d[0];
                    }
                }
                writeln!(fp, "{cname},M,{s},{:.4}", (t0.elapsed().as_nanos() as f64) / (512.0 * mult_fast as f64)).unwrap();

                let t0 = Instant::now();
                for _ in 0..mult_fast {
                    for i in 0..512 {
                        let z = black_box(fld.sqr(black_box(&xs[i])));
                        g_sink ^= z.d[0];
                    }
                }
                writeln!(fp, "{cname},S,{s},{:.4}", (t0.elapsed().as_nanos() as f64) / (512.0 * mult_fast as f64)).unwrap();

                let t0 = Instant::now();
                for _ in 0..5 {
                    for i in 0..512 {
                        let z = black_box(fld.inv(black_box(&xs[i])));
                        g_sink ^= z.d[0];
                    }
                }
                writeln!(fp, "{cname},I_fermat,{s},{:.4}", (t0.elapsed().as_nanos() as f64) / (512.0 * 5.0)).unwrap();

                let t0 = Instant::now();
                for _ in 0..5 {
                    for i in 0..512 {
                        let z = black_box(fld.inv_egcd_normal(black_box(&xn[i])));
                        g_sink ^= z.d[0];
                    }
                }
                writeln!(fp, "{cname},I_egcd,{s},{:.4}", (t0.elapsed().as_nanos() as f64) / (512.0 * 5.0)).unwrap();

                let t0 = Instant::now();
                for _ in 0..mult_fast {
                    for i in 0..512 {
                        let z = black_box(fld.add(black_box(&xs[i]), black_box(&ys[i])));
                        g_sink ^= z.d[0];
                    }
                }
                writeln!(fp, "{cname},A,{s},{:.4}", (t0.elapsed().as_nanos() as f64) / (512.0 * mult_fast as f64)).unwrap();

                let t0 = Instant::now();
                for _ in 0..mult_fast {
                    for i in 0..512 {
                        let z = black_box(fld.const_mul(black_box(&xs[i]), 3));
                        g_sink ^= z.d[0];
                    }
                }
                writeln!(fp, "{cname},C,{s},{:.4}", (t0.elapsed().as_nanos() as f64) / (512.0 * mult_fast as f64)).unwrap();
            }
        };
        bench_field("secp256k1", &f_secp);
        bench_field("p256", &f_p256);
        bench_field("curve25519", &f_25519);
    }

    // [9/9] Welch's t-test (fixed vs random, dudect style, RDTSC)
    println!("[Rust 9/9] Welch t-test (fixed vs random, n={n_welch} per class)...");
    {
        let mut fp = BufWriter::new(File::create(out_dir.join("rust_welch.csv")).unwrap());
        writeln!(fp, "method,checkpoint_n,t_raw,t_trimmed95,mean0_cyc,mean1_cyc,max_abs_t_raw").unwrap();

        let mut rng_w = Mt19937_64::new(seed + 2026);
        let k_fixed_256 = U256::from_hex("8000000000000000000000000000000000000000000000000000000001010101");
        let k_fixed_255 = U256::from_hex("4000000000000000000000000000000000000000000000000000000001010101");
        let mut c_u9 = [0u8; 32];
        c_u9[0] = 9;
        let u9_norm = c25519::decode_u_coordinate(&c_u9, &c_pr.p);

        let checkpoints: Vec<usize> = if quick {
            vec![100, 200, 300, 400]
        } else {
            vec![100, 250, 500, 1000, 2000, 3500, 5000]
        };

        let mut run_welch = |mname: &str, is_secp: bool, fn_op: &dyn Fn(&U256) -> u64| {
            let mut cls0 = Vec::with_capacity(n_welch);
            let mut cls1 = Vec::with_capacity(n_welch);
            let kf_local = if is_secp { k_fixed_256 } else { k_fixed_255 };
            let mut rand_keys = Vec::with_capacity(n_welch);
            for _ in 0..n_welch {
                if is_secp {
                    rand_keys.push(rng_scalar_256_below(&mut rng_w, &s_pr.n));
                } else {
                    let mut kr = rng_u256(&mut rng_w);
                    kr.d[3] = (kr.d[3] & 0x7FFFFFFFFFFFFFFF) | (1u64 << 62);
                    rand_keys.push(kr);
                }
            }
            for w in 0..30 {
                let k = if (w & 1) != 0 { &kf_local } else { &rand_keys[w % n_welch] };
                g_sink ^= fn_op(black_box(k));
            }
            let mut assign = Vec::with_capacity(2 * n_welch);
            for _ in 0..n_welch {
                assign.push(0u8);
                assign.push(1u8);
            }
            rng_w.shuffle(&mut assign);
            let mut trial_keys = Vec::with_capacity(assign.len());
            let mut r_idx = 0usize;
            for &c in &assign {
                if c == 0 {
                    trial_keys.push(kf_local);
                } else {
                    trial_keys.push(rand_keys[r_idx]);
                    r_idx += 1;
                }
            }

            let mut cp_idx = 0usize;
            let mut max_abs_t = 0.0f64;
            for (step, &cls) in assign.iter().enumerate() {
                let k_use = &trial_keys[step];
                let t0 = rdtsc_begin();
                let res = fn_op(black_box(k_use));
                let t1 = rdtsc_end();
                g_sink ^= res;
                let cyc = (t1 - t0) as f64;
                if cls == 0 {
                    cls0.push(cyc);
                } else {
                    cls1.push(cyc);
                }
                let min_sz = cls0.len().min(cls1.len());
                if cp_idx < checkpoints.len() && min_sz >= checkpoints[cp_idx] {
                    let tr = calc_t(&cls0, &cls1);
                    let tt = calc_trimmed95_t(&cls0, &cls1);
                    max_abs_t = max_abs_t.max(tr.abs());
                    let m0 = cls0.iter().sum::<f64>() / (cls0.len() as f64);
                    let m1 = cls1.iter().sum::<f64>() / (cls1.len() as f64);
                    writeln!(
                        fp,
                        "{mname},{},{tr:.4},{tt:.4},{m0:.1},{m1:.1},{max_abs_t:.4}",
                        checkpoints[cp_idx]
                    )
                    .unwrap();
                    cp_idx += 1;
                }
            }
        };

        run_welch("secp256k1_jacobian", true, &|k| {
            let r = black_box(secp256k1::scalar_mul_jacobian(k, &s_pr.g_norm, &f_secp, false));
            r.x.d[0]
        });
        run_welch("secp256k1_rcb_ladder", true, &|k| {
            let r = black_box(secp256k1::scalar_mul_rcb_ladder_ct(k, &s_pr.g_norm, &f_secp));
            r.x.d[0]
        });
        run_welch("curve25519_ladder", false, &|k| {
            let r = black_box(c25519::x25519_ladder_raw(k, &u9_norm, &f_25519));
            r.d[0]
        });
        run_welch("ed25519_ladder", false, &|k| {
            let r = black_box(c25519::ed25519_scalar_mul_ladder_ct(k, &c_pr.b_norm, &f_25519));
            r.x.d[0]
        });
    }

    println!("DONE (Rust)! Output written to '{}'. Sink={g_sink}", out_dir.display());
}
