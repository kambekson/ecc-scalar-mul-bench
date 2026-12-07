# Three-Backend Elliptic Curve Cryptography Benchmark Suite (`C++20`, Pure `Rust`, `CPython`)

Experimental benchmark and formal verification repository accompanying the MSc thesis:

> **«Эллиптикалық қисықтардағы алгоритмдерді зерттеу және жүзеге асыру»**  
> *(Research and Implementation of Elliptic Curve Algorithms)*  
> Author: **Kambar Kenzhekhanov** (`7M06307 – Cryptology`, L. N. Gumilyov Eurasian National University, Astana, 2026)

---

## Highlights

- **Strict 3-Backend Parity:** `C++20` and pure `Rust` (zero external crypto crates) share identical 4×64-bit Montgomery `REDC`/`CIOS` field arithmetic and branchless bit-masking (`ct_select`, `ct_cswap`), alongside a pure-Python (`CPython 3.12`) reference backend.
- **4 Standardized Curves:** `secp256k1` ($a = 0$, GLV), `NIST P-256` ($a = -3$), `Curve25519` (`X25519`), and `Ed25519`.
- **6,438 Verification Checks (`0` failures):**
  - `2,762` unit/RFC/boundary tests in `C++20` (`results_v3/tests_cpp.csv`)
  - `2,762` matching tests in pure `Rust` (`results_v3/tests_rust.csv`)
  - `914` cross-backend checks (`OpenSSL / cryptography 50.0.2`, `RFC 7748 / 8032 / 6979`, `C++20 ↔ Rust ↔ CPython`) (`results_v3/tests_openssl_cross.csv`)
  - Exact parity across `394` verification dump rows and `612` operation-count rows (`diffs = 0`).
- **Controlled Benchmarking:** Deterministic input vectors (`results_v3/inputs_v3.csv`, `seed = 20260418`), `CPU 0` core affinity (`SetProcessAffinityMask = 1`, `HIGH_PRIORITY_CLASS`, `-mno-avx -mno-avx2`), `2,000`-resample paired bootstrap `95%` confidence intervals, and interleaved `dudect` Welch $t$-tests (`n = 5,000` in `C++20`/`Rust`, `n = 400` in `CPython`).
- **SHA-256 Integrity Manifest:** Every source file, raw CSV, figure, and JSON summary is hashed in `results_v3/manifest_v3.json` and verifiable via `verify_manifest.py`.

---

## Repository Structure

```text
ecc-scalar-mul-bench/
├── ecc_stand_cpp/              # C++20 4×64 CIOS/REDC stand (7 source/header files)
│   ├── main.cpp
│   ├── u256.hpp
│   ├── montgomery.hpp
│   ├── secp256k1.hpp
│   ├── p256.hpp
│   ├── curve25519_ed25519.hpp
│   └── hash.hpp
├── ecc_stand_rust/             # Pure Rust 4×64 CIOS/REDC stand (0 crypto dependencies)
│   ├── Cargo.toml
│   ├── Cargo.lock
│   ├── .cargo/config.toml
│   └── src/
├── ecc_stand_py/               # Reference CPython backend, OpenSSL cross-check, stats & plots
│   ├── verify_and_bench_py.py
│   └── analyze_v3.py
├── results_v3/                 # Raw CSV logs, report_v3.txt, summary_v3.json, manifest_v3.json
├── figures_v3/                 # Figures 1–11 generated from results_v3/
├── verify_manifest.py          # SHA-256 checksum audit against results_v3/manifest_v3.json
├── requirements.txt            # Python dependencies (cryptography, matplotlib, numpy)
├── .gitattributes              # Raw-byte preservation for SHA-256 manifest verification
├── .gitignore
└── LICENSE
```

---

## Recorded Benchmark Environment (`results_v3/sysinfo_v3.txt`)

| Component | Version / Specification |
| :--- | :--- |
| CPU | `12th Gen Intel(R) Core(TM) i7-12700H` (14 cores, 20 logical, pinned to `CPU 0`) |
| RAM | `15.73 GB` |
| OS | `Microsoft Windows 11 Pro (10.0.26300)` |
| C++20 Compiler | `g++ 16.2.0` (`-O3 -march=native -mno-avx -mno-avx2 -std=c++20 -static`) |
| Rust Toolchain | `rustc 1.100.1`, `cargo 1.100.1` (`opt-level=3`, `lto="thin"`, `codegen-units=1`, `-avx,-avx2`) |
| Python & Libraries | `Python 3.12.10`, `cryptography 50.0.2`, `matplotlib 3.11.2`, `numpy 2.5.5` |

---

## Quick Verification & Reproduction

### 1. Verify Checksums of Archived Sources, Results, and Figures

```bash
python verify_manifest.py
```

### 2. Install Python Dependencies

```bash
pip install -r requirements.txt
```

### 3. Build and Run All Three Stands (`seed = 20260418`)

**Windows PowerShell:**

```powershell
# Build C++20 and pure Rust stands
g++ -O3 -march=native -mno-avx -mno-avx2 -std=c++20 -Wall -Wextra -static -static-libgcc -static-libstdc++ -Iecc_stand_cpp ecc_stand_cpp/main.cpp -o ecc_stand_cpp/ecc_stand.exe
cargo build --release --manifest-path ecc_stand_rust/Cargo.toml

# Run C++20, Rust, and CPython/OpenSSL verification + benchmarks
.\ecc_stand_cpp\ecc_stand.exe --out results_v3 --seed 20260418
.\ecc_stand_rust\target\release\ecc_stand_rust.exe --out results_v3 --seed 20260418
python ecc_stand_py/verify_and_bench_py.py --out results_v3 --seed 20260418

# Generate summary_v3.json, report_v3.txt, manifest_v3.json, and figures
python ecc_stand_py/analyze_v3.py --out results_v3 --figs figures_v3 --seed 20260418
```

*(Note: CPU affinity and process priority APIs in the C++/Rust binaries target Windows; on Linux/macOS adapt `SetProcessAffinityMask` / `SetPriorityClass` calls or pin externally with `taskset -c 0`.)*

---

## Key Verified Findings (`results_v3/report_v3.txt`)

- **Empirical $I/M$ Shift:** On 4×64 Montgomery arithmetic, constant-time Fermat inversion yields $I_{\text{Fermat}}/M \approx 404\text{–}413$ (`C++20`) and $384\text{–}393$ (`Rust`), versus $I_{\text{EGCD}}/M \approx 33.1\text{–}33.4$ in `CPython`. Consequently, variable-base $w$-NAF ($w=4$, $I=3$) matches plain Jacobian (`76.65` vs `77.55 us` in `C++20`; `82.70` vs `83.30 us` in `Rust`), while $w = 2$ minimizes total latency (`69.55 us` / `78.30 us`) and `secp256k1 GLV + w-NAF` leads overall (`56.80 us` / `57.70 us`, decomposition overhead `0.09%–0.11%`).
- **Complete Constant-Time Ladders:** `Curve25519` $x$-only ladder (`58.50 us` `C++20`, `61.05 us` `Rust`) outperforms `secp256k1` complete `RCB` ladder (`201.50 us` `C++20`, `178.15 us` `Rust`) by **2.92–3.44×**; `Ed25519` complete ladder measures `101.60 us` (`C++20`) and `104.05 us` (`Rust`), and `NIST P-256 RCB` ladder (`a = -3`) measures `176.40 us` (`C++20`) and `187.15 us` (`Rust`).
- **Fixed-Base `Comb` & Double-Scalar Verification:** `Lim–Lee Comb` ($w = 4..8$, `T_online = 18.70–32.30 us`) breaks even at just **$q^* = 2\text{–}3$** queries ($w = 4..6$) and $q^* = 3\text{–}5$ queries ($w = 8$). Straus $w$-NAF (`89.60 us` / `93.40 us`) accelerates full `ECDSA Verify` by **1.77–1.78×** (`167.90 -> 94.70 us` in `C++20`; `176.20 -> 99.10 us` in `Rust`).
- **Montgomery Batch Inversion (`m = 1..128`):** Per-element inversion cost drops from `6.94 us` / `6.13 us` (`m = 1`) to `0.12 us` / `0.11 us` (`m = 128`), achieving **55.28×** (`C++20`) and **54.97×** (`Rust`) speedups.
- **`dudect` Welch $t$-Test:** Branchless `curve25519_ladder`, `ed25519_ladder`, and `secp256k1_rcb_ladder` pass with $|t_{\text{trim95}}| \le 1.50$ (`C++20`) and $|t_{\text{trim95}}| \le 3.25$ (`Rust`), below the `4.5` threshold, whereas variable-time Jacobian leaks strongly across all three stands ($t_{\text{trim95}} \le -87.25$).

<p align="center">
  <img src="figures_v3/fig5_varbase_timing.png" width="75%" alt="Variable-base scalar multiplication timings across C++20, Rust, and CPython"><br>
  <img src="figures_v3/fig11_hamming_welch.png" width="75%" alt="Hamming weight correlation and dudect Welch t-test across backends">
</p>
