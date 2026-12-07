#!/usr/bin/env python3
"""
Phase 1 Statistical Analysis & Kazakh Visualization Suite (draft_v3):
Reads C++20, pure Rust, and CPython benchmark/verification CSVs from results_v3/,
verifies cross-backend parity, computes summary statistics and paired bootstrap
95% confidence intervals across all 3 backends, calibrates the additive cost
model C_m, computes Comb break-even q*, analyzes Hamming-weight & Welch t-test
side-channel results, writes report_v3.txt, summary_v3.json, manifest_v3.json,
and generates 7 Kazakh-labeled 200-dpi PNG figures in figures_v3/.
"""

import argparse
import csv
import hashlib
import json
import math
import os
import platform
import random
import statistics
import subprocess
from collections import defaultdict
from datetime import datetime, timezone
from pathlib import Path

import cryptography
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt


plt.rcParams.update({
    "font.family": "DejaVu Sans",
    "font.size": 9.8,
    "axes.titlesize": 11.0,
    "axes.titleweight": "bold",
    "axes.labelsize": 9.8,
    "xtick.labelsize": 8.6,
    "ytick.labelsize": 8.8,
    "legend.fontsize": 8.2,
    "figure.titlesize": 11.8,
    "axes.grid": True,
    "grid.alpha": 0.28,
    "grid.linestyle": "--",
    "axes.spines.top": False,
    "axes.spines.right": False,
})


def load_csv(path: Path):
    with open(path, newline="", encoding="utf-8") as fp:
        return list(csv.DictReader(fp))


def quantiles_inclusive(vals):
    if not vals:
        return {
            "n": 0, "min": 0.0, "q1": 0.0, "median": 0.0,
            "q3": 0.0, "iqr": 0.0, "max": 0.0, "mean": 0.0, "sd": 0.0,
        }
    s = sorted(vals)
    if len(s) >= 2:
        q1, med, q3 = statistics.quantiles(s, n=4, method="inclusive")
        sd = statistics.stdev(s)
    else:
        q1 = med = q3 = s[0]
        sd = 0.0
    return {
        "n": len(s),
        "min": s[0],
        "q1": q1,
        "median": med,
        "q3": q3,
        "iqr": q3 - q1,
        "max": s[-1],
        "mean": statistics.fmean(s),
        "sd": sd,
    }


def per_input_medians(rows, key_col, key_val, val_col="time_ns", scale=1.0):
    by_inp = defaultdict(list)
    for r in rows:
        if r[key_col] == key_val:
            by_inp[int(r["input_id"])].append(float(r[val_col]) * scale)
    return {iid: statistics.median(vs) for iid, vs in sorted(by_inp.items())}


def paired_ratio_ci(a_by_id, b_by_id, seed=20260418, n_boot=2000):
    """Median and 95% bootstrap CI of paired ratios T_A / T_B (>1 means B faster)."""
    common = sorted(set(a_by_id.keys()) & set(b_by_id.keys()))
    ratios = [a_by_id[i] / b_by_id[i] for i in common if b_by_id[i] > 0]
    if not ratios:
        return {"n_pairs": 0, "median_ratio": 0.0, "ci_low": 0.0, "ci_high": 0.0}
    med = statistics.median(ratios)
    rng = random.Random(seed)
    n = len(ratios)
    boots = sorted(
        statistics.median(ratios[rng.randrange(n)] for _ in range(n))
        for _ in range(n_boot)
    )
    return {
        "n_pairs": n,
        "median_ratio": med,
        "ci_low": boots[int(0.025 * (n_boot - 1))],
        "ci_high": boots[int(0.975 * (n_boot - 1))],
    }


def get_cpu_name():
    try:
        if platform.system() == "Windows":
            import winreg
            key = winreg.OpenKey(
                winreg.HKEY_LOCAL_MACHINE,
                r"HARDWARE\DESCRIPTION\System\CentralProcessor\0",
            )
            val, _ = winreg.QueryValueEx(key, "ProcessorNameString")
            return val.strip()
    except Exception:
        pass
    return platform.processor() or "Unknown CPU"


def run_version_cmd(candidates):
    for exe in candidates:
        try:
            res = subprocess.run([exe, "--version"], capture_output=True, text=True, check=False)
            if res.returncode == 0 and res.stdout.strip():
                return res.stdout.splitlines()[0].strip()
        except Exception:
            pass
    return None


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as fp:
        while True:
            chunk = fp.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def pearson_and_slope(xs, ys):
    mx = statistics.fmean(xs)
    my = statistics.fmean(ys)
    dx = [x - mx for x in xs]
    dy = [y - my for y in ys]
    sxx = sum(a * a for a in dx)
    syy = sum(b * b for b in dy)
    sxy = sum(a * b for a, b in zip(dx, dy))
    r = sxy / math.sqrt(sxx * syy) if sxx > 0 and syy > 0 else 0.0
    slope = sxy / sxx if sxx > 0 else 0.0
    return r, slope


def summarize_fops(rows):
    res = defaultdict(dict)
    grouped = defaultdict(list)
    for r in rows:
        grouped[(r["curve"], r["op"])].append(float(r["time_ns_per_op"]))
    for (c, op), vs in sorted(grouped.items()):
        res[c][op] = quantiles_inclusive(vs)
    for c, ops in res.items():
        if "M" in ops and ops["M"]["median"] > 0:
            if "I_fermat" in ops:
                ops["ratio_I_fermat_over_M"] = ops["I_fermat"]["median"] / ops["M"]["median"]
            if "I_egcd" in ops:
                ops["ratio_I_egcd_over_M"] = ops["I_egcd"]["median"] / ops["M"]["median"]
    return dict(res)


def summarize_timings(rows, order):
    stats = {}
    inp_meds = {}
    for m in order:
        vals_us = [float(r["time_ns"]) / 1000.0 for r in rows if r["method"] == m]
        if vals_us:
            stats[m] = quantiles_inclusive(vals_us)
            inp_meds[m] = per_input_medians(rows, "method", m, scale=1.0 / 1000.0)
    return stats, inp_meds


def analyze_counts_and_model(cnt_rows, fops_summary, var_stats, inv_op_name):
    by_m = defaultdict(lambda: defaultdict(list))
    for r in cnt_rows:
        m = r["method"]
        for c in ("M", "S", "I", "A", "C", "CSWAP"):
            by_m[m][c].append(float(r[c]))
    out = {}
    for m, cols in sorted(by_m.items()):
        med_ops = {c: statistics.median(vs) for c, vs in cols.items()}
        if m.startswith("p256"):
            cname = "p256"
        elif m.startswith("curve25519") or m.startswith("ed25519"):
            cname = "curve25519"
        else:
            cname = "secp256k1"
        f = fops_summary[cname]
        t_I = f["I_fermat"]["median"] if m == "curve25519_ladder" else f[inv_op_name]["median"]
        cm_us = (
            med_ops["M"] * f["M"]["median"]
            + med_ops["S"] * f["S"]["median"]
            + med_ops["I"] * t_I
            + med_ops["A"] * f["A"]["median"]
            + med_ops["C"] * f["C"]["median"]
        ) / 1000.0
        entry = {"ops_median": med_ops, "cost_model_us": cm_us}
        if m in var_stats:
            t_actual = var_stats[m]["median"]
            entry["actual_median_us"] = t_actual
            entry["overhead_pct"] = ((t_actual - cm_us) / t_actual * 100.0) if t_actual > 0 else 0.0
            entry["model_ratio"] = (t_actual / cm_us) if cm_us > 0 else 0.0
        out[m] = entry
    return out


def analyze_comb(comb_rows, ref_wnaf_us, ref_glv_us, include_wnaf=True):
    res = {"comb": {}, "wnaf_table": {}}
    ws = (4, 5, 6, 8) if include_wnaf else (4, 5, 6)
    for cw in ws:
        tbl_us = [float(r["time_ns"]) / 1000.0 for r in comb_rows if r["method"] == "comb" and int(r["w"]) == cw and r["phase"] == "table"]
        on_us = [float(r["time_ns"]) / 1000.0 for r in comb_rows if r["method"] == "comb" and int(r["w"]) == cw and r["phase"] == "online"]
        if not tbl_us or not on_us:
            continue
        st_tbl = quantiles_inclusive(tbl_us)
        st_on = quantiles_inclusive(on_us)
        t_tbl = st_tbl["median"]
        t_on = st_on["median"]
        res["comb"][str(cw)] = {
            "table_us": st_tbl,
            "online_us": st_on,
            "points": (1 << cw) - 1,
            "mem_kb": ((1 << cw) * 65) / 1024.0,
            "q_star_vs_wnaf": math.ceil(t_tbl / (ref_wnaf_us - t_on)) if ref_wnaf_us > t_on else None,
            "q_star_vs_glv": math.ceil(t_tbl / (ref_glv_us - t_on)) if ref_glv_us > t_on else None,
            "speedup_online_vs_wnaf": ref_wnaf_us / t_on if t_on > 0 else 0.0,
            "speedup_online_vs_glv": ref_glv_us / t_on if t_on > 0 else 0.0,
        }
    if include_wnaf:
        for ww in (2, 3, 4, 5, 6):
            tbl_us = [float(r["time_ns"]) / 1000.0 for r in comb_rows if r["method"] == "wnaf" and int(r["w"]) == ww and r["phase"] == "table"]
            if tbl_us:
                res["wnaf_table"][str(ww)] = quantiles_inclusive(tbl_us)
    return res


def analyze_native_suite(prefix: str, out_dir: Path, method_order, seed: int):
    fops = summarize_fops(load_csv(out_dir / f"{prefix}_field_ops.csv"))
    var_stats, var_inp = summarize_timings(load_csv(out_dir / f"{prefix}_timings.csv"), method_order)
    counts = load_csv(out_dir / f"{prefix}_counts.csv")
    counts_model = analyze_counts_and_model(counts, fops, var_stats, "I_fermat")

    pairs_spec = [
        ("secp_affine_vs_jacobian", "secp256k1_affine", "secp256k1_jacobian"),
        ("secp_affine_vs_wnaf", "secp256k1_affine", "secp256k1_wnaf"),
        ("secp_affine_vs_glv_wnaf", "secp256k1_affine", "secp256k1_glv_wnaf"),
        ("secp_jacobian_vs_wnaf", "secp256k1_jacobian", "secp256k1_wnaf"),
        ("secp_wnaf_vs_glv_wnaf", "secp256k1_wnaf", "secp256k1_glv_wnaf"),
        ("secp_jacobian_vs_glv_wnaf", "secp256k1_jacobian", "secp256k1_glv_wnaf"),
        ("secp_rcb_ladder_vs_jacobian", "secp256k1_rcb_ladder", "secp256k1_jacobian"),
        ("secp_rcb_ladder_vs_rcb_binary", "secp256k1_rcb_ladder", "secp256k1_rcb_binary"),
        ("p256_jacobian_vs_wnaf", "p256_jacobian", "p256_wnaf"),
        ("p256_rcb_ladder_vs_jacobian", "p256_rcb_ladder", "p256_jacobian"),
        ("p256_jacobian_vs_secp_jacobian", "secp256k1_jacobian", "p256_jacobian"),
        ("ed25519_complete_vs_wnaf", "ed25519_complete", "ed25519_wnaf"),
        ("ed25519_ladder_vs_curve25519_ladder", "ed25519_ladder", "curve25519_ladder"),
        ("secp_rcb_ladder_vs_curve25519_ladder", "secp256k1_rcb_ladder", "curve25519_ladder"),
    ]
    speedups = {name: paired_ratio_ci(var_inp[a], var_inp[b], seed=seed) for name, a, b in pairs_spec}

    glv_ns = [float(r["time_ns"]) for r in load_csv(out_dir / f"{prefix}_glv_decomp.csv")]
    glv_st = quantiles_inclusive(glv_ns)
    glv_us = glv_st["median"] / 1000.0
    glv_tot = var_stats["secp256k1_glv_wnaf"]["median"]
    glv_info = {
        "ns": glv_st,
        "median_us": glv_us,
        "share_of_glv_wnaf_pct": (glv_us / glv_tot * 100.0) if glv_tot > 0 else 0.0,
    }

    comb = analyze_comb(
        load_csv(out_dir / f"{prefix}_comb.csv"),
        var_stats["secp256k1_wnaf"]["median"],
        var_stats["secp256k1_glv_wnaf"]["median"],
        True,
    )

    dbl_rows = load_csv(out_dir / f"{prefix}_double_scalar.csv")
    dbl_stats, dbl_inp = {}, {}
    for curve, m in [
        ("secp256k1", "separate_jac"), ("secp256k1", "separate_wnaf"),
        ("secp256k1", "shamir_basic"), ("secp256k1", "straus_wnaf"),
        ("p256", "separate_wnaf"), ("p256", "straus_wnaf"),
    ]:
        key = f"{curve}_{m}"
        vals_us = [float(r["time_ns"]) / 1000.0 for r in dbl_rows if r["curve"] == curve and r["method"] == m]
        dbl_stats[key] = quantiles_inclusive(vals_us)
        by_i = defaultdict(list)
        for r in dbl_rows:
            if r["curve"] == curve and r["method"] == m:
                by_i[int(r["input_id"])].append(float(r["time_ns"]) / 1000.0)
        dbl_inp[key] = {k: statistics.median(v) for k, v in sorted(by_i.items())}
    dbl_speedups = {
        "secp_sep_jac_vs_straus_wnaf": paired_ratio_ci(dbl_inp["secp256k1_separate_jac"], dbl_inp["secp256k1_straus_wnaf"], seed),
        "secp_sep_wnaf_vs_straus_wnaf": paired_ratio_ci(dbl_inp["secp256k1_separate_wnaf"], dbl_inp["secp256k1_straus_wnaf"], seed),
        "secp_shamir_basic_vs_straus_wnaf": paired_ratio_ci(dbl_inp["secp256k1_shamir_basic"], dbl_inp["secp256k1_straus_wnaf"], seed),
        "p256_sep_wnaf_vs_straus_wnaf": paired_ratio_ci(dbl_inp["p256_separate_wnaf"], dbl_inp["p256_straus_wnaf"], seed),
    }

    proto_order = [
        "ecdh_x25519", "ecdh_secp256k1",
        "ecdsa_sign_secp256k1", "ecdsa_verify_secp256k1_naive", "ecdsa_verify_secp256k1_straus",
        "ecdsa_sign_p256", "ecdsa_verify_p256_straus",
        "eddsa_sign_ed25519", "eddsa_verify_ed25519",
    ]
    proto_rows = load_csv(out_dir / f"{prefix}_protocols.csv")
    proto_stats, proto_inp = {}, {}
    for p in proto_order:
        vals_us = [float(r["time_ns"]) / 1000.0 for r in proto_rows if r["protocol"] == p]
        proto_stats[p] = quantiles_inclusive(vals_us)
        proto_inp[p] = per_input_medians(proto_rows, "protocol", p, scale=1.0 / 1000.0)
    proto_speedups = {
        "secp_ecdsa_verify_naive_vs_straus": paired_ratio_ci(proto_inp["ecdsa_verify_secp256k1_naive"], proto_inp["ecdsa_verify_secp256k1_straus"], seed),
        "ecdh_secp_vs_x25519": paired_ratio_ci(proto_inp["ecdh_secp256k1"], proto_inp["ecdh_x25519"], seed),
    }

    win_rows = load_csv(out_dir / f"{prefix}_windows.csv")
    win_stats = {"full": {}, "online": {}}
    for mode in ("full", "online"):
        for w in (2, 3, 4, 5, 6):
            vals_us = [float(r["time_ns"]) / 1000.0 for r in win_rows if r["mode"] == mode and int(r["w"]) == w]
            win_stats[mode][str(w)] = quantiles_inclusive(vals_us)

    batch_rows = load_csv(out_dir / f"{prefix}_batch.csv")
    batch_stats = {}
    for m in (1, 2, 4, 8, 16, 32, 64, 128):
        si = quantiles_inclusive([float(r["time_ns"]) / 1000.0 for r in batch_rows if int(r["m"]) == m and r["mode"] == "individual"])
        sb = quantiles_inclusive([float(r["time_ns"]) / 1000.0 for r in batch_rows if int(r["m"]) == m and r["mode"] == "batch"])
        batch_stats[str(m)] = {
            "individual_us": si,
            "batch_us": sb,
            "per_elem_indiv_us": si["median"] / m,
            "per_elem_batch_us": sb["median"] / m,
            "speedup": si["median"] / sb["median"] if sb["median"] > 0 else 0.0,
        }

    hw_rows = load_csv(out_dir / f"{prefix}_hamming.csv")
    hws = [2, 32, 64, 128, 192, 255]
    hw_res = {}
    for m in ("jacobian", "rcb_ladder", "curve25519_ladder"):
        per_w, xs, ys = {}, [], []
        for hw in hws:
            vs = [float(r["time_ns"]) / 1000.0 for r in hw_rows if r["method"] == m and int(r["hw"]) == hw]
            per_w[str(hw)] = quantiles_inclusive(vs)
            xs.append(float(hw))
            ys.append(per_w[str(hw)]["median"])
        r_corr, slope = pearson_and_slope(xs, ys)
        hw_res[m] = {
            "weights_us": per_w,
            "ratio_255_over_2": per_w["255"]["median"] / per_w["2"]["median"] if per_w["2"]["median"] > 0 else 0.0,
            "pearson_r": r_corr,
            "slope_us_per_bit": slope,
        }

    welch_rows = load_csv(out_dir / f"{prefix}_welch.csv")
    welch_map = {}
    for r in welch_rows:
        welch_map.setdefault(r["method"], []).append({
            "n": int(r["checkpoint_n"]),
            "t_raw": float(r["t_raw"]),
            "t_trimmed95": float(r["t_trimmed95"]),
            "mean0_cyc": float(r["mean0_cyc"]),
            "mean1_cyc": float(r["mean1_cyc"]),
            "max_abs_t_raw": float(r["max_abs_t_raw"]),
        })

    return {
        "field_ops": fops,
        "var_stats": var_stats,
        "var_inp": var_inp,
        "counts_rows": counts,
        "counts_model": counts_model,
        "speedups": speedups,
        "glv_decomp": glv_info,
        "comb": comb,
        "double_scalar": dbl_stats,
        "double_scalar_speedups": dbl_speedups,
        "protocols": proto_stats,
        "protocol_speedups": proto_speedups,
        "windows": win_stats,
        "batch_inv": batch_stats,
        "hamming": hw_res,
        "welch": welch_map,
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--out", "--results", dest="out", default=r"c:\Users\kkenz\Desktop\thesis\draft_v3\results_v3")
    parser.add_argument("--figs", "--figures", dest="figs", default=r"c:\Users\kkenz\Desktop\thesis\draft_v3\figures_v3")
    parser.add_argument("--seed", type=int, default=20260418)
    args = parser.parse_args()

    out_dir = Path(args.out)
    fig_dir = Path(args.figs)
    fig_dir.mkdir(parents=True, exist_ok=True)
    base_dir = out_dir.parent

    tests_cpp = load_csv(out_dir / "tests_cpp.csv")
    tests_rust = load_csv(out_dir / "tests_rust.csv")
    tests_oss = load_csv(out_dir / "tests_openssl_cross.csv")

    cpp_total = sum(int(r["count"]) for r in tests_cpp)
    rust_total = sum(int(r["count"]) for r in tests_rust)
    oss_total = sum(int(r["count"]) for r in tests_oss)
    cpp_ok = all(r["status"] == "Сәйкес" for r in tests_cpp)
    rust_ok = all(r["status"] == "Сәйкес" for r in tests_rust)
    oss_failed = sum(int(r["failed"]) for r in tests_oss)

    cpp_dump = (out_dir / "cpp_verify_dump.csv").read_text(encoding="utf-8").splitlines()
    rust_dump = (out_dir / "rust_verify_dump.csv").read_text(encoding="utf-8").splitlines()
    dump_diffs = sum(1 for a, b in zip(cpp_dump, rust_dump) if a != b) + abs(len(cpp_dump) - len(rust_dump))

    native_method_order = [
        "secp256k1_affine", "secp256k1_jacobian", "secp256k1_wnaf", "secp256k1_glv_wnaf",
        "secp256k1_rcb_binary", "secp256k1_rcb_ladder",
        "p256_jacobian", "p256_wnaf", "p256_rcb_binary", "p256_rcb_ladder",
        "curve25519_ladder",
        "ed25519_complete", "ed25519_wnaf", "ed25519_ladder",
    ]
    py_method_order = native_method_order[:6] + [
        "secp256k1_comb_w4_online", "secp256k1_comb_w6_online", "secp256k1_double_straus_wnaf",
    ] + native_method_order[6:]

    cpp_suite = analyze_native_suite("cpp", out_dir, native_method_order, args.seed)
    rust_suite = analyze_native_suite("rust", out_dir, native_method_order, args.seed)

    cnt_diffs = sum(
        1 for a, b in zip(cpp_suite["counts_rows"], rust_suite["counts_rows"]) if a != b
    ) + abs(len(cpp_suite["counts_rows"]) - len(rust_suite["counts_rows"]))

    if not cpp_ok or not rust_ok or oss_failed != 0 or dump_diffs != 0 or cnt_diffs != 0:
        raise RuntimeError(
            f"Verification/parity failure! cpp_ok={cpp_ok}, rust_ok={rust_ok}, "
            f"oss_failed={oss_failed}, dump_diffs={dump_diffs}, cnt_diffs={cnt_diffs}"
        )

    py_fops = summarize_fops(load_csv(out_dir / "py_field_ops.csv"))
    py_var_stats, py_var_inp = summarize_timings(load_csv(out_dir / "py_timings.csv"), py_method_order)
    py_counts = load_csv(out_dir / "py_counts.csv")
    py_counts_model = analyze_counts_and_model(py_counts, py_fops, py_var_stats, "I_egcd")
    py_comb = analyze_comb(
        load_csv(out_dir / "py_comb.csv"),
        py_var_stats["secp256k1_wnaf"]["median"],
        py_var_stats["secp256k1_glv_wnaf"]["median"],
        False,
    )
    py_welch = {}
    for r in load_csv(out_dir / "py_welch.csv"):
        py_welch.setdefault(r["method"], []).append({
            "n": int(r["checkpoint_n"]),
            "t_raw": float(r["t_raw"]),
            "t_trimmed95": float(r["t_trimmed95"]),
            "mean0_ns": float(r["mean0_ns"]),
            "mean1_ns": float(r["mean1_ns"]),
            "max_abs_t_raw": float(r["max_abs_t_raw"]),
        })

    ratio_rust_over_cpp = {
        m: paired_ratio_ci(rust_suite["var_inp"][m], cpp_suite["var_inp"][m], seed=args.seed)
        for m in native_method_order
    }
    ratio_py_over_cpp = {
        m: paired_ratio_ci(py_var_inp[m], cpp_suite["var_inp"][m], seed=args.seed)
        for m in native_method_order if m in py_var_inp
    }
    ratio_py_over_rust = {
        m: paired_ratio_ci(py_var_inp[m], rust_suite["var_inp"][m], seed=args.seed)
        for m in native_method_order if m in py_var_inp
    }

    home_cargo = str(Path.home() / ".cargo" / "bin" / "rustc.exe")
    gpp_ver = run_version_cmd([
        "g++",
        r"C:\Users\kkenz\AppData\Local\Microsoft\WinGet\Packages\BrechtSanders.WinLibs.POSIX.UCRT_Microsoft.Winget.Source_8wekyb3d8bbwe\mingw64\bin\g++.exe",
    ]) or "g++ (MinGW-W64 UCRT)"
    rustc_ver = run_version_cmd(["rustc", home_cargo]) or "rustc"

    summary = {
        "metadata": {
            "generated_at": datetime.now(timezone.utc).isoformat(),
            "seed": args.seed,
            "os": platform.platform(),
            "cpu": get_cpu_name(),
            "cpp_compiler": gpp_ver,
            "cpp_flags": "-O3 -march=native -mno-avx -mno-avx2 -std=c++20 -static",
            "rust_compiler": rustc_ver,
            "rust_flags": "opt-level=3, lto=thin, codegen-units=1, panic=abort (target=x86_64-pc-windows-gnu)",
            "python_version": platform.python_version(),
            "cryptography_version": cryptography.__version__,
            "matplotlib_version": matplotlib.__version__,
        },
        "tests": {
            "cpp_groups": tests_cpp,
            "cpp_total": cpp_total,
            "cpp_all_passed": cpp_ok,
            "rust_groups": tests_rust,
            "rust_total": rust_total,
            "rust_all_passed": rust_ok,
            "openssl_groups": tests_oss,
            "openssl_total": oss_total,
            "openssl_failed": oss_failed,
            "cpp_rust_dump_rows": len(cpp_dump) - 1,
            "cpp_rust_dump_diffs": dump_diffs,
            "cpp_rust_counts_rows": len(cpp_suite["counts_rows"]),
            "cpp_rust_counts_diffs": cnt_diffs,
            "grand_total_checks": cpp_total + rust_total + oss_total,
        },
        "field_ops_cpp": cpp_suite["field_ops"],
        "field_ops_rust": rust_suite["field_ops"],
        "field_ops_py": py_fops,
        "varbase_cpp_us": cpp_suite["var_stats"],
        "varbase_rust_us": rust_suite["var_stats"],
        "varbase_py_us": py_var_stats,
        "paired_speedups_cpp": cpp_suite["speedups"],
        "paired_speedups_rust": rust_suite["speedups"],
        "backend_ratio_rust_over_cpp": ratio_rust_over_cpp,
        "backend_ratio_py_over_cpp": ratio_py_over_cpp,
        "backend_ratio_py_over_rust": ratio_py_over_rust,
        "counts_and_model_cpp": cpp_suite["counts_model"],
        "counts_and_model_rust": rust_suite["counts_model"],
        "counts_and_model_py": py_counts_model,
        "glv_decomp_cpp": cpp_suite["glv_decomp"],
        "glv_decomp_rust": rust_suite["glv_decomp"],
        "comb_cpp": cpp_suite["comb"],
        "comb_rust": rust_suite["comb"],
        "comb_py": py_comb,
        "double_scalar_cpp_us": cpp_suite["double_scalar"],
        "double_scalar_rust_us": rust_suite["double_scalar"],
        "double_scalar_speedups": cpp_suite["double_scalar_speedups"],
        "double_scalar_speedups_rust": rust_suite["double_scalar_speedups"],
        "protocols_cpp_us": cpp_suite["protocols"],
        "protocols_rust_us": rust_suite["protocols"],
        "protocol_speedups": cpp_suite["protocol_speedups"],
        "protocol_speedups_rust": rust_suite["protocol_speedups"],
        "windows_cpp_us": cpp_suite["windows"],
        "windows_rust_us": rust_suite["windows"],
        "batch_inv_cpp": cpp_suite["batch_inv"],
        "batch_inv_rust": rust_suite["batch_inv"],
        "hamming_cpp": cpp_suite["hamming"],
        "hamming_rust": rust_suite["hamming"],
        "welch": {
            "cpp": cpp_suite["welch"],
            "rust": rust_suite["welch"],
            "py": py_welch,
        },
    }

    # ========================================================================
    # Write report_v3.txt
    # ========================================================================
    lines = [
        "=" * 102,
        "ECC EXPERIMENT SUITE V3 (C++20 + PURE RUST + CPYTHON + OPENSSL/RFC CROSS-VERIFICATION)",
        "=" * 102,
    ]
    for k, v in summary["metadata"].items():
        lines.append(f"{k:22s}: {v}")
    lines.append("")
    lines.append("--- 1. UNIT, RFC & OPENSSL CROSS-VERIFICATION ---")
    for g in tests_cpp:
        lines.append(f"  [C++20] {g['group']:60s} : {g['count']:>5s} ({g['status']})")
    for g in tests_rust:
        lines.append(f"  [Rust ] {g['group']:60s} : {g['count']:>5s} ({g['status']})")
    for g in tests_oss:
        lines.append(f"  [Cross] {g['group']:60s} : {g['passed']}/{g['count']} failed={g['failed']} ({g['status']})")
    lines.append(
        f"  C++20 vs Rust dumpParity: {len(cpp_dump)-1} rows, diffs={dump_diffs} | "
        f"opCounts: {len(cpp_suite['counts_rows'])} rows, diffs={cnt_diffs}"
    )
    lines.append(f"  GRAND TOTAL VERIFIED CHECKS: {summary['tests']['grand_total_checks']} (FAILURES = 0)")
    lines.append("")

    lines.append("--- 2. FIELD OPERATION MICROBENCHMARK (ns/op, median) ---")
    for lbl, fd in [
        ("C++20 Montgomery", cpp_suite["field_ops"]),
        ("Rust  Montgomery", rust_suite["field_ops"]),
        ("CPython % p", py_fops),
    ]:
        lines.append(f"  [{lbl}]")
        for c in ("secp256k1", "p256", "curve25519"):
            ops = fd[c]
            lines.append(
                f"    {c:10s}: M={ops['M']['median']:7.2f} | S={ops['S']['median']:7.2f} | "
                f"A={ops['A']['median']:6.2f} | C={ops['C']['median']:6.2f} | "
                f"I_ferm={ops['I_fermat']['median']:9.1f} | I_egcd={ops['I_egcd']['median']:9.1f} | "
                f"I_ferm/M={ops.get('ratio_I_fermat_over_M',0):6.1f} | I_egcd/M={ops.get('ratio_I_egcd_over_M',0):6.1f}"
            )
    lines.append("")

    lines.append("--- 3. VARIABLE-BASE SCALAR MULTIPLICATION (C++20 vs Rust vs CPython) ---")
    lines.append(
        f"  {'Method':24s} | {'C++20(us)':>9s} {'Rust(us)':>9s} {'Rust/C++':>14s} | "
        f"{'Py(us)':>10s} | {'Py/C++(95%CI)':>18s} | {'Py/Rust(95%CI)':>18s}"
    )
    lines.append("  " + "-" * 114)
    for m in native_method_order:
        cm = cpp_suite["var_stats"][m]["median"]
        rm = rust_suite["var_stats"][m]["median"]
        rc = ratio_rust_over_cpp[m]
        pm = py_var_stats.get(m, {}).get("median")
        pc = ratio_py_over_cpp.get(m)
        pr = ratio_py_over_rust.get(m)
        pm_s = f"{pm:10.1f}" if pm is not None else "       N/A"
        pc_s = f"{pc['median_ratio']:5.1f}x [{pc['ci_low']:.1f}..{pc['ci_high']:.1f}]" if pc else "N/A"
        pr_s = f"{pr['median_ratio']:5.1f}x [{pr['ci_low']:.1f}..{pr['ci_high']:.1f}]" if pr else "N/A"
        rc_s = f"{rc['median_ratio']:.2f}x[{rc['ci_low']:.2f}..{rc['ci_high']:.2f}]"
        lines.append(f"  {m:24s} | {cm:9.2f} {rm:9.2f} {rc_s:>14s} | {pm_s} | {pc_s:>18s} | {pr_s:>18s}")
    lines.append("")

    lines.append("--- 4. PAIRED ALGORITHMIC SPEEDUPS (C++20 & Rust, 95% CI, n=32) ---")
    for k in cpp_suite["speedups"]:
        sc = cpp_suite["speedups"][k]
        sr = rust_suite["speedups"][k]
        lines.append(
            f"  {k:36s}: C++={sc['median_ratio']:6.2f}x [{sc['ci_low']:.2f}..{sc['ci_high']:.2f}] | "
            f"Rust={sr['median_ratio']:6.2f}x [{sr['ci_low']:.2f}..{sr['ci_high']:.2f}]"
        )
    lines.append("")

    lines.append("--- 5. OPERATION COUNTS & CALIBRATED COST MODEL Cm (C++20 vs Rust) ---")
    lines.append(
        f"  {'Method':24s} | {'M':>6s} {'S':>5s} {'I':>3s} {'A':>6s} {'C':>5s} | "
        f"{'C++ Cm':>8s} {'C++ T':>8s} {'Ov%':>6s} | {'Rust Cm':>8s} {'Rust T':>8s} {'Ov%':>6s}"
    )
    for m in sorted(cpp_suite["counts_model"].keys()):
        dc = cpp_suite["counts_model"][m]
        dr = rust_suite["counts_model"][m]
        op = dc["ops_median"]
        lines.append(
            f"  {m:24s} | {int(op['M']):6d} {int(op['S']):5d} {int(op['I']):3d} {int(op['A']):6d} {int(op['C']):5d} | "
            f"{dc['cost_model_us']:8.2f} {dc.get('actual_median_us',0):8.2f} {dc.get('overhead_pct',0):5.1f}% | "
            f"{dr['cost_model_us']:8.2f} {dr.get('actual_median_us',0):8.2f} {dr.get('overhead_pct',0):5.1f}%"
        )
    lines.append("")

    lines.append("--- 6. GLV DECOMPOSITION SEPARATE COST ---")
    lines.append(
        f"  C++20: {cpp_suite['glv_decomp']['ns']['median']:.1f} ns ({cpp_suite['glv_decomp']['median_us']:.3f} us, "
        f"{cpp_suite['glv_decomp']['share_of_glv_wnaf_pct']:.2f}% of glv_wnaf) | "
        f"Rust: {rust_suite['glv_decomp']['ns']['median']:.1f} ns ({rust_suite['glv_decomp']['median_us']:.3f} us, "
        f"{rust_suite['glv_decomp']['share_of_glv_wnaf_pct']:.2f}% of glv_wnaf)"
    )
    lines.append("")

    lines.append("--- 7. FIXED-BASE COMB BREAK-EVEN ANALYSIS (C++20 vs Rust) ---")
    for cw in ("4", "5", "6", "8"):
        cc = cpp_suite["comb"]["comb"][cw]
        cr = rust_suite["comb"]["comb"][cw]
        lines.append(
            f"  Comb w={cw} ({cc['points']} pts, {cc['mem_kb']:.2f} KB): "
            f"C++ tbl={cc['table_us']['median']:7.1f}, onl={cc['online_us']['median']:6.2f} (q*={cc['q_star_vs_wnaf']}/{cc['q_star_vs_glv']}) | "
            f"Rust tbl={cr['table_us']['median']:7.1f}, onl={cr['online_us']['median']:6.2f} (q*={cr['q_star_vs_wnaf']}/{cr['q_star_vs_glv']})"
        )
    lines.append("")

    lines.append("--- 8. DOUBLE-SCALAR & PROTOCOLS (C++20 vs Rust, us) ---")
    for k in cpp_suite["double_scalar"]:
        lines.append(
            f"  [Dbl] {k:28s}: C++={cpp_suite['double_scalar'][k]['median']:8.2f} us | "
            f"Rust={rust_suite['double_scalar'][k]['median']:8.2f} us"
        )
    for k in cpp_suite["double_scalar_speedups"]:
        sc = cpp_suite["double_scalar_speedups"][k]
        sr = rust_suite["double_scalar_speedups"][k]
        lines.append(f"        {k:34s}: C++={sc['median_ratio']:.2f}x | Rust={sr['median_ratio']:.2f}x")
    for p in cpp_suite["protocols"]:
        lines.append(
            f"  [Pro] {p:28s}: C++={cpp_suite['protocols'][p]['median']:8.2f} us | "
            f"Rust={rust_suite['protocols'][p]['median']:8.2f} us"
        )
    lines.append("")

    lines.append("--- 9. W-NAF WINDOWS (w=2..6) & BATCH INVERSION (m=1..128) (C++20 vs Rust, us) ---")
    for ws in ("2", "3", "4", "5", "6"):
        lines.append(
            f"  w={ws}: C++ full={cpp_suite['windows']['full'][ws]['median']:7.2f}, onl={cpp_suite['windows']['online'][ws]['median']:6.2f}, tbl={cpp_suite['comb']['wnaf_table'][ws]['median']:6.2f} | "
            f"Rust full={rust_suite['windows']['full'][ws]['median']:7.2f}, onl={rust_suite['windows']['online'][ws]['median']:6.2f}, tbl={rust_suite['comb']['wnaf_table'][ws]['median']:6.2f}"
        )
    for ms_k in ("1", "2", "4", "8", "16", "32", "64", "128"):
        bc = cpp_suite["batch_inv"][ms_k]
        br = rust_suite["batch_inv"][ms_k]
        lines.append(
            f"  m={int(ms_k):3d}: C++ {bc['per_elem_batch_us']:6.2f}/el ({bc['speedup']:5.2f}x) | "
            f"Rust {br['per_elem_batch_us']:6.2f}/el ({br['speedup']:5.2f}x)"
        )
    lines.append("")

    lines.append("--- 10. SIDE-CHANNEL: HAMMING WEIGHT & WELCH T-TEST ---")
    for m, hd in cpp_suite["hamming"].items():
        hr = rust_suite["hamming"][m]
        lines.append(
            f"  [HW] {m:18s}: C++ r={hd['pearson_r']:+.3f} (255/2={hd['ratio_255_over_2']:.4f}) | "
            f"Rust r={hr['pearson_r']:+.3f} (255/2={hr['ratio_255_over_2']:.4f})"
        )
    for lbl, wm in [("C++ ", cpp_suite["welch"]), ("Rust", rust_suite["welch"])]:
        for m, rows_w in wm.items():
            last = rows_w[-1]
            max_trim = max(abs(x["t_trimmed95"]) for x in rows_w)
            lines.append(
                f"  [{lbl} Welch n={last['n']}] {m:20s}: t_raw={last['t_raw']:8.3f}, "
                f"t_trim95={last['t_trimmed95']:8.3f}, max|t_raw|={last['max_abs_t_raw']:8.3f}, "
                f"max|t_trim95|={max_trim:8.3f}"
            )
    for m, rows_w in py_welch.items():
        last = rows_w[-1]
        lines.append(
            f"  [Py   Welch n={last['n']:3d}] {m:20s}: t_raw={last['t_raw']:8.3f}, "
            f"t_trim95={last['t_trimmed95']:8.3f}, max|t_raw|={last['max_abs_t_raw']:8.3f}"
        )

    (out_dir / "report_v3.txt").write_text("\n".join(lines) + "\n", encoding="utf-8")
    (out_dir / "summary_v3.json").write_text(json.dumps(summary, indent=2, ensure_ascii=False), encoding="utf-8")

    # ========================================================================
    # Generate 7 Kazakh-labeled 200-dpi PNG Figures (3-backend v3)
    # ========================================================================
    C_BLUE = "#1f77b4"
    C_NAVY = "#0b3c5d"
    C_TEAL = "#17a2b8"
    C_ORANGE = "#d95f02"
    C_RED = "#c0392b"
    C_GREEN = "#27ae60"
    C_PURPLE = "#8e44ad"
    C_GRAY = "#5d6d7e"

    # Fig 5: Variable-base scalar multiplication (C++20 vs Rust vs CPython, secp256k1)
    fig, (ax1, ax2) = plt.subplots(2, 1, figsize=(8.0, 7.2), dpi=200)
    secp_ms = ["secp256k1_affine", "secp256k1_rcb_ladder", "secp256k1_rcb_binary", "secp256k1_jacobian", "secp256k1_wnaf", "secp256k1_glv_wnaf"]
    secp_lbls = ["Аффиндік", "RCB сатысы\n(CT)", "RCB бинарлы", "Якоби\n(2M+5S)", "w-NAF\n(w=4)", "GLV+w-NAF\n(w=4)"]
    x5 = list(range(len(secp_ms)))
    w5 = 0.36
    c_meds = [cpp_suite["var_stats"][m]["median"] for m in secp_ms]
    r_meds = [rust_suite["var_stats"][m]["median"] for m in secp_ms]
    b1 = ax1.bar([i - w5 / 2 for i in x5], c_meds, width=w5, color=C_BLUE, edgecolor="black", linewidth=0.7, label="C++20 (Montgomery 4×64)")
    b2 = ax1.bar([i + w5 / 2 for i in x5], r_meds, width=w5, color=C_ORANGE, edgecolor="black", linewidth=0.7, label="Rust (Montgomery 4×64)")
    ax1.set_yscale("log")
    ax1.set_xticks(x5)
    ax1.set_xticklabels(secp_lbls, rotation=0, ha="center", fontsize=8.8)
    ax1.set_ylabel("Медиана уақыты, мкс (лог. шкала)")
    ax1.set_title("А) C++20 және Rust бағдарламалық стендтері (secp256k1, n=32×9)")
    ax1.legend(loc="upper right", fontsize=8.8)
    for rect, val in zip(b1, c_meds):
        ax1.text(rect.get_x() + rect.get_width() / 2, val * 1.12, f"{val:.0f}", ha="center", va="bottom", fontsize=8.4, color=C_NAVY)
    for rect, val in zip(b2, r_meds):
        ax1.text(rect.get_x() + rect.get_width() / 2, val * 1.12, f"{val:.0f}", ha="center", va="bottom", fontsize=8.4, color="#9a3e00")
    ax1.set_ylim(top=max(c_meds + r_meds) * 3.0)

    py_meds = [py_var_stats[m]["median"] / 1000.0 for m in secp_ms]
    b_py = ax2.bar(x5, py_meds, width=0.48, color=[C_RED, C_PURPLE, C_GRAY, C_BLUE, C_TEAL, C_GREEN], edgecolor="black", linewidth=0.7)
    ax2.set_yscale("log")
    ax2.set_xticks(x5)
    ax2.set_xticklabels(secp_lbls, rotation=0, ha="center", fontsize=8.8)
    ax2.set_ylabel("Медиана уақыты, мс (лог. шкала)")
    ax2.set_title("Б) CPython % p және CPython / (C++20, Rust) қатынастары")
    for rect, val, m in zip(b_py, py_meds, secp_ms):
        rc_ratio = ratio_py_over_cpp[m]["median_ratio"]
        rr_ratio = ratio_py_over_rust[m]["median_ratio"]
        ax2.text(
            rect.get_x() + rect.get_width() / 2, val * 1.15,
            f"{val:.2f} мс\n(/{rc_ratio:.1f}×; /{rr_ratio:.1f}×)",
            ha="center", va="bottom", fontsize=8.3,
        )
    ax2.set_ylim(top=max(py_meds) * 3.4)
    fig.tight_layout(h_pad=1.4)
    fig.savefig(fig_dir / "fig5_varbase_timing.png", dpi=200)
    plt.close(fig)

    # Fig 6: Cross-curve comparison + Cost Model Cm vs Actual T (C++20 vs Rust)
    fig, (ax1, ax2) = plt.subplots(2, 1, figsize=(8.0, 7.4), dpi=200)
    curves_cmp = [
        ("secp256k1\nGLV+wNAF", "secp256k1_glv_wnaf"),
        ("secp256k1\nw-NAF", "secp256k1_wnaf"),
        ("secp256k1\nЯкоби", "secp256k1_jacobian"),
        ("secp256k1\nRCB саты", "secp256k1_rcb_ladder"),
        ("P-256\nw-NAF", "p256_wnaf"),
        ("P-256\nЯкоби", "p256_jacobian"),
        ("P-256\nRCB саты", "p256_rcb_ladder"),
        ("Curve25519\nX25519 саты", "curve25519_ladder"),
        ("Ed25519\nw-NAF", "ed25519_wnaf"),
        ("Ed25519\nсаты", "ed25519_ladder"),
    ]
    x6 = list(range(len(curves_cmp)))
    w6 = 0.27
    t_cpp6 = [cpp_suite["var_stats"][m]["median"] for _, m in curves_cmp]
    t_rust6 = [rust_suite["var_stats"][m]["median"] for _, m in curves_cmp]
    cm_cpp6 = [cpp_suite["counts_model"][m]["cost_model_us"] for _, m in curves_cmp]
    ax1.bar([i - w6 for i in x6], t_cpp6, width=w6, color=C_BLUE, edgecolor="black", linewidth=0.5, label="C++20 нақты T")
    ax1.bar(x6, t_rust6, width=w6, color=C_ORANGE, edgecolor="black", linewidth=0.5, label="Rust нақты T")
    ax1.bar([i + w6 for i in x6], cm_cpp6, width=w6, color="#d5dbdb", edgecolor="black", hatch="//", linewidth=0.5, label="Өрістік модель C_m (C++20)")
    ax1.set_xticks(x6)
    ax1.set_xticklabels([l for l, _ in curves_cmp], rotation=20, ha="right", fontsize=8.5)
    ax1.set_ylabel("Медиана уақыты, мкс")
    ax1.set_title("А) 4 қисық бойынша C++20, Rust және модель C_m")
    ax1.set_ylim(0, max(t_cpp6 + t_rust6) * 1.38)
    ax1.legend(loc="upper left", fontsize=8.6)

    ct_labels = ["secp256k1\nRCB сатысы", "NIST P-256\nRCB сатысы", "Ed25519\n(2.9) сатысы", "Curve25519\nX25519 сатысы"]
    ct_methods = ["secp256k1_rcb_ladder", "p256_rcb_ladder", "ed25519_ladder", "curve25519_ladder"]
    y6 = list(range(len(ct_methods)))
    h6 = 0.35
    ct_c = [cpp_suite["var_stats"][m]["median"] for m in ct_methods]
    ct_r = [rust_suite["var_stats"][m]["median"] for m in ct_methods]
    bc_h = ax2.barh([y + h6 / 2 for y in y6], ct_c, height=h6, color=C_BLUE, edgecolor="black", linewidth=0.6, label="C++20")
    br_h = ax2.barh([y - h6 / 2 for y in y6], ct_r, height=h6, color=C_ORANGE, edgecolor="black", linewidth=0.6, label="Rust")
    ax2.set_yticks(y6)
    ax2.set_yticklabels(ct_labels, fontsize=8.8)
    ax2.set_xlabel("Медиана уақыты, мкс")
    ax2.set_title("Б) Тұрақты уақытты (CT) сатылар: C++20 vs Rust")
    ax2.legend(loc="upper right", fontsize=8.8)
    xmax = max(ct_c + ct_r)
    for bar, v in zip(bc_h, ct_c):
        ax2.text(v + xmax * 0.015, bar.get_y() + bar.get_height() / 2, f"{v:.1f} мкс", va="center", fontsize=8.6)
    for bar, v in zip(br_h, ct_r):
        ax2.text(v + xmax * 0.015, bar.get_y() + bar.get_height() / 2, f"{v:.1f} мкс", va="center", fontsize=8.6)
    ax2.set_xlim(0, xmax * 1.24)
    ax2.text(
        0.56, 0.50,
        f"GLV жіктеу уақыты:\nC++20: {cpp_suite['glv_decomp']['median_us']:.3f} мкс ({cpp_suite['glv_decomp']['share_of_glv_wnaf_pct']:.2f}%)\n"
        f"Rust:  {rust_suite['glv_decomp']['median_us']:.3f} мкс ({rust_suite['glv_decomp']['share_of_glv_wnaf_pct']:.2f}%)",
        transform=ax2.transAxes,
        bbox=dict(boxstyle="round,pad=0.35", facecolor="#eef7fa", edgecolor=C_TEAL),
        fontsize=8.5,
    )
    fig.tight_layout(h_pad=1.4)
    fig.savefig(fig_dir / "fig6_glv_and_curves.png", dpi=200)
    plt.close(fig)

    # Fig 7: Fixed-base Comb break-even q* (C++20 & Rust)
    fig, (ax1, ax2) = plt.subplots(2, 1, figsize=(8.0, 7.2), dpi=200)
    qs = list(range(1, 61))
    ref_wnaf_us = cpp_suite["var_stats"]["secp256k1_wnaf"]["median"]
    ref_glv_us = cpp_suite["var_stats"]["secp256k1_glv_wnaf"]["median"]
    ax1.plot(qs, [q * ref_wnaf_us / 1000.0 for q in qs], "--", color=C_BLUE, linewidth=1.8, label=f"C++20 w-NAF ({ref_wnaf_us:.1f} мкс)")
    ax1.plot(qs, [q * ref_glv_us / 1000.0 for q in qs], "-.", color=C_GREEN, linewidth=1.8, label=f"C++20 GLV+w-NAF ({ref_glv_us:.1f} мкс)")
    comb_colors = {"4": C_TEAL, "5": C_ORANGE, "6": C_RED, "8": C_PURPLE}
    for cw_s in ("4", "5", "6", "8"):
        cd = cpp_suite["comb"]["comb"][cw_s]
        tt, to = cd["table_us"]["median"], cd["online_us"]["median"]
        ax1.plot(
            qs, [(tt + q * to) / 1000.0 for q in qs],
            color=comb_colors[cw_s], linewidth=2.0,
            label=f"Comb w={cw_s} C++20: онл={to:.1f}мкс (q*={cd['q_star_vs_wnaf']}/{cd['q_star_vs_glv']})",
        )
    ax1.set_xlabel("Бекітілген база G сұраныстарының саны q")
    ax1.set_ylabel("Жиынтық уақыт T_table + q·T_online, мс")
    ax1.set_title("А) Comb өтелу қисықтары және шекті q*")
    ax1.legend(loc="upper left", fontsize=8.3)

    w_lbls = [f"w={c}\n({cpp_suite['comb']['comb'][c]['mem_kb']:.1f} КБ)" for c in ("4", "5", "6", "8")]
    x7 = list(range(len(w_lbls)))
    on_c = [cpp_suite["comb"]["comb"][c]["online_us"]["median"] for c in ("4", "5", "6", "8")]
    on_r = [rust_suite["comb"]["comb"][c]["online_us"]["median"] for c in ("4", "5", "6", "8")]
    tb_c = [cpp_suite["comb"]["comb"][c]["table_us"]["median"] for c in ("4", "5", "6", "8")]
    tb_r = [rust_suite["comb"]["comb"][c]["table_us"]["median"] for c in ("4", "5", "6", "8")]
    b7c = ax2.bar([i - 0.19 for i in x7], on_c, width=0.36, color=C_BLUE, edgecolor="black", label="C++20 онлайн T_online")
    b7r = ax2.bar([i + 0.19 for i in x7], on_r, width=0.36, color=C_ORANGE, edgecolor="black", label="Rust онлайн T_online")
    ax2.set_ylabel("Онлайн сұраныс T_online, мкс")
    ax2_r = ax2.twinx()
    ax2_r.plot(x7, tb_c, "o--", color=C_NAVY, linewidth=1.8, label="C++20 кесте T_table (оң ось)")
    ax2_r.plot(x7, tb_r, "s:", color=C_RED, linewidth=1.8, label="Rust кесте T_table (оң ось)")
    ax2_r.set_ylabel("Кесте құру T_table, мкс", color=C_NAVY)
    ax2_r.grid(False)
    ax2.set_xticks(x7)
    ax2.set_xticklabels(w_lbls, fontsize=8.8)
    ax2.set_title("Б) Онлайн жылдамдық пен кесте құны (C++20 vs Rust)")
    for r_, v in zip(b7c, on_c):
        ax2.text(r_.get_x() + r_.get_width() / 2, v + 1.2, f"{v:.1f}", ha="center", va="bottom", fontsize=8.5, color=C_NAVY)
    for r_, v in zip(b7r, on_r):
        ax2.text(r_.get_x() + r_.get_width() / 2, v + 1.2, f"{v:.1f}", ha="center", va="bottom", fontsize=8.5, color="#9a3e00")
    ax2.set_ylim(0, max(on_c + on_r) * 1.72)
    ax2_r.set_ylim(0, max(tb_c + tb_r) * 1.32)
    h1, l1 = ax2.get_legend_handles_labels()
    h2, l2 = ax2_r.get_legend_handles_labels()
    ax2.legend(h1 + h2, l1 + l2, loc="upper left", fontsize=8.2)
    fig.tight_layout(h_pad=1.4)
    fig.savefig(fig_dir / "fig7_comb_breakeven.png", dpi=200)
    plt.close(fig)

    # Fig 8: Double-scalar & Protocols (C++20 vs Rust)
    fig, (ax1, ax2) = plt.subplots(2, 1, figsize=(8.0, 7.6), dpi=200)
    dbl_keys = ["secp256k1_separate_jac", "secp256k1_separate_wnaf", "secp256k1_shamir_basic", "secp256k1_straus_wnaf", "p256_separate_wnaf", "p256_straus_wnaf"]
    dbl_lbls = ["secp256k1\nБөлек Якоби", "secp256k1\nБөлек w-NAF", "secp256k1\nШамир", "secp256k1\nШтраус w-NAF", "P-256\nБөлек w-NAF", "P-256\nШтраус w-NAF"]
    x8 = list(range(len(dbl_keys)))
    w8 = 0.36
    dc_m = [cpp_suite["double_scalar"][k]["median"] for k in dbl_keys]
    dr_m = [rust_suite["double_scalar"][k]["median"] for k in dbl_keys]
    b8c = ax1.bar([i - w8 / 2 for i in x8], dc_m, width=w8, color=C_BLUE, edgecolor="black", linewidth=0.6, label="C++20")
    b8r = ax1.bar([i + w8 / 2 for i in x8], dr_m, width=w8, color=C_ORANGE, edgecolor="black", linewidth=0.6, label="Rust")
    ax1.set_xticks(x8)
    ax1.set_xticklabels(dbl_lbls, rotation=10, ha="right", fontsize=8.6)
    ax1.set_ylabel("Медиана уақыты, мкс")
    ax1.set_title("А) Қос скалярлы көбейту [u₁]G + [u₂]Q (C++20 vs Rust)")
    ax1.legend(loc="upper right", fontsize=8.8)
    ymax8 = max(dc_m + dr_m)
    for b_, v in zip(b8c, dc_m):
        ax1.text(b_.get_x() + b_.get_width() / 2, v + ymax8 * 0.015, f"{v:.0f}", ha="center", va="bottom", fontsize=8.3)
    for b_, v in zip(b8r, dr_m):
        ax1.text(b_.get_x() + b_.get_width() / 2, v + ymax8 * 0.015, f"{v:.0f}", ha="center", va="bottom", fontsize=8.3)
    ax1.set_ylim(0, ymax8 * 1.20)

    proto_order = list(cpp_suite["protocols"].keys())
    p_lbls = [
        "ECDH X25519", "ECDH secp256k1",
        "ECDSA Sign (secp)", "ECDSA Verify (бөлек)", "ECDSA Verify (Штраус)",
        "ECDSA Sign (P-256)", "ECDSA Verify (P-256)",
        "EdDSA Sign (Ed25519)", "EdDSA Verify (Ed25519)",
    ]
    y8 = list(range(len(proto_order)))
    pc_m = [cpp_suite["protocols"][p]["median"] for p in proto_order]
    pr_m = [rust_suite["protocols"][p]["median"] for p in proto_order]
    b8pc = ax2.barh([y + 0.18 for y in y8], pc_m, height=0.35, color=C_BLUE, edgecolor="black", linewidth=0.5, label="C++20")
    b8pr = ax2.barh([y - 0.18 for y in y8], pr_m, height=0.35, color=C_ORANGE, edgecolor="black", linewidth=0.5, label="Rust")
    ax2.set_yticks(y8)
    ax2.set_yticklabels(p_lbls, fontsize=8.8)
    ax2.set_xlabel("Медиана уақыты, мкс")
    ax2.set_title("Б) Криптографиялық хаттамалар деңгейі (C++20 vs Rust)")
    ax2.legend(loc="lower right", fontsize=8.8)
    xpmax = max(pc_m + pr_m)
    for b_, v in zip(b8pc, pc_m):
        ax2.text(v + xpmax * 0.012, b_.get_y() + b_.get_height() / 2, f"{v:.0f}", va="center", fontsize=8.3)
    for b_, v in zip(b8pr, pr_m):
        ax2.text(v + xpmax * 0.012, b_.get_y() + b_.get_height() / 2, f"{v:.0f}", va="center", fontsize=8.3)
    ax2.set_xlim(0, xpmax * 1.16)
    fig.tight_layout(h_pad=1.4)
    fig.savefig(fig_dir / "fig8_double_scalar_protocols.png", dpi=200)
    plt.close(fig)

    # Fig 9: w-NAF window width w=2..6 (C++20 vs Rust)
    fig, (ax1, ax2) = plt.subplots(2, 1, figsize=(8.0, 7.0), dpi=200)
    ws = [2, 3, 4, 5, 6]
    ax1.plot(ws, [cpp_suite["windows"]["full"][str(w)]["median"] for w in ws], "o-", color=C_BLUE, linewidth=2.0, label="C++20 толық w-NAF")
    ax1.plot(ws, [rust_suite["windows"]["full"][str(w)]["median"] for w in ws], "s--", color=C_ORANGE, linewidth=2.0, label="Rust толық w-NAF")
    ax1.plot(ws, [cpp_suite["windows"]["online"][str(w)]["median"] for w in ws], "^-", color=C_GREEN, linewidth=1.8, label="C++20 онлайн цикл")
    ax1.plot(ws, [rust_suite["windows"]["online"][str(w)]["median"] for w in ws], "v:", color=C_RED, linewidth=1.8, label="Rust онлайн цикл")
    ax1.plot(ws, [cpp_suite["comb"]["wnaf_table"][str(w)]["median"] for w in ws], "D--", color=C_PURPLE, linewidth=1.5, label="C++20 кесте T_table")
    ax1.set_xticks(ws)
    ax1.set_xlabel("w-NAF терезе ені w")
    ax1.set_ylabel("Медиана уақыты, мкс")
    ax1.set_title("А) w=2..6 терезесінің толық және онлайн уақыты")
    ax1.legend(fontsize=8.5, ncol=2)

    dens = [100.0 / (w + 1) for w in ws]
    pts_w = [1 << (w - 2) for w in ws]
    ax2.bar([w - 0.18 for w in ws], dens, width=0.35, color=C_TEAL, edgecolor="black", label="Нөлдік емес үлесі 1/(w+1), %")
    ax2.set_ylabel("Нөлдік емес үлесі, %", color=C_TEAL)
    ax2_r = ax2.twinx()
    ax2_r.plot([w + 0.18 for w in ws], pts_w, "D-", color=C_RED, linewidth=2.0, label="Кесте 2^(w-2) нүкте")
    ax2_r.set_ylabel("Кесте нүктелері 2^(w-2)", color=C_RED)
    ax2_r.grid(False)
    ax2.set_xticks(ws)
    ax2.set_xlabel("w-NAF терезе ені w")
    ax2.set_title("Б) Сиректік 1/(w+1) және жад өсуі 2^(w-2)")
    h9_1, l9_1 = ax2.get_legend_handles_labels()
    h9_2, l9_2 = ax2_r.get_legend_handles_labels()
    ax2.legend(h9_1 + h9_2, l9_1 + l9_2, loc="upper center", fontsize=8.5)
    fig.tight_layout(h_pad=1.4)
    fig.savefig(fig_dir / "fig9_wnaf_windows.png", dpi=200)
    plt.close(fig)

    # Fig 10: Montgomery Batch Inversion (m=1..128, C++20 vs Rust)
    fig, (ax1, ax2) = plt.subplots(2, 1, figsize=(8.0, 7.0), dpi=200)
    ms = [1, 2, 4, 8, 16, 32, 64, 128]
    ax1.plot(ms, [cpp_suite["batch_inv"][str(m)]["per_elem_indiv_us"] for m in ms], "o--", color=C_RED, linewidth=1.8, label="C++20 жеке Ферма (1 эл.)")
    ax1.plot(ms, [rust_suite["batch_inv"][str(m)]["per_elem_indiv_us"] for m in ms], "x:", color=C_PURPLE, linewidth=1.8, label="Rust жеке Ферма (1 эл.)")
    ax1.plot(ms, [cpp_suite["batch_inv"][str(m)]["per_elem_batch_us"] for m in ms], "s-", color=C_BLUE, linewidth=2.0, label="C++20 топтық Монтгомери (1 эл.)")
    ax1.plot(ms, [rust_suite["batch_inv"][str(m)]["per_elem_batch_us"] for m in ms], "^-", color=C_ORANGE, linewidth=2.0, label="Rust топтық Монтгомери (1 эл.)")
    ax1.set_xscale("log", base=2)
    ax1.set_xticks(ms)
    ax1.set_xticklabels([str(m) for m in ms])
    ax1.set_xlabel("Топтама өлшемі m (элемент саны)")
    ax1.set_ylabel("Бір элементке уақыт, мкс")
    ax1.set_title("А) Бір элементке шаққандағы инверсия құны")
    ax1.legend(loc="center right", fontsize=8.5)

    x10 = list(range(len(ms)))
    spc = [cpp_suite["batch_inv"][str(m)]["speedup"] for m in ms]
    spr = [rust_suite["batch_inv"][str(m)]["speedup"] for m in ms]
    b10c = ax2.bar([i - 0.18 for i in x10], spc, width=0.36, color=C_BLUE, edgecolor="black", linewidth=0.6, label="C++20")
    b10r = ax2.bar([i + 0.18 for i in x10], spr, width=0.36, color=C_ORANGE, edgecolor="black", linewidth=0.6, label="Rust")
    ax2.set_xticks(x10)
    ax2.set_xticklabels([str(m) for m in ms])
    ax2.set_xlabel("Топтама өлшемі m")
    ax2.set_ylabel("Жеделдету T_indiv / T_batch (×)")
    ax2.set_title("Б) Топтық инверсияның жеделдету коэффициенті")
    ax2.legend(loc="upper left", fontsize=8.8)
    ysmax = max(spc + spr)
    for b_, v in zip(b10c, spc):
        ax2.text(b_.get_x() + b_.get_width() / 2, v + ysmax * 0.015, f"{v:.1f}", ha="center", va="bottom", fontsize=8.3)
    for b_, v in zip(b10r, spr):
        ax2.text(b_.get_x() + b_.get_width() / 2, v + ysmax * 0.015, f"{v:.1f}", ha="center", va="bottom", fontsize=8.3)
    ax2.set_ylim(0, ysmax * 1.20)
    fig.tight_layout(h_pad=1.4)
    fig.savefig(fig_dir / "fig10_batch_inv.png", dpi=200)
    plt.close(fig)

    # Fig 11: Hamming weight invariance & Welch's t-test (C++20 & Rust)
    fig, (ax1, ax2) = plt.subplots(2, 1, figsize=(8.0, 7.6), dpi=200)
    hws = [2, 32, 64, 128, 192, 255]
    for m, lbl, col, mk, ls in [
        ("jacobian", "secp256k1 Якоби (айнымалы)", C_RED, "o", "-"),
        ("rcb_ladder", "secp256k1 RCB сатысы (CT)", C_PURPLE, "s", "-"),
        ("curve25519_ladder", "Curve25519 X25519 сатысы (CT)", C_BLUE, "^", "-"),
    ]:
        ys_c = [cpp_suite["hamming"][m]["weights_us"][str(hw)]["median"] for hw in hws]
        ys_r = [rust_suite["hamming"][m]["weights_us"][str(hw)]["median"] for hw in hws]
        ax1.plot(hws, ys_c, marker=mk, linestyle=ls, linewidth=1.9, color=col, label=f"C++20 {lbl} (r={cpp_suite['hamming'][m]['pearson_r']:.2f})")
        ax1.plot(hws, ys_r, marker=mk, linestyle="--", linewidth=1.6, alpha=0.85, color=col, label=f"Rust {lbl} (r={rust_suite['hamming'][m]['pearson_r']:.2f})")
    ax1.set_xticks(hws)
    ax1.set_xlabel("Скалярдың Хэмминг салмағы HW(k), бит")
    ax1.set_ylabel("Медиана уақыты, мкс")
    ax1.set_title("А) Хэмминг салмағынан уақыт тәуелділігі (C++20 vs Rust)")
    ax1.set_ylim(45, 215)
    ax1.legend(loc="center left", bbox_to_anchor=(0.01, 0.56), fontsize=7.6, ncol=2)

    for b_lbl, wm, lstyle in [("C++20", cpp_suite["welch"], "-"), ("Rust", rust_suite["welch"], "--")]:
        for m, lbl, col in [
            ("secp256k1_jacobian", "Якоби |t_raw|", C_RED),
            ("secp256k1_rcb_ladder", "RCB сатысы |t_trim95|", C_PURPLE),
            ("curve25519_ladder", "X25519 |t_trim95|", C_BLUE),
            ("ed25519_ladder", "Ed25519 |t_trim95|", C_GREEN),
        ]:
            rows_w = wm[m]
            ns = [x["n"] for x in rows_w]
            ts = [max(0.01, abs(x["t_raw"] if "jacobian" in m else x["t_trimmed95"])) for x in rows_w]
            ax2.plot(ns, ts, linestyle=lstyle, marker="o", markersize=3.8, linewidth=1.7, color=col, label=f"{b_lbl} {lbl}")
    ax2.axhline(4.5, color="black", linestyle=":", linewidth=1.6, label="Критикалық шек |t| = 4.5")
    ax2.set_yscale("log")
    ax2.set_xscale("log")
    ax2.set_ylim(0.005, 90000)
    ax2.set_xlabel("Бір класқа өлшеу саны N (логарифмдік)")
    ax2.set_ylabel("|t| Уэлч статистикасы (лог. шкала)")
    ax2.set_title("Б) dudect Уэлч t-тесті (N=100..5000, C++20 және Rust)")
    ax2.legend(loc="upper left", fontsize=7.6, ncol=2)
    fig.tight_layout(h_pad=1.4)
    fig.savefig(fig_dir / "fig11_hamming_welch.png", dpi=200)
    plt.close(fig)

    # Manifest SHA-256
    manifest = {"generated_at": summary["metadata"]["generated_at"], "files": {}}
    tracked_dirs = [
        base_dir / "ecc_stand_cpp",
        base_dir / "ecc_stand_rust",
        base_dir / "ecc_stand_rust" / "src",
        base_dir / "ecc_stand_py",
        out_dir,
        fig_dir,
    ]
    for d in tracked_dirs:
        if not d.exists():
            continue
        for fpath in sorted(d.iterdir()):
            if fpath.is_file() and fpath.suffix.lower() in {".hpp", ".cpp", ".rs", ".toml", ".py", ".csv", ".txt", ".json", ".png"}:
                if fpath.name == "manifest_v3.json":
                    continue
                rel = str(fpath.relative_to(base_dir)).replace("\\", "/")
                manifest["files"][rel] = {"bytes": fpath.stat().st_size, "sha256": sha256_file(fpath)}
    (out_dir / "manifest_v3.json").write_text(json.dumps(manifest, indent=2, ensure_ascii=False), encoding="utf-8")

    print("DONE analyze_v3.py! Report, JSON, Manifest, and 7 Kazakh 200-dpi PNG figures written.")


if __name__ == "__main__":
    main()
