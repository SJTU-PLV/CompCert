#!/usr/bin/env python3
"""Regenerate performance summaries from saved raw samples (stdlib only)."""

import argparse
import csv
import json
import math
from pathlib import Path
import random
import statistics


SUMMARY_FIELDS = [
    "benchmark", "status", "samples_c", "samples_rust", "failures_c",
    "failures_rust", "c_mean_ns", "c_median_ns", "c_stdev_ns", "c_min_ns",
    "c_max_ns", "c_iqr_ns", "rust_mean_ns", "rust_median_ns",
    "rust_stdev_ns", "rust_min_ns", "rust_max_ns", "rust_iqr_ns",
    "slowdown", "slowdown_ci_low", "slowdown_ci_high",
]
PAPER_FIELDS = [
    "Benchmark", "C_median_ms", "Rust_median_ms", "Slowdown", "Samples", "Status"
]
COMPILE_SUMMARY_FIELDS = [
    "benchmark", "phase", "status", "samples", "failures", "mean_ns",
    "median_ns", "stdev_ns", "min_ns", "max_ns", "iqr_ns",
]
VARIANT_SUMMARY_FIELDS = [
    "benchmark", "implementation", "status", "samples", "failures",
    "mean_ns", "median_ns", "stdev_ns", "min_ns", "max_ns", "iqr_ns",
    "slowdown_vs_c", "slowdown_ci_low", "slowdown_ci_high",
    "change_vs_runtime_only", "change_ci_low", "change_ci_high",
    "paired_median_ratio_vs_c", "paired_median_ratio_vs_runtime_only",
    "change_vs_static_first", "change_vs_static_first_ci_low", "change_vs_static_first_ci_high",
    "change_vs_struct_access", "change_vs_struct_access_ci_low", "change_vs_struct_access_ci_high",
]


def percentile(values, probability):
    if not values:
        raise ValueError("percentile requires at least one value")
    if not 0.0 <= probability <= 1.0:
        raise ValueError("probability must be between zero and one")
    ordered = sorted(values)
    if len(ordered) == 1:
        return float(ordered[0])
    position = (len(ordered) - 1) * probability
    lower = math.floor(position)
    upper = math.ceil(position)
    if lower == upper:
        return float(ordered[lower])
    weight = position - lower
    return ordered[lower] * (1.0 - weight) + ordered[upper] * weight


def describe(values):
    values = [float(value) for value in values]
    if not values:
        return None
    if any(not math.isfinite(value) or value <= 0 for value in values):
        raise ValueError("timings must be finite and positive")
    return {
        "n": len(values),
        "mean": statistics.fmean(values),
        "median": statistics.median(values),
        "stdev": statistics.stdev(values) if len(values) > 1 else 0.0,
        "min": min(values),
        "max": max(values),
        "iqr": percentile(values, 0.75) - percentile(values, 0.25),
    }


def slowdown(c_median, rust_median):
    if not math.isfinite(c_median) or not math.isfinite(rust_median):
        raise ValueError("medians must be finite")
    if c_median <= 0 or rust_median <= 0:
        raise ValueError("medians must be positive")
    return rust_median / c_median


def geometric_mean(values):
    values = [float(value) for value in values]
    if not values:
        return None
    if any(not math.isfinite(value) or value <= 0 for value in values):
        raise ValueError("geometric mean requires finite positive values")
    return math.exp(statistics.fmean(math.log(value) for value in values))


def bootstrap_slowdown_ci(c_values, rust_values, *, resamples=2000, seed=0):
    if resamples <= 0:
        return None, None
    c_values, rust_values = list(c_values), list(rust_values)
    if not c_values or not rust_values:
        return None, None
    describe(c_values)
    describe(rust_values)
    rng = random.Random(seed)
    ratios = []
    for _ in range(resamples):
        c_sample = [rng.choice(c_values) for _ in c_values]
        rust_sample = [rng.choice(rust_values) for _ in rust_values]
        ratios.append(slowdown(statistics.median(c_sample), statistics.median(rust_sample)))
    return percentile(ratios, 0.025), percentile(ratios, 0.975)


def paired_values(rows, left, right):
    pairs = {}
    for row in rows:
        if row.get("warmup", "").lower() != "false" or row.get("valid", "").lower() != "true":
            continue
        implementation = row.get("implementation")
        if implementation not in (left, right):
            continue
        key = row.get("block", row.get("repetition"))
        pairs.setdefault(key, {})[implementation] = float(row["normalized_duration_ns"])
    return [(pair[left], pair[right]) for pair in pairs.values()
            if left in pair and right in pair]


def bootstrap_paired_ratio_ci(pairs, *, resamples=2000, seed=0):
    """CI for ratio-of-medians, resampling complete measurement blocks."""
    if not pairs or resamples <= 0:
        return None, None
    for left, right in pairs:
        describe([left, right])
    rng = random.Random(seed)
    ratios = []
    for _ in range(resamples):
        sample = [rng.choice(pairs) for _ in pairs]
        ratios.append(slowdown(statistics.median(x[0] for x in sample),
                               statistics.median(x[1] for x in sample)))
    return percentile(ratios, 0.025), percentile(ratios, 0.975)


def median_of_paired_ratios(pairs):
    return statistics.median(right / left for left, right in pairs) if pairs else None


def analyze_variant_rows(rows, preflight, variant_ids, *, bootstrap_resamples=2000,
                         seed=0, expected_repetitions=None):
    implementations = ["c", *variant_ids]
    preflight_by_name = {entry["benchmark"]: entry for entry in preflight}
    by_benchmark = {}
    for row in rows:
        by_benchmark.setdefault(row["benchmark"], []).append(row)
    output = []
    slowdowns = {variant: [] for variant in variant_ids}
    for name in sorted(set(preflight_by_name) | set(by_benchmark)):
        pre = preflight_by_name.get(name, {})
        if pre.get("status") != "PASS":
            for implementation in implementations:
                output.append({"benchmark": name, "implementation": implementation,
                               "status": pre.get("status", "NO_PREFLIGHT")})
            continue
        measured = [row for row in by_benchmark.get(name, [])
                    if row.get("warmup", "").lower() == "false"]
        stats_by_impl = {}
        failures_by_impl = {}
        for implementation in implementations:
            impl_rows = [row for row in measured if row.get("implementation") == implementation]
            values = [float(row["normalized_duration_ns"]) for row in impl_rows
                      if row.get("valid", "").lower() == "true"]
            failures = sum(row.get("valid", "").lower() != "true" for row in impl_rows)
            if expected_repetitions is not None:
                failures += abs(expected_repetitions - len(impl_rows))
            stats_by_impl[implementation] = describe(values)
            failures_by_impl[implementation] = failures
        complete = all(stats_by_impl.values()) and not any(failures_by_impl.values())
        for implementation in implementations:
            stats = stats_by_impl[implementation]
            row = {"benchmark": name, "implementation": implementation,
                   "status": "PASS" if complete else "MEASUREMENT_FAIL",
                   "samples": stats["n"] if stats else 0,
                   "failures": failures_by_impl[implementation]}
            if stats:
                row.update({f"{field}_ns": stats[field]
                            for field in ("mean", "median", "stdev", "min", "max", "iqr")})
            if complete and implementation != "c":
                c_pairs = paired_values(measured, "c", implementation)
                low, high = bootstrap_paired_ratio_ci(
                    c_pairs, resamples=bootstrap_resamples,
                    seed=seed + sum((name + implementation).encode("utf-8")))
                row.update(
                    slowdown_vs_c=slowdown(stats_by_impl["c"]["median"], stats["median"]),
                    slowdown_ci_low=low, slowdown_ci_high=high,
                    paired_median_ratio_vs_c=median_of_paired_ratios(c_pairs),
                )
                slowdowns[implementation].append(row["slowdown_vs_c"])
                if implementation != "runtime_only" and "runtime_only" in stats_by_impl:
                    base_pairs = paired_values(measured, "runtime_only", implementation)
                    rel_low, rel_high = bootstrap_paired_ratio_ci(
                        base_pairs, resamples=bootstrap_resamples,
                        seed=seed + 17 + sum((name + implementation).encode("utf-8")))
                    ratio = slowdown(stats_by_impl["runtime_only"]["median"], stats["median"])
                    row.update(change_vs_runtime_only=ratio - 1.0,
                               change_ci_low=rel_low - 1.0 if rel_low is not None else None,
                               change_ci_high=rel_high - 1.0 if rel_high is not None else None,
                               paired_median_ratio_vs_runtime_only=
                                   median_of_paired_ratios(base_pairs))
                if implementation == "combined":
                    for baseline in ("static_first", "struct_access"):
                        if baseline not in stats_by_impl:
                            continue
                        pairs = paired_values(measured, baseline, implementation)
                        extra_low, extra_high = bootstrap_paired_ratio_ci(
                            pairs, resamples=bootstrap_resamples,
                            seed=seed + 31 + sum((name + baseline).encode("utf-8")))
                        extra = slowdown(stats_by_impl[baseline]["median"], stats["median"]) - 1.0
                        row[f"change_vs_{baseline}"] = extra
                        row[f"change_vs_{baseline}_ci_low"] = \
                            extra_low - 1.0 if extra_low is not None else None
                        row[f"change_vs_{baseline}_ci_high"] = \
                            extra_high - 1.0 if extra_high is not None else None
            output.append(row)
    return output, {variant: geometric_mean(values) for variant, values in slowdowns.items()}


def read_samples(path):
    with Path(path).open(newline="", encoding="utf-8") as stream:
        return list(csv.DictReader(stream))


def write_csv(path, fields, rows):
    path = Path(path)
    with path.open("w", newline="", encoding="utf-8") as stream:
        writer = csv.DictWriter(stream, fieldnames=fields, extrasaction="ignore")
        writer.writeheader()
        writer.writerows(rows)


def analyze_rows(rows, preflight, *, bootstrap_resamples=2000, seed=0,
                 expected_repetitions=None):
    by_benchmark = {}
    for row in rows:
        by_benchmark.setdefault(row["benchmark"], []).append(row)
    preflight_by_name = {entry["benchmark"]: entry for entry in preflight}
    names = sorted(set(by_benchmark) | set(preflight_by_name))
    summary_rows, paper_rows, slowdowns = [], [], []
    for name in names:
        pre = preflight_by_name.get(name, {})
        if pre.get("status") != "PASS":
            status = pre.get("status", "NO_PREFLIGHT")
            summary_rows.append({"benchmark": name, "status": status})
            paper_rows.append({"Benchmark": name, "Status": status, "Samples": 0})
            continue
        measured = [row for row in by_benchmark.get(name, [])
                    if row.get("warmup", "").lower() == "false"]
        c_valid = [float(row["normalized_duration_ns"]) for row in measured
                   if row["implementation"] == "c" and row["valid"].lower() == "true"]
        r_valid = [float(row["normalized_duration_ns"]) for row in measured
                   if row["implementation"] == "rust" and row["valid"].lower() == "true"]
        c_rows = [row for row in measured if row["implementation"] == "c"]
        r_rows = [row for row in measured if row["implementation"] == "rust"]
        c_fail = sum(row["valid"].lower() != "true" for row in c_rows)
        r_fail = sum(row["valid"].lower() != "true" for row in r_rows)
        if expected_repetitions is not None:
            c_fail += abs(expected_repetitions - len(c_rows))
            r_fail += abs(expected_repetitions - len(r_rows))
        c_stats, r_stats = describe(c_valid), describe(r_valid)
        if c_fail or r_fail or not c_stats or not r_stats:
            status = "MEASUREMENT_FAIL"
            summary_rows.append({"benchmark": name, "status": status,
                                 "samples_c": len(c_valid), "samples_rust": len(r_valid),
                                 "failures_c": c_fail, "failures_rust": r_fail})
            paper_rows.append({"Benchmark": name, "Status": status,
                               "Samples": min(len(c_valid), len(r_valid))})
            continue
        ratio = slowdown(c_stats["median"], r_stats["median"])
        low, high = bootstrap_slowdown_ci(c_valid, r_valid,
            resamples=bootstrap_resamples, seed=seed + sum(name.encode("utf-8")))
        row = {
            "benchmark": name, "status": "PASS", "samples_c": len(c_valid),
            "samples_rust": len(r_valid), "failures_c": c_fail,
            "failures_rust": r_fail, "slowdown": ratio,
            "slowdown_ci_low": low, "slowdown_ci_high": high,
        }
        for prefix, stats in (("c", c_stats), ("rust", r_stats)):
            for field in ("mean", "median", "stdev", "min", "max", "iqr"):
                row[f"{prefix}_{field}_ns"] = stats[field]
        summary_rows.append(row)
        paper_rows.append({
            "Benchmark": name,
            "C_median_ms": c_stats["median"] / 1_000_000.0,
            "Rust_median_ms": r_stats["median"] / 1_000_000.0,
            "Slowdown": ratio,
            "Samples": min(len(c_valid), len(r_valid)),
            "Status": "PASS",
        })
        slowdowns.append(ratio)
    return summary_rows, paper_rows, geometric_mean(slowdowns)


def analyze_compile_rows(rows, expected_repetitions=None):
    grouped = {}
    for row in rows:
        grouped.setdefault((row["benchmark"], row["phase"]), []).append(row)
    output = []
    for (benchmark, phase), group in sorted(grouped.items()):
        values = [float(row["duration_ns"]) for row in group
                  if row["valid"].lower() == "true"]
        failures = len(group) - len(values)
        if expected_repetitions is not None:
            failures += abs(expected_repetitions - len(group))
        stats = describe(values)
        result = {"benchmark": benchmark, "phase": phase,
                  "status": "PASS" if stats and not failures else "MEASUREMENT_FAIL",
                  "samples": len(values), "failures": failures}
        if stats:
            for field in ("mean", "median", "stdev", "min", "max", "iqr"):
                result[f"{field}_ns"] = stats[field]
        output.append(result)
    return output


def analyze_directory(experiment_dir):
    experiment_dir = Path(experiment_dir)
    manifest = json.loads((experiment_dir / "manifest.json").read_text(encoding="utf-8"))
    preflight = json.loads((experiment_dir / "preflight.json").read_text(encoding="utf-8"))["benchmarks"]
    rows = read_samples(experiment_dir / "raw_samples.csv")
    configured_variants = manifest.get("configuration", {}).get("rust_variants")
    if configured_variants is None:
        summary, paper, geomean = analyze_rows(
            rows, preflight,
            bootstrap_resamples=int(manifest["measurement"]["bootstrap_resamples"]),
            seed=int(manifest["measurement"]["random_seed"]),
            expected_repetitions=int(manifest["measurement"]["repetitions"]),
        )
        write_csv(experiment_dir / "summary.csv", SUMMARY_FIELDS, summary)
        write_csv(experiment_dir / "paper_table.csv", PAPER_FIELDS, paper)
        geometric_means = {"rust": geomean}
        method = "slowdown = Rust median normalized time / C median normalized time"
    else:
        summary, geometric_means = analyze_variant_rows(
            rows, preflight, list(configured_variants),
            bootstrap_resamples=int(manifest["measurement"]["bootstrap_resamples"]),
            seed=int(manifest["measurement"]["random_seed"]),
            expected_repetitions=int(manifest["measurement"]["repetitions"]),
        )
        write_csv(experiment_dir / "summary.csv", VARIANT_SUMMARY_FIELDS, summary)
        paper = [{"Benchmark": row["benchmark"], "Implementation": row["implementation"],
                  "Median_ms": (row.get("median_ns") or 0) / 1_000_000.0,
                  "Slowdown": row.get("slowdown_vs_c", ""),
                  "Samples": row.get("samples", 0), "Status": row["status"]}
                 for row in summary]
        write_csv(experiment_dir / "paper_table.csv",
                  ["Benchmark", "Implementation", "Median_ms", "Slowdown", "Samples", "Status"],
                  paper)
        geomean = geometric_means.get("runtime_only")
        method = ("slowdown = implementation median normalized time / C median normalized time; "
                  "paired CIs resample complete blocks")
    compile_path = experiment_dir / "compile_times.csv"
    compile_summary = analyze_compile_rows(
        read_samples(compile_path),
        expected_repetitions=int(manifest["measurement"]["compile_repetitions"]),
    ) if compile_path.is_file() else []
    write_csv(experiment_dir / "compile_summary.csv", COMPILE_SUMMARY_FIELDS, compile_summary)
    payload = {
        "schema_version": 1,
        "method": method,
        "geometric_mean_slowdown": geomean,
        "geometric_mean_slowdown_by_variant": geometric_means,
        "benchmarks_in_geometric_mean": sorted({r["benchmark"] for r in summary
                                                 if r["status"] == "PASS"}),
        "summary": summary,
        "compile_summary": compile_summary,
    }
    (experiment_dir / "summary.json").write_text(
        json.dumps(payload, indent=2, ensure_ascii=False), encoding="utf-8")
    failures = [entry for entry in preflight if entry.get("status") != "PASS"]
    failures.extend({"benchmark": row["benchmark"], "status": row["status"],
                     "stage": "execution"}
                    for row in summary if row["status"] not in ("PASS", "EXCLUDED_KNOWN_FAILURE"))
    failures.extend({"benchmark": row["benchmark"], "status": row["status"],
                     "stage": row["phase"]}
                    for row in compile_summary if row["status"] != "PASS")
    (experiment_dir / "failures.json").write_text(
        json.dumps({"schema_version": 1, "failures": failures}, indent=2,
                   ensure_ascii=False), encoding="utf-8")
    return payload


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("experiment_dir", type=Path)
    args = parser.parse_args(argv)
    payload = analyze_directory(args.experiment_dir)
    print(json.dumps({"geometric_mean_slowdown": payload["geometric_mean_slowdown"],
                      "benchmarks": len(payload["benchmarks_in_geometric_mean"])}, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
