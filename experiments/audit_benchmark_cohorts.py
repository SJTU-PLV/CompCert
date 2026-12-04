#!/usr/bin/env python3
"""Audit benchmark cohorts and recompute comparable multi-variant aggregates.

The script is read-only with respect to experiment archives.  Each positional
argument is ``LABEL=EXPERIMENT_DIR``.  Statistics are recomputed on the
intersection of complete measured benchmark cohorts; samples from different
runs are never merged or paired with one another.
"""

import argparse
import csv
import json
import random
from pathlib import Path

try:
    from experiments import aggregate_bootstrap as aggregate
except ImportError:  # Direct execution from experiments/.
    import aggregate_bootstrap as aggregate


def read_csv(path):
    with path.open(newline="") as stream:
        return list(csv.DictReader(stream))


def read_preflight(path):
    payload = json.loads(path.read_text(encoding="utf-8"))
    return payload["benchmarks"] if isinstance(payload, dict) else payload


def audit_archive(label, path):
    manifest = json.loads((path / "manifest.json").read_text(encoding="utf-8"))
    raw = read_csv(path / "raw_samples.csv")
    compile_rows = read_csv(path / "compile_times.csv")
    preflight = read_preflight(path / "preflight.json")
    implementations, blocks = aggregate.load_complete_blocks(path / "raw_samples.csv")
    formal = [row for row in raw if row["warmup"] == "false"]
    warmups = [row for row in raw if row["warmup"] == "true"]
    block_keys = {(row["benchmark"], int(row["block"])) for row in formal}
    aggregate_path = path / "aggregate_bootstrap.json"
    reported_aggregate = (json.loads(aggregate_path.read_text(encoding="utf-8"))
                          if aggregate_path.is_file() else None)
    return {
        "label": label,
        "path": str(path.resolve()),
        "manifest": manifest,
        "selected": manifest.get("selected_benchmarks", []),
        "performance_benchmarks": sorted(blocks),
        "preflight_pass": sorted(row["benchmark"] for row in preflight
                                 if row["status"] == "PASS"),
        "excluded": {row["benchmark"]: row.get("reason", "") for row in preflight
                     if row["status"] == "EXCLUDED_KNOWN_FAILURE"},
        "other_failures": {row["benchmark"]: row["status"] for row in preflight
                           if row["status"] not in ("PASS", "EXCLUDED_KNOWN_FAILURE")},
        "formal_execution_samples": len(formal),
        "valid_formal_execution_samples": sum(row["valid"] == "true" for row in formal),
        "warmup_samples": len(warmups),
        "formal_blocks": len(block_keys),
        "compile_samples": len(compile_rows),
        "valid_compile_samples": sum(row["valid"] == "true" for row in compile_rows),
        "implementations": implementations,
        "reported_full_cohort_statistics": reported_aggregate,
        "blocks": blocks,
    }


def recompute_on_cohort(record, cohort, resamples, seed, reference, target):
    blocks = {name: record["blocks"][name] for name in cohort}
    point, medians = aggregate.ratios_for_sample(blocks, record["implementations"])
    point_ratio = aggregate.geometric_mean(
        [values[target] / values[reference] for values in medians.values()])
    rng = random.Random(seed)
    distributions = {name: [] for name in point}
    target_ratios = []
    for _ in range(resamples):
        current, current_medians = aggregate.ratios_for_sample(
            blocks, record["implementations"], rng)
        for name, value in current.items():
            distributions[name].append(value)
        target_ratios.append(aggregate.geometric_mean(
            [values[target] / values[reference]
             for values in current_medians.values()]))
    results = {
        name: {
            "point": value,
            "ci95_low": aggregate.percentile(distributions[name], 0.025),
            "ci95_high": aggregate.percentile(distributions[name], 0.975),
        }
        for name, value in point.items()
    }
    ratio = {
        "point": point_ratio,
        "ci95_low": aggregate.percentile(target_ratios, 0.025),
        "ci95_high": aggregate.percentile(target_ratios, 0.975),
    }
    return {
        "benchmarks": len(cohort),
        "results": results,
        f"{target}_vs_{reference}_ratio": ratio,
        f"{target}_improvement_vs_{reference}": {
            "point": 1.0 - ratio["point"],
            "ci95_low": 1.0 - ratio["ci95_high"],
            "ci95_high": 1.0 - ratio["ci95_low"],
        },
    }


def parse_archive(value):
    if "=" not in value:
        raise argparse.ArgumentTypeError("archive must be LABEL=PATH")
    label, path = value.split("=", 1)
    if not label:
        raise argparse.ArgumentTypeError("archive label must not be empty")
    directory = Path(path)
    if not (directory / "manifest.json").is_file():
        raise argparse.ArgumentTypeError(f"missing manifest in {directory}")
    return label, directory


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archives", nargs="+", type=parse_archive)
    parser.add_argument("--resamples", type=int, default=10000)
    parser.add_argument("--seed", type=int, default=20261024)
    parser.add_argument("--reference", default="runtime_only")
    parser.add_argument("--target", default="combined_fused")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args(argv)
    records = [audit_archive(label, path) for label, path in args.archives]
    common = sorted(set.intersection(
        *(set(record["performance_benchmarks"]) for record in records)))
    union = sorted(set.union(
        *(set(record["performance_benchmarks"]) for record in records)))
    payload = {
        "schema_version": 1,
        "method": ("each archive is analyzed independently; complete blocks are paired only "
                   "within a run; aggregates below use the intersection cohort"),
        "seed": args.seed,
        "resamples": args.resamples,
        "common_performance_cohort": common,
        "union_performance_cohort": union,
        "archives": [],
    }
    for record in records:
        summary = {key: value for key, value in record.items()
                   if key not in ("manifest", "blocks")}
        summary["only_in_this_archive"] = sorted(
            set(record["performance_benchmarks"]) - set(common))
        summary["missing_from_union"] = sorted(
            set(union) - set(record["performance_benchmarks"]))
        summary["common_cohort_statistics"] = recompute_on_cohort(
            record, common, args.resamples, args.seed, args.reference, args.target)
        payload["archives"].append(summary)
    rendered = json.dumps(payload, indent=2, ensure_ascii=False) + "\n"
    if args.output:
        args.output.write_text(rendered, encoding="utf-8")
    print(rendered, end="")
    return payload


if __name__ == "__main__":
    main()
