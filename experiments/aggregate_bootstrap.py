#!/usr/bin/env python3
"""Paired block bootstrap for multi-variant performance aggregates."""

import argparse
import csv
import json
import math
import random
import statistics
from pathlib import Path


def percentile(values, probability):
    ordered = sorted(values)
    position = (len(ordered) - 1) * probability
    lower = math.floor(position)
    upper = math.ceil(position)
    if lower == upper:
        return ordered[lower]
    fraction = position - lower
    return ordered[lower] * (1.0 - fraction) + ordered[upper] * fraction


def geometric_mean(values):
    return math.exp(sum(math.log(value) for value in values) / len(values))


def load_complete_blocks(path):
    grouped = {}
    with path.open(newline="") as stream:
        for row in csv.DictReader(stream):
            if row["warmup"] != "false" or row["valid"] != "true":
                continue
            key = (row["benchmark"], int(row["block"]))
            grouped.setdefault(key, {})[row["implementation"]] = float(
                row["normalized_duration_ns"])
    implementations = sorted({name for block in grouped.values() for name in block})
    if "c" not in implementations:
        raise ValueError("missing C samples")
    benchmarks = sorted({benchmark for benchmark, _ in grouped})
    result = {}
    for benchmark in benchmarks:
        blocks = [block for (name, _), block in sorted(grouped.items())
                  if name == benchmark]
        if not blocks or any(set(block) != set(implementations) for block in blocks):
            raise ValueError(f"incomplete implementation block for {benchmark}")
        result[benchmark] = blocks
    return implementations, result


def ratios_for_sample(blocks_by_benchmark, implementations, rng=None):
    slowdowns = {name: [] for name in implementations if name != "c"}
    medians = {}
    for benchmark, blocks in blocks_by_benchmark.items():
        selected = blocks if rng is None else [blocks[rng.randrange(len(blocks))]
                                               for _ in blocks]
        current = {name: statistics.median(block[name] for block in selected)
                   for name in implementations}
        medians[benchmark] = current
        for name in slowdowns:
            slowdowns[name].append(current[name] / current["c"])
    aggregates = {name: geometric_mean(values) for name, values in slowdowns.items()}
    return aggregates, medians


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("experiment_dir", type=Path)
    parser.add_argument("--resamples", type=int, default=10000)
    parser.add_argument("--seed", type=int, default=20261024)
    parser.add_argument("--reference", default="runtime_only")
    parser.add_argument("--target", default="combined_fused")
    args = parser.parse_args()
    implementations, blocks = load_complete_blocks(args.experiment_dir / "raw_samples.csv")
    point, point_medians = ratios_for_sample(blocks, implementations)
    if args.reference not in point or args.target not in point:
        raise ValueError("reference or target variant is absent")
    rng = random.Random(args.seed)
    distributions = {name: [] for name in point}
    target_ratios = []
    for _ in range(args.resamples):
        aggregate, medians = ratios_for_sample(blocks, implementations, rng)
        for name, value in aggregate.items():
            distributions[name].append(value)
        per_benchmark = [medians[name][args.target] / medians[name][args.reference]
                         for name in sorted(medians)]
        target_ratios.append(geometric_mean(per_benchmark))
    results = {
        name: {"point": point[name], "ci95_low": percentile(values, 0.025),
               "ci95_high": percentile(values, 0.975)}
        for name, values in distributions.items()
    }
    point_ratio = geometric_mean(
        [values[args.target] / values[args.reference] for values in point_medians.values()])
    ratio = {"point": point_ratio, "ci95_low": percentile(target_ratios, 0.025),
             "ci95_high": percentile(target_ratios, 0.975)}
    payload = {
        "schema_version": 1,
        "method": ("paired block bootstrap; independently resample complete seven-implementation "
                   "blocks within each benchmark, then geometric mean of per-benchmark ratios "
                   "of medians"),
        "seed": args.seed,
        "resamples": args.resamples,
        "benchmarks": len(blocks),
        "results": results,
        f"{args.target}_vs_{args.reference}_ratio": ratio,
        f"{args.target}_improvement_vs_{args.reference}": {
            "point": 1.0 - ratio["point"],
            "ci95_low": 1.0 - ratio["ci95_high"],
            "ci95_high": 1.0 - ratio["ci95_low"],
        },
    }
    output = args.experiment_dir / "aggregate_bootstrap.json"
    output.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(payload, indent=2))


if __name__ == "__main__":
    main()
