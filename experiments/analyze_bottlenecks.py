#!/usr/bin/env python3
"""Build a static/dynamic evidence table for a saved ablation experiment.

The method-call counts are syntactic occurrences in each generated benchmark
source, not dynamic execution counts. Runtime support modules are excluded.
"""

import argparse
import csv
import json
import re
from pathlib import Path


METHODS = ("load", "store", "offset", "clone", "with_mut")


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("experiment_dir", type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()

    summary_rows = list(csv.DictReader((args.experiment_dir / "summary.csv").open()))
    summary = {(row["benchmark"], row["implementation"]): row for row in summary_rows}
    benchmarks = sorted(
        benchmark
        for benchmark, implementation in summary
        if implementation == "c" and summary[benchmark, implementation]["median_ns"]
    )

    result = []
    for benchmark in benchmarks:
        variant_dir = args.experiment_dir / "prepared" / benchmark / "rust_variants" / "combined"
        sources = [
            path
            for path in variant_dir.glob("*.rs")
            if path.name not in {"ptr.rs", "callback.rs", "stdio.rs"}
        ]
        source = "\n".join(path.read_text(errors="replace") for path in sources)
        stderr_path = variant_dir / "translation.stderr"
        diagnostics = stderr_path.read_text(errors="replace") if stderr_path.exists() else ""

        counts = {
            method: len(re.findall(rf"\.{method}\s*\(", source)) for method in METHODS
        }
        native_array = sum(
            int(value)
            for value in re.findall(r"StaticDirect\s+[^\n]*?\baccesses=(\d+)", diagnostics)
        )
        readonly_slice = sum(
            int(value)
            for value in re.findall(r"NativeReadOnlySlice\s+[^\n]*?\baccesses=(\d+)", diagnostics)
        )

        c = summary[benchmark, "c"]
        runtime = summary[benchmark, "runtime_only"]
        combined = summary[benchmark, "combined"]
        runtime_ns = float(runtime["median_ns"])
        combined_ns = float(combined["median_ns"])
        result.append(
            {
                "benchmark": benchmark,
                "c_median_ms": float(c["median_ns"]) / 1e6,
                "runtime_median_ms": runtime_ns / 1e6,
                "combined_median_ms": combined_ns / 1e6,
                "runtime_slowdown": float(runtime["slowdown_vs_c"]),
                "combined_slowdown": float(combined["slowdown_vs_c"]),
                "combined_change_percent": (combined_ns / runtime_ns - 1.0) * 100.0,
                **{f"ptr_{method}_sites": counts[method] for method in METHODS},
                "native_array_accesses": native_array,
                "native_readonly_slice_accesses": readonly_slice,
            }
        )

    fields = list(result[0])
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        with args.output.open("w", newline="") as handle:
            writer = csv.DictWriter(handle, fieldnames=fields)
            writer.writeheader()
            writer.writerows(result)
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
