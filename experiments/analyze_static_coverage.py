#!/usr/bin/env python3
"""Read-only aggregation of Clight2Rust Static-first diagnostics.

This script does not change compiler decisions.  It runs ccomp in isolated
temporary directories and parses the existing ``[static-direct]`` diagnostics.
The current compiler retains one primary fallback reason per allocation; the
output therefore labels reason counts as primary reasons rather than pretending
to reconstruct a complete multi-reason set.
"""

from __future__ import annotations

import argparse
import csv
import json
import re
import shutil
import subprocess
import tempfile
from collections import Counter
from pathlib import Path


SUMMARY_RE = re.compile(
    r"arrays=(?P<candidates>\d+) static=(?P<accepted_allocations>\d+) "
    r"dynamic=(?P<dynamic>\d+) accesses=(?P<native_array_accesses>\d+) "
    r"native-functions=(?P<native_functions>\d+) "
    r"native-allocations=(?P<native_slice_allocations>\d+)"
)
RANGE_RE = re.compile(r"required-range unknown=(\d+) insufficient-calls=(\d+)")
DECISION_RE = re.compile(r"decisions native-access=(\d+) native-call=(\d+)")
FALLBACK_RE = re.compile(r"fallback ([A-Za-z0-9_]+)=(\d+)")
STATIC_RE = re.compile(
    r"StaticDirect (?P<function>[^: ]+)::(?P<allocation>[^ ]+) "
    r"accesses=(?P<accesses>\d+)"
)
DYNAMIC_RE = re.compile(
    r"Dynamic (?P<function>[^: ]+)::(?P<allocation>[^ ]+) "
    r"reason=(?P<reason>[A-Za-z0-9_]+)"
)
READONLY_RE = re.compile(
    r"readonly-candidate (?P<function>[^: ]+)::(?P<parameter>[^ ]+) "
    r"strict=(?P<strict>true|false) range=(?P<range>[^ ]+) .* "
    r"compatible=(?P<compatible>true|false)"
)


def parse_diagnostics(stderr: str) -> dict:
    result: dict = {
        "candidates": 0,
        "accepted_allocations": 0,
        "dynamic": 0,
        "native_array_accesses": 0,
        "native_functions": 0,
        "native_slice_allocations": 0,
        "required_range_unknown": 0,
        "insufficient_calls": 0,
        "native_slice_access_decisions": 0,
        "native_slice_call_decisions": 0,
        "primary_fallback_reasons": {},
        "native_array_details": [],
        "dynamic_details": [],
        "readonly_candidates": [],
    }
    for line in stderr.splitlines():
        if not line.startswith("[static-direct]"):
            continue
        body = line.removeprefix("[static-direct]").strip()
        if match := SUMMARY_RE.fullmatch(body):
            result.update({key: int(value) for key, value in match.groupdict().items()})
        elif match := RANGE_RE.fullmatch(body):
            result["required_range_unknown"] = int(match.group(1))
            result["insufficient_calls"] = int(match.group(2))
        elif match := DECISION_RE.fullmatch(body):
            result["native_slice_access_decisions"] = int(match.group(1))
            result["native_slice_call_decisions"] = int(match.group(2))
        elif match := FALLBACK_RE.fullmatch(body):
            result["primary_fallback_reasons"][match.group(1)] = int(match.group(2))
        elif match := STATIC_RE.search(body):
            result["native_array_details"].append(
                {
                    "function": match.group("function"),
                    "allocation": match.group("allocation"),
                    "accesses": int(match.group("accesses")),
                }
            )
        elif match := DYNAMIC_RE.search(body):
            result["dynamic_details"].append(match.groupdict())
        elif match := READONLY_RE.search(body):
            item = match.groupdict()
            item["strict"] = item["strict"] == "true"
            item["compatible"] = item["compatible"] == "true"
            result["readonly_candidates"].append(item)
    return result


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--ccomp", type=Path, default=Path("ccomp"))
    parser.add_argument("--test-dir", type=Path, default=Path("test/c"))
    parser.add_argument("--config", type=Path, default=Path("experiments/performance_fused_ablation_config.json"))
    parser.add_argument("--json", type=Path, required=True)
    parser.add_argument("--csv", type=Path, required=True)
    args = parser.parse_args()

    config = json.loads(args.config.read_text())
    cohort = config.get("benchmark_cohort", config)
    expected = cohort["expected_benchmarks"]
    excluded = set(cohort.get("known_failures", cohort.get("known_exclusions", {})).keys())
    benchmarks = [name for name in expected if name not in excluded]
    ccomp = args.ccomp.resolve()
    test_dir = args.test_dir.resolve()

    rows = []
    reason_totals: Counter[str] = Counter()
    for benchmark in benchmarks:
        source = test_dir / f"{benchmark}.c"
        with tempfile.TemporaryDirectory(prefix=f"static-coverage-{benchmark}-") as directory:
            root = Path(directory)
            shutil.copytree(test_dir.parent, root / "test")
            work = root / "test" / "c"
            local_source = work / source.name
            proc = subprocess.run(
                [str(ccomp), "-drustlight", "-fstatic-direct", local_source.name],
                cwd=work,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
            )
        if proc.returncode != 0:
            raise SystemExit(f"{benchmark}: ccomp failed\n{proc.stderr}")
        parsed = parse_diagnostics(proc.stderr)
        parsed["benchmark"] = benchmark
        parsed["stderr_diagnostics"] = [
            line for line in proc.stderr.splitlines() if line.startswith("[static-direct]")
        ]
        rows.append(parsed)
        reason_totals.update(parsed["primary_fallback_reasons"])

    integer_fields = [
        "candidates", "accepted_allocations", "dynamic", "native_array_accesses",
        "native_functions", "native_slice_allocations", "required_range_unknown",
        "insufficient_calls", "native_slice_access_decisions", "native_slice_call_decisions",
    ]
    totals = {field: sum(row[field] for row in rows) for field in integer_fields}
    totals["primary_fallback_reasons"] = dict(sorted(reason_totals.items()))
    document = {
        "method": "existing ccomp -fstatic-direct diagnostics",
        "cohort": benchmarks,
        "excluded_known_failures": sorted(excluded),
        "reason_semantics": "one retained primary fallback reason per dynamic allocation",
        "totals": totals,
        "benchmarks": rows,
    }
    args.json.parent.mkdir(parents=True, exist_ok=True)
    args.json.write_text(json.dumps(document, indent=2, sort_keys=True) + "\n")

    with args.csv.open("w", newline="") as output:
        fields = ["benchmark", *integer_fields, "primary_fallback_reasons", "native_objects"]
        writer = csv.DictWriter(output, fieldnames=fields)
        writer.writeheader()
        for row in rows:
            writer.writerow(
                {
                    **{field: row[field] for field in fields if field in row},
                    "primary_fallback_reasons": json.dumps(row["primary_fallback_reasons"], sort_keys=True),
                    "native_objects": json.dumps(
                        {
                            "arrays": row["native_array_details"],
                            "readonly": [item for item in row["readonly_candidates"] if item["compatible"]],
                        },
                        sort_keys=True,
                    ),
                }
            )
    print(json.dumps(totals, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
