import csv
import json
from pathlib import Path
import tempfile
from types import SimpleNamespace
import unittest

from experiments import analyze_performance as analysis
from experiments import audit_benchmark_cohorts as cohort_audit
from experiments import performance


class PerformanceAnalysisTests(unittest.TestCase):
    def test_slowdown(self):
        self.assertEqual(analysis.slowdown(10.0, 15.0), 1.5)

    def test_geometric_mean(self):
        self.assertAlmostEqual(analysis.geometric_mean([1.0, 4.0]), 2.0)
        self.assertIsNone(analysis.geometric_mean([]))

    def test_descriptive_statistics(self):
        stats = analysis.describe([1, 2, 3, 4])
        self.assertEqual(stats["median"], 2.5)
        self.assertAlmostEqual(stats["stdev"], 1.2909944487358056)
        self.assertEqual(stats["iqr"], 1.5)

    def test_empty_samples(self):
        self.assertIsNone(analysis.describe([]))
        summary, paper, geomean = analysis.analyze_rows(
            [], [{"benchmark": "empty", "status": "PASS"}], bootstrap_resamples=0)
        self.assertEqual(summary[0]["status"], "MEASUREMENT_FAIL")
        self.assertIsNone(geomean)
        self.assertEqual(paper[0]["Samples"], 0)

    def test_failed_benchmark_is_excluded(self):
        rows = [{"benchmark": "vmach", "implementation": "c", "warmup": "false",
                 "valid": "true", "normalized_duration_ns": "10"}]
        preflight = [{"benchmark": "vmach", "status": "EXCLUDED_KNOWN_FAILURE"}]
        summary, paper, geomean = analysis.analyze_rows(rows, preflight)
        self.assertEqual(summary[0]["status"], "EXCLUDED_KNOWN_FAILURE")
        self.assertEqual(paper[0]["Status"], "EXCLUDED_KNOWN_FAILURE")
        self.assertIsNone(geomean)

    def test_raw_samples_round_trip(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "raw.csv"
            original = [{field: "" for field in performance.SAMPLE_FIELDS}]
            original[0].update(benchmark="fib", implementation="c", valid="true")
            performance.write_csv(path, performance.SAMPLE_FIELDS, original)
            loaded = analysis.read_samples(path)
            self.assertEqual(loaded[0]["benchmark"], "fib")
            self.assertEqual(loaded[0]["valid"], "true")

    def test_seeded_execution_order(self):
        first = performance.execution_order(2, 4, 12345)
        second = performance.execution_order(2, 4, 12345)
        different = performance.execution_order(2, 4, 54321)
        self.assertEqual(first, second)
        self.assertNotEqual(first, different)
        self.assertEqual(len(first), 12)

    def test_five_implementation_blocks_are_complete_and_reproducible(self):
        implementations = ["c", "runtime_only", "static_first", "struct_access", "combined"]
        first = performance.execution_order(1, 3, 77, implementations)
        self.assertEqual(first, performance.execution_order(1, 3, 77, implementations))
        self.assertEqual(len(first), 20)
        for warmup in (True, False):
            blocks = 1 if warmup else 3
            for block in range(blocks):
                actual = [entry[3] for entry in first
                          if entry[0] == warmup and entry[1] == block]
                self.assertEqual(set(actual), set(implementations))
                self.assertEqual(len(actual), 5)

    def test_seven_implementation_blocks_are_complete_and_reproducible(self):
        implementations = ["c", "runtime_only", "static_first", "struct_access",
                           "combined", "fused_only", "combined_fused"]
        order = performance.execution_order(2, 3, 20261024, implementations)
        self.assertEqual(order,
                         performance.execution_order(2, 3, 20261024, implementations))
        self.assertEqual(len(order), (2 + 3) * 7)
        for warmup, blocks in ((True, 2), (False, 3)):
            for block in range(blocks):
                actual = [entry[3] for entry in order
                          if entry[0] == warmup and entry[1] == block]
                self.assertEqual(set(actual), set(implementations))
                self.assertEqual(len(actual), 7)

    def test_variant_config_and_ids(self):
        config = {"rust_variants": {"runtime_only": [],
                                     "static_first": ["-fstatic-direct"]}}
        self.assertEqual(performance.rust_variants(config),
                         [("runtime_only", []), ("static_first", ["-fstatic-direct"])])
        self.assertEqual(performance.rust_variants({}), [("rust", [])])
        for invalid in ({"c": []}, {"Bad-ID": []}, {"ok": ["not-a-flag"]}):
            with self.assertRaises(ValueError):
                performance.rust_variants({"rust_variants": invalid})
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "duplicate.json"
            path.write_text('{"schema_version":1,"rust_variants":{"same":[],"same":[]}}')
            with self.assertRaisesRegex(ValueError, "duplicate JSON key"):
                performance.load_config(path)

    def test_common_batch_size_uses_same_count_for_all_variants(self):
        self.assertEqual(performance.calibrate_common_batch_size(
            [2_000_000, 4_000_000, 8_000_000], 200_000_000, 1000), 100)
        self.assertEqual(performance.calibrate_common_batch_size(
            [2_000_000, 2_000_000_000, 4_000_000], 200_000_000, 1000,
            10_000_000_000), 5)

    def test_paired_variant_statistics_and_missing_sample(self):
        rows = []
        values = {"c": [10, 12, 11], "runtime_only": [20, 24, 22],
                  "static_first": [15, 18, 16], "struct_access": [18, 21, 20],
                  "combined": [14, 17, 15]}
        for implementation, samples in values.items():
            for block, value in enumerate(samples):
                rows.append({"benchmark": "fib", "implementation": implementation,
                             "block": str(block), "warmup": "false", "valid": "true",
                             "normalized_duration_ns": str(value)})
        summary, geomeans = analysis.analyze_variant_rows(
            rows, [{"benchmark": "fib", "status": "PASS"}],
            ["runtime_only", "static_first", "struct_access", "combined"], bootstrap_resamples=100,
            seed=3, expected_repetitions=3)
        by_impl = {row["implementation"]: row for row in summary}
        self.assertEqual(by_impl["static_first"]["slowdown_vs_c"], 16 / 11)
        self.assertEqual(by_impl["static_first"]["change_vs_runtime_only"], 16 / 22 - 1)
        self.assertEqual(by_impl["static_first"]["paired_median_ratio_vs_c"], 1.5)
        self.assertAlmostEqual(geomeans["runtime_only"], 2.0)
        self.assertEqual(by_impl["combined"]["change_vs_static_first"], 15 / 16 - 1)
        self.assertEqual(by_impl["combined"]["change_vs_struct_access"], 15 / 20 - 1)
        missing = rows[:-1]
        failed, _ = analysis.analyze_variant_rows(
            missing, [{"benchmark": "fib", "status": "PASS"}],
            ["runtime_only", "static_first", "struct_access", "combined"],
            expected_repetitions=3)
        self.assertTrue(all(row["status"] == "MEASUREMENT_FAIL" for row in failed))

    def test_formal_gate_rejects_dirty_and_unknown_environment(self):
        config = {
            "warmups": 5, "repetitions": 30, "compile_repetitions": 30,
            "batch_target_ms": 200, "rust_variants": {"runtime_only": []},
            "expected_benchmarks": ["fib", "vmach"],
        }
        args = SimpleNamespace(smoke=False, skip_compile_times=False)
        environment = {"operator_confirmation": {
            "stable_power": "unknown", "thermal_stable": "unknown",
            "background_load_controlled": "unknown"}}
        cohort = performance.benchmark_cohort_status(
            config, [Path("fib.c"), Path("vmach.c")])
        gates = performance.formal_requirements_for(
            config, args, cohort, " M experiments/performance.py", environment)
        self.assertFalse(gates["clean_worktree"])
        self.assertFalse(gates["stable_power_confirmed"])
        self.assertFalse(all(gates.values()))

    def test_explicit_benchmark_cohort_reports_names(self):
        config = {"expected_benchmarks": ["fib", "vmach"]}
        complete = performance.benchmark_cohort_status(
            config, [Path("fib.c"), Path("vmach.c")])
        self.assertTrue(complete["complete"])
        mismatch = performance.benchmark_cohort_status(
            config, [Path("fib.c"), Path("extra.c")])
        self.assertFalse(mismatch["complete"])
        self.assertEqual(mismatch["missing"], ["vmach"])
        self.assertEqual(mismatch["unexpected"], ["extra"])

    def test_legacy_config_runs_but_cannot_pass_cohort_gate(self):
        cohort = performance.benchmark_cohort_status({}, [Path("fib.c")])
        self.assertFalse(cohort["declared"])
        self.assertFalse(cohort["complete"])
        self.assertEqual(cohort["selected"], ["fib"])

    def test_common_cohort_reanalysis_keeps_runs_independent(self):
        record = {
            "implementations": ["c", "runtime_only", "combined_fused"],
            "blocks": {
                "a": [
                    {"c": 10, "runtime_only": 20, "combined_fused": 15},
                    {"c": 12, "runtime_only": 24, "combined_fused": 18},
                ],
                "b": [
                    {"c": 5, "runtime_only": 20, "combined_fused": 10},
                    {"c": 6, "runtime_only": 24, "combined_fused": 12},
                ],
            },
        }
        result = cohort_audit.recompute_on_cohort(
            record, ["a", "b"], 20, 7, "runtime_only", "combined_fused")
        self.assertEqual(result["benchmarks"], 2)
        self.assertAlmostEqual(result["results"]["runtime_only"]["point"],
                               (2 * 4) ** 0.5)
        self.assertAlmostEqual(
            result["combined_fused_improvement_vs_runtime_only"]["point"],
            1.0 - (0.75 * 0.5) ** 0.5)

    def test_batch_calibration_and_normalization(self):
        self.assertEqual(performance.calibrate_batch_size(2_000_000, 4_000_000,
                                                          200_000_000, 1000), 100)
        self.assertEqual(performance.calibrate_batch_size(
            2_000_000, 2_000_000_000, 200_000_000, 1000, 10_000_000_000), 5)
        self.assertEqual(performance.normalize_batch_duration(900, 3), 300.0)

    def test_illegal_or_zero_timing(self):
        for values in ([0], [-1], [float("inf")], [float("nan")]):
            with self.assertRaises(ValueError):
                analysis.describe(values)
        with self.assertRaises(ValueError):
            analysis.slowdown(0, 1)
        with self.assertRaises(ValueError):
            performance.normalize_batch_duration(0, 1)
        with self.assertRaises(ValueError):
            performance.calibrate_batch_size(0, 1, 10, 10)

    def test_csv_and_json_analysis_agree(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            manifest = {"measurement": {"bootstrap_resamples": 10, "random_seed": 7,
                                        "repetitions": 3, "compile_repetitions": 0}}
            (root / "manifest.json").write_text(json.dumps(manifest))
            (root / "preflight.json").write_text(json.dumps({"benchmarks": [
                {"benchmark": "fib", "status": "PASS"},
                {"benchmark": "vmach", "status": "EXCLUDED_KNOWN_FAILURE"},
            ]}))
            rows = []
            for implementation, values in (("c", [10, 12, 11]), ("rust", [20, 22, 21])):
                for value in values:
                    rows.append({"benchmark": "fib", "implementation": implementation,
                                 "warmup": "false", "valid": "true",
                                 "normalized_duration_ns": value})
            fields = ["benchmark", "implementation", "warmup", "valid",
                      "normalized_duration_ns"]
            analysis.write_csv(root / "raw_samples.csv", fields, rows)
            payload = analysis.analyze_directory(root)
            with (root / "summary.csv").open(newline="") as stream:
                csv_rows = {row["benchmark"]: row["status"] for row in csv.DictReader(stream)}
            json_rows = {row["benchmark"]: row["status"] for row in payload["summary"]}
            self.assertEqual(csv_rows, json_rows)
            self.assertEqual(json_rows["fib"], "PASS")
            self.assertEqual(json_rows["vmach"], "EXCLUDED_KNOWN_FAILURE")


if __name__ == "__main__":
    unittest.main()
