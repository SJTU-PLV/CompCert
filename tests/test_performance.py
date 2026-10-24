import csv
import json
from pathlib import Path
import tempfile
import unittest

from experiments import analyze_performance as analysis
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
