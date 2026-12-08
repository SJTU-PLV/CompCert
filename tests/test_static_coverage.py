import importlib.util
from pathlib import Path
import unittest


ROOT = Path(__file__).resolve().parents[1]
SPEC = importlib.util.spec_from_file_location(
    "analyze_static_coverage", ROOT / "experiments" / "analyze_static_coverage.py"
)
MODULE = importlib.util.module_from_spec(SPEC)
assert SPEC.loader is not None
SPEC.loader.exec_module(MODULE)


class StaticCoverageParserTests(unittest.TestCase):
    def test_separates_allocation_and_decision_denominators(self):
        parsed = MODULE.parse_diagnostics("""
[static-direct] readonly-candidate f::p strict=true range=[0,4) address-taken=false calls=1 compatible=true
[static-direct] arrays=3 static=1 dynamic=2 accesses=7 native-functions=1 native-allocations=1
[static-direct] required-range unknown=2 insufficient-calls=1
[static-direct] decisions native-access=4 native-call=1
[static-direct] fallback CallReceivesAllocation=2
[static-direct] StaticDirect f::a accesses=7 calls(no-access=0 read-only=0 may-write=0 may-escape=0 unknown=0)
""")
        self.assertEqual(parsed["candidates"], 3)
        self.assertEqual(parsed["native_array_accesses"], 7)
        self.assertEqual(parsed["native_slice_access_decisions"], 4)
        self.assertEqual(parsed["native_slice_call_decisions"], 1)
        self.assertEqual(parsed["primary_fallback_reasons"], {"CallReceivesAllocation": 2})
        self.assertTrue(parsed["readonly_candidates"][0]["compatible"])


if __name__ == "__main__":
    unittest.main()
