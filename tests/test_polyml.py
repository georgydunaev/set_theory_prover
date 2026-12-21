"""A run of Poly/ML that did not reach its end is a failure."""

from pathlib import Path
import subprocess
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from tools import polyml


class TestPolyML(unittest.TestCase):
    def test_missing_compiler_has_a_readable_error(self):
        with patch.object(polyml, "find_poly_binary", side_effect=RuntimeError("Poly/ML missing")):
            code, out, err = polyml.run_polyml("val x = 1;")
        self.assertNotEqual(code, 0)
        self.assertEqual(out, "")
        self.assertIn("Poly/ML missing", err)

    def test_timeout_is_a_failure_without_a_traceback(self):
        with patch.object(polyml, "find_poly_binary", return_value="poly"), patch.object(
            polyml.subprocess, "run", side_effect=subprocess.TimeoutExpired(["poly"], 20)
        ):
            code, out, err = polyml.run_polyml("val x = 1;")
        self.assertEqual(code, 124)
        self.assertEqual(out, "")
        self.assertIn("time limit", err)


if __name__ == "__main__":
    unittest.main()
