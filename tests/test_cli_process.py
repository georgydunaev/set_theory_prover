"""Failure paths must not advertise a working compiler or successful proof check."""

import contextlib
import io
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import obelisk_cli as cli


class TestCLIProcess(unittest.TestCase):
    def test_partial_certificate_is_never_installed(self):
        with tempfile.TemporaryDirectory() as work:
            output = Path(work, "proof.lp")
            output.write_text("previous certificate")
            code, _, _ = cli.run_lp_export("""
                val stream = TextIO.openOut obeliskLPOutput;
                val _ = TextIO.output (stream, "partial");
                val _ = TextIO.closeOut stream;
                val _ = raise Fail "export interrupted";
            """, str(output))
            self.assertNotEqual(code, 0)
            self.assertEqual(output.read_text(), "previous certificate")

    def test_record_lookup_reports_checker_failure(self):
        output = io.StringIO()
        with patch.object(cli, "run_polyml", return_value=(124, "", "time limit")), contextlib.redirect_stderr(output):
            code = cli.cmd_theorem("thm_a01", exact=True)
        self.assertEqual(code, 124)
        self.assertIn("time limit", output.getvalue())
        self.assertNotIn("Unknown theorem", output.getvalue())

    def test_missing_compiler_has_a_readable_error(self):
        with patch.object(cli, "find_poly_binary", side_effect=RuntimeError("Poly/ML missing")):
            code, out, err = cli.run_polyml("val x = 1;")
        self.assertNotEqual(code, 0)
        self.assertEqual(out, "")
        self.assertIn("Poly/ML missing", err)

    def test_timeout_is_a_failure_without_a_traceback(self):
        with patch.object(cli, "find_poly_binary", return_value="poly"), patch.object(
            cli.subprocess, "run", side_effect=subprocess.TimeoutExpired(["poly"], 20)
        ):
            code, out, err = cli.run_polyml("val x = 1;")
        self.assertEqual(code, 124)
        self.assertEqual(out, "")
        self.assertIn("time limit", err)

    def test_status_reports_a_missing_or_failed_compiler(self):
        for missing in (True, False):
            with self.subTest(missing=missing):
                output = io.StringIO()
                lookup = {"side_effect": RuntimeError("missing")} if missing else {"return_value": "poly"}
                with patch.object(cli, "find_poly_binary", **lookup), patch.object(
                    cli.subprocess, "run", return_value=subprocess.CompletedProcess(["poly", "-v"], 1, "", "broken")
                ), contextlib.redirect_stdout(output):
                    code = cli.cmd_status(as_json=True)
                data = json.loads(output.getvalue())
                self.assertNotEqual(code, 0)
                self.assertEqual(data["polyml"]["status"], "unavailable")
                self.assertTrue(data["polyml"]["error"])
                self.assertNotIn("theorems_certified", data)


if __name__ == "__main__":
    unittest.main()
