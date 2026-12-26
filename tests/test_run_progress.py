"""The status of a site run names the failed gate steps, or the reason when no step failed (#8529)."""
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

HELPER = Path(__file__).resolve().parents[1] / "tools/run_progress.py"
PASSED = "4ab6. definitions (slice aq, #8485)    1s PASS\n"


class GateFailure(unittest.TestCase):
    def failure(self, **logs):
        with tempfile.TemporaryDirectory() as run:
            for name, text in logs.items():
                Path(run, name + ".log" if name == "gate" else name + ".txt").write_text(text)
            return subprocess.run([sys.executable, str(HELPER), "--gate-failure", run],
                                  capture_output=True, text=True, check=True).stdout.strip()

    def test_names_every_failed_step(self):
        gate = PASSED + "5j. quick tests (#8189)     192s FAIL\n    == test_x: FAILED\n" + \
            PASSED.replace("4ab6", "4ab2").replace("PASS", "FAIL") + "VERIFICATION FAILED (logs: x)\n"
        self.assertEqual(self.failure(gate=gate, log="the export\n"), "5j 4ab2")

    def test_gives_the_reason_without_a_failed_step(self):
        gate = "Pedestal gate logs: /x\n" + PASSED + "Pedestal gate: sources or HEAD changed during verification\n"
        self.assertEqual(self.failure(gate=gate),
                         "no step failed; Pedestal gate: sources or HEAD changed during verification")

    def test_names_the_step_where_the_gate_stopped(self):
        self.assertEqual(self.failure(gate=PASSED + "5j. quick tests"), "no step failed; 5j. quick tests")

    def test_gate_without_output(self):
        self.assertEqual(self.failure(gate="", log="1. x  1s FAIL\n"), "no step failed; the gate printed nothing")

    def test_run_from_before_the_gate_log(self):
        self.assertEqual(self.failure(log="5j. quick tests  1s FAIL\n"), "5j")


if __name__ == "__main__":
    unittest.main()
