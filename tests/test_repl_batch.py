#!/usr/bin/env python3
"""
Unit tests for Obelisk CLI REPL Readline History & Non-Interactive Batch Mode (TKT-022).
"""

import os
import signal
import subprocess
import sys
import tempfile
import time
import unittest
from pathlib import Path

REPO_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
if REPO_DIR not in sys.path:
    sys.path.insert(0, REPO_DIR)

from tools.obelisk_repl import ObeliskReplRunner, REPO_ROOT


class TestObeliskReplBatchAndHistory(unittest.TestCase):
    def test_batch_pipe_execution_suppresses_prompt_and_verifies_theorem(self):
        repl_script = REPO_ROOT / "tools" / "obelisk_repl.py"
        surface_code = (
            "theorem BatchRefl : forall (A:Class). forall (x:Class). x in A -> x in A :=\n"
            "  Lambda (A:Class). Lambda (x:Class). fn (h : x in A) => h;\n"
        )
        proc = subprocess.run(
            [sys.executable, str(repl_script)],
            input=surface_code,
            text=True,
            capture_output=True,
            cwd=str(REPO_ROOT),
            timeout=25,
        )
        self.assertEqual(proc.returncode, 0, f"Batch REPL failed: {proc.stderr}\n{proc.stdout}")
        self.assertIn("REPL_OK:", proc.stdout)
        self.assertNotIn("obelisk>", proc.stdout)

    def test_readline_history_file_creation_and_persistence(self):
        with tempfile.TemporaryDirectory() as tmpdir:
            hist_path = Path(tmpdir) / ".obelisk_history"
            runner = ObeliskReplRunner(history_path=hist_path, timeout_sec=10.0, interactive=True)
            runner.load_history()
            runner.record_history_entry("formula F = forall (A:Class). A == A;")
            runner.record_history_entry(":quit")
            runner.save_history()

            self.assertTrue(hist_path.exists(), "Expected history file to be created")
            contents = hist_path.read_text(encoding="utf-8")
            self.assertIn("formula F = forall (A:Class). A == A;", contents)
            self.assertIn(":quit", contents)

    def test_timeout_enforced_and_cleans_up_poly_process(self):
        runner = ObeliskReplRunner(timeout_sec=1.0, interactive=False)
        # Infinite loop in SML evaluated via :sml
        code, out, err = runner.evaluate_snippet(":sml let fun loop () = loop () in loop () end")
        self.assertEqual(code, 124)
        self.assertIn("TIMEOUT", err)
        self.assertIsNone(runner._active_proc)

    def test_sigint_terminates_cleanly_without_zombie_processes(self):
        repl_script = REPO_ROOT / "tools" / "obelisk_repl.py"
        proc = subprocess.Popen(
            [sys.executable, str(repl_script), "--batch"],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            cwd=str(REPO_ROOT),
        )
        try:
            time.sleep(0.2)
            proc.send_signal(signal.SIGINT)
            rc = proc.wait(timeout=5.0)
            self.assertIn(rc, (130, -signal.SIGINT, 0))
        finally:
            if proc.poll() is None:
                proc.kill()
                proc.wait()
            for stream in (proc.stdin, proc.stdout, proc.stderr):
                if stream is not None:
                    stream.close()


if __name__ == "__main__":
    unittest.main()
