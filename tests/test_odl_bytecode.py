"""Exercise the serialized boundary, not a second VM implementation."""
import json
import importlib.util
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest import mock
import time_limit

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("odl_bytecode", ROOT / "tools/run_odl_bytecode.py")
runner = importlib.util.module_from_spec(spec)
spec.loader.exec_module(runner)


class BytecodeBoundary(unittest.TestCase):
    def run_code(self, code, raw=False, env=None):
        with tempfile.TemporaryDirectory(prefix="bytecode paths ") as temporary:
            path = Path(temporary) / "input.json"
            path.write_text(code if raw else json.dumps(code))
            return subprocess.run(["python3", str(ROOT / "tools/run_odl_bytecode.py"), str(path)],
                                  capture_output=True, text=True, timeout=time_limit.SECONDS, env=env)

    def test_structural_limits(self):
        for code, message in (([0] * (runner.MAX_INSTRUCTIONS + 1), "instruction limit"),
                              ([runner.MAX_OPCODE + 1], "magnitude limit")):
            with self.subTest(message=message), self.assertRaisesRegex(ValueError, message):
                runner.decode(code)
        self.assertIn("1024", runner.decode([runner.MAX_OPCODE]))
        self.assertEqual(runner.decode([]), "(nil Nat)")
        self.assertEqual(runner.decode([0] * runner.MAX_INSTRUCTIONS).count("cons"), runner.MAX_INSTRUCTIONS)

    def test_malformed_and_oversized_json(self):
        for raw in (" " * (runner.MAX_BYTES + 1), "[" * 2000, "[NaN]", "[Infinity]", "[0,]"):
            with self.subTest(prefix=raw[:20]):
                result = self.run_code(raw, raw=True)
                self.assertNotEqual(result.returncode, 0)
                self.assertEqual(result.stdout, "")
                self.assertNotIn("Traceback", result.stderr)

    def test_timeout_is_failure(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "input.json"
            path.write_text("[]")
            with mock.patch.object(runner.subprocess, "run", side_effect=subprocess.TimeoutExpired("poly", 60)) as run:
                with self.assertRaises(subprocess.TimeoutExpired):
                    runner.run(path)
                self.assertEqual(run.call_args.kwargs["timeout"], runner.TIMEOUT_SECONDS)

    def test_exhaustion_does_not_emit_a_stack(self):
        result = self.run_code([0], env=dict(os.environ, OBELISK_ODL_FUEL="1"))
        self.assertNotEqual(result.returncode, 0)
        self.assertEqual(result.stdout, "")

    def test_empty_program(self):
        result = self.run_code([])
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(json.loads(result.stdout), [])

    def test_compiler_serialization_round_trip(self):
        emitted = subprocess.run(["bash", "tools/run_odl.sh", "--emit-nats",
                                  "examples/bootstrap/instruction_compiler.odl", "bytecode"],
                                 cwd=ROOT, capture_output=True, text=True, check=True, timeout=100)
        result = self.run_code(json.loads(emitted.stdout))
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(json.loads(result.stdout), [5])

    def test_vm_failure_is_process_failure(self):
        for code in ([2], [9], [9, 0]):
            result = self.run_code(code)
            self.assertNotEqual(result.returncode, 0)
            self.assertNotIn("[", result.stdout)

    def test_non_integer_input_rejected(self):
        for code in ([True], [-1], [1.5], ["0; arbitrary code"], {"code": [0]}):
            result = self.run_code(code)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("JSON list", result.stderr)


if __name__ == "__main__":
    unittest.main()
