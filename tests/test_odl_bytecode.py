"""Exercise the serialized boundary, not a second VM implementation."""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]


class BytecodeBoundary(unittest.TestCase):
    def run_code(self, code):
        with tempfile.TemporaryDirectory(prefix="bytecode paths ") as temporary:
            path = Path(temporary) / "input.json"
            path.write_text(json.dumps(code))
            return subprocess.run(["python3", str(ROOT / "tools/run_odl_bytecode.py"), str(path)],
                                  capture_output=True, text=True, timeout=30)

    def test_compiler_serialization_round_trip(self):
        emitted = subprocess.run(["bash", "tools/run_odl.sh", "--emit-nats",
                                  "examples/bootstrap/instruction_compiler.odl", "bytecode"],
                                 cwd=ROOT, capture_output=True, text=True, check=True, timeout=30)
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
