"""The JSON boundary must fail closed; inference runs inside the ODL library."""
import importlib.util
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
import time_limit

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("odl_proof", ROOT / "tools/run_odl_proof.py")
runner = importlib.util.module_from_spec(spec)
spec.loader.exec_module(runner)
A = ["atom", 0]
B = ["atom", 1]


class ProofBoundary(unittest.TestCase):
    def run_proof(self, document, raw=False, env=None):
        with tempfile.TemporaryDirectory(prefix="proof input ") as directory:
            path = Path(directory) / "proof with spaces.json"
            path.write_text(document if raw else json.dumps(document))
            return subprocess.run(["python3", str(ROOT / "tools/run_odl_proof.py"), str(path)],
                                  capture_output=True, text=True, timeout=time_limit.SECONDS, env=env)

    def test_identity_roundtrip(self):
        result = self.run_proof(json.loads((ROOT / "examples/bootstrap/identity_proof.json").read_text()))
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(json.loads(result.stdout), [1])

    def test_rejects_wrong_goal_and_invalid_mp(self):
        for proof in (["K", A, B], ["MP", ["K", A, B], ["K", B, A]]):
            with self.subTest(proof=proof):
                result = self.run_proof({"version": 1, "goal": A, "proof": proof})
                self.assertNotEqual(result.returncode, 0)
                self.assertNotIn("[1]", result.stdout)

    def test_syntax_is_strict(self):
        good = {"version": 1, "goal": A, "proof": ["K", A, B]}
        cases = [dict(good, version=True), dict(good, extra=0),
                 dict(good, proof=["axiom", A]), dict(good, proof=["K", A]),
                 dict(good, goal=["atom", True]), dict(good, goal=["atom", -1]),
                 dict(good, goal=["atom", "0); val invalid : Nat = 1;"]),
                 dict(good, goal=["atom", runner.MAX_ATOM + 1]),
                 dict(good, goal=["imp", A])]
        for document in cases:
            with self.subTest(document=document), self.assertRaises(ValueError):
                runner.decode(document)
        result = self.run_proof('{"version":1,"version":1,"goal":["atom",0],"proof":[]}', raw=True)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("Duplicate", result.stderr)

    def test_resource_limits_are_failures(self):
        f = A
        for _ in range(runner.MAX_DEPTH + 1):
            f = ["imp", A, f]
        with self.assertRaises(ValueError):
            runner.decode({"version": 1, "goal": f, "proof": ["K", A, B]})
        import os
        env = dict(os.environ, OBELISK_ODL_FUEL="1")
        result = self.run_proof({"version": 1, "goal": ["imp", A, ["imp", B, A]],
                                 "proof": ["K", A, B]}, env=env)
        self.assertNotEqual(result.returncode, 0)
        self.assertNotIn("[1]", result.stdout)


if __name__ == "__main__":
    unittest.main()
