"""Codec (program/mktd1/pedestal/codec.ML) is up to date with typetheory.ML, and tests/test_codec.ML
passes: unordered lists do not depend on input order, save and load round-trips, and
non-canonical or malformed text is rejected; tests/test_unordered_conj.ML checks the
conjunction of an unordered list in the pedestal."""
import os
import subprocess
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


class TestCodec(unittest.TestCase):
    def test_generated_up_to_date(self):
        for tool in ("gen_codec.py", "gen_proof_passes.py"):
            r = subprocess.run(["python3", os.path.join(ROOT, "tools", tool), "--check"],
                               capture_output=True, text=True)
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)

    def test_sml(self):
        with open(os.path.join(ROOT, "tests", "test_codec.ML")) as f:
            r = subprocess.run(["poly", "-q", "--error-exit", "--maxheap", "3300"], stdin=f, cwd=os.path.join(ROOT, "program"),
                               capture_output=True, text=True, timeout=300)
        self.assertIn("CODEC_OK", r.stdout, r.stdout[-3000:] + r.stderr[-2000:])

    def test_unordered_conj(self):
        env = dict(os.environ, OBELISK_CHECK_ONLY="none", OBELISK_CHECK_UPTO="mktd1/library/unordered_conj.ML")
        with open(os.path.join(ROOT, "tests", "test_unordered_conj.ML")) as f:
            r = subprocess.run(["poly", "-q", "--error-exit", "--maxheap", "3300", "--use", "mktd1/main/all.ML"], stdin=f,
                               cwd=os.path.join(ROOT, "program"), env=env,
                               capture_output=True, text=True, timeout=600)
        self.assertIn("UCONJ_OK", r.stdout, r.stdout[-3000:] + r.stderr[-2000:])

    def test_thm_store(self):
        env = dict(os.environ, OBELISK_CHECK_ONLY="none", OBELISK_CHECK_UPTO="mktd1/library/class_injections.ML")
        with open(os.path.join(ROOT, "tests", "test_thm_store.ML")) as f:
            r = subprocess.run(["poly", "-q", "--error-exit", "--maxheap", "3300", "--use", "mktd1/main/all.ML"], stdin=f,
                               cwd=os.path.join(ROOT, "program"), env=env,
                               capture_output=True, text=True, timeout=600)
        self.assertIn("THMSTORE_OK", r.stdout, r.stdout[-3000:] + r.stderr[-2000:])


if __name__ == "__main__":
    unittest.main()
