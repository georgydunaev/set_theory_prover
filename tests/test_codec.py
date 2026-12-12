"""Codec (program/types/codec.ML) is up to date with typetheory.ML, and tests/test_codec.ML
passes: unordered lists do not depend on input order, save and load round-trips, and
non-canonical or malformed text is rejected."""
import os
import subprocess
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


class TestCodec(unittest.TestCase):
    def test_generated_up_to_date(self):
        r = subprocess.run(["python3", os.path.join(ROOT, "tools", "gen_codec.py"), "--check"],
                           capture_output=True, text=True)
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)

    def test_sml(self):
        with open(os.path.join(ROOT, "tests", "test_codec.ML")) as f:
            r = subprocess.run(["poly", "-q", "--maxheap", "3300"], stdin=f, cwd=os.path.join(ROOT, "program"),
                               capture_output=True, text=True, timeout=300)
        self.assertIn("CODEC_OK", r.stdout, r.stdout[-3000:] + r.stderr[-2000:])


if __name__ == "__main__":
    unittest.main()
