"""Every .mktd3 example compiles: the MKTD3 pedestal accepts all its theorems (#8508).

An example whose file name contains `wrong` shows an error and must be refused.
The examples are found, not listed, so a new example is checked without a change here.
"""
import glob
import os
import subprocess
import sys
import unittest

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
COMMANDS = os.path.join(REPO, "tools", "file_commands.py")
PATTERNS = ("examples/**/*.mktd3", "program/mktd3/examples/**/*.mktd3")


def examples():
    found = set()
    for pattern in PATTERNS:
        found.update(glob.glob(os.path.join(REPO, pattern), recursive=True))
    return sorted(found)


class ExamplesCompile(unittest.TestCase):
    def test_examples_are_found(self):
        self.assertGreater(len(examples()), 1)

    def test_each_example(self):
        for path in examples():
            name = os.path.relpath(path, REPO)
            with self.subTest(example=name):
                result = subprocess.run([sys.executable, COMMANDS, "compile", path],
                                        cwd=REPO, capture_output=True, text=True, timeout=300)
                if "wrong" in os.path.basename(path):
                    self.assertNotEqual(result.returncode, 0, f"{name} should be refused")
                else:
                    self.assertEqual(result.returncode, 0,
                                     f"{name} is refused:\n{(result.stdout + result.stderr)[-2000:]}")


if __name__ == "__main__":
    unittest.main()
