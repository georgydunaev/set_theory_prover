"""tools/skipped_tests.py and the gate: a test that skips itself is named with its reason and is not remembered as passed."""
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
import skipped_tests  # noqa: E402

SUITE = '''
import sys, unittest
class A(unittest.TestCase):
    def test_docstring(self):
        """The first line of a docstring."""
        self.skipTest("it's gone")
    @unittest.skip("no x")
    def test_decorated(self): pass
    def test_noise(self):
        sys.stderr.write("a line\\\\nerr ... ")
        self.skipTest("late")
    def test_parts(self):
        for i in (1, 2):
            with self.subTest(i=i): self.skipTest("part %d" % i)
    def test_passes(self): pass
class B(unittest.TestCase):
    @classmethod
    def setUpClass(cls): raise unittest.SkipTest("no \\\\"y\\\\" or 'z'")
    def test_x(self): pass
'''.replace("\\\\", "\\")
PASSES = "import unittest\nclass C(unittest.TestCase):\n    def test_c(self): pass\n"
MODULE = 'import unittest\nraise unittest.SkipTest("no module")\n'


class SkippedTests(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.folder = Path(folder.name)
        (self.folder / "tests").mkdir()
        for name, text in (("test_a", SUITE), ("test_c", PASSES), ("test_m", MODULE)):
            (self.folder / f"tests/{name}.py").write_text(text)

    def log(self, name, *options):
        run = subprocess.run([sys.executable, "-B", "-m", "unittest", "discover", *options, "-s", "tests", "-p", f"{name}.py"],
                             cwd=self.folder, capture_output=True, text=True, timeout=100)
        self.assertEqual(run.returncode, 0, run.stderr)
        return run.stderr

    def test_every_reason_is_found(self):
        lines = skipped_tests.skipped(self.log("test_a", "-v"))
        self.assertEqual(sorted((re.split(r" \(", line)[0], line.split("): ")[-1]) for line in lines),
                         [("setUpClass", "no \"y\" or 'z'"), ("test_decorated", "no x"), ("test_docstring", "it's gone"),
                          ("test_noise", "late"), ("test_parts", "part 1"), ("test_parts", "part 2")])
        self.assertIn("no module", skipped_tests.skipped(self.log("test_m", "-v"))[0])
        self.assertEqual(skipped_tests.skipped(self.log("test_c", "-v")), [])

    def test_a_log_without_reasons_is_no_pass(self):
        self.assertEqual(skipped_tests.skipped(self.log("test_a")), ["the log gives 0 reasons for 6 skipped tests"])

    def test_the_gate_does_not_mark_a_skipped_test_as_passed(self):
        gate = (ROOT / "tools/verify_pedestals.sh").read_text(encoding="utf-8")
        functions = [re.search(rf"^{name}\(\) .*?}}$" if name == "skips" else rf"^{name}\(\) {{.*?^}}$", gate, re.M | re.S).group(0)
                     for name in ("skips", "run_test")]
        script = "\n".join([*functions, 'mark() { echo "$1 $2"; }', "run_test test_a", "run_test test_m", "run_test test_c"])
        run = subprocess.run(["bash", "-c", script], env={"PATH": "/usr/bin:/bin:" + str(Path(sys.executable).parent),
                                                          "REPO": str(self.folder), "TMP": str(self.folder)},
                             capture_output=True, text=True, timeout=100)
        self.assertEqual(run.stdout.split("\n")[:-1], ["begin test_a", "begin test_m", "begin test_c", "pass test_c"], run.stderr)
        for name in ("test_a", "test_m", "test_c"):
            self.assertRegex((self.folder / f"{name}.result").read_text(), r"^\d+ ok$")


if __name__ == "__main__":
    unittest.main()
