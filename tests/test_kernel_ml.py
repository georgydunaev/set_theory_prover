"""The kernel-only SML tests tests/kernel_*.ML pass: each is run in a fresh Poly/ML process
after the kernel files 00-08, must reach its end and must print no FAIL line."""
import glob
import os
import subprocess
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
KERNEL = ["shared/libs/node_memo.ML"] + ["mktd1/kernel/%s.ML" % f for f in (
    "00_preamble", "01_core_ast", "02_globvars", "03_printers", "04_subst", "05_rules",
    "06_definitions", "07_theorems")] + ["mktd1/tactics/08_tactics.ML"]


class TestKernelMl(unittest.TestCase):
    def test_kernel_files(self):
        tests = sorted(glob.glob(os.path.join(ROOT, "tests", "kernel_*.ML")))
        self.assertTrue(tests)
        for path in tests:
            with self.subTest(os.path.basename(path)):
                files = KERNEL + [path]
                script = "".join('val _ = PolyML.use "%s";\n' % f for f in files)
                r = subprocess.run(["poly", "-q", "--error-exit", "--maxheap", "900"],
                                   input=script + 'val _ = print "\\nKERNEL_TEST_END\\n";\n',
                                   cwd=os.path.join(ROOT, "program"),
                                   capture_output=True, text=True, timeout=110)
                out = r.stdout + r.stderr
                self.assertEqual(r.returncode, 0, out[-3000:])
                self.assertIn("\nKERNEL_TEST_END\n", out, out[-3000:])
                failed = [l for l in out.splitlines() if "FAIL" in l]
                self.assertEqual(failed, [])


if __name__ == "__main__":
    unittest.main()
