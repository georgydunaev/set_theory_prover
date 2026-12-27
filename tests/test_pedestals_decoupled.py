"""Each pedestal stands alone: its files load, of this repository, only files of the same pedestal (MKTD1A's also
program/shared/libs/), and the pedestals of BASE, NBGT and MKTD3 compile with nothing else loaded.

[WHY] tests/test_program_layout.py separates the systems by folder; this test also separates a pedestal from the
untrusted library, front end and pages of its own system."""
import os
import subprocess
import sys
import unittest
import time_limit

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "tests"))
import test_program_layout as layout  # noqa: E402

# pedestal -> (prefixes of its files, prefixes it may load besides them)
PEDESTALS = {
    "BASE": (("base/base_pedestal.ML",), ()),
    "NBGT": (("nbgt/nbgt_pedestal.ML",), ()),
    "MKTDS": (("mktds/mktds_pedestal.ML",), ()),
    "MKTD1A": (("mktd1/pedestal/",), ("shared/libs/",)),
    "MKTD3": (("mktd3/pedestal/",), ()),
}
ALONE = {
    "BASE": ["base/base_pedestal.ML"],
    "NBGT": ["nbgt/nbgt_pedestal.ML"],
    "MKTDS": ["mktds/mktds_pedestal.ML"],
    "MKTD3": ["mktd3/pedestal/dependent_%s.ML" % part for part in
              ("syntax", "substitution", "reduction", "definitions", "eval", "typechecker")],
}
END = "PEDESTAL_ALONE_END"


class TestPedestalsDecoupled(unittest.TestCase):
    def test_loads(self):
        files = set(layout.tracked())
        for name, (own, more) in PEDESTALS.items():
            pedestal = [f for f in files if f.endswith(".ML") and f.startswith(own)]
            self.assertTrue(pedestal, name)
            for f in pedestal:
                for g in layout.loads(f, files):
                    self.assertTrue(g.startswith(own + more), "%s: %s loads %s" % (name, f, g))

    def test_mktd3_list_is_complete(self):
        self.assertEqual(sorted(ALONE["MKTD3"]),
                         sorted(f for f in layout.tracked()
                                if f.startswith("mktd3/pedestal/") and f.endswith(".ML")))

    def test_compile_alone(self):
        for name, files in ALONE.items():
            with self.subTest(name):
                script = "".join('val _ = PolyML.use "%s";\n' % f for f in files)
                r = subprocess.run(["poly", "-q", "--error-exit", "--maxheap", "500"],
                                   input=script + 'val _ = print "\\n%s\\n";\n' % END,
                                   cwd=os.path.join(ROOT, "program"), capture_output=True,
                                   text=True, timeout=time_limit.SECONDS)
                self.assertEqual(r.returncode, 0, (r.stdout + r.stderr)[-3000:])
                self.assertIn("\n%s\n" % END, r.stdout)


if __name__ == "__main__":
    unittest.main()
