"""NBGT (program/nbgt/): tests/nbgt_pedestal.ML must reach its end without a FAIL line, and a
theorem must not be constructible outside the pedestal (each attempt must be a compile error)."""
import os
import subprocess
import unittest
import time_limit

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FILES = ["shared/libs/000_use_all_libs.ML", "shared/libs/display_name.ML", "shared/libs/marked_names.ML",
         "nbgt/nbgt_pedestal.ML", "nbgt/nbgt_deduction.ML",
         "nbgt/nbgt_print.ML", "nbgt/nbgt_reader.ML", "nbgt/nbgt_theorems.ML"]
END = "\nNBGT_TEST_END\n"


def poly(files, code=""):
    script = "".join('val _ = PolyML.use "%s";\n' % f for f in files) + code
    r = subprocess.run(["poly", "-q", "--error-exit", "--maxheap", "500"],
                       input=script + '\nval _ = print "\\nNBGT_TEST_END\\n";\n',
                       cwd=os.path.join(ROOT, "program"), capture_output=True, text=True,
                       timeout=time_limit.SECONDS)
    return r.returncode, r.stdout + r.stderr


class TestNbgtPedestal(unittest.TestCase):
    def test_inferences(self):
        code, out = poly(FILES + [os.path.join(ROOT, "tests", "nbgt_pedestal.ML")])
        self.assertEqual(code, 0, out[-3000:])
        self.assertIn(END, out, out[-3000:])
        self.assertIn("@@ok ", out)
        self.assertEqual([l for l in out.splitlines() if "FAIL" in l], [])

    def test_pedestal_loads_alone(self):
        code, out = poly(["nbgt/nbgt_pedestal.ML"],
                         "val th : NBGTPedestal.thm = NBGTPedestal.refl (NBGTLanguage.Free \"a\");")
        self.assertEqual(code, 0, out[-3000:])
        self.assertIn(END, out)

    def test_thm_is_abstract(self):
        # The message is checked too, so that a misspelt attempt does not count as a refusal.
        for attempt, message in (
                ("val th = NBGTPedestal.Thm NBGTLanguage.Bot;", "has not been declared"),
                ("val th : NBGTPedestal.thm = NBGTLanguage.Bot;", "incompatible types"),
                ("fun f (NBGTPedestal.Thm x) = x;", "has not been declared"),
                ("structure Fake = struct datatype thm = Thm of "
                 "NBGTLanguage.form end;\n"
                 "val h = NBGTPedestal.concl (Fake.Thm NBGTLanguage.Bot);", "Type error")):
            with self.subTest(attempt):
                code, out = poly(["nbgt/nbgt_pedestal.ML"], attempt)
                self.assertNotEqual(code, 0)
                self.assertNotIn(END, out)
                self.assertIn(message, out)


if __name__ == "__main__":
    unittest.main()
