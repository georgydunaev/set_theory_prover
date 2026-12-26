"""MKTDS (program/mktds/): tests/mktds_pedestal.ML must reach its end without a FAIL line, and a
theorem must not be constructible outside the pedestal (each attempt must be a compile error)."""
import os
import subprocess
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
END = "\nMKTDS_TEST_END\n"


def poly(files, code=""):
    script = "".join('val _ = PolyML.use "%s";\n' % f for f in files) + code
    r = subprocess.run(["poly", "-q", "--error-exit", "--maxheap", "2000"],
                       input=script + '\nval _ = print "\\nMKTDS_TEST_END\\n";\n',
                       cwd=os.path.join(ROOT, "program"), capture_output=True, text=True,
                       timeout=300)
    return r.returncode, r.stdout + r.stderr


class TestMktdsPedestal(unittest.TestCase):
    def test_inferences(self):
        code, out = poly(["shared/libs/000_use_all_libs.ML", "mktds/mktds_all.ML",
                          os.path.join(ROOT, "tests", "mktds_pedestal.ML")])
        self.assertEqual(code, 0, out[-3000:])
        self.assertIn(END, out, out[-3000:])
        self.assertIn("@@ok ", out)
        self.assertEqual([l for l in out.splitlines() if "@@FAIL" in l], [])

    def test_pedestal_loads_alone(self):
        code, out = poly(["mktds/mktds_pedestal.ML"], "val th : MKTDSPedestal.thm = MKTDSPedestal.assume (MKTDSLanguage.bot ());")
        self.assertEqual(code, 0, out[-3000:])
        self.assertIn(END, out)

    def test_thm_is_abstract(self):
        # The message is checked too, so that a misspelt attempt does not count as a refusal.
        for attempt, message in (
                ("val th = MKTDSPedestal.Thm ([], [], MKTDSLanguage.bot ());", "has not been declared"),
                ("val th : MKTDSPedestal.thm = ([], [], MKTDSLanguage.bot ());", "incompatible types"),
                ("val d = MKTDSPedestal.defined;", "has not been declared")):
            with self.subTest(attempt):
                code, out = poly(["mktds/mktds_pedestal.ML"], attempt)
                self.assertNotEqual(code, 0)
                self.assertNotIn(END, out)
                self.assertIn(message, out)


if __name__ == "__main__":
    unittest.main()
