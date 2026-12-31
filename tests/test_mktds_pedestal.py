"""MKTDS (program/mktds/): tests/mktds_pedestal.ML must reach its end without a FAIL line, and a
theorem must not be constructible outside the pedestal (each attempt must be a compile error)."""
import os
import subprocess
import sys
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
        # tools/libraries.py checks the libraries of MKTDS that have changed, and those that use them
        r = subprocess.run([sys.executable, os.path.join(ROOT, "tools", "libraries.py"), "run", "mktds",
                            os.path.join(ROOT, "tests", "mktds_pedestal.ML")], capture_output=True, text=True, timeout=1200)
        out = r.stdout + r.stderr
        self.assertEqual(r.returncode, 0, out[-3000:])
        self.assertIn("@@ok ", out)
        self.assertEqual([l for l in out.splitlines() if "@@FAIL" in l], [])

    def test_pedestal_loads_alone(self):
        code, out = poly(["mktds/mktds_pedestal.ML"], "val th : MKTDSPedestal.thm = MKTDSPedestal.assume (MKTDSLanguage.bot ());")
        self.assertEqual(code, 0, out[-3000:])
        self.assertIn(END, out)

    def test_pedestal_with_the_axioms_used(self):
        # Only the generator of the pages loads this wrapper, so a new value of the pedestal that it lacks was found first by the site.
        code, out = poly(["mktds/mktds_pedestal.ML", "mktds/mktds_axioms_used.ML"],
                         "val [] : string list = MKTDSPedestal.axioms_used (MKTDSPedestal.assume (MKTDSLanguage.bot ()));")
        self.assertEqual(code, 0, out[-3000:])
        self.assertIn(END, out)

    def test_two_threads(self):
        # GitHub #317: one name, defined by two threads as true and as false. The long body takes time to check.
        code, out = poly(["mktds/mktds_pedestal.ML", "../tests/two_threads.ML"], """
          local
            open MKTDSLanguage
            val truth = imp (bot ()) (bot ())
            val long = Node ("And", [], List.tabulate (3000, fn _ => truth))
            fun define name body () = MKTDSPedestal.define {name = name, args = [], body = body, result = Form}
            fun pair i = let val name = "Race" ^ Int.toString i in (define name long, define name (bot ())) end
          in
            val () = print (if TwoThreads.exclude 300 pair then "@@excluded" else "@@TWO DEFINITIONS")
            val names = List.map #name (MKTDSPedestal.definitions ())
            val () = print (if length (List.filter (String.isPrefix "Race") names) = 300 then "@@each once" else "@@NOT ONCE")
          end;""")
        self.assertEqual(code, 0, out[-3000:])
        self.assertIn("@@excluded", out)
        self.assertIn("@@each once", out)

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
