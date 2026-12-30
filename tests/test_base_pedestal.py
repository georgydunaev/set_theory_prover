"""BASE (program/base/): tests/base_pedestal.ML must reach its end without a FAIL line, and a
theorem must not be constructible outside the pedestal (each attempt must be a compile error)."""
import os
import subprocess
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FILES = ["shared/libs/000_use_all_libs.ML", "shared/libs/display_name.ML", "shared/libs/marked_names.ML",
         "base/base_pedestal.ML", "base/base_deduction.ML", "base/base_theorems.ML",
         "base/base_print.ML"]
LIBRARY = FILES + ["base/base_trees.ML", "base/base_prover.ML", "base/base_pairs.ML",
                   "base/base_inference.ML", "base/class_prover.ML", "base/base_library.ML",
                   "base/base_sets.ML", "base/base_relations.ML"]
END = "\nBASE_TEST_END\n"


def poly(files, code=""):
    script = "".join('val _ = PolyML.use "%s";\n' % f for f in files) + code
    r = subprocess.run(["poly", "-q", "--error-exit", "--maxheap", "1500"],
                       input=script + '\nval _ = print "\\nBASE_TEST_END\\n";\n',
                       cwd=os.path.join(ROOT, "program"), capture_output=True, text=True,
                       timeout=300)
    return r.returncode, r.stdout + r.stderr


class TestBasePedestal(unittest.TestCase):
    def test_inferences(self):
        code, out = poly(FILES + [os.path.join(ROOT, "tests", "base_pedestal.ML")])
        self.assertEqual(code, 0, out[-3000:])
        self.assertIn(END, out, out[-3000:])
        self.assertIn("@@ok ", out)
        self.assertEqual([l for l in out.splitlines() if "FAIL" in l], [])

    def test_library_loads(self):
        # a proof that the pedestal refuses, or that the search does not find, raises while loading
        code, out = poly(LIBRARY, "val _ = List.app (fn (_, th) => ignore (BasePedestal.concl th)) "
                                  "(BaseLibrary.theorems () @ BaseInference.theorems);\n"
                                  'use "../tests/base_labels.ML";\n'
                                  # #8570: a second definition of a name would change what the statements before it say
                                  + "open BaseNotation;\n" + "".join(
            'val _ = (BaseLibrary.%s; print "\\n@@taken\\n") handle BaseHilbert.HILBERT m => print ("\\n@@refused " ^ m ^ "\\n");\n' % a
            for a in ('define_pred "isSet" "x" (n "x" == n "x")', 'define_term "isSet" "x" (n "x")', 'define_pred "union" "x" Fals',
                      # GitHub #352: names of the pedestal that have no surface syntax of their own
                      'define_term "singleton" "x" (n "x")', 'define_term "choice" "x" (n "x")')))
        self.assertEqual(code, 0, out[-3000:])
        self.assertIn(END, out)
        self.assertIn("@@ok base_labels", out)
        self.assertEqual([l for l in out.splitlines() if "@@FAIL" in l], [])
        self.assertNotIn("@@taken", out)
        self.assertEqual([l for l in out.splitlines() if l.startswith("@@refused ")],
                         ["@@refused isSet: the name is already used"] * 2 + [f"@@refused {name}: the name is already used" for name in ("union", "singleton", "choice")], out[-3000:])

    def test_pedestal_loads_alone(self):
        code, out = poly(["base/base_pedestal.ML"],
                         "val th : BasePedestal.thm = BasePedestal.axiom \"refl\";")
        self.assertEqual(code, 0, out[-3000:])
        self.assertIn(END, out)

    def test_thm_is_abstract(self):
        # The message is checked too, so that a misspelt attempt does not count as a refusal.
        for attempt, message in (
                ("val th = BasePedestal.Thm BaseLanguage.Bot;", "has not been declared"),
                ("val th : BasePedestal.thm = BaseLanguage.Bot;", "incompatible types"),
                ("fun f (BasePedestal.Thm x) = x;", "has not been declared"),
                ("structure Fake = struct datatype thm = Thm of "
                 "BaseLanguage.form end;\n"
                 "val h = BasePedestal.concl (Fake.Thm BaseLanguage.Bot);", "Type error")):
            with self.subTest(attempt):
                code, out = poly(["base/base_pedestal.ML"], attempt)
                self.assertNotEqual(code, 0)
                self.assertNotIn(END, out)
                self.assertIn(message, out)


if __name__ == "__main__":
    unittest.main()
