"""The proof checker of MKTD3 as a theory file: it accepts the whole library and proves what the SML checker proves, it has the same
verdict on changed proofs and on the judgments of the tests of the pedestal, and it refuses known ways to prove False."""
import os
import shutil
import sys
import tempfile
import unittest
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "tools"))
import check_mktd3_in_obt as mktd3  # noqa: E402
import obt_checkers  # noqa: E402

SLICES = ["e_mktd3_formation_rules", "j_mktd3_refusals", "m_mktd3_alpha", "p_mktd3_contexts", "r_mktd3_instantiation",
          "s_mktd3_membership_guards", "ac_mktd3_family_values", "ak_mktd3_w_types", "al_transparent_let", "ae_mktd3_transport",
          "ai_sum_tree", "ao_small_types"]
FALSE = " 'False const "
CLASS_IN = " 'In const %s app %s app "                      # x in A
RUSSELL = CLASS_IN % ("0 bound", "0 bound") + FALSE + "pi " # not (z in z), z the innermost variable
SETS = " Class 'isSet const 0 bound app sigma "             # some class is a set
SOME = " Prop %s %s 2 bound pi pi 1 bound pi pi "              # both parts, for some proof of the first one
REFUSED = [
    ("Russell's class", "Class Class" + RUSSELL + "lam 'c member", "a proper class may be an element"),
    # GitHub #316: the member and the class of the second part have different numbers
    ("a guard that speaks of another class", "Class Class" + SOME % (CLASS_IN % ("1 bound", "1 bound") + FALSE + "pi ", SETS) + "lam 'c member",
     "a proper class may be an element"),
    ("a guard in one case of two", "Class Class 'Or const 'isSet const 0 bound app app" + RUSSELL + "app lam 'c member",
     "a proper class may be an element"),
    ("pairs with one guard", "Class Class Class 'isSet const 0 bound app lam lam 'c pairMember", "a proper class may be part"),
    ("elements of what is no class", "Prop Class 'isSet const 0 bound app lam 'c member", "is no class"),
    ("isSet a second time", "Class Prop pi Class Class lam 'isSet define", "used already"),
    ("a declared name, defined later", "Prop 'P axiom Prop 'False const 'P define", "used already"),
    ("a definition by itself", "Prop 'P const 'False const pi 'P define", "nothing is kept"),
    ("a proof that cites itself", "'False const 'a const 'a theorem", "nothing is kept"),
    ("the type of all large types", "0 large 0 large 'a theorem", "another sort"),
    ("Prop : Prop", "Prop Prop 'a theorem", "another"),
    ("a small type of all classes", "3 small Class 'a theorem", "not small"),
    ("a statement that is no type", "0 lit 0 lit 'a theorem", "stands for a type"),
    ("a variable without a binder", "Nat 0 bound 'a theorem", "without a binder"),
    ("a variable without a binder, in a statement", "0 bound 'a axiom", "without a binder"),
    ("witnesses from Prop", "Prop Class 'isSet const 0 bound app sigma 'a theorem", "another"),
    ("no such instruction", "sorry 'a theorem", "unknown instruction"),
    ("nothing kept", "Nat 999 term 'a theorem", "nothing is kept"),
    ("nothing on the stack", "pi", "something is missing"),
    ("an argument too many", "Nat 0 lit 'b 'a theorem", "too many arguments"),
    ("a type and no proof", "Nat 'a theorem", "something is missing"),
]


class TestMktd3Checker(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.folder = tempfile.mkdtemp(prefix="mktd3_obt_")
        cls.addClassCleanup(shutil.rmtree, cls.folder)
        names = ", ".join('"slice_%s"' % name for name in SLICES)
        cases = ('PolyML.use "../tests/mktd3_checker_cases.ML"; val _ = Mktd3CheckerCases.changed "%s/changed.txt" 400;\n'
                 'val _ = mktd3CheckerSlices "%s/slices.txt" [%s];\n' % (cls.folder, cls.folder, names))
        with ThreadPoolExecutor(2) as pool:
            compiled = pool.submit(obt_checkers.compile_checker, mktd3.NAME, cls.folder)
            pool.submit(mktd3.export, cls.folder, cases).result()
            cls.program = compiled.result()

    def text(self, name):
        with open(os.path.join(self.folder, name)) as f:
            return f.read()

    def test_the_library(self):
        printed, expected = obt_checkers.check(self.program, self.text("proofs.txt")), self.text("theorems.txt")
        self.assertIn("\nmember omega : Class := ", expected)
        self.assertIn("\ntheorem thm_membership_well_orders_ordinals : ", expected)
        self.assertGreater(len(expected.splitlines()), 1000)
        self.assertTrue(printed == expected, printed[-500:])

    def same_verdicts(self, name, least):
        cases = [case.split("\n", 1) for case in self.text(name).split("=== ")[1:]]
        for verdict in ("accepted", "refused"):
            self.assertGreater(sum(label.startswith(verdict) for label, _ in cases), least)
        first = obt_checkers.check(self.program, "").count("\n") - 1
        for (label, words), printed in zip(cases, obt_checkers.each(self.program, [words for _, words in cases])):
            with self.subTest(label):
                lines = printed.splitlines()
                # every entry has its line, up to the judgment itself, which is the last one
                self.assertEqual(len(lines), first + words.count("\n") + label.startswith("accepted"), lines[-1])
                self.assertEqual(lines[-1] == "end", label.startswith("accepted"), lines[-1])

    def test_changed_proofs(self):
        self.same_verdicts("changed.txt", 100)

    def test_judgments_of_the_pedestal_tests(self):
        self.same_verdicts("slices.txt", 50)

    def test_refused(self):
        for (what, _, message), printed in zip(REFUSED, obt_checkers.each(self.program, [words for _, words, _ in REFUSED])):
            with self.subTest(what):
                self.assertRegex(printed.splitlines()[-1], "^error: ")
                self.assertIn(message, printed.splitlines()[-1])

    def test_a_guard_of_the_member(self):
        words = "Class Class" + SOME % (CLASS_IN % ("1 bound", "1 bound") + FALSE + "pi ", " 'isSet const 2 bound app ") + "lam 'c member "
        self.assertTrue(obt_checkers.check(self.program, words).endswith("\nend\n"))

    def test_a_class_that_is_unfolded_for_ever(self):
        """c = {z | z in z}: (c in c) unfolds to itself, and comparing it with another proposition ends."""
        words = "Class Class" + CLASS_IN % ("0 bound", "0 bound") + "lam 'c member "
        itself = CLASS_IN % ("'c const", "'c const")
        proof = itself + "0 bound lam 'a theorem"
        self.assertTrue(obt_checkers.check(self.program, words + itself + itself + "pi " + proof).endswith("\nend\n"))
        self.assertIn("another type", obt_checkers.check(self.program, words + itself + FALSE + "pi " + proof))


if __name__ == "__main__":
    unittest.main()
