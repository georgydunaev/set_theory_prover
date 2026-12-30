"""The proof checker of NBGT as a theory file: it accepts all recorded proofs and proves what NBGTPedestal proves, it agrees with
NBGTPedestal on random steps, and it refuses proofs that break a condition of a rule."""
import os
import shutil
import sys
import tempfile
import unittest

sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "tools"))
import check_nbgt_in_obt as nbgt  # noqa: E402
import obt_checkers  # noqa: E402

IN = " 'x free 'y free in "             # x in y
# (what is wrong, the proof, a part of the message)
REFUSED = [
    ("another premise", IN + "bot weakening 'x free refl mp 'a theorem", "not the premise"),
    ("no implication", "'x free refl 'x free refl mp 'a theorem", "a proof of an implication"),
    ("the name is in the premise", IN + IN + "'x quantified_implication 'a theorem", "the name is in the premise"),
    ("a variable without a quantifier", "0 bound 'x free in bot weakening 'a theorem", "without a quantifier"),
    ("the same, below a quantifier", "1 bound 0 bound in all double_negation 'a theorem", "without a quantifier"),
    ("the same, in a term", IN + "0 bound 1 'compl app 'x instantiation 'a theorem", "without a quantifier"),
    ("the same, in an equation", IN + "'x free 0 bound 'x leibniz 'a theorem", "without a quantifier"),
    ("an unknown symbol", "'x free 1 'iota app refl 'a theorem", "a symbol with another arity"),
    ("another arity", "'x free 1 'upair app refl 'a theorem", "a symbol with another arity"),
    ("a term where a formula is needed", "'x free bot weakening 'a theorem", "two formulas are needed"),
    ("a formula where a term is needed", "bot refl 'a theorem", "a term is needed"),
    ("a formula where a proof is needed", "bot 'x gen 'a theorem", "a proof is needed"),
    ("a proof where a formula is needed", "'x free refl double_negation 'a theorem", "a formula is needed"),
    ("a formula is no theorem", "bot 'a theorem", "one proof is needed"),
    ("two proofs", "'x free refl 'x free refl 'a theorem", "one proof is needed"),
    ("no such axiom", "'falsity axiom 'a theorem", "no axiom falsity"),
    ("no such instruction", "sorry 'a theorem", "unknown instruction"),
    ("nothing kept", "'x free refl 12 keep 1 ref 'a theorem", "nothing is kept"),
    ("nothing on the stack", "mp", "are needed"),
    ("an argument too many", "'x free refl 'b 'a theorem", "wrong number of arguments"),
]


class TestNbgtChecker(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.folder = tempfile.mkdtemp(prefix="nbgt_obt_")
        cls.addClassCleanup(shutil.rmtree, cls.folder)
        cls.program = obt_checkers.compile_checker(nbgt.NAME, cls.folder)
        nbgt.export(cls.folder, 'PolyML.use "../tests/nbgt_checker_cases.ML"; val _ = NBGTCheckerCases.write "%s/cases.txt" 400;\n' % cls.folder)

    def text(self, name):
        with open(os.path.join(self.folder, name)) as f:
            return f.read()

    def test_all_theorems(self):
        expected = self.text("theorems.txt")
        self.assertIn("\nuniverse_least : ", expected)
        self.assertIn("\nno_self_member : (all (imp (in 0 0) (bot)))\n", expected)
        obt_checkers.compare(obt_checkers.check(self.program, self.text("proofs.txt")), expected)

    def test_random_steps(self):
        cases = [line.split("\t") for line in self.text("cases.txt").splitlines()]
        good = [c for c in cases if c[1] != "error"]
        bad = [c for c in cases if c[1] == "error"]
        self.assertGreater(len(good), 300)
        self.assertGreater(len(bad), 100)
        # one run for all that are accepted; a run ends at the first proof that is refused
        self.assertEqual(obt_checkers.check(self.program, "\n".join(w for w, _ in good)).splitlines(), [line for _, line in good] + ["end"])
        for (words, _), printed in zip(bad, obt_checkers.each(self.program, [w for w, _ in bad])):
            with self.subTest(words):
                self.assertRegex(printed, r"\Aerror: ")

    def test_refused(self):
        for (what, _, message), printed in zip(REFUSED, obt_checkers.each(self.program, [proof for _, proof, _ in REFUSED])):
            with self.subTest(what):
                self.assertRegex(printed, r"\Aerror: ")
                self.assertIn(message, printed)


if __name__ == "__main__":
    unittest.main()
