"""The proof checker of BASE as a theory file: it accepts all recorded proofs and proves what BasePedestal proves, it
agrees with BasePedestal on random steps, and it refuses proofs that break a condition of a rule."""
import os
import shutil
import sys
import tempfile
import unittest
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "tools"))
import check_base_in_obt as base  # noqa: E402

BOT_BOT = " bot assume bot impI "       # |- bot --> bot
P_XX = " 'x free 'x free eq "           # x = x
# (what is wrong, the proof, a part of the message)
REFUSED = [
    ("a hypothesis is left", "bot assume 'a theorem", "hypotheses are left in a"),
    ("the antecedent differs", "'refl axiom" + BOT_BOT + "'refl axiom impE 'a theorem", "antecedent differs"),
    ("no implication", "'refl axiom 'refl axiom impE 'a theorem", "not an implication"),
    ("the name is in a hypothesis", P_XX + "assume 'x allI" + P_XX + "impI 'a theorem", "a hypothesis is about x"),
    ("a term for a name with a hypothesis", P_XX + "assume bot class 'x instTerm" + P_XX + "impI 'a theorem", "hypotheses are left"),
    ("a formula with a hypothesis", "'P 0 meta assume bot 'P instMeta 'P 0 meta impI 'a theorem", "hypotheses are left"),
    ("a bound variable without a binder, assumed", "0 bound 0 bound eq assume", "not a well-formed formula"),
    ("the same, introduced", "'refl axiom 0 bound 0 bound eq impI 'a theorem", "not a well-formed formula"),
    ("the same, in a term", "'refl axiom 0 bound 'x instTerm 'a theorem", "not a well-formed term"),
    ("the same, below a binder", "'refl axiom 1 bound 0 bound in class 'x instTerm 'a theorem", "not a well-formed term"),
    ("the same, in a formula", "'instantiation axiom 0 bound 0 bound eq 'F 'z instMeta 'a theorem", "not a well-formed formula"),
    ("a parameter twice", "'instantiation axiom bot 'F 'z 'z instMeta 'a theorem", "repeated parameters"),
    ("another arity", "'instantiation axiom bot 'F instMeta 'a theorem", "another arity of F"),
    ("no such axiom", "'falsity axiom 'a theorem", "no axiom falsity"),
    ("no such instruction", "sorry 'a theorem", "no instruction sorry"),
    ("nothing kept", "'refl axiom 12 keepProof 1 proof 'a theorem", "nothing is kept"),
    ("a formula is no proof", "bot 1 keepForm 1 proof 'a theorem", "nothing is kept"),
    ("nothing on the stack", "impE", "something is missing"),
    ("an argument too many", "'refl axiom 'b 'a theorem", "too many arguments"),
]


class TestBaseChecker(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.folder = tempfile.mkdtemp(prefix="base_obt_")
        cls.addClassCleanup(shutil.rmtree, cls.folder)
        cls.program = base.compile_checker(cls.folder)
        base.export(cls.folder, 'PolyML.use "../tests/base_checker_cases.ML"; val _ = BaseCheckerCases.write "%s/cases.txt" 300;\n' % cls.folder)

    def text(self, name):
        with open(os.path.join(self.folder, name)) as f:
            return f.read()

    def printed(self, proofs):
        return base.check(self.program, proofs)

    def each(self, proofs):
        """What is printed for each proof. [WHY] Threads: a program made by Poly/ML waits 0.4 seconds before it ends."""
        with ThreadPoolExecutor(16) as pool:
            return list(pool.map(self.printed, proofs))

    def test_all_theorems(self):
        printed, expected = self.printed(self.text("proofs.txt")), self.text("theorems.txt")
        self.assertIn("\nrussell_class_is_proper : ", expected)
        self.assertIn("\ntarski : ", expected)
        self.assertGreater(len(expected.splitlines()), 200)
        self.assertTrue(printed == expected, printed[-500:])

    def test_random_steps(self):
        cases = [line.split("\t") for line in self.text("cases.txt").splitlines()]
        good = [c for c in cases if c[1] != "error"]
        bad = [c for c in cases if c[1] == "error"]
        self.assertGreater(len(good), 300)
        self.assertGreater(len(bad), 100)
        # one run for all that are accepted; a run ends at the first proof that is refused
        self.assertEqual(self.printed("\n".join(w for w, _ in good)).splitlines(), [line for _, line in good] + ["end"])
        for (words, _), printed in zip(bad, self.each(w for w, _ in bad)):
            with self.subTest(words):
                self.assertRegex(printed, r"\Aerror: ")

    def test_refused(self):
        for (what, _, message), printed in zip(REFUSED, self.each(proof for _, proof, _ in REFUSED)):
            with self.subTest(what):
                self.assertRegex(printed, r"\Aerror: ")
                self.assertIn(message, printed)

    def test_a_broken_proof_of_a_theorem(self):
        lines = self.text("proofs.txt").splitlines(keepends=True)
        expected = self.text("theorems.txt").splitlines()
        end = next(i for i, line in enumerate(lines) if "'russell_class_is_proper theorem" in line)
        self.assertEqual(self.printed("".join(lines[:end + 1])).splitlines(), expected[:end + 1] + ["end"])
        words = "".join(lines[:end + 1]).split()
        # a proof without one of its rules does not prove the same theorems
        rules = [i for i, w in enumerate(words) if w in ("impE", "impI", "allI", "instTerm", "instMeta")][::11]
        for i, printed in zip(rules, self.each(" ".join(words[:i] + words[i + 1:]) for i in rules)):
            with self.subTest(i):
                self.assertRegex(printed.splitlines()[-1], "error: ")


if __name__ == "__main__":
    unittest.main()
