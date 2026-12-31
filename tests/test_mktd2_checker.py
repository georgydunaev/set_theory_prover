"""The proof checker of MKTD2 as a theory file: it accepts every entry of MKTD2 and refuses each of the other entries of the MKTD3 library,
and it has the verdict of the strict rules of the prover on random types and terms."""
import collections
import os
import re
import shutil
import sys
import tempfile
import unittest
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "tools"))
import check_mktd2_in_obt as mktd2  # noqa: E402
import obt_checkers  # noqa: E402

PREDICATE = " Class Prop pi "                           # Class -> Prop
# (what is wrong, the text, a part of the message); the MKTD3 checker accepts each of them
REFUSED = [
    ("a list of predicates", PREDICATE + "list 'a axiom", "R1"),
    # (fn p => 0) (isSet, 0): the function does not use what it is given
    ("a symbol as a part of a pair", "Nat Class Prop pi Nat sigma 0 lit lam 'isSet const 0 lit pair app 'a theorem", "R"),
    ("a large type as a value", "Nat 1 large Nat sigma 0 lit lam Class 0 lit pair app 'a theorem", "R"),
    ("trees with a class of branches", "Nat Nat Class lam w 'a axiom", "R4"),
    ("the type of all large types in a statement", "0 large 0 large sum 'a axiom", "R5"),
    ("a definition that quantifies over all predicates on classes", PREDICATE + "Class" + PREDICATE + " 0 bound 1 bound app pi lam 'c define", "R1"),
]
# the same definition, marked as an exception, is accepted, and its line says so
MARKED = PREDICATE + "Class" + PREDICATE + " 0 bound 1 bound app pi lam 'c dataTerm"


class TestMktd2Checker(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.folder = tempfile.mkdtemp(prefix="mktd2_obt_")
        cls.addClassCleanup(shutil.rmtree, cls.folder)
        cases = ('val _ = Mktd2ProofWords.refused "%s/refused.txt";\nval _ = PolyML.use "../tests/mktd2_checker_cases.ML";\n'
                 'val _ = Mktd2CheckerCases.write "%s/cases.txt" 500;\n' % (cls.folder, cls.folder))
        with ThreadPoolExecutor(2) as pool:
            compiled = pool.submit(obt_checkers.compile_checker, mktd2.NAME, cls.folder)
            pool.submit(mktd2.export, cls.folder, cases).result()
            cls.program = compiled.result()

    def text(self, name):
        with open(os.path.join(self.folder, name)) as f:
            return f.read()

    def cases(self, name):
        """The label of each case and the last line that is printed for it."""
        cases = [case.split("\n", 1) for case in self.text(name).split("=== ")[1:]]
        return [(label, printed.splitlines()[-1]) for (label, _), printed in zip(cases, obt_checkers.each(self.program, [words for _, words in cases]))]

    def test_the_library(self):
        expected = self.text("theorems.txt")
        self.assertIn("\ntheorem thm_membership_well_orders_ordinals : ", expected)
        self.assertIn("\ndataTerm NatW : ", expected)
        self.assertGreater(len(expected.splitlines()), 1000)
        obt_checkers.compare(obt_checkers.check(self.program, self.text("proofs.txt")), expected)

    def test_entries_outside_mktd2(self):
        cases = self.cases("refused.txt")
        self.assertIn("pst_funext", [label.split("\t")[0] for label, _ in cases])
        for label, line in cases:
            with self.subTest(label):
                self.assertRegex(line, "^error: (R1: |ref: nothing is kept)")

    def test_random_terms(self):
        found = collections.Counter()
        for label, line in self.cases("cases.txt"):
            with self.subTest(label):
                rule = re.match(r"(strict|broken R\d)", label)[1]
                found[rule] += 1
                self.assertEqual("strict" if line == "end" else line.replace("error: ", "broken ")[:9], rule)
        self.assertGreater(found["strict"], 200)
        for rule, least in (("R1", 50), ("R4", 5), ("R5", 5), ("R7", 3)):
            self.assertGreaterEqual(found["broken " + rule], least, rule)

    def test_refused(self):
        for (what, _, message), printed in zip(REFUSED, obt_checkers.each(self.program, [words for _, words, _ in REFUSED])):
            with self.subTest(what):
                self.assertIn("error: " + message, printed.splitlines()[-1])

    def test_a_marked_definition(self):
        self.assertRegex(obt_checkers.check(self.program, MARKED), r"\ndataTerm c : \(pi .*\) := .*\nend\n\Z")


if __name__ == "__main__":
    unittest.main()
