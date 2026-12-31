"""The proof checker of MKTDS as a theory file: it accepts all recorded proofs of the system and proves what MKTDSPedestal proves, it
agrees with MKTDSPedestal on random steps, and it refuses proofs that break a condition of a rule."""
import collections
import os
import shutil
import sys
import tempfile
import unittest

sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "tools"))
import check_mktds_in_obt as mktds  # noqa: E402
import obt_checkers  # noqa: E402

RULES = ("axiom definition assume impI impE allI allE notI notE andI andE orI orE iffI iffE1 iffE2 exI exE exUniqueI exUniqueE1 exUniqueE2 "
         "allSetI allSetE allInI allInE exInI exInE with_conditions instantiate discharge").split()
X, Y = " 'x var ", " 'y var "
IN = X + Y + "2 'In node "              # x in y
SET = X + "1 'isSet node "
P = " 'P metaForm "
# (what is wrong, the text, a part of the message)
REFUSED = [
    ("a hypothesis is left", IN + "assume 'a theorem", "without hypotheses is needed"),
    ("the variable is free in a hypothesis", IN + "assume 'x allI 'a theorem", "a side condition is false"),
    ("a bound variable catches the term", "'y var " + X + X + "2 'Eq node 'y 1 'Ex node 'x 1 'All node assume allE 'a theorem", "a side condition is false"),
    ("the witness is not chosen freely", IN + "'x 1 'Ex node assume " + IN + "assume exE 'a theorem", "a side condition is false"),
    ("a bound variable twice", IN + "'x 'x 1 'All node assume 'a theorem", "the bound variables of a symbol"),
    ("no bound variable", IN + "1 'All node assume 'a theorem", "the bound variables of a symbol"),
    ("a formula for a term", IN + X + "2 'In node assume 'a theorem", "the arguments of a symbol"),
    ("a term for a formula", X + "assume 'a theorem", "a formula is needed"),
    ("no such symbol", X + "1 'isOrdinary node assume 'a theorem", "nothing is kept"),
    ("no such axiom", "0 'falsity instance 'a theorem", "nothing is kept"),
    ("a symbol defined twice", IN + "'isSet define", "the name is used already"),
    ("a definition with a free variable", IN + "'isLoose define", "not a definition"),
    ("the same, with a metavariable for a variable", "'?x var '?x var 2 'In node 'isLoose define", "not a definition"),
    ("a definition with another argument", "'B metaTerm 1 'isSet node 'A 'isLoose define", "not a definition"),
    ("a definition with an argument twice", "'A metaTerm 1 'isSet node 'A 'A 'isLoose define", "not a definition"),
    ("the definition with one variable twice", "'x 'x 'isSet definition 'a theorem", "a side condition is false"),
    ("a theorem name twice", "'x 'y 'isSet definition 'a theorem 'x 'y 'isSet definition 'a theorem", "the name is used already"),
    # x is not free in P is no theorem; as a condition it stays until a theorem without metavariables says it
    ("a condition discharged by another theorem", "'x 'y 'isSet definition " + P + "'x notFree " + P + "assume 1 with_conditions discharge 'a theorem",
     "no condition has this statement"),
    ("a condition discharged from a hypothesis", SET + "assume " + P + "assume discharge 'a theorem", "a theorem and a proof are needed"),
    ("no such member", IN + "assume 1 andI 1 andE 'a theorem", "no such member"),
    ("a case is missing", "0 'Bot node " + IN + IN + "2 'Or node assume 0 orE 'a theorem", "not one case for each member"),
    ("no such instruction", "sorry", "an unknown instruction"),
    ("nothing on the stack", "impE", "are needed"),
]
# what the pedestal proves too: conditions stay in a scheme, and falsity follows from the empty disjunction
ACCEPTED = [
    (P + P + "assume 'x allI impI 'case theorem", "scheme case : (Imp %P (All 'x %P)) if notFree 'x %P"),
    ("0 'Or node 0 'Bot node 0 'Or node assume 0 orE impI 'case theorem", "theorem case : (Imp (Or) (Bot))"),
]


class TestMktdsChecker(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.folder = tempfile.mkdtemp(prefix="mktds_obt_")
        cls.addClassCleanup(shutil.rmtree, cls.folder)
        cls.program = obt_checkers.compile_checker(mktds.NAME, cls.folder)
        mktds.export(cls.folder, 'PolyML.use "../tests/mktds_checker_cases.ML"; val _ = MKTDSCheckerCases.write "%s/cases.txt" 500;\n' % cls.folder)
        # the axioms stand before each case, because their instances are asked for
        cls.axioms = "".join(line + "\n" for line in cls.text("proofs.txt").splitlines() if line.endswith((" define", " axiom")))

    @classmethod
    def text(cls, name):
        with open(os.path.join(cls.folder, name)) as f:
            return f.read()

    def last(self, texts):
        """The last line that is printed for each text, before `end`."""
        return [[line for line in printed.splitlines() if line != "end"][-1] for printed in obt_checkers.each(self.program, [self.axioms + t for t in texts])]

    def test_all_theorems(self):
        expected = self.text("theorems.txt")
        self.assertIn("\nscheme vacuous_all : (Imp %P (All ?x %P)) if notFree ?x %P\n", expected)
        self.assertIn("\ntheorem russell_class_is_proper : (Not (isSet (Class 'x (Not (In 'x 'x)))))\n", expected)
        obt_checkers.compare(obt_checkers.check(self.program, self.text("proofs.txt")), expected)

    def test_random_steps(self):
        cases = [line.split("\t") for line in self.text("cases.txt").splitlines()]
        good = [c for c in cases if c[2] != "error"]
        bad = [c for c in cases if c[2] == "error"]
        accepted = collections.Counter(rule for rule, _, _ in good)
        # [WHY] An accepted discharge needs the proof of a condition, 6 million characters: the proofs of the system have those, not the cases.
        self.assertEqual([rule for rule in RULES if rule not in ("assume", "discharge") and accepted[rule] < 5], [])
        self.assertGreater(self.text("proofs.txt").count(" discharge"), 5)
        self.assertGreater(len(bad), 300)
        # one run for all that are accepted, each with a name of its own; a run ends at the first proof that is refused
        words = "\n".join(w.replace("'case theorem", "'case%d theorem" % i) for i, (_, w, _) in enumerate(good))
        printed = [line for line in obt_checkers.check(self.program, self.axioms + words).splitlines() if " case" in line or line.startswith("error")]
        self.assertEqual(printed, [line.replace(" case ", " case%d " % i, 1) for i, (_, _, line) in enumerate(good)])
        for (rule, words, _), line in zip(bad, self.last([w for _, w, _ in bad])):
            with self.subTest(rule, words=words):
                self.assertRegex(line, r"\Aerror: ")

    def test_refused(self):
        for (what, _, message), line in zip(REFUSED, self.last([proof for _, proof, _ in REFUSED])):
            with self.subTest(what):
                self.assertRegex(line, r"\Aerror: ")
                self.assertIn(message, line)

    def test_single_proofs(self):
        for (words, expected), line in zip(ACCEPTED, self.last([words for words, _ in ACCEPTED])):
            with self.subTest(words):
                self.assertEqual(line, expected)


if __name__ == "__main__":
    unittest.main()
