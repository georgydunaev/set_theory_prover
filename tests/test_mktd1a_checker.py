"""The proof checker of MKTD1A as a theory file: it accepts the first theorems of the library and a proof with each of its rules, it refuses
what breaks a condition of a rule, and what it accepts of hundreds of random proofs is true in a small model.
The whole library: tools/check_mktd1a_in_obt.py."""
import os
import random
import shutil
import subprocess
import sys
import tempfile
import unittest
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [os.path.join(os.path.dirname(HERE), "tools"), HERE]
import check_mktd1a_in_obt as mktd1a  # noqa: E402
import obt_checkers  # noqa: E402
from mktd1a_model import Model  # noqa: E402

UPTO = "mktd1/library/definition_theorems.ML"       # the libraries up to this one load in seconds
X, Y = "0 param", "2 param"
P, Q = f"{X} {Y} in", f"{Y} {X} in"                 # x in y, y in x
SET = " 1 'isSet pred "
EQ = " 2 'Eq pred "
OWN = "0 bound 0 bound in "                         # z in z, below a binder of z
RUSSELL = OWN + "not class "                        # {z | not (z in z)}
CASES = f"{P} assume 1 keep {Q} {P} 2 or 1 orI 1 ref {Q} assume 2 keep {Q} {P} 2 or 0 orI 2 ref {P} {Q} 2 or assume 3 keep "

# A proof for each rule: the name, the text, the formula
PROOFS = [
    ("impI", f"{P} assume 1 keep 1 ref impI", "(implies (in (param 0) (param 2)) (in (param 0) (param 2)))"),
    ("orE", CASES + "orE 3 ref impI",
     "(implies (or (in (param 0) (param 2)) (in (param 2) (param 0))) (or (in (param 2) (param 0)) (in (param 0) (param 2))))"),
    ("an empty disjunction", f"{P} 0 or assume 1 keep orE 1 ref impI", "(implies (or) (in (param 0) (param 2)))"),
    ("double negation", f"{P} assume 1 keep 1 ref {P} not not assume 3 keep {P} not assume 2 keep notE {P} botE 2 ref {P} excludedMiddle orE 3 ref impI",
     "(implies (not (not (in (param 0) (param 2)))) (in (param 0) (param 2)))"),
    ("all and some", "2 param 0 bound in all assume 1 keep 0 param allE 0 bound 0 param in 2 param someI 0 allI 1 ref 1 bound 0 bound in all some assume 2 keep 2 someE 2 ref impI",
     "(implies (some (all (in 1 0))) (all (some (in 0 1))))"),
    ("Russell's class is no set",
     f"{RUSSELL} 1 keep 1 ref in assume 3 keep classE 3 ref notE 3 ref notI 4 keep "
     f"1 ref {SET} assume 2 keep 4 ref {OWN} not classI notE 2 ref notI", "(not (pred 'isSet (class (not (in 0 0)))))"),
    ("and", f"{P} {Q} 2 and assume 1 keep 1 andE 1 ref 0 andE 2 andI topI 2 andI 1 ref impI",
     "(implies (and (in (param 0) (param 2)) (in (param 2) (param 0))) (and (and (in (param 2) (param 0)) (in (param 0) (param 2))) (top)))"),
    ("iff", f"{P} {Q} iff assume 1 keep iffE2 1 ref iffE1 iffI 1 ref impI",
     "(implies (iff (in (param 0) (param 2)) (in (param 2) (param 0))) (iff (in (param 2) (param 0)) (in (param 0) (param 2))))"),
    ("epsI", f"0 bound {SET} 0 bound {Y} in 2 and some assume 1 keep epsI classE 1 ref impI",
     "(implies (some (and (pred 'isSet 0) (in 0 (param 2)))) (in (eps (in 0 (param 2))) (param 2)))"),
    ("epsClassI and substDef", f"{Y} 0 bound in 1 keep {Y} 0 bound in epsClass substDef iffE1 1 ref some assume 2 keep epsClassI impE 2 ref impI",
     "(implies (some (in (param 2) 0)) (in (param 2) (epsClass (in (param 2) 0))))"),
    ("letDef", f"0 bound {Y} in {X} letDef", "(iff (let (param 0) (in 0 (param 2))) (some (and (pred 'Eq 0 (param 0)) (in 0 (param 2)))))"),
    ("atMostOneDef", f"0 bound {Y} in atMostOneDef",
     "(iff (atMostOne (in 0 (param 2))) (all (all (implies (and (in 1 (param 2)) (in 0 (param 2))) (pred 'Eq 1 0)))))"),
    ("exactlyOneDef", f"0 bound {Y} in exactlyOneDef", "(iff (exactlyOne (in 0 (param 2))) (and (some (in 0 (param 2))) (atMostOne (in 0 (param 2)))))"),
    ("theDef", f"0 bound {Y} in theDef",
     "(pred 'Eq (the (in 0 (param 2))) (class (and (exactlyOne (in 0 (param 2))) (some (and (in 0 (param 2)) (in 1 0))))))"),
    ("ifDef", f"{P} {X} {Y} ifDef",
     "(pred 'Eq (if (in (param 0) (param 2)) (param 0) (param 2)) (class (or (and (in (param 0) (param 2)) (in 0 (param 0))) "
     "(and (not (in (param 0) (param 2))) (in 0 (param 2))))))"),
    ("a letter", "0 param 1 'phi letter 1 keep assume 2 keep 2 ref impI", "(implies (letter 'phi (param 0)) (letter 'phi (param 0)))"),
]

REFUSED = [
    ("Russell's class as a member of itself", f"{RUSSELL} 1 keep 1 ref in assume topI 1 ref classI", "classI"),
    ("a class that is no set", f"top 'def_c 'Any 1 definePred {X} 1 'Any pred assume {P} assume 0 bound {Y} in classI", "not about isSet"),
    ("another instance in classI", f"{X} {SET} assume {Q} assume 0 bound {Y} in classI", "is not the instance"),
    ("the parameter of allI in a hypothesis", f"{P} assume 0 allI", "in a hypothesis"),
    ("the parameter of someE in the formula", f"{P} assume 1 keep 1 ref 0 bound {Y} in some assume 0 someE", "in the formula"),
    ("the parameter of someE in the formula with some", f"topI {X} {X} in assume 0 bound {X} in some assume 0 someE", "in the formula"),
    ("the parameter of someE in a hypothesis", f"{Y} {Y} in 1 keep {Q} assume 2 keep {P} assume 3 keep 1 ref assume 3 andI 2 andE 3 ref 0 bound {Y} in some assume 0 someE",
     "in a hypothesis"),
    ("another instance in someI", f"{P} assume 0 bound {Y} in {Y} someI", "is not the instance"),
    ("another premise", f"{P} {Q} implies assume {Q} assume impE", "is not the premise"),
    ("a premise with a bound variable for the parameter", f"{X} 0 bound in all {Q} implies assume 0 bound 0 bound in all assume impE", "is not the premise"),
    ("another negated formula", f"{P} not assume {Q} assume notE", "is not the negated one"),
    ("iffI of two other implications", f"{P} {Q} implies assume 1 keep 1 ref iffI", "converse"),
    ("another member in orI", f"{P} assume {P} {Q} 2 or 1 orI", "is not that member"),
    ("a member that is not there", f"{P} assume {P} {Q} 2 or 2 orI", "is not that member"),
    ("a member of a conjunction that is not there", f"{P} {Q} 2 and assume 2 andE", "no such member"),
    ("a case for another formula", CASES.replace(f"{P} {Q} 2 or assume", f"{P} {P} 2 or assume") + "orE", "not a member of the disjunction"),
    ("cases with two conclusions", f"{P} assume 1 keep 1 ref {Q} assume 2 keep 2 ref {P} {Q} 2 or assume orE", "two formulas"),
    ("a case too few", f"{Q} assume 1 keep 1 ref {P} {Q} 2 or assume orE", "a case is missing"),
    ("a hypothesis that is left", f"{P} assume 'case theorem", "a hypothesis is left"),
    ("what is discharged is no hypothesis", f"{P} assume topI impI", "a hypothesis"),
    ("epsI without isSet", f"0 bound {SET} not 0 bound {Y} in 2 and some assume epsI", "not about isSet"),
    ("a variable without a binder", "0 bound 0 bound in assume", "without a binder"),
    ("a variable without a binder in a class", f"0 bound {Y} in all assume 0 bound allE", "without a binder"),
    ("a variable without a binder in botE", "bot assume 0 bound 0 bound in botE", "without a binder"),
    ("a formula where a class is needed", f"bot {Y} in", "a formula stands for a class"),
    ("a class where a formula is needed", f"{X} not", "a formula stands for a class"),
    ("a predicate as an operator", f"{X} {X} 1 'isSet pred in", "a formula stands for a class"),
    # definitions
    ("Russell's class as a definition", OWN + "not 'def_r 'R 0 defineMember", "a proper class may be an element"),
    ("a guard in one case of two", f"{OWN} not 0 bound {SET} 2 or 'def_r 'R 0 defineMember", "a proper class may be an element"),
    ("a guard that speaks of an argument", f"1 bound {SET} {OWN} not 2 and 'def_r 'R 1 defineMember", "a proper class may be an element"),
    ("a definition by itself", "0 'c op 'def_c 'c 0 defineClass", "without a definition"),
    ("a definition with a parameter", f"{X} 'def_c 'c 0 defineClass", "or a parameter"),
    ("a definition with too few arguments", "1 bound 'def_c 'c 1 defineClass", "without a binder"),
    ("a class as a predicate", "0 bound 'def_c 'c 1 definePred", "a formula is needed"),
    ("isSet a second time", "top 'def_c 'isSet 1 definePred", "used already"),
    ("a name a second time", "top 'def_is_set 'c 0 definePred", "used already"),
    ("a primitive operator a second time", "'c primitive 'c primitive", "used already"),
    ("a primitive operator that is defined later", "'c primitive 0 bound 'def_c 'c 1 defineClass", "used already"),
    ("an axiom with a parameter", f"{P} 'a axiom", "without a definition"),
    ("an axiom about an unknown symbol", "0 'c pred 'a axiom", "without a definition"),
    ("an axiom about a letter", "0 'c letter 'a axiom", "without a definition"),
    ("a theorem that cites itself", "'a cite 'a theorem", "nothing is kept"),
    ("no such instruction", "sorry", "unknown instruction"),
    ("an argument too many", "'b 'a 1 2 topI", "too many arguments"),
    ("a formula as a proof", f"{P} 'a theorem", "one proof is needed"),
    ("something is left", "topI topI 'a theorem", "one proof is needed"),
]
VAR = "'x name 1 'variable code "      # the tree of the variable named x
REFUSED += [
    ("an unknown former", "0 'both code codeDef", "unknown former"),
    ("the code of any formula", "'phi name 1 'letter code codeDef", "unknown former"),
    ("a former with too few parts", f"{VAR} 1 'impl code codeDef", "another number of parts"),
    ("a former with too many parts", f"{VAR} {VAR} 2 'variable code codeDef", "another number of parts"),
    ("a symbol without a name", "0 'operator code codeDef", "another number of parts"),
    ("a code with a variable without a binder", "0 bound 1 'neg code codeDef", "without a binder"),
    ("the code of a name", "'x name codeDef", "a tree is needed"),
    ("the code of a class", f"{X} codeDef", "a tree is needed"),
    ("a formula as a tree", "bot codeDef", "a tree is needed"),
    ("a formula as a part of a tree", "bot 1 'neg code codeDef", "a formula stands for a class"),
    ("a definition by a code, whose tag could be what is defined", "0 'bot code 'def_c 'c 0 defineClass", "without a definition"),
    ("a definition by a name", "'x name 'def_c 'c 0 defineClass", "without a definition"),
    ("an axiom about a code", "0 'bot code 1 'isSet pred 'a axiom", "without a definition"),
]
SEED = 20261231


def changed(line, chance):
    """The text with one or two of its words changed, moved, removed or repeated."""
    words = line.split()
    for _ in range(chance.choice((1, 1, 1, 2))):
        i, j = chance.randrange(len(words)), chance.randrange(len(words))
        kind = chance.randrange(8)
        if kind == 0:
            del words[i]
        elif kind == 1:
            words[i], words[j] = words[j], words[i]
        elif kind == 2:
            words.insert(j, words[i])
        elif words[i].isdigit():
            words[i] = chance.choice([w for w in words if w.isdigit()] + ["0", "1", "2"])
        else:
            swaps = [("iffE1", "iffE2"), ("all", "some", "atMostOne", "exactlyOne"), ("implies", "iff"), ("and", "or"), ("in", "implies"), ("eps", "class", "the", "epsClass"),
                     ("let", "subst"), ("impI", "notI", "impE", "notE"), ("letDef", "substDef"), ("bound", "param"), ("top", "bot"), ("allI", "andE")]
            same = [s for s in swaps if words[i] in s]
            words[i] = chance.choice(same[0] if same else [w for w in words if w.startswith("'") == words[i].startswith("'") and not w.isdigit()])
    return " ".join(words)


def random_formula(chance, depth=2):
    """The text of a formula about x, y and the variable z of a binder around it, as a function of the text for z."""
    if depth == 0 or chance.random() < 0.3:
        s, t = chance.choice([(0, 1), (1, 0), (0, 0), (2, 0), (0, 2), (1, 2)])
        w = chance.choice(["in", "in", "2 'Eq pred", "2 'Subclass pred"])
        return lambda z: f"{(z, X, Y)[s]} {(z, X, Y)[t]} {w}"
    w = chance.choice(["not", "implies", "iff", "2 and", "2 or"])
    a, b = random_formula(chance, depth - 1), random_formula(chance, depth - 1)
    return (lambda z: f"{a(z)} not") if w == "not" else lambda z: f"{a(z)} {b(z)} {w}"


def random_proof(chance):
    """A step with a condition, on random formulas; whether the condition holds is left to chance."""
    b, c = random_formula(chance), random_formula(chance)
    s, t = chance.sample([X, Y, "4 param"], 2)
    z = "0 bound"
    n = s.split()[0]
    return chance.choice([
        f"{b(s)} assume 1 keep {n} allI 1 ref impI",
        f"{b(z)} all assume 1 keep {t} allE {n} allI 1 ref impI",
        f"{b(s)} assume 1 keep {b(z)} {chance.choice([s, t])} someI 1 ref impI",
        f"{b(s)} assume 1 keep 1 ref {b(z)} some assume 2 keep {n} someE 2 ref impI",
        f"{c(s)} assume 3 keep {b(s)} assume 1 keep 2 andI {c(z)} {b(z)} 2 and {s} someI 1 ref {b(z)} some assume 2 keep {n} someE 2 ref impI 3 ref impI",
        f"{s} 1 {chance.choice(['isSet', 'Any'])!r} pred".replace("'isSet'", "'isSet").replace("'Any'", "'Any") +
        f" assume 1 keep {b(s)} assume 2 keep {b(z)} classI 2 ref impI 1 ref impI",
    ])


class TestMktd1aChecker(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.folder = tempfile.mkdtemp(prefix="mktd1a_obt_")
        cls.addClassCleanup(shutil.rmtree, cls.folder)
        code = ('use "mktd1/main/all.ML"; use "obt/checkers/proof_words.ML"; use "mktd1/mktd1a_proof_words.ML";\n'
                'val names = Mktd1aProofWords.library ();\n'
                'val () = Mktd1aProofWords.export "%s" 0 names;\n'
                'val () = List.app (fn i => Mktd1aProofWords.export "%s" (i + 1) [List.nth (names, i)]) (List.tabulate (length names, fn i => i));\n'
                'use "../tests/mktd1a_codes_cases.ML"; val () = Codes.write "%s/codes.txt";\n' % (cls.folder, cls.folder, cls.folder))
        with ThreadPoolExecutor(2) as pool:
            compiled = pool.submit(obt_checkers.compile_checker, mktd1a.NAME, cls.folder)
            r = subprocess.run(["poly", "-q", "--error-exit", "--maxheap", "3000"], input=code, capture_output=True, text=True, timeout=300,
                               cwd=os.path.join(obt_checkers.ROOT, "program"), env={**os.environ, "OBELISK_CHECK_UPTO": UPTO, "OBELISK_ALL_CONGRUENCE": "1"})
            if r.returncode != 0:
                raise RuntimeError((r.stdout + r.stderr)[-2000:])
            cls.program = compiled.result()

    def text(self, name):
        with open(os.path.join(self.folder, name)) as f:
            return f.read()

    def test_the_first_theorems(self):
        expected = self.text("theorems0.txt")
        self.assertIn("\ntheorem thm_size_limitation : ", expected)
        obt_checkers.compare(obt_checkers.check(self.program, self.text("proofs0.txt")), expected)

    def test_each_rule(self):
        for (what, words, formula), printed in zip(PROOFS, obt_checkers.each(self.program, [words + " 'case theorem" for _, words, _ in PROOFS])):
            with self.subTest(what):
                self.assertEqual(printed.splitlines()[-2:], ["theorem case : " + formula, "end"])
                self.assertTrue(all(self.is_true(printed)))

    def test_codes_of_formulas(self):
        """The equation of each former of a formula or class is the one of the pedestal, with its tag and the bits of the names."""
        cases = [line.split("\t") for line in self.text("codes.txt").splitlines()]
        self.assertEqual(len({former for former, _, _ in cases}), 27)
        for (former, words, formula), printed in zip(cases, obt_checkers.each(self.program, [words + " 'case theorem" for _, words, _ in cases])):
            with self.subTest(former):
                self.assertEqual(printed.splitlines()[-2:], ["theorem case : " + formula, "end"])

    def test_refused(self):
        for (what, _, message), printed in zip(REFUSED, obt_checkers.each(self.program, [words for _, words, _ in REFUSED])):
            with self.subTest(what):
                self.assertRegex(printed.splitlines()[-1], "^error: .*(%s)" % message)

    def test_a_definition_by_members(self):
        words = f"0 bound {SET} 1 bound 0 bound in not 2 and 'def_c 'Others 1 defineMember"
        printed = obt_checkers.check(self.program, words).splitlines()
        self.assertEqual(printed[-2:], ["defineMember def_c : (all (all (iff (in 0 (op 'Others 1)) (and (pred 'isSet 0) (not (in 1 0))))))", "end"])

    def is_true(self, printed):
        """For each theorem and definition, whether it holds in the model."""
        model = Model(printed.splitlines())
        return [model.holds(formula) for kind, _, formula in model.lines if kind != "axiom"]

    def test_what_is_accepted_is_true(self):
        chance = random.Random(SEED)
        first = "0 bound " + SET + "1 bound 0 bound in 2 and 'def_c 'Others 1 defineMember 0 bound 1 'Others op 0 bound in 'def_d 'Odd 1 definePred "
        seeds = [("", words + " 'case theorem") for _, words, _ in PROOFS] + [("", first + "topI 'case theorem")]
        count = len([name for name in os.listdir(self.folder) if name.startswith("proofs")]) - 1
        for k in range(1, count + 1):
            *signature, proof = self.text("proofs%d.txt" % k).splitlines()
            holds = {name for kind, name, formula in self.model_of(k).lines if kind == "axiom" and self.model_of(k).holds(formula)}
            axioms = {name for kind, name, _ in self.model_of(k).lines if kind == "axiom"}
            if all(name[1:] in holds or name[1:] not in axioms for name in proof.split()):
                # an axiom that is false in the model may not be cited after a change either
                kept = [line for line in signature if not (line.endswith(" axiom") and line.split()[-2][1:] not in holds)]
                seeds.append(("\n".join(kept) + "\n", proof))
        self.assertGreater(len(seeds), len(PROOFS) + 8)
        cases = [(signature, changed(proof, chance)) for _ in range(CHANGES) for signature, proof in seeds]
        cases += [("top 'def_any 'Any 1 definePred ", random_proof(chance) + " 'case theorem") for _ in range(300)]
        accepted = 0
        for (_, proof), printed in zip(cases, obt_checkers.each(self.program, [a + b for a, b in cases])):
            if printed.endswith("\nend\n"):
                accepted += 1
                self.assertTrue(all(self.is_true(printed)), proof + "\n" + printed.splitlines()[-2])
        self.assertGreater(accepted, len(cases) // 20)
        self.assertGreater(len(cases) - accepted, len(cases) // 2)

    def model_of(self, k):
        return Model(self.text("theorems%d.txt" % k).splitlines())


CHANGES = 8

if __name__ == "__main__":
    unittest.main()
