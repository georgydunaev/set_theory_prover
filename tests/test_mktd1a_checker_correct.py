"""The proof that the checker of MKTD1A prints only what the rules of MKTD1A give (program/obt/checkers/mktd1a_checker_correct.obt) is accepted, and
it fails for a checker with a mistake: in each case below one condition or one step of mktd1a_checker.obt is changed, and a theorem about it must
be rejected. About 40 seconds."""
import shutil
import subprocess
import tempfile
import unittest
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

REPOSITORY = Path(__file__).resolve().parents[1]
OBT = REPOSITORY / "program/obt"
# the mistake, the text of mktd1a_checker.obt, what stands there instead, the first theorem that must be rejected
MISTAKES = [
    ('a binder is taken for another one',
     '(binderNumber someB) =COMP= 1',
     '(binderNumber someB) =COMP= 0', 'same_binder'),
    ('terms are compared without their parts',
     '(andb (eqNat (opNumber j) (opNumber k)) (eqTms ss ts))',
     '(eqNat (opNumber j) (opNumber k))', 'same_tm'),
    ('the limit of a term forgets the parameters of its first part',
     '(limit (limit m t) b)',
     '(limit m b)', 'limits'),
    ('one of two hypotheses is lost',
     '(cons Hyp (hyp n b j) (joined (cons Hyp (hyp m a i) hs) ks))',
     '(joined (cons Hyp (hyp m a i) hs) ks)', 'joined_good'),
    ('another hypothesis is dropped',
     '(eqNat m n) hs (cons Hyp (hyp m a l) (drop n hs))',
     '(lt m n) hs (cons Hyp (hyp m a l) (drop n hs))', 'drop_good'),
    ('a parameter above the limit is called new',
     '(ite Bool (lt n l) (notb (occurs n a)) true)',
     '(ite Bool (lt l n) (notb (occurs n a)) true)', 'new_ok'),
    ('no hypothesis stays after impI',
     '(proved (drop n hs) (op2 impO a b) s2)',
     '(proved (nil Hyp) (op2 impO a b) s2)', 'impI_ok'),
    ('the premise is not compared',
     '(sameTm a c) "impE',
     'true "impE', 'impE_ok'),
    ('the hypotheses of the premise are lost',
     '(proved (joined hs ks) b s2)',
     '(proved hs b s2)', 'impE_ok'),
    ('the parameter of allI may be in a hypothesis',
     '(isNewFor n hs) "allI',
     'true "allI', 'allI_ok'),
    ('a variable without a binder is put into a formula',
     '(closedAt 0 t) "allE',
     'true "allE', 'allE_ok'),
    ('any formula shows existence',
     '(sameTm (put t 0 b) a) "someI',
     'true "someI', 'someI_ok'),
    ('the parameter of someE may be in the conclusion',
     '(notb (occurs m c))',
     'true', 'someE_ok'),
    ('the parameter of someE may be in the formula with some',
     '(notb (occurs m b))',
     'true', 'someE_ok'),
    ('a case may have another conclusion',
     '(andb (sameTm a t) (sameTm b c))',
     '(sameTm a t)', 'cases_ok'),
    ('one case is enough',
     '(cases hs c (reversedOn (nil Tm) ts) s1)',
     '(cases hs c (nil Tm) s1)', 'orE_ok'),
    ('a proper class may be an element',
     '(ite A (sameTm t (isSet a)) (yes a) no)',
     '(yes a)', 'isSetOf_ok'),
    ('the first member of epsI is not looked at',
     '(sameTm s (isSet (bound 0))) "epsI',
     'true "epsI', 'epsI_ok'),
    ('atMostOneDef forgets one of the two',
     '(op2 andO (outer 0 b) b)',
     '(op2 andO b b)', 'atMostOneDef_ok'),
    ('two hypotheses get one number',
     '(nil Hyp)) a)) s1) kept g (succ h))',
     '(nil Hyp)) a)) s1) kept g h)', 'doAssume_ok'),
    ('a hypothesis may be left in a theorem',
     '(onNil Hyp String hs (stated',
     '(onNil Hyp String (nil Hyp) (stated', 'doTheorem_ok'),
    ('an axiom may have a parameter',
     '(ite String (andb (closedAt 0 a) (known g a))',
     '(ite String (closedAt 0 a)', 'doAxiom_ok'),
    ('a symbol may be defined twice',
     '(ite String (isNew g (symbolKey k f))',
     '(ite String true', 'defined_ok'),
    ('a definition may speak of the symbol that it defines',
     '(ite String (known g b) (stated',
     '(ite String true (stated', 'defined_ok'),
    ('a definition by elements needs no guard',
     '(ite String (hasSetGuard ts)',
     '(ite String true', 'doDefine_ok'),
    ('a name may be used again',
     '(ite String (isNew g (statementKey c))',
     '(ite String true', 'stated_ok'),
]


def check(path):
    run = subprocess.run([str(REPOSITORY / "obelisk"), "check", str(path)], capture_output=True, text=True, cwd=REPOSITORY)
    return run.stdout + run.stderr


def with_mistake(mistake):
    _, old, new, _ = mistake
    with tempfile.TemporaryDirectory() as folder:
        for name in ("std", "checkers"):
            shutil.copytree(OBT / name, Path(folder) / name)
        file = Path(folder) / "checkers/mktd1a_checker.obt"
        text = file.read_text(encoding="utf-8")
        assert text.count(old) == 1, old
        file.write_text(text.replace(old, new), encoding="utf-8")
        return check(Path(folder) / "checkers/mktd1a_checker_correct.obt")


class Mktd1aCheckerCorrect(unittest.TestCase):
    def test_the_proof(self):
        self.assertIn("[PASS]", check(OBT / "checkers/mktd1a_checker_correct.obt"))

    def test_mistakes(self):
        with ThreadPoolExecutor(3) as pool:
            for mistake, output in zip(MISTAKES, pool.map(with_mistake, MISTAKES)):
                with self.subTest(mistake[0]):
                    self.assertIn("[FAIL]", output)
                    # "rejected  THEOREM: ...", or for a file that the checked file uses "it uses FILE, where THEOREM is rejected"
                    first = next(line for line in output.splitlines() if "rejected  " in line)
                    self.assertRegex(first, f"rejected  {mistake[3]}: |where {mistake[3]} is rejected")


if __name__ == "__main__":
    unittest.main()
