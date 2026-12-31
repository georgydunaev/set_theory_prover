"""The proof that the checker of MKTDS prints only what the rules of MKTDS give (program/obt/checkers/mktds_checker_correct.obt) is accepted, and
it fails for a checker with a mistake: in each case below one condition or one step of mktds_checker.obt is changed, and a theorem about it must
be rejected. About 20 seconds."""
import shutil
import subprocess
import tempfile
import unittest
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

REPOSITORY = Path(__file__).resolve().parents[1]
OBT = REPOSITORY / "program/obt"
# the mistake, the text of mktds_checker.obt, what stands there instead, the first theorem that must be rejected
MISTAKES = [
    ('a variable is equal to its metavariable',
     '(isNamed f (variable w)) =COMP= false',
     '(isNamed f (variable w)) =COMP= (eqString f w)', 'same_var'),
    ('terms are compared without their variables',
     '(andb (eqString f w) (andb (eqVars xs ys) (eqTms ts es)))',
     '(andb (eqString f w) (eqTms ts es))', 'same_tm'),
    ('the hypothesis stays in no list',
     '(proved cs (without p hs) (node2 "Imp" p q) s2)',
     '(proved cs (nil Tm) (node2 "Imp" p q) s2)', 'impI_ok'),
    ('the premise is not compared',
     '(demand (sameTm p r) "impE: not the premise"',
     '(demand true "impE: not the premise"', 'impE_ok'),
    ('a variable that is free in a hypothesis is bound',
     '(under cs (notFreeIn x hs) (ds. (proved ds hs (bind "All" x p) s1)))',
     '(proved cs hs (bind "All" x p) s1)', 'allI_ok'),
    ('a term is put where its variables are caught',
     '(putUnder cs t x p (ds. q. (proved ds hs q s2)))',
     '(proved cs hs (put cs t x p) s2)', 'allE_ok'),
    ('any symbol for a conjunction',
     '(withMembers "And" "andE: not a conjunction"',
     '(withMembers "Or" "andE: not a conjunction"', 'andE_ok'),
    ('a case may have another conclusion',
     '(demand (sameTm q r) "orE: another conclusion"',
     '(demand true "orE: another conclusion"', 'cases_ok'),
    ('one case is enough',
     '(cases r (cons Tm p ps) (nil Thm) (hs\'. (k hs\'))) =COMP= (fault "orE: not one case for each member")',
     "(cases r (cons Tm p ps) (nil Thm) (hs'. (k hs'))) =COMP= (k (nil Tm))", 'cases_ok'),
    ('the witness may be free in the conclusion',
     '(notFreeIn x (cons Tm q (without p ks)))',
     '(notFreeIn x (without p ks))', 'exE_ok'),
    ('any formula shows existence',
     '(demand (isInstance ds r q) "exI:',
     '(demand true "exI:', 'exI_ok'),
    ('the bound variable may be free in the class',
     '(under cs (notFreeIn x (cons Tm a (without (node2 "In" (var x) a) hs)))',
     '(under cs (notFreeIn x (without (node2 "In" (var x) a) hs))', 'allInI_ok'),
    ('every theorem discharges every condition',
     '(andb (groundCond c) (sameTm (statement c) p))',
     '(groundCond c)', 'discharged_ok'),
    ('a theorem with hypotheses discharges a condition',
     '(onNil Tm (Answer (List Item)) ks\n',
     '(onNil Tm (Answer (List Item)) (nil Tm)\n', 'discharge_ok'),
    ('the conditions of an axiom are not looked at',
     '(under (nil Cond) (instanceConds pus (nil Cond) cs) (ds. (proved ds (nil Tm) (instance pus p) st1)))',
     '(proved (nil Cond) (nil Tm) (instance pus p) st1)', 'axiomInstance_ok'),
    ('a symbol takes any arguments',
     '(demand (takes ar sos)',
     '(demand true', 'applySymbol_ok'),
    ('a hypothesis may be left in a theorem',
     '(onNil Tm String hs (k ds q)',
     '(onNil Tm String (nil Tm) (k ds q)', 'oneTheorem_ok'),
    ('a name may be used again',
     '(ite String (isNew g (symbolKey f))',
     '(ite String true', 'doDefine_ok'),
    ('a definition may have a free variable',
     '(ite String (andb (distinctNames ns) (isBody ns (nil Var) b))',
     '(ite String (distinctNames ns)', 'doDefine_ok'),
]


def check(path):
    run = subprocess.run([str(REPOSITORY / "obelisk"), "check", str(path)], capture_output=True, text=True, cwd=REPOSITORY)
    return run.stdout + run.stderr


def with_mistake(mistake):
    _, old, new, _ = mistake
    with tempfile.TemporaryDirectory() as folder:
        for name in ("std", "checkers"):
            shutil.copytree(OBT / name, Path(folder) / name)
        file = Path(folder) / "checkers/mktds_checker.obt"
        text = file.read_text(encoding="utf-8")
        assert text.count(old) == 1, old
        file.write_text(text.replace(old, new), encoding="utf-8")
        return check(Path(folder) / "checkers/mktds_checker_correct.obt")


class MktdsCheckerCorrect(unittest.TestCase):
    def test_the_proof(self):
        self.assertIn("[PASS]", check(OBT / "checkers/mktds_checker_correct.obt"))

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
