"""The proof that the checker of MKTD2 prints only what the strict rules of MKTD2 give (program/obt/checkers/mktd2_checker_correct.obt) is accepted,
and it fails for a checker with a mistake: in each case below one condition or one step of mktd2_checker.obt is changed, and a theorem about it
must be rejected. The mistakes in the machine that it shares with MKTD3: test_mktd3_checker_correct.py. About 25 seconds."""
import shutil
import subprocess
import tempfile
import unittest
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

REPOSITORY = Path(__file__).resolve().parents[1]
OBT = REPOSITORY / "program/obt"
# the mistake, the text of mktd2_checker.obt, what stands there instead, the first theorem that must be rejected
MISTAKES = [
    ("the second reason is forgotten", "(either m l) =COMP= (ite String (eqString m \"\") l m)", "(either m l) =COMP= m", "either_right"),
    ("every sort is Prop", "(isProp (done Sort r)) =COMP= (eqSort r prop)", "(isProp (done Sort r)) =COMP= true", "is_prop"),
    ("the types of proper classes have sets as elements", "(setFormer left g hs classF ts) =COMP= false", "(setFormer left g hs classF ts) =COMP= true", "set_former"),
    ("the functions into any type are sets", "(andb (isSmall left g hs a) (setElements left g (cons Tm a hs) b))", "(isSmall left g hs a)", "set_form"),
    ("the arities of the trees are not looked at", "(a. b. (andb (setElements left g hs a) (smallArities left g hs b)))", "(a. b. (setElements left g hs a))", "set_wF"),
    ("R1 is not asked of a function type", "(either (piReason left g hs a b) (either (broken left g hs a) (broken left g (cons Tm a hs) b)))",
     "(either (broken left g hs a) (broken left g (cons Tm a hs) b))", "strict_next"),
    ("R1 is not asked of a function", "(overSets left g hs a \"R1: a function over", "(ite String true \"\" \"R1: a function over", "lam_over"),
    ("R5: a function may have large types as values", "(ite String (isLargeSort c) \"R5: a function", "(ite String false \"R5: a function", "lam_over"),
    ("R4 is not asked of w", "(a. b. (either (arityReason left g hs b) (either (broken left g hs a) (familyReason left g hs b))))",
     "(a. b. (either (broken left g hs a) (familyReason left g hs b)))", "w_ok"),
    ("R5: LargeType n may occur", "(reasonIf (isLarge r) \"R5: the type of all", "(reasonIf false \"R5: the type of all", "strict_next"),
    ("R5: a large type may be a part of a pair", "(reasonIf (andb (isLargeSort c) (notb (isSmall left g hs u)))", "(reasonIf false", "part_ok"),
    ("R7: a symbol may be a value", "(reasonUnless (isStrict left g hs c) \"R7", "(reasonUnless true \"R7", "value_ok"),
    ("the domain at the head of an application is not looked at", "(ite String (isParameter left g hs a) \"\" (broken left g hs a))", "\"\"", "head_ok"),
    ("the arguments after the first are not looked at", "(symbolArgument left g hs x) (broken left g hs x)) (argumentsOf left g hs (put x b) ts))",
     "(symbolArgument left g hs x) (broken left g hs x)) \"\")", "arguments_ok"),
    ("the family of a recursor is not looked at", "(p. b. s. (either (familyReason left g hs p) (either", "(p. b. s. (either \"\" (either", "elim_natRecR"),
    ("Prop is taken for a type parameter", "(isTypeFamily (succ left) g hs (sort r)) =COMP= (notb (isProp (done Sort r)))", "(isTypeFamily (succ left) g hs (sort r)) =COMP= true", "types_next"),
    ("a type parameter may come after data", "(orb (andb (notb (anyOf ds)) (isTypeFamily", "(orb (andb true (isTypeFamily", "scheme_parameter_ok"),
    ("the type of a symbol may mention data before it", "(andb (notb (mentions ds a)) (andb", "(andb true (andb", "scheme_parameter_ok"),
    ("data is taken for a parameter", "(cons Bool true ds) b)))) : String ;", "(cons Bool false ds) b)))) : String ;", "scheme_ok"),
    ("a small type is the type of a type former", "(isTypeFormer left g hs (sort r)) =COMP= (isLarge r)", "(isTypeFormer left g hs (sort r)) =COMP= true", "type_former_ok"),
    ("the type of a parameter of a type former is not looked at", "(andb (isStrict left g hs a) (isTypeFormer left g (cons Tm a hs) b))", "(isTypeFormer left g (cons Tm a hs) b)", "type_former_ok"),
    ("the proof of a theorem is not looked at", "(either (scheme left g (nil Tm) (nil Bool) a) (scheme left g (nil Tm) (nil Bool) t))", "(scheme left g (nil Tm) (nil Bool) a)", "strict_entry_ok"),
    ("every definition is judged by its type alone", "\"\" (definitionReason left g (nil Tm) t))))) ;", "\"\" \"\")))) ;", "strict_entry_ok"),
]


def check(path):
    run = subprocess.run([str(REPOSITORY / "obelisk"), "check", str(path)], capture_output=True, text=True, cwd=REPOSITORY)
    return run.stdout + run.stderr


def with_mistake(mistake):
    _, old, new, _ = mistake
    with tempfile.TemporaryDirectory() as folder:
        for name in ("std", "checkers"):
            shutil.copytree(OBT / name, Path(folder) / name)
        file = Path(folder) / "checkers/mktd2_checker.obt"
        text = file.read_text(encoding="utf-8")
        assert text.count(old) == 1, old
        file.write_text(text.replace(old, new), encoding="utf-8")
        return check(Path(folder) / "checkers/mktd2_checker_correct.obt")


class Mktd2CheckerCorrect(unittest.TestCase):
    def test_the_proof(self):
        self.assertIn("[PASS]", check(OBT / "checkers/mktd2_checker_correct.obt"))

    def test_mistakes(self):
        with ThreadPoolExecutor(3) as pool:
            for mistake, output in zip(MISTAKES, pool.map(with_mistake, MISTAKES)):
                with self.subTest(mistake[0]):
                    self.assertIn("[FAIL]", output)
                    # the file with the theorem is one that the checked file uses: "it uses FILE, where THEOREM is rejected"
                    first = next(line for line in output.splitlines() if "rejected  " in line)
                    self.assertIn(f"where {mistake[3]} is rejected", first)


if __name__ == "__main__":
    unittest.main()
