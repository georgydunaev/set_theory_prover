"""The proof that the BASE checker is correct (program/obt/checkers/base_checker_correct.obt) is accepted, and it fails for a checker with
a mistake: in each case below one condition or one step of base_checker.obt is changed, and a theorem about it must be rejected. About 10 seconds."""
import shutil
import subprocess
import tempfile
import unittest
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

REPOSITORY = Path(__file__).resolve().parents[1]
OBT = REPOSITORY / "program/obt"
# the mistake, the text of base_checker.obt, what stands there instead, the first theorem that must be rejected
MISTAKES = [
    ("allI without its condition", "(ite (Answer Sequent) (occursForms x hs)", "(ite (Answer Sequent) false", "allI_ok"),
    ("impE does not compare", "(ite (Answer Sequent) (sameForm p r)", "(ite (Answer Sequent) true", "impE_ok"),
    ("impI removes too much", "(done Sequent (sequent (without p hs) (imp p q)))", "(done Sequent (sequent (nil Form) (imp p q)))", "impI_ok"),
    ("assume takes every formula", "(ite (Answer Sequent) (closedForm 0 p) (done Sequent (sequent (cons", "(ite (Answer Sequent) true (done Sequent (sequent (cons", "assume_ok"),
    ("instMeta ignores the arity", "(ite (Answer Sequent) (arityForm m (length String xs) p)", "(ite (Answer Sequent) true", "instMeta_ok"),
    ("a term is not shifted", "(shift e t) (valueOf xs ts e x)", "t (valueOf xs ts e x)", "valueOf_closed"),
    ("a theorem with hypotheses is printed", "=COMP= (cat \"error: hypotheses are left in \" (cat x \"\\n\"))", "=COMP= (cat x (cat \" :\" (showForm p (cat \"\\n\" r))))", "theoremText_ok"),
]


def check(path):
    run = subprocess.run([str(REPOSITORY / "obelisk"), "check", str(path)], capture_output=True, text=True, cwd=REPOSITORY)
    return run.stdout + run.stderr


def with_mistake(mistake):
    _, old, new, _ = mistake
    with tempfile.TemporaryDirectory() as folder:
        for name in ("std", "checkers"):
            shutil.copytree(OBT / name, Path(folder) / name)
        file = Path(folder) / "checkers/base_checker.obt"
        text = file.read_text(encoding="utf-8")
        assert text.count(old) == 1, old
        file.write_text(text.replace(old, new), encoding="utf-8")
        return check(Path(folder) / "checkers/base_checker_correct.obt")


class BaseCheckerCorrect(unittest.TestCase):
    def test_the_proof(self):
        self.assertIn("[PASS]", check(OBT / "checkers/base_checker_correct.obt"))

    def test_mistakes(self):
        with ThreadPoolExecutor(3) as pool:
            for mistake, output in zip(MISTAKES, pool.map(with_mistake, MISTAKES)):
                with self.subTest(mistake[0]):
                    self.assertIn("[FAIL]", output)
                    first = next(line for line in output.splitlines() if "rejected  " in line)
                    self.assertIn(mistake[3], first)


if __name__ == "__main__":
    unittest.main()
