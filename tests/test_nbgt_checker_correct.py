"""The proof that the NBGT checker is correct (program/obt/checkers/nbgt_checker_correct.obt) is accepted, and it fails for a checker with
a mistake: in each case below one condition or one step of nbgt_checker.obt is changed, and a theorem about it must be rejected. About 10 seconds."""
import shutil
import subprocess
import tempfile
import unittest
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

REPOSITORY = Path(__file__).resolve().parents[1]
OBT = REPOSITORY / "program/obt"
# the mistake, the text of nbgt_checker.obt, what stands there instead, the first theorem that must be rejected
MISTAKES = [
    ("quantified_implication without its condition", "(demand (notb (occurs x p))", "(demand true", "quantified_implication_ok"),
    ("mp does not compare", "(demand (sameTm p r)", "(demand true", "mp_ok"),
    ("mp gives the premise", "\"mp: the formula is not the premise of the implication\" (done Tm q)", "\"mp: the formula is not the premise of the implication\" (done Tm (imp r q))", "mp_ok"),
    ("leibniz does not check a term", "(checked p (checked s (checked t (done", "(checked p (checked s (checked s (done", "leibniz_ok"),
    ("two symbols have one word", "(word eqO) =COMP= \"eq\"", "(word eqO) =COMP= \"in\"", "same_op"),
    ("a formula is printed as a theorem", "(theorem x ws (cons Item (aForm p) st) kept) =COMP= \"error: theorem: one proof is needed\\n\"",
     "(theorem x ws (cons Item (aForm p) st) kept) =COMP= (cat x (cat \" : \" (show p (cat \"\\n\" (run ws (nil String) st kept)))))", "theorem_ok"),
    ("imp gives a proof", "(cons Item (aForm (imp p q)) st2)", "(cons Item (aProof (imp p q)) st2)", "implication_ok"),
]


def check(path):
    run = subprocess.run([str(REPOSITORY / "obelisk"), "check", str(path)], capture_output=True, text=True, cwd=REPOSITORY)
    return run.stdout + run.stderr


def with_mistake(mistake):
    _, old, new, _ = mistake
    with tempfile.TemporaryDirectory() as folder:
        for name in ("std", "checkers"):
            shutil.copytree(OBT / name, Path(folder) / name)
        file = Path(folder) / "checkers/nbgt_checker.obt"
        text = file.read_text(encoding="utf-8")
        assert text.count(old) == 1, old
        file.write_text(text.replace(old, new), encoding="utf-8")
        return check(Path(folder) / "checkers/nbgt_checker_correct.obt")


class NbgtCheckerCorrect(unittest.TestCase):
    def test_the_proof(self):
        self.assertIn("[PASS]", check(OBT / "checkers/nbgt_checker_correct.obt"))

    def test_mistakes(self):
        with ThreadPoolExecutor(3) as pool:
            for mistake, output in zip(MISTAKES, pool.map(with_mistake, MISTAKES)):
                with self.subTest(mistake[0]):
                    self.assertIn("[FAIL]", output)
                    first = next(line for line in output.splitlines() if "rejected  " in line)
                    self.assertIn(mistake[3], first)


if __name__ == "__main__":
    unittest.main()
