"""The proofs that the checkers of MKTD3 and MKTD2 print only what the rules of MKTD3 give (program/obt/checkers/mktd3_checker_correct.obt and
mktd2_checker_correct.obt) are accepted, and they fail for a checker with a mistake: in each case below one condition or one step of
mktd3_proofs.obt is changed, and a theorem about it must be rejected. About 20 seconds."""
import shutil
import subprocess
import tempfile
import unittest
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

REPOSITORY = Path(__file__).resolve().parents[1]
OBT = REPOSITORY / "program/obt"
# the mistake, the text of mktd3_proofs.obt, what stands there instead, the first theorem that must be rejected
MISTAKES = [
    ("two binders have one word", "(binderWord sigmaB) =COMP= \"sigma\"", "(binderWord sigmaB) =COMP= \"pi\"", "binder_of_word"),
    ("fst takes the second part", "(given2 Tm us (x. y. (whnf left x)) (elim fstR", "(given2 Tm us (x. y. (whnf left y)) (elim fstR", "fst_ok"),
    ("a definition by elements unfolds with too few arguments", "(ite (Answer Tm) (eqNat (length Tm ts) n) (done Tm (applyTo (app t z) ts)) noUnfolding)",
     "(done Tm (applyTo (app t z) ts))", "member_ok"),
    ("every number is the next one of every number", "(isAfter left n g (succ m) x) =COMP= (conv left n g (lit m) x)",
     "(isAfter left n g (succ m) x) =COMP= true", "after_ok"),
    ("a function is equal to every other function", "(onBind Bool lamB t (a. b. (conv left n g b (app (shift 1 u) (bound 0))))", "(onBind Bool lamB t (a. b. true)", "extended_ok"),
    ("the argument of a function is not checked", "(andThen Tm Tm (check left g hs x a) (v. (done Tm (put x b))))", "(done Tm (put x b))", "type_app"),
    ("refl is accepted if one side fits", "(andb (equal left g x z) (equal left g y z))", "(equal left g x z)", "check_refl"),
    ("a function over another type", "(demand Tm (equal left g b c) \"a function over another type\"", "(demand Tm true \"a function over another type\"", "check_lam"),
    ("a proposition is a large type", "(checkSmall left g hs t prop (large n)) =COMP= (wrong Tm \"a type of another sort\")", "(checkSmall left g hs t prop (large n)) =COMP= (done Tm t)", "small_ok"),
    ("the level of a pair of types is that of the first", "(done Nat (maximum m n))", "(done Nat m)", "both_ok"),
    ("a name may be used again", "(demand Entry (isNew (entryOf g c)) \"the name is used already\"", "(demand Entry true \"the name is used already\"", "new_ok"),
    ("a proof is not checked", "(newSymbol g c a (andThen Tm Entry (check depth g (nil Tm) t a) (v. (done Entry (entry a opaque)))))", "(newSymbol g c a (done Entry (entry a opaque)))", "proved_ok"),
    ("a proper class may be an element", "(demand Entry (orb (isLeastInductive n u) (failsForClass n u))", "(demand Entry true", "member_line_ok"),
    ("a symbol gets another type than the printed one", "(typeLine \"axiom\" c a (run", "(typeLine \"axiom\" c nat (run", "axiom_ok"),
]


def check(path):
    run = subprocess.run([str(REPOSITORY / "obelisk"), "check", str(path)], capture_output=True, text=True, cwd=REPOSITORY)
    return run.stdout + run.stderr


def with_mistake(mistake):
    _, old, new, _ = mistake
    with tempfile.TemporaryDirectory() as folder:
        for name in ("std", "checkers"):
            shutil.copytree(OBT / name, Path(folder) / name)
        file = Path(folder) / "checkers/mktd3_proofs.obt"
        text = file.read_text(encoding="utf-8")
        assert text.count(old) == 1, old
        file.write_text(text.replace(old, new), encoding="utf-8")
        return check(Path(folder) / "checkers/mktd3_checker_correct.obt")


class Mktd3CheckerCorrect(unittest.TestCase):
    def test_the_proofs(self):
        for name in ("mktd3", "mktd2"):
            with self.subTest(name):
                self.assertIn("[PASS]", check(OBT / f"checkers/{name}_checker_correct.obt"))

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
