#!/usr/bin/env python3
"""./obelisk session (tools/mktd1_session.py, program/mktd1/theories/mktd1_session.ML): what a person who writes a proof step
by step is told, and that the file it saves is accepted by ./obelisk check. The first run saves the state of the MKTD1A
library (tools/heap_debug.sh)."""
import os
import subprocess
import sys
import tempfile
import unittest

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, REPO)
from tools import mktd1_session  # noqa: E402

LEMMA = "lemma t_incl : ∀z A B. A ⊆ B ⟶ z ∈ A ⟶ z ∈ B;\n"


def obelisk(command, *arguments, typed=""):
    return subprocess.run([sys.executable, os.path.join(REPO, "tools", "file_commands.py"), command, *arguments],
                          input=typed, cwd=REPO, capture_output=True, encoding="utf-8", timeout=900)


class Text(unittest.TestCase):
    def test_pieces(self):
        self.assertEqual(mktd1_session.split_pieces('take x; # a; b\n show A\n by "a;b" ; rest'), (["take x", 'show A by "a;b"'], " rest"))

    def test_signs(self):
        formula = "∀z A. ¬z ∈ A ∧ (A ⊆ B ∨ ⊥) ⟶ ∃x. x ∈ A ∪ B"
        self.assertEqual(mktd1_session.in_signs(mktd1_session.in_ascii(formula)), formula)
        self.assertEqual(mktd1_session.in_signs("inner in in'"), "inner ∈ in'")

    def test_written_with_its_blocks(self):
        pieces = ["lemma t : A", "take x", "have r : B proof take y", "show B by k", "qed", "show A by r", "qed"]
        self.assertEqual(mktd1_session.written(pieces), "lemma t : A\nproof\n  take x;\n  have r : B proof\n    take y;\n"
                         "    show B by k;\n  qed;\n  show A by r;\nqed;\n")


class Session(unittest.TestCase):
    def test_a_proof_with_mistakes(self):
        with tempfile.TemporaryDirectory() as folder:
            path = os.path.join(folder, "own.mktd1")
            result = obelisk("session", typed=LEMMA + f"""take z A B; assume h k;
                have m : z ∈ B by k;
                have m : z in A by k;
                undo
                have r : forall x. x in A --> x in B proof;
                  take x; assume p; show x in B by subE h p;
                qed;
                show z in A by k;
                undo
                state
                show by r [z] k;
                qed;
                show Bot by k;
                lemma t_again : forall A. A c= A;
                take A; show by subI (t_incl [A]);
                save {path}
                """)
            self.assertEqual(result.returncode, 1, result.stderr)      # something was refused
            for part in ["h : A ⊆ B\n  k : z ∈ A\n  to show: z ∈ B", "refused: `have m : z in B by k`", "expected  z ∈ B", "found     z ∈ A",
                         "taken back: `have m : z in A by k`", "to show: ∀x. x ∈ A ⟶ x ∈ B", "`qed;` closes the block", "r : ∀x. x ∈ A ⟶ x ∈ B",
                         "shown: z ∈ A\n  but the statement asks here for: z ∈ B", "Known at this step:\n    h : A ⊆ B",
                         "checked: t_incl : ∀z A B. A ⊆ B ⟶ z ∈ A ⟶ z ∈ B", "No proof is open", "saved to"]:
                self.assertIn(part, result.stdout)
            self.assertNotIn("m : z ∈ A\n    r", result.stdout)
            self.assertEqual(obelisk("check", path).returncode, 1)     # t_again is still open
            # the same file again: the open proof goes on
            result = obelisk("session", path, typed="drop\nsave\n")
            self.assertIn("1 lemma checked; one proof is open", result.stdout)
            result = obelisk("check", path)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn("accepts 1 theorem", result.stdout)

    def test_a_name_that_is_taken(self):
        result = obelisk("session", typed=LEMMA + "take z A B; assume h k; show by subE h k; qed;\nlemma t_incl : forall A. A = A;\n")
        self.assertIn("A theorem with this name exists already", result.stdout)

    def test_branches_rules_and_definitions(self):
        result = obelisk("session", typed="""lemma t_or : forall x A B. x in A \\/ x in B --> x in B \\/ x in A;
            take x A B; assume h; cases h;
            case p by orI2 p;
            case q; show by orI1 q; qed;
            qed;
            definition t_twice (x) : t_twice(x) = x u+ x;
            rule t_both (p : A set) (q : B set) : A set /\\ B set
            proof show by andI p q; qed;
            """)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        for part in ["next branch, `case h;`: x ∈ A ⟶ x ∈ B ∨ x ∈ A", "next branch, `case h;`: x ∈ B ⟶", "checked: t_or", "the steps of a rule"]:
            self.assertIn(part, result.stdout)
        self.assertEqual(result.stdout.count("  accepted"), 2)

    def test_the_lemma_of_the_first_experiment(self):
        """Statement 3.24, first half: the sheet docs/explain/tutorials/mktd1_reader_sheet.tex asks a reader to prove it."""
        result = obelisk("session", os.path.join(REPO, "examples/tutorial/mktd1_conditional.mktd1"))
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("1 lemma checked", result.stdout)


if __name__ == "__main__":
    unittest.main()
