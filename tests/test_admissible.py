#!/usr/bin/env python3
"""Admissible constants and axioms: tools/admissible.py, and the lines `model` in tools/theory_files.py."""
import os
import sys
import tempfile
import unittest

REPO_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, REPO_DIR)
from tools import admissible, theory_files, view_obt  # noqa: E402
from tools.theory_check import obt_verdicts  # noqa: E402

TYPES = os.path.join(REPO_DIR, "program/mktd3/theories/mktd3_types.obt")
FILES = {
    "construction.obt": f'use "{TYPES}";\nabbrevTerm pairOfTwo : (Sigma (n : Nat) * Nat) := (pair (n. Nat) 2 2) ;\n'
                        "Thm first_is_two : (Id Nat (fst pairOfTwo) 2) := (refl 2) ;\n",
    "two.obt": f'use "{TYPES}";\nmodel "construction.obt";\n# a number\nAdmissibleConst two : Nat := (fst pairOfTwo) ;\n'
               "AdmissibleAxiom two_law : (Id Nat two 2) := first_is_two ;\n"
               "AdmissibleAxiom two_twice (n : Nat) : (Id Nat two two) := (refl two) ;\n"
               "AdmissibleConst three : Nat\n  with three_law : (Id Nat three (succ two))\n  := (exists_intro (n. (Id Nat n (succ two))) 3 (refl 3)) ;\n"
               "AdmissibleConst four : Nat and five : Nat with four_law : (Id Nat four (succ three)) and five_law : (Id Nat five (succ four)) :=\n"
               "  (exists_intro (n. (Exists (m : Nat) * (And (h : (Id Nat n (succ three))) * (Id Nat m (succ n))))) (succ three)\n"
               "    (exists_intro (m. (And (h : (Id Nat (succ three) (succ three))) * (Id Nat m (succ (succ three))))) (succ (succ three))\n"
               "      (pair (h. (Id Nat (succ (succ three)) (succ (succ three)))) (refl (succ three)) (refl (succ (succ three)))))) ;\n",
    "user.obt": 'use "two.obt";\nThm t : (Id Nat two 2) := two_law ;\nThm u : (Id Nat three (succ two)) := three_law ;\nThm w : (Id Nat five (succ four)) := five_law ;\nThm v : (Id Nat two two) := (two_twice 5) ;\n',
    "sees.obt": 'use "two.obt";\nThm t : (Id Nat two 2) := (refl 2) ;\n',                  # the model stays hidden
    "sees_three.obt": 'use "two.obt";\nThm t : (Id Nat three 3) := (refl 3) ;\n',
    "names.obt": 'use "two.obt";\nThm t : (Id Nat 2 2) := first_is_two ;\n',               # and so do the names of its construction
    "again.obt": 'use "two.obt";\nabbrevTerm pairOfTwo : Nat := 0 ;\nThm t : (Id Nat pairOfTwo 0) := (refl 0) ;\n',     # which are free
    "both.obt": 'use "two.obt";\nuse "construction.obt";\nThm t : (Id Nat (fst pairOfTwo) 2) := first_is_two ;\n',
    "wrong.obt": f'use "{TYPES}";\nmodel "construction.obt";\nAdmissibleConst two : Nat := 2 ;\nAdmissibleAxiom two_law : (Id Nat two 3) := first_is_two ;\n',
    "no_such.obt": f'use "{TYPES}";\nAdmissibleConst n : Nat with law : (Id Nat n (succ n)) := (exists_intro (n. (Id Nat n (succ n))) 0 (refl 0)) ;\n',
    "named.obt": f'use "{TYPES}";\nmodel "construction.obt";\nAdmissibleConst two : Nat := 2 ;\nAdmissibleAxiom law : (Id Nat (fst pairOfTwo) two) := (refl 2) ;\n',
    "lemma.obt": f'use "{TYPES}";\nAdmissibleConst two : Nat := 2 ;\nThm law : (Id Nat two 2) := (refl 2) ;\n',
    "only_model.obt": 'model "construction.obt";\n',
}


class Admissible(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.folder = folder.name
        for name, text in FILES.items():
            with open(os.path.join(self.folder, name), "w", encoding="utf-8") as f:
                f.write(text)

    def problems(self, name):
        return [b["problem"] for b in obt_verdicts(os.path.join(self.folder, name)) if b["problem"]]

    def test_users_see_constants_and_axioms(self):
        for name in ("two.obt", "user.obt", "again.obt", "both.obt"):
            self.assertEqual(self.problems(name), [], name)
        for name, problem in (("sees.obt", "two"), ("sees_three.obt", "three"), ("names.obt", "first_is_two")):
            found = self.problems(name)
            self.assertEqual(len(found), 1, name)
            self.assertIn(problem, found[0], name)

    def test_an_axiom_needs_its_proof_about_the_model(self):
        for name in ("wrong.obt", "no_such.obt"):
            self.assertEqual(len(self.problems(name)), 1, name)

    def test_refused(self):
        for name, problem in (("named.obt", "its users do not see pairOfTwo"), ("lemma.obt", "line 3: a file with admissible"), ("only_model.obt", "write `use`")):
            self.assertIn(problem, self.problems(name)[0], name)

    def test_it_is_no_assumption_and_a_model_gives_its_own(self):
        with open(os.path.join(self.folder, "construction.obt"), "a", encoding="utf-8") as f:
            f.write("Axm behind : (Id Nat 0 0) ;\n")
        user = os.path.join(self.folder, "user.obt")
        self.assertEqual(self.problems("user.obt"), [])
        rules = {os.path.basename(u["file"]): (u["axioms"], u["constants"]) for u in theory_files.Files().rules_of_used(user)}
        self.assertEqual((rules["two.obt"], rules["construction.obt"]), (([], []), (["behind"], [])))

    def test_the_two_texts(self):
        text = "AdmissibleConst c : (Pi (x : A) -> B) # said with : ;\n  with law : (P c) := p ;\nAdmissibleAxiom a : C := q ;\n"
        proved, seen = admissible.proved(text)
        self.assertEqual(seen, {"law_exists": "proved", "c": "constant that exists", "law": "axiom that holds", "a": "axiom"})
        self.assertEqual(proved.count("\n"), text.count("\n"))
        users = admissible.for_users(theory_files.without_proofs(proved), seen)
        self.assertEqual(" ".join(users.split()), "Const c c : (Pi (x : A) -> B) ; End ; Axm law : (P c); Axm a : C ;")
        for wrong in ("AdmissibleConst c (x : A) : B := t ;", "AdmissibleConst c := t ;", "AdmissibleAxiom a : B ;", "AdmissibleConst c : A with : B := t ;",
                      "AdmissibleConst c : A and d with l : B := t ;"):
            with self.assertRaises(admissible.AdmissibleError, msg=wrong):
                admissible.proved(wrong)

    def test_the_pages_know_the_lines_of_the_names(self):
        text = 'model "x.obt";\nAdmissibleConst c : A := t ;\nAdmissibleAxiom a : C := q ;\nAdmissibleConst d : A\n  with l : P := p ;\n'
        self.assertEqual(view_obt.declarations(text), {"c": 2, "a": 3, "d": 4, "l": 5, "l_exists": 5})


if __name__ == "__main__":
    unittest.main()
