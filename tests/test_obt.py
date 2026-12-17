#!/usr/bin/env python3
"""Theory files (.obt): the checker program/obt/obt_checker.ML and the viewer tools/view_obt.py."""

import html
import json
import os
import re
import subprocess
import sys
import tempfile
import unittest

REPO_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(REPO_DIR, "tools"))
import view_obt  # noqa: E402

TYPES = os.path.join(REPO_DIR, "program", "obt", "types.obt")

BASIC = """
Type T Formation T : type ; Introduction tt : T ; ff : T ; End ;
Type Nat Formation Nat : type ; Introduction 0 : Nat ; (n : Nat) |- (succ n) : Nat ; End ;
Type Id (A : type)
  Formation (x : A) (y : A) |- (Id A x y) : type ;
  Introduction (x : A) |- (refl x) : (Id A x x) ;
End ;
Type Pi (A : type) (B(x : A) : type)
  Formation (Pi (x : A) -> (B x)) : type ;
  Introduction (b(x : A) : (B x)) |- (fn (x : A) => (b x)) : (Pi (x : A) -> (B x)) ;
  Elimination (f : (Pi (x : A) -> (B x))) (a : A) |- (f a) : (B a) ;
End ;
"""
POLY = """Type poly
  Elimination (A : type) (x : A) |- (f x) : A ;
  Computation (n : Nat) |- (f n) = 0 : Nat ;
End ;
"""

# name -> (text after BASIC, the problems of its blocks: "" for accepted, else words of the message)
CASES = {
    "equation_applies": (POLY + "Thm t : (Id Nat (f 1) (f 2)) := (refl (f 1)) ;", ["", "", ""]),
    "equation_at_another_type": (POLY + "Thm attack : (Id T (f tt) (f ff)) := (refl (f tt)) ;", ["", "", "is not"]),
    "equation_at_another_type_under_a_binder": (
        POLY + "Thm attack : (Id (Pi (x : T) -> T) (fn (x : T) => (f x)) (fn (x : T) => (f tt)))"
               " := (refl (fn (x : T) => (f x))) ;", ["", "", "is not"]),
    "equation_under_a_binder": (
        POLY + "Thm t : (Id (Pi (x : Nat) -> Nat) (fn (x : Nat) => (f x)) (fn (x : Nat) => 0))"
               " := (refl (fn (x : Nat) => 0)) ;", ["", "", ""]),
    "no_computation_rule": ("Thm t : (Id Nat ((fn (x : Nat) => x) 0) 0) := (refl 0) ;", ["is not"]),
    "false_theorem": ("Thm t : (Id Nat 0 1) := (refl 0) ;", ["is not"]),
    "failed_theorem_is_not_used": (
        "Thm bad : (Id Nat 0 1) := (refl 0) ; Thm t : (Id Nat 0 1) := bad ;", ["is not", "no rule"]),
    "theorem_is_used": (
        "Thm id : (Pi (x : Nat) -> Nat) := (fn (x : Nat) => x) ; Thm two : Nat := (id 2) ;", ["", ""]),
    "elements_of_a_type_are_types": (
        "Type Prop Formation Prop : type ; (P : Prop) |- P : type ; True : Prop ; Introduction yes : True ; End ;"
        " Thm t : True := yes ; Axm a : True ; Thm u : (Id True a a) := (refl a) ; Axm b : yes ;",
        ["", "", "", "", "", "", "", "not a type"]),
    "type_is_not_a_term": ("Thm t : type := Nat ; Thm u : (Id type Nat Nat) := (refl Nat) ;", ["type", "type"]),
    "an_element_is_not_a_type": ("Thm t : Nat := T ;", ["of the form type, expected Nat"]),
    "computes_for_ever": (
        "Type lp Introduction (n : Nat) |- (lp n) : Nat ; Computation (n : Nat) |- (lp n) = (lp (succ n)) : Nat ; End ;"
        " Thm t : (Id Nat (lp 0) 0) := (refl 0) ;", ["", "", "gave up"]),
    "theorem_named_as_symbol": ("Thm refl : Nat := 0 ;", ["already has rules"]),
    "symbol_named_as_theorem": ("Thm c : Nat := 0 ; Type D Introduction c : T ; End ;", ["", "already a theorem"]),
    "premise_not_a_type": ("Type B Formation (x : 0) |- (B x) : type ; End ;", ["not a type"]),
    "premise_twice": ("Type B Formation (x : Nat) (x : T) |- (B x) : type ; End ;", ["declared twice"]),
    "sides_of_two_types": ("Type B Computation (succ 0) = tt : Nat ; End ;", ["expected"]),
    "right_side_not_determined": (
        "Type B Introduction c : Nat ; Computation (n : Nat) |- c = n : Nat ; End ;", ["", "does not determine"]),
    "unknown_name": ("Thm t : Nat := zero ;", ["no rule"]),
    "only_some_sections": ("Type E Formation E : type ; End ;", [""]),
}
SYNTAX = ["Type Nat Formation Nat : T", "Thm t : Nat = 0 ;", "Type N Introduction 0 = 0 : N ; End ;",
          "Thm t : Nat := 0 ; Thm t : Nat := 0 ;", "Thm t : Nat := $ ;"]


def check(text):
    with tempfile.TemporaryDirectory() as work:
        path = os.path.join(work, "t.obt")
        with open(path, "w", encoding="ascii") as f:
            f.write(text)
        proc = subprocess.run([sys.executable, os.path.join(REPO_DIR, "obelisk_cli.py"), "compile", path, "--json"],
                              text=True, capture_output=True, timeout=60)
    return proc.returncode, json.loads(proc.stdout)["blocks"]


class TestChecker(unittest.TestCase):
    def test_types(self):
        with open(TYPES, encoding="ascii") as f:
            rc, blocks = check(f.read())
        self.assertEqual([b for b in blocks if b["problem"]], [])
        self.assertEqual(rc, 0)
        self.assertEqual({b["kind"] for b in blocks}, {"rule", "theorem"})

    def test_cases(self):
        _, basic = check(BASIC)
        self.assertEqual([b for b in basic if b["problem"]], [])
        for name, (text, expected) in CASES.items():
            with self.subTest(name):
                rc, blocks = check(BASIC + text)
                found = [b["problem"] or "" for b in blocks[len(basic):]]
                self.assertEqual(len(found), len(expected), found)
                for problem, words in zip(found, expected):
                    self.assertEqual(bool(problem), bool(words), found)
                    self.assertIn(words, problem)
                self.assertEqual(rc, 1 if any(expected) else 0)

    def test_syntax(self):
        for text in SYNTAX:
            with self.subTest(text):
                rc, blocks = check(text)
                self.assertEqual((rc, [b["part"] for b in blocks]), (1, ["syntax"]))


RUSSELL = """
Type Prop Formation Prop : type ; False : Prop ; (P : Prop) |- P : type ; End ;
Type Implies (A : Prop) (B : Prop)
  Formation (Implies A B) : Prop ;
  Introduction (b(x : A) : B) |- (assume A (x. (b x))) : (Implies A B) ;
  Elimination (f : (Implies A B)) (a : A) |- (mp f a) : B ;
End ;
Type Class
  Formation Class : type ;
  Elimination (x : Class) (y : Class) |- (In x y) : Prop ;
  Introduction R : Class ;
  Computation (x : Class) |- (In x R) = (Implies (In x x) False) : Prop ;
End ;
Thm unfolds : (Implies (In R R) (Implies (In R R) False)) := (assume (In R R) (h. h)) ;
Thm other : (Implies (In R R) (In R R)) := (assume False (h. h)) ;
"""


class TestLazyComparison(unittest.TestCase):
    def test_a_formula_that_contains_itself(self):
        """R in R unfolds for ever; the comparison still ends, with yes and with no."""
        _, blocks = check(RUSSELL)
        self.assertEqual([b["block"] for b in blocks if b["problem"]], ["other"])


class TestZFCT(unittest.TestCase):
    def setUp(self):
        with open(os.path.join(REPO_DIR, "program", "obt", "zfct.obt"), encoding="ascii") as f:
            self.text = f.read()

    def test_rules_and_theorems_are_accepted(self):
        _, blocks = check(self.text)
        self.assertEqual([(b["block"], b["problem"]) for b in blocks if b["problem"]], [])
        self.assertIn("no_set_of_all_sets", [b["block"] for b in blocks])

    def test_the_axioms_are_those_of_the_article(self):
        with open(os.path.join(REPO_DIR, "docs", "reference", "rules", "zfct_axioms.tex"), encoding="utf-8") as f:
            table = f.read().split("\\section{Axioms}")[1].split("\\end{tabular}")[0]
        article = {name.replace(" ", "_") for name in re.findall(r"^([a-z][a-z ]*) & ", table, re.M)}
        stated = set(re.findall(r"^Axm (\w+)", self.text, re.M)) | {"separation", "replacement"}
        self.assertEqual(stated, article)

    def test_unrestricted_comprehension_is_not_a_rule(self):
        """The Russell set would need separation without a set to separate from."""
        bad = "Thm russell : (Ex (b. (All (x. (Iff (In x b) (Not (In x x)))))))" \
              " := (separation (x. (Not (In x x)))) ;"
        _, blocks = check(self.text + bad)
        self.assertEqual([b["block"] for b in blocks if b["problem"]], ["russell"])


class TestGenerated(unittest.TestCase):
    def test_examples_are_current_and_proved(self):
        """examples/obt/ is what ./obelisk obt writes now, and each file passes its own rules."""
        proc = subprocess.run([sys.executable, os.path.join(REPO_DIR, "tools", "generate_obt_examples.py"), "--check"],
                              text=True, capture_output=True, timeout=300)
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)

    def test_a_damaged_proof_is_rejected(self):
        with open(os.path.join(REPO_DIR, "examples", "obt", "mktd3_first_steps.obt"), encoding="ascii") as f:
            text = f.read()
        self.assertEqual(text.count("(fst (snd h))"), 1)
        _, blocks = check(text.replace("(fst (snd h))", "(snd (snd h))"))
        self.assertEqual([b["block"] for b in blocks if b["problem"]], ["t_inter_left"])


class TestViewer(unittest.TestCase):
    def setUp(self):
        with open(TYPES, encoding="ascii") as f:
            self.text = f.read()

    def test_the_text_is_unchanged(self):
        self.assertEqual(view_obt.terminal(view_obt.lines_of(self.text, False), False, False), self.text)
        painted = view_obt.terminal(view_obt.lines_of(self.text, False), True, False)
        self.assertEqual(re.sub(r"\033\[[\d;]*m", "", painted), self.text)
        page = view_obt.page(view_obt.lines_of(self.text, False), "types.obt", True)
        body = re.search(r"<pre>(.*)</pre>", page, re.S)[1]
        self.assertEqual(html.unescape(re.sub(r"<[^>]*>", "", body)) + "\n", self.text)

    def test_roles(self):
        roles = {}
        for _, word, role in view_obt.read_tokens(self.text):
            roles.setdefault(word, set()).add(role)
        self.assertEqual(roles["Formation"], {"keyword"})
        self.assertEqual(roles["Thm"], {"theorem"})
        self.assertEqual(roles["swap"], {"name"})
        self.assertEqual(roles["Nat"], {"name", "type"})
        self.assertEqual(roles["Id"], {"name", "type"})
        self.assertEqual(roles["k"], {"bound"})
        self.assertEqual(roles["nat_rec"], {None})
        self.assertEqual({w for w, r in roles.items() if "type" in r}, {"Pi", "Sigma", "Nat", "Sum", "Id"})

    def test_hostile_text(self):
        lines = view_obt.lines_of("# <script>alert(1)</script> \033[2J\n", True)
        self.assertNotIn("<script>", view_obt.page(lines, "<b>.obt", True))
        self.assertNotIn("\033", view_obt.terminal(lines, False, True))

    def test_command(self):
        run = [sys.executable, os.path.join(REPO_DIR, "obelisk_cli.py"), "view"]
        with tempfile.TemporaryDirectory() as work:
            target = os.path.join(work, "page.html")
            for arguments in ([TYPES, "--html", target], ["--html", target, TYPES]):
                written = subprocess.run(run + arguments, text=True, capture_output=True, timeout=30)
                self.assertEqual(written.returncode, 0, written.stderr)
                self.assertTrue(os.path.isfile(target))
                os.remove(target)
        shown = subprocess.run(run + [TYPES], text=True, capture_output=True, timeout=30)
        self.assertEqual(shown.returncode, 0, shown.stderr)
        self.assertIn("⊢", shown.stdout)
        self.assertNotIn("\033", shown.stdout)


if __name__ == "__main__":
    unittest.main()
