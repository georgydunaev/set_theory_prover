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
Type T Formation T : (LargeType 0) ; Introduction tt : T ; ff : T ; End ;
Type Nat Formation Nat : (LargeType 0) ; Introduction 0 : Nat ; (n : Nat) |- (succ n) : Nat ; End ;
Type Id (A : (LargeType 0))
  Formation (x : A) (y : A) |- (Id A x y) : (LargeType 0) ;
  Introduction (x : A) |- (refl x) : (Id A x x) ;
End ;
Type Pi (A : (LargeType 0)) (B(x : A) : (LargeType 0))
  Formation (Pi (x : A) -> (B x)) : (LargeType 0) ;
  Introduction (b(x : A) : (B x)) |- (fn (x : A) => (b x)) : (Pi (x : A) -> (B x)) ;
  Elimination (f : (Pi (x : A) -> (B x))) (a : A) |- (f a) : (B a) ;
End ;
"""
POLY = """Type poly
  Elimination (A : (LargeType 0)) (x : A) |- (f x) : A ;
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
    "computes_for_ever": (
        "Type lp Introduction (n : Nat) |- (lp n) : Nat ; Computation (n : Nat) |- (lp n) = (lp (succ n)) : Nat ; End ;"
        " Thm t : (Id Nat (lp 0) 0) := (refl 0) ;", ["", "", "gave up"]),
    "theorem_named_as_symbol": ("Thm refl : Nat := 0 ;", ["already has rules"]),
    "symbol_named_as_theorem": ("Thm c : Nat := 0 ; Type D Introduction c : T ; End ;", ["", "already a theorem"]),
    "premise_not_a_type": ("Type B Formation (x : 0) |- (B x) : (LargeType 0) ; End ;", ["not a type"]),
    "premise_twice": ("Type B Formation (x : Nat) (x : T) |- (B x) : (LargeType 0) ; End ;", ["declared twice"]),
    "sides_of_two_types": ("Type B Computation (succ 0) = tt : Nat ; End ;", ["expected"]),
    "right_side_not_determined": (
        "Type B Introduction c : Nat ; Computation (n : Nat) |- c = n : Nat ; End ;", ["", "does not determine"]),
    "unknown_name": ("Thm t : Nat := zero ;", ["no rule"]),
    "only_some_sections": ("Type E Formation E : (LargeType 0) ; End ;", [""]),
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
