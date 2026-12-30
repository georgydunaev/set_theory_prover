#!/usr/bin/env python3
"""Warnings about the rules of a theory file (program/obt/obt_warnings.ML): a rule that no proof can use, a
missing case, and two rules that fit one term and may disagree. They change no verdict and no exit code."""

import json
import os
import re
import subprocess
import sys
import tempfile
import unittest

REPO_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

TYPES = """
Type Nat Formation Nat : type ; Introduction 0 : Nat ; (n : Nat) |- (succ n) : Nat ; End ;
Type Bool Formation Bool : type ; Introduction true : Bool ; false : Bool ; End ;
Type Empty Formation Empty : type ; End ;
Type List (A : type) Formation (List A) : type ;
  Introduction (nil A) : (List A) ; (h : A) (t : (List A)) |- (cons A h t) : (List A) ; End ;
Type Sum (A : type) (B : type) Formation (Sum A B) : type ;
  Introduction (a : A) |- (inl A B a) : (Sum A B) ; (b : B) |- (inr A B b) : (Sum A B) ; End ;
Type Pi (A : type) (B(x : A) : type) Formation (Pi (x : A) -> (B x)) : type ;
  Introduction (b(x : A) : (B x)) |- (fn (x : A) => (b x)) : (Pi (x : A) -> (B x)) ;
  Elimination (f : (Pi (x : A) -> (B x))) (a : A) |- (f a) : (B a) ;
  Computation (b(x : A) : (B x)) (a : A) |- ((fn (x : A) => (b x)) a) =COMP= (b a) : (B a) ; End ;
Type Vec Formation (n : Nat) |- (Vec n) : type ;
  Introduction empty : (Vec 0) ; (n : Nat) (h : Nat) (t : (Vec n)) |- (more n h t) : (Vec (succ n)) ; End ;
abbrevType Numbers := (List Nat) ;
Const plus (m : Nat) (n : Nat) |- (plus m n) : Nat ; Computation
  (n : Nat) |- (plus 0 n) =COMP= n : Nat ;
  (m : Nat) (n : Nat) |- (plus (succ m) n) =COMP= (succ (plus m n)) : Nat ; End ;
"""

MISSING = {  # the text, and the term of the warning; None: no warning
    "successor": ("Const f (n : Nat) |- (f n) : Nat ; Computation (f 0) =COMP= 0 : Nat ; End ;", "(f (succ n))"),
    "complete": ("Const f (n : Nat) |- (f n) : Nat ; Computation (f 0) =COMP= 0 : Nat ; (n : Nat) |- (f (succ n)) =COMP= n : Nat ; End ;", None),
    "nested": ("Const f (n : Nat) |- (f n) : Nat ; Computation (f 0) =COMP= 0 : Nat ;"
               " (n : Nat) |- (f (succ (succ n))) =COMP= n : Nat ; End ;", "(f 1)"),
    "two_arguments": ("Const f (m : Nat) (b : Bool) |- (f m b) : Nat ; Computation (b : Bool) |- (f 0 b) =COMP= 0 : Nat ;"
                      " (n : Nat) |- (f (succ n) true) =COMP= n : Nat ; End ;", "(f (succ n) false)"),
    "names_differ": ("Const f (m : Nat) (n : Nat) |- (f m n) : Nat ; Computation (n : Nat) |- (f 0 n) =COMP= 0 : Nat ;"
                     " (n : Nat) |- (f (succ n) 0) =COMP= n : Nat ; End ;", "(f (succ n) (succ n1))"),
    "the_type_gives_a_parameter": ("Const f (l : (List Nat)) |- (f l) : Nat ; Computation (f (nil Nat)) =COMP= 0 : Nat ;"
                                   " (l : (List Nat)) |- (f (cons Nat 0 l)) =COMP= 0 : Nat ; End ;", "(f (cons Nat (succ n) t))"),
    "polymorphic": ("Const f (A : type) (l : (List A)) |- (f A l) : Nat ; Computation"
                    " (A : type) (a : A) (l : (List A)) |- (f A (cons A a l)) =COMP= 0 : Nat ; End ;", "(f A (nil A))"),
    "polymorphic_complete": ("Const f (A : type) (l : (List A)) |- (f A l) : Nat ; Computation (A : type) |- (f A (nil A)) =COMP= 0 : Nat ;"
                             " (A : type) (a : A) (l : (List A)) |- (f A (cons A a l)) =COMP= 0 : Nat ; End ;", None),
    "abbreviated_type": ("Const f (l : Numbers) |- (f l) : Nat ; Computation (f (nil Nat)) =COMP= 0 : Nat ; End ;", "(f (cons Nat h t))"),
    "mutual": ("Const f (n : Nat) |- (f n) : Nat ; and g (n : Nat) |- (g n) : Nat ; Computation (n : Nat) |- (f n) =COMP= (g n) : Nat ;"
               " (n : Nat) |- (g (succ n)) =COMP= (f n) : Nat ; End ;", "(g 0)"),
    "function": ("Const f (g : (Pi (x : Nat) -> Nat)) (n : Nat) |- (f g n) : Nat ; Computation"
                 " (g : (Pi (x : Nat) -> Nat)) |- (f g 0) =COMP= (g 0) : Nat ; End ;", "(f g (succ n))"),
    # no warning: there is no such element, or it is not known
    "no_rules": ("Const f (n : Nat) |- (f n) : Nat ; End ;", None),
    "empty_type": ("Const f (s : (Sum Empty Nat)) |- (f s) : Nat ; Computation (n : Nat) |- (f (inr Empty Nat n)) =COMP= n : Nat ; End ;", None),
    "type_with_an_index": ("Const f (v : (Vec 0)) |- (f v) : Nat ; Computation (f empty) =COMP= 0 : Nat ; End ;", None),
    "premise_twice": ("Const f (m : Nat) (n : Nat) |- (f m n) : Bool ; Computation (n : Nat) |- (f n n) =COMP= true : Bool ; End ;", None),
    "function_in_a_pattern": ("Const f (n : Nat) |- (f n) : Nat ; Computation (n : Nat) |- (f (plus n 1)) =COMP= n : Nat ; End ;", None),
}

OVERLAP = {  # the text, and the warning; None: no warning
    "constants": ("Const f (n : Nat) |- (f n) : Nat ; Computation (n : Nat) |- (f n) =COMP= 0 : Nat ; (n : Nat) |- (f n) =COMP= 1 : Nat ; End ;",
                  "Computation 1 and 2 both fit (f n) and may disagree: 0 and 1; the first is used"),
    "nested_overlap": ("Const f (m : Nat) (n : Nat) |- (f m n) : Nat ; Computation (n : Nat) |- (f 0 n) =COMP= n : Nat ;"
               " (m : Nat) |- (f (succ m) 0) =COMP= 0 : Nat ; (m : Nat) (k : Nat) |- (f m (succ k)) =COMP= m : Nat ; End ;",
               "Computation 1 and 3 both fit (f 0 (succ k)) and may disagree: (succ k) and 0; the first is used"),
    "same_form": ("Const f (m : Nat) (n : Nat) |- (f m n) : Nat ; Computation (n : Nat) |- (f 0 n) =COMP= n : Nat ;"
                  " (m : Nat) |- (f m 0) =COMP= m : Nat ; (m : Nat) (n : Nat) |- (f (succ m) (succ n)) =COMP= 0 : Nat ; End ;", None),
    "equal_by_computing": ("Const f (n : Nat) |- (f n) : Nat ; Computation (n : Nat) |- (f n) =COMP= (plus 1 n) : Nat ;"
                           " (f 0) =COMP= 1 : Nat ; End ;", None),
    "premises_of_different_types": ("Const f (A : type) (x : A) |- (f x) : Nat ; Computation (n : Nat) |- (f n) =COMP= 0 : Nat ;"
                                    " (b : Bool) |- (f b) =COMP= 1 : Nat ; End ;", None),
    "a_type_and_its_instance": ("Const f (A : type) (x : A) |- (f x) : Nat ; Computation (A : type) (x : A) |- (f x) =COMP= 0 : Nat ;"
                                " (b : Bool) |- (f b) =COMP= 1 : Nat ; End ;",
                                "Computation 1 and 2 both fit (f b) and may disagree: 0 and 1; the first is used"),
}


def obelisk(*arguments):
    return subprocess.run([sys.executable, os.path.join(REPO_DIR, "tools", "file_commands.py"), *arguments],
                          text=True, capture_output=True, timeout=110, check=False)


class TestObtWarnings(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.dir = tmp.name

    def write(self, name, text):
        path = os.path.join(self.dir, name)
        with open(path, "w", encoding="ascii") as f:
            f.write(text)
        return path

    def warnings(self, text, name="t.obt"):
        proc = obelisk("compile", self.write(name, text), "--json")
        self.assertEqual((proc.returncode, proc.stderr), (0, ""), proc.stdout)
        report = json.loads(proc.stdout)
        self.assertEqual(report["status"], "PASS")
        return [w["problem"] for w in report["warnings"]]

    def test_each_constant(self):
        # one file: each text declares f under the name of its case
        cases = {**{name: (text, term and "no computation rule fits " + term) for name, (text, term) in MISSING.items()}, **OVERLAP}
        self.assertEqual(len(cases), len(MISSING) + len(OVERLAP))
        proc = obelisk("compile", self.write("t.obt", TYPES + "\n".join(re.sub(r"\bf\b", name, text) for name, (text, _) in cases.items())), "--json")
        self.assertEqual((proc.returncode, proc.stderr), (0, ""), proc.stdout)
        found = {}
        for w in json.loads(proc.stdout)["warnings"]:
            found.setdefault(w["block"], []).append(w["problem"])
        for name, (_, expected) in cases.items():
            with self.subTest(name):
                self.assertEqual(found.pop("g" if name == "mutual" else name, []),
                                 [re.sub(r"\bf\b(?= |\))", name, expected)] if expected else [])
        self.assertEqual(found, {})

    def test_a_rule_that_cannot_be_used(self):
        head = "Type prop Formation prop : type ; Elimination (P : prop) |- P : type ; End ;\n"
        either = "Type Or (A : prop) (B : prop) Formation (Or A B) : prop ; Introduction (a : A) |- (inl B a) : (Or A B) ; %s End ;\n"
        rule = "(middle A) : (Or A A) ;"
        self.assertEqual(self.warnings(head + either % rule),
                         ["Introduction 2 can never be used: nothing determines B in (middle A)"])
        # the checker agrees: the rule is refused where it is cited
        cited = head + either % rule + "Schema use (A : prop) : (Or A A) := (middle A) ;"
        proc = obelisk("compile", self.write("cited.obt", cited))
        self.assertEqual(proc.returncode, 1)
        self.assertIn("cannot find B", proc.stdout)
        # (inl B a) does not mention A, but the type of a does
        self.assertEqual(self.warnings(head + either % "(both A B) : (Or A B) ;"), [])
        # a computation rule of a constant
        same = "Const h (m : Nat) (n : Nat) |- (h m n) : Nat ; Computation (m : Nat) %s |- (h m m) =COMP= 0 : Nat ; (m : Nat) (n : Nat) |- (h m n) =COMP= 0 : Nat ; End ;"
        self.assertEqual(self.warnings(TYPES + same % "(n : Nat)"), ["Computation 1 can never be used: nothing determines n in (h m m)"])
        self.assertEqual(self.warnings(TYPES + same % ""), [])

    def test_constants_whose_rules_may_prove_anything(self):
        """GitHub #347. Each text proves False when the theory has the usual axioms, and nothing else warns about it."""
        logic = ("Type prop Formation prop : type ; Elimination (P : prop) |- P : type ; End ;\n"
                 "Type False Formation False : prop ; End ; Type True Formation True : prop ; Introduction yes : True ; End ;\n"
                 "Type Both (A : prop) (B : prop) Formation (Both A B) : prop ; Introduction (a : A) (b : B) |- (both a b) : (Both A B) ;"
                 "  Elimination (p : (Both A B)) |- (left p) : A ; End ;\n"
                 "Type Some (A : type) Formation (Some A) : prop ; Introduction (a : A) |- (some a) : (Some A) ;"
                 "  Elimination (C : prop) (c(x : A) : C) (h : (Some A)) |- (from c h) : C ; End ;\n"
                 "Type In Formation (x : Nat) (c : Nat) |- (In x c) : prop ; End ;\n")
        quotient = ("Type Quot Formation Quot : type ; Introduction (n : Nat) |- (cls n) : Quot ;"
                    "  Elimination (C : type) (c(n : Nat) : C) (q : Quot) |- (lift c q) : C ; End ;\n"
                    "Type Same Formation (p : Quot) (q : Quot) |- (Same p q) : prop ; End ; Axm glue (m : Nat) (n : Nat) : (Same (cls m) (cls n)) ;\n")
        for text, expected in (
                ("Const k (A : prop) |- k : A ; Computation k =COMP= yes : True ; End ;",
                 ["nothing in k determines A, so it has more than one type, and its computation rules are checked at one"]),
                ("Const k (A : prop) (a : A) |- (k a) : A ; End ;", []),      # the type of a determines A
                ("Const c c : prop ; Computation (Both c c) =COMP= False : prop ; End ;",
                 ["Computation 1 rewrites (Both c c), and Both has rules of its own"]),
                ("Const c c : Nat ; Computation (x : Nat) |- (In x c) =COMP= False : prop ; End ;", []),
                ("Const w (h : (Some Nat)) |- (w h) : Nat ; Computation (a : Nat) |- (w (some a)) =COMP= a : Nat ; End ;",
                 ["Computation 1 takes (some a) apart, which the Elimination rules of Some do only for a result in prop"]),
                ("Const w (h : (Some Nat)) |- (w h) : True ; Computation (a : Nat) |- (w (some a)) =COMP= yes : True ; End ;", []),
                (quotient + "Const r (q : Quot) |- (r q) : Nat ; Computation (n : Nat) |- (r (cls n)) =COMP= n : Nat ; End ;",
                 ["Computation 1 takes (cls n) apart, about which the axiom glue speaks"])):
            with self.subTest(text):
                self.assertEqual(self.warnings(TYPES + logic + text), expected)

    def test_types_of_a_used_file(self):
        self.write("types.obt", TYPES + "Const old (n : Nat) |- (old n) : Nat ; Computation (old 0) =COMP= 0 : Nat ; End ;")
        text = 'use "types.obt";\n' + MISSING["successor"][0]
        # the used file has its own warnings, when it is compiled itself
        self.assertEqual(self.warnings(text), ["no computation rule fits (f (succ n))"])
        self.assertEqual(self.warnings('use "types.obt";\n' + MISSING["complete"][0]), [])

    def test_commands_go_on(self):
        path = self.write("t.obt", TYPES + MISSING["successor"][0] + " abbrevTerm zero : Nat := (f 0) ;")
        line = "f: no computation rule fits (f (succ n))"
        proc = obelisk("compile", path)
        self.assertEqual((proc.returncode, proc.stderr), (0, ""))
        self.assertIn("  warning   " + line, proc.stdout.splitlines())
        proc = obelisk("extract", path, "zero")
        self.assertEqual((proc.returncode, proc.stdout, proc.stderr), (0, "zero = 0\n", "warning: " + line + "\n"))

    def test_a_rejected_file_has_only_its_errors(self):
        proc = obelisk("compile", self.write("t.obt", TYPES + MISSING["successor"][0] + " Thm wrong : Nat := true ;"), "--json")
        self.assertEqual((proc.returncode, json.loads(proc.stdout)["warnings"]), (1, []))


if __name__ == "__main__":
    unittest.main()
