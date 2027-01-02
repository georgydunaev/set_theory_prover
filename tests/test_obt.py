#!/usr/bin/env python3
"""Theory files (.obt): the type checker program/obt/obt_type_checker.ML and the viewer tools/view_obt.py."""

import html
import json
import os
import re
import subprocess
import sys
import tempfile
import unittest
from unittest import mock
import time_limit

REPO_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(REPO_DIR, "tools"))
import view_obt  # noqa: E402
sys.path.insert(0, REPO_DIR)
from tools import polyml, theory_files  # noqa: E402
from tools.sml_utils import sml_string  # noqa: E402

TYPES = os.path.join(REPO_DIR, "examples", "obt", "first_theorems.obt")
STD = os.path.join(REPO_DIR, "program", "obt", "std")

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
POLY = """Const f
  (A : type) (x : A) |- (f x) : A ;
  Computation (n : Nat) |- (f n) =COMP= 0 : Nat ;
End ;
"""

# name -> (text after BASIC, the problems of its blocks: "" for accepted, else words of the message)
CASES = {
    "equation_applies": (POLY + "Thm t : (Id Nat (f 1) (f 2)) := (refl (f 1)) ;", ["", "", ""]),
    "equation_at_another_type": (POLY + "Thm wrong : (Id T (f tt) (f ff)) := (refl (f tt)) ;", ["", "", "is not"]),
    "equation_at_another_type_under_a_binder": (
        POLY + "Thm wrong : (Id (Pi (x : T) -> T) (fn (x : T) => (f x)) (fn (x : T) => (f tt)))"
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
        "Type Prop Formation Prop : type ; True : Prop ; Elimination (P : Prop) |- P : type ; Introduction yes : True ; End ;"
        " Thm t : True := yes ; Axm a : True ; Thm u : (Id True a a) := (refl a) ; Axm b : yes ;",
        ["", "", "", "", "", "", "", "not a type"]),
    "type_is_not_a_term": ("Thm t : type := Nat ; Thm u : (Id type Nat Nat) := (refl Nat) ;", ["type", "type"]),
    "an_element_is_not_a_type": ("Thm t : Nat := T ;", ["of the form type, expected Nat"]),
    "computes_for_ever": (
        "Const lp (n : Nat) |- (lp n) : Nat ; Computation (n : Nat) |- (lp n) =COMP= (lp (succ n)) : Nat ; End ;"
        " Thm t : (Id Nat (lp 0) 0) := (refl 0) ;", ["", "", "gave up"]),
    "theorem_named_as_symbol": ("Thm refl : Nat := 0 ;", ["already has rules"]),
    "rule_named_as_theorem": ("Thm c : Nat := 0 ; Type D Formation D : type ; Introduction c : D ; End ;", ["", "", "already a theorem"]),
    "symbol_named_as_theorem": ("Thm c : Nat := 0 ; Const c c : T ; End ;", ["", "already"]),
    "premise_not_a_type": ("Type B Formation (x : 0) |- (B x) : type ; End ;", ["not a type"]),
    "premise_twice": ("Type B Formation (x : Nat) (x : T) |- (B x) : type ; End ;", ["declared twice"]),
    "sides_of_two_types": ("Const B B : Nat ; Computation (succ B) =COMP= tt : Nat ; End ;", ["", "expected"]),
    "right_side_not_determined": (
        "Const c c : Nat ; Computation (n : Nat) |- c =COMP= n : Nat ; End ;", ["", "does not determine"]),
    "unknown_name": ("Thm t : Nat := zero ;", ["no rule"]),
    "universes": (
        "Type U Formation (n : Nat) |- (U n) : type ; (n : Nat) |- (U n) : (U (succ n)) ;"
        " Elimination (n : Nat) (A : (U n)) |- A : type ; Introduction t : (U 0) ; s : t ; End ; Thm a : t := s ; Thm b : s := s ; Thm c : (U 1) := (U 0) ; Thm d : (U 0) := (U 0) ;",
        ["", "", "", "", "", "", "not a type", "", "expected (U 0)"]),
    "universe_not_determined": (
        "Type U Formation U : type ; Elimination (n : Nat) (A : U) |- A : type ; End ;", ["", "does not determine"]),
    "type_of_a_rule_computes": (
        "Type U Formation (n : Nat) |- (U n) : type ; End ;"
        " Const k (n : Nat) |- (k n) : Nat ; Computation (n : Nat) |- (k n) =COMP= 0 : Nat ; End ;"
        " Const e (n : Nat) |- (e n) : (U (k n)) ; End ;"
        " Thm a : (U 0) := (e 2) ; Thm b : (U 1) := (e 2) ;", ["", "", "", "", "", "expected"]),
    "schema": (
        "Schema same (A : type) (x : A) : (Id A x x) := (refl x) ; Thm a : (Id Nat 2 2) := (same Nat 2) ;"
        " Thm b : (Id T 0 0) := (same T 0) ; Thm c : (Id Nat 1 2) := (same Nat 1) ;", ["", "", "expected", "is not"]),
    "schema_over_a_family": (
        "Schema use (B(x : Nat) : type) (f(x : Nat) : (B x)) (a : Nat) : (B a) := (f a) ;"
        " Thm a : (Id Nat 1 1) := (use (x. (Id Nat x x)) (x. (refl x)) 1) ;"
        " Thm b : (Id Nat 1 2) := (use (x. (Id Nat x 2)) (x. (refl x)) 1) ;", ["", "", "is not"]),
    "schema_of_a_false_statement": (
        "Schema all (A : type) : A := 0 ; Thm a : T := (all T) ;", ["expected", "no rule"]),
    "schema_proof_uses_one_instance": ("Schema s (x : Nat) : (Id Nat x 0) := (refl 0) ;", ["is not"]),
    "schema_twice": ("Schema s (x : Nat) : Nat := x ; Schema s (x : Nat) : T := tt ;", ["", "already declared"]),
    "axiom_with_parameters": (
        "Axm same (A : type) (x : A) : (Id A x x) ; Thm a : (Id Nat 2 2) := (same Nat 2) ;"
        " Thm b : (Id T 0 0) := (same T 0) ; Thm c : (Id Nat 1 2) := (same Nat 1) ;", ["", "", "expected", "is not"]),
    "axiom_with_parameters_over_a_family": (
        "Axm use (B(x : Nat) : type) (a : Nat) : (B a) ; Thm a : (Id Nat 1 1) := (use (x. (Id Nat x x)) 1) ;", ["", ""]),
    "axiom_with_a_parameter_that_is_not_a_type": ("Axm bad (x : 0) : T ;", ["not a type"]),
    "axiom_with_a_statement_that_is_not_a_type": ("Axm bad (x : Nat) : x ;", ["not a type"]),
    "axiom_with_parameters_twice": ("Axm s (x : Nat) : T ; Axm s (x : Nat) : Nat ;", ["", "already declared"]),
    "axiom_with_parameters_named_as_symbol": ("Axm refl (x : Nat) : T ;", ["already declared"]),
    "inclusion": (
        "Type S Formation S : type ; R : type ; Introduction s : S ; r : R ; (x : S) |- x : R ; End ;"
        " Thm a : R := s ; Thm b : S := r ; Thm c : R := 0 ; Thm d : (Id R r s) := (refl r) ;",
        ["", "", "", "", "", "", "expected S", "expected R", "is not"]),
    "inclusion_after_computing": (
        "Type S Formation S : type ; R : type ; Introduction s : S ; (x : S) |- x : R ; End ;"
        " Const c c : Nat ; Computation c =COMP= 2 : Nat ; End ; Thm a : S := c ;", ["", "", "", "", "", "", "expected S"]),
    "inclusion_not_determined": (
        "Type S Formation S : type ; (n : Nat) |- (R n) : type ; Introduction (n : Nat) (x : S) |- x : (R n) ; End ;",
        ["", "", "does not determine"]),
    "type_without_formation_rule": ("Type B Introduction b : Nat ; End ; Thm t : Nat := b ;", ["no Formation rule", "no rule"]),
    "type_declared_twice": (
        "Type Nat Formation Nat : type ; Introduction 0 : Nat ; other : Nat ; End ; Thm x : Nat := other ;",
        ["Nat is already declared", "no rule"]),
    "type_with_the_constructor_of_another_type": (
        "Type S Formation S : type ; Introduction s : S ; tt : S ; End ; Thm x : S := tt ; Thm y : T := tt ; Thm z : T := s ;",
        ["", "", "", "", "", "expected"]),
    "type_with_the_name_of_a_constant": (
        "Const k k : Nat ; End ; Type k Formation k : type ; End ;", ["", "k is already declared"]),
    "type_with_an_equation_about_an_earlier_symbol": (
        "Const k k : Nat ; End ; Type S Formation S : type ; Computation k =COMP= 0 : Nat ; End ; Thm x : (Id Nat k 0) := (refl 0) ;",
        ["", "", "", ""]),
    "constant": (
        "Const two two : Nat ; Computation two =COMP= 2 : Nat ; End ; Thm t : (Id Nat two 2) := (refl 2) ;", ["", "", ""]),
    "constant_without_computation": ("Const k k : Nat ; End ; Thm t : Nat := k ;", ["", ""]),
    "constant_with_a_rule_about_another_symbol": (
        "Const k k : Nat ; Computation (succ 0) =COMP= 0 : Nat ; End ; Thm t : (Id Nat 1 0) := (refl 0) ;",
        ["", "does not mention", "is not"]),
    "constant_rule_about_another_symbol": ("Const k (n : Nat) |- (succ n) : Nat ; End ;", ["is about succ"]),
    "constant_that_is_a_type": ("Const K K : type ; End ;", ["is a type"]),
    "constant_twice": ("Const k k : Nat ; End ; Const k k : T ; End ;", ["", "already"]),
    "family_written_by_its_name": (
        "Type S (B(x : Nat) : type) Formation (S B) : type ; Introduction (a : Nat) (b : (B a)) |- (mk B a b) : (S B) ; End ;"
        " Thm t : (S (y. (Id Nat y y))) := (mk (z. (Id Nat z z)) 1 (refl 1)) ;"
        " Thm u : (S (y. (Id Nat y 0))) := (mk (z. (Id Nat z 0)) 1 (refl 1)) ;", ["", "", "", "is not"]),
    "only_some_sections": ("Type E Formation E : type ; End ;", [""]),
}
SYNTAX = ["Type Nat Formation Nat : T", "Thm t : Nat = 0 ;", "Type N Introduction 0 =COMP= 0 : N ; End ;",
          "Type S (B(x : Nat) : type) Formation B : type ; End ;", "Const k k =COMP= 0 : Nat ; End ;", "Const k k : Nat ; Computation k : Nat ; End ;", "Const k k : Nat ;",
          "Thm t : Nat := 0 ; Thm t : Nat := 0 ;", "Thm t : Nat := $ ;"]


def check(text):
    with tempfile.TemporaryDirectory() as work:
        path = os.path.join(work, "t.obt")
        with open(path, "w", encoding="ascii") as f:
            f.write(text)
        proc = subprocess.run([sys.executable, os.path.join(REPO_DIR, "tools", "file_commands.py"), "compile", path, "--json"],
                              text=True, capture_output=True, timeout=time_limit.SECONDS)
    return proc.returncode, json.loads(proc.stdout)["blocks"]


class TestChecker(unittest.TestCase):
    def test_types(self):
        rc, blocks = check(theory_files.Files().whole(TYPES))
        self.assertEqual([b for b in blocks if b["problem"]], [])
        self.assertEqual(rc, 0)
        self.assertEqual({b["kind"] for b in blocks}, {"rule", "theorem"})

    def test_the_standard_library(self):
        """Each file of the library is accepted, and none has an axiom or, but for what uses `app` or `apply`, a function that may not end."""
        for name in sorted(os.listdir(STD)):
            with self.subTest(name):
                rc, blocks = check(theory_files.Files().whole(os.path.join(STD, name)))
                self.assertEqual((rc, [b for b in blocks if b["problem"] or b["part"] == "Axiom"]), (0, []))
                ends = subprocess.run([sys.executable, os.path.join(REPO_DIR, "tools", "file_commands.py"), "termination", os.path.join(STD, name), "--json"],
                                      text=True, capture_output=True, timeout=time_limit.SECONDS)
                # [WHY] applying a function that is kept in data is what the termination checker never answers. Only `app`, of Pi, and
                # `apply`, of Fun, do that by themselves; a function that uses them inherits the answer.
                functions = json.loads(ends.stdout)["functions"]
                unknown = {f["function"]: f["reason"] for f in functions if f["answer"] != "terminates"}
                inherited = {"it uses " + g for g in (*unknown, "app", "apply")}
                self.assertEqual([f["function"] for f in functions if f["missing_case"]], [])
                self.assertEqual({f for f, reason in unknown.items() if reason not in inherited}, {"app", "apply"} & unknown.keys())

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

    def test_a_numeral_is_no_machine_number(self):
        """[WHY] Read into the SML type int, of 63 bits in Poly/ML, a long numeral stopped the program with Overflow."""
        for numeral in ("100001", str(2**63), "9" * 40):
            with self.subTest(numeral):
                rc, blocks = check(BASIC + f"Thm big : Nat := {numeral} ;")
                self.assertEqual((rc, len(blocks)), (1, 1))
                self.assertIn(f"expected a numeral up to 100000, found {numeral}", blocks[0]["problem"])
        rc, blocks = check(BASIC + "Thm big : Nat := 2025 ;")
        self.assertEqual((rc, blocks[-1]["problem"]), (0, None))


# decision mktd3/no-repetition: abbreviations of formulas, terms and proofs, seen through by the type checker
ABBREVIATIONS = """
Type prop Formation prop : type ; Elimination (P : prop) |- P : type ; End ;
Type Class Formation Class : type ; End ;
Type In Formation (x : Class) (y : Class) |- (In x y) : prop ; End ;
Type Forall (A : type) (B(x : A) : prop)
  Formation (Forall (x : A) -> (B x)) : prop ;
  Introduction (b(x : A) : (B x)) |- (fn (x : A) => (b x)) : (Forall (x : A) -> (B x)) ;
  Elimination (f : (Forall (x : A) -> (B x))) (a : A) |- (f a) : (B a) ;
End ;
abbrevFm self_in (x : Class) := (In x x) ;
abbrevTerm same (x : Class) : Class := x ;
abbrevPrf keep (x : Class) (h : (self_in x)) : (In x x) := h ;
abbrevPrf idp : (Forall (x : Class) -> (Forall (_ : (self_in x)) -> (In x x))) := (fn (x : Class) => (fn (h : (self_in x)) => h)) ;
Thm use_keep : (Forall (y : Class) -> (Forall (_ : (In y y)) -> (self_in (same y)))) := (fn (y : Class) => (fn (h : (In y y)) => (keep y h))) ;
Thm use_idp : (Forall (y : Class) -> (Forall (_ : (In y y)) -> (In y y))) := (fn (y : Class) => (fn (h : (In y y)) => (idp y h))) ;
abbrevTerm bad_term (x : Class) : (In x x) := x ;
abbrevFm bad_fm (x : Class) := x ;
"""


class TestAbbreviations(unittest.TestCase):
    def test_abbreviations(self):
        rc, blocks = check(ABBREVIATIONS)
        verdicts = {b["block"]: (b["kind"], b["problem"] or "") for b in blocks if b["part"].startswith("abbrev") or b["kind"] == "theorem"}
        self.assertEqual(verdicts["self_in"], ("definition", ""))
        self.assertEqual(verdicts["same"], ("definition", ""))
        for name in ("keep", "idp", "use_keep", "use_idp"):
            self.assertEqual(verdicts[name], ("theorem", ""), name)
        self.assertIn("abbrevPrf", verdicts["bad_term"][1])
        self.assertIn("expected prop", verdicts["bad_fm"][1])
        self.assertEqual(rc, 1)

    def test_a_definition_assumes_nothing(self):
        """No name is defined by itself or twice: otherwise every formula F has a proof, with no rule assumed for it."""
        rules = ABBREVIATIONS[:ABBREVIATIONS.index("abbrevFm self_in")] + "Const F F : prop ; End ;\n"
        liar = ("Thm nope : (Forall (h : L) -> F) := (fn (h : L) => (h h)) ;\nThm bad : F := (nope nope) ;\n")
        for text, first in ((f"abbrevFm L := (Forall (h : L) -> F) ;\n{liar}", "no rule gives a type to L"),
                            (f"Const L L : prop ; End ;\nabbrevFm L := (Forall (h : L) -> F) ;\n{liar}", "L is already declared"),
                            ("abbrevPrf a (x : Class) : F := (a x) ;\n", "a"),
                            ("Thm b : F := b ;\n", "b")):
            rc, blocks = check(rules + text)
            problems = [b["problem"] for b in blocks if b["problem"]]
            self.assertEqual(rc, 1, text)
            self.assertIn(first, problems[0])
            self.assertFalse([b for b in blocks if b["kind"] == "theorem" and not b["problem"]], text)

    def test_type_is_no_name(self):
        """If `type` were a formula, every type would be a proof of it: Nat : type."""
        rules = ABBREVIATIONS[:ABBREVIATIONS.index("abbrevFm self_in")]
        for text in ("abbrevFm type := (Forall (P : prop) -> P) ;\nThm every : type := Class ;\n",
                     "Thm type : prop := (Forall (P : prop) -> P) ;\nThm every : type := Class ;\n",
                     "Const type type : prop ; End ;\nThm every : type := Class ;\n",
                     "Schema type (P : prop) : prop := P ;\nThm every : type := Class ;\n"):
            rc, blocks = check(rules + text)
            self.assertEqual(rc, 1, text)
            self.assertIn("type is no name", [b["problem"] for b in blocks if b["problem"]][0])
            self.assertTrue(blocks[-1]["problem"], text)

    def test_a_rule_uses_declared_symbols(self):
        """The left side of a typing rule names only what is declared above, so a definition, theorem or schema foo below
        does not change what the rule says. (The rules of these texts contradict each other once foo has a type.)"""
        unlike = ("Type G Formation G : type ; Introduction (g foo) : G ; (g bar) : G ; End ;\n"
                  "Const val (x : G) |- (val x) : Nat ; Computation (val (g foo)) =COMP= 0 : Nat ; (val (g bar)) =COMP= 1 : Nat ; End ;\n")
        step = "Thm step : (Id Nat (val (g foo)) (val (g bar))) := (refl (val (g foo))) ;\nThm bad : (Id Nat 0 1) := step ;\n"
        apart = ("Type F Formation F : type ; End ;\n"
                 "Type H Formation (H %s) : type ; (x : T) |- (H x) : type ;\n"
                 "  Computation (H %s) =COMP= F : type ; (x : T) |- (H x) =COMP= T : type ; End ;\n"
                 "Schema s (x : T) : (H x) := tt ;\n")
        bad = "Thm bad : F := (s %s) ;\n"
        family = apart.replace("(H %s) : type", "(x : T) |- (H %s) : type").replace("(H %s) =COMP=", "(x : T) |- (H %s) =COMP=")
        for text in (unlike + "abbrevTerm foo : Nat := 0 ;\nabbrevTerm bar : Nat := 0 ;\n" + step,
                     apart % ("foo", "foo") + "Thm foo : T := tt ;\n" + bad % "foo",
                     apart % ("foo", "foo") + "abbrevPrf foo : T := tt ;\n" + bad % "foo",
                     family % ("(foo x)", "(foo x)") + "Schema foo (x : T) : T := x ;\n" + bad % "(foo tt)"):
            rc, blocks = check(BASIC + text)
            self.assertEqual(rc, 1, text)
            self.assertIn("uses foo, which is not declared above", [b["problem"] for b in blocks if b["problem"]][0], text)
            self.assertTrue(blocks[-1]["problem"], text)

    def test_a_theorem_is_not_proved_twice(self):
        """A name has one statement: abbrevPrf does not replace that of a theorem."""
        rc, blocks = check(BASIC + "Thm a : Nat := 0 ;\nabbrevPrf a : (Id Nat 0 0) := (refl 0) ;\n")
        self.assertEqual(rc, 1)
        self.assertIn("a is already declared", blocks[-1]["problem"])


RUSSELL = """
Type Prop Formation Prop : type ; False : Prop ; Elimination (P : Prop) |- P : type ; End ;
Type Implies (A : Prop) (B : Prop)
  Formation (Implies A B) : Prop ;
  Introduction (b(x : A) : B) |- (assume A (x. (b x))) : (Implies A B) ;
  Elimination (f : (Implies A B)) (a : A) |- (mp f a) : B ;
End ;
Type Class
  Formation Class : type ;
  Elimination (x : Class) (y : Class) |- (In x y) : Prop ;
  Introduction R : Class ;
  Computation (x : Class) |- (In x R) =COMP= (Implies (In x x) False) : Prop ;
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
        # classical is a rule of the logic, not an axiom of set theory
        stated = set(re.findall(r"^Axm (\w+)", self.text, re.M)) - {"classical"}
        self.assertEqual(stated, article)

    def test_ch_is_a_definition(self):
        """CH is a name for a sentence: it unfolds, and no axiom states it."""
        unfolded = "(All (w. (All (p. (Implies (And (isOmega w) (isPower p w))" \
                   " (All (s. (Implies (Subset s p) (Or (Injects s w) (Injects p s))))))))))"
        good = f"Thm ch_unfolds : (Implies CH {unfolded}) := (assume CH (h. h)) ;"
        _, blocks = check(self.text + good)
        self.assertEqual([b["block"] for b in blocks if b["problem"]], [])
        self.assertNotRegex(self.text, r"(?m)^Axm[^;]*\bCH\b")

    def test_unrestricted_comprehension_is_not_a_rule(self):
        """The Russell set would need separation without a set to separate from."""
        bad = "Thm russell : (Ex (b. (All (x. (Iff (In x b) (Not (In x x)))))))" \
              " := (separation (x. (Not (In x x)))) ;"
        _, blocks = check(self.text + bad)
        self.assertEqual([b["block"] for b in blocks if b["problem"]], ["russell"])


class TestRocqAndLean(unittest.TestCase):
    """program/obt/rocq.obt, lean3.obt and lean4.obt: the type theories of three proof assistants, and what tells them apart."""

    # name -> (file, theorem, accepted)
    CASES = {
        "rocq_universe_in_itself": ("rocq", "(U (typ 0)) := (U (typ 0))", False),
        "rocq_universe_in_the_next": ("rocq", "(U (typ 1)) := (U (typ 0))", True),
        "rocq_prop_is_not_small": ("rocq", "(U (typ 0)) := (U prop)", False),
        "rocq_type_in_the_next_universe": ("rocq", "(U (typ 1)) := nat", True),
        "rocq_proposition_two_universes_up": ("rocq", "(U (typ 1)) := False", True),
        "rocq_type_is_no_proposition": ("rocq", "(U prop) := nat", False),
        "rocq_no_way_down": ("rocq", "(Pi (A : (U (typ 1))) -> (U (typ 0))) := (fn (A : (U (typ 1))) => A)", False),
        "rocq_family_over_the_next_universe": (
            "rocq", "(Pi (F : (Pi (A : (U (typ 1))) -> (U prop))) -> (Pi (h : (F nat)) -> (F nat)))"
                    " := (fn (F : (Pi (A : (U (typ 1))) -> (U prop))) => (fn (h : (F nat)) => h))", True),
        "rocq_predicative_typ": ("rocq", "(U (typ 0)) := (Pi (A : (U (typ 0))) -> A)", False),
        "rocq_impredicative_prop": ("rocq", "(U prop) := (Pi (A : (U (typ 0))) -> (Pi (P : (U prop)) -> P))", True),
        "rocq_no_witness_from_ex": (
            "rocq", "(Pi (e : (ex nat (n. (eq nat n n)))) -> nat)"
                    " := (fn (e : (ex nat (n. (eq nat n n)))) => (ex_ind (e. nat) (x. h. x) e))", False),
        "rocq_proofs_are_not_equal_by_computing": (
            "rocq", "(Pi (P : (U prop)) -> (Pi (h : P) -> (Pi (k : P) -> (eq P h k))))"
                    " := (fn (P : (U prop)) => (fn (h : P) => (fn (k : P) => (eq_refl h))))", False),
        "rocq_cast_needs_refl": (
            "rocq", "(Pi (A : (U (typ 0))) -> (Pi (h : (eq (U (typ 0)) A A)) -> (Pi (a : A) -> (eq A (eq_rect (B. e. B) a h) a))))"
                    " := (fn (A : (U (typ 0))) => (fn (h : (eq (U (typ 0)) A A)) => (fn (a : A) => (eq_refl a))))", False),
        "lean3_universe_in_itself": ("lean3", "(Sort 1) := (Sort 1)", False),
        "lean3_universe_in_the_next": ("lean3", "(Sort 2) := (Sort 1)", True),
        "lean3_is_not_cumulative": ("lean3", "(Sort 2) := Nat", False),
        "lean3_predicative_type": ("lean3", "(Sort 1) := (Pi (A : (Sort 1)) -> A)", False),
        "lean3_impredicative_prop": ("lean3", "(Sort 0) := (Pi (A : (Sort 1)) -> (Pi (P : (Sort 0)) -> P))", True),
        "lean3_no_witness_from_exists": (
            "lean3", "(Pi (e : (Nonempty Nat)) -> Nat)"
                    " := (fn (e : (Nonempty Nat)) => (Nonempty_elim (x. x) e))", False),
        "lean3_choice": ("lean3", "(Pi (e : (Nonempty Nat)) -> Nat) := (fn (e : (Nonempty Nat)) => (choice e))", True),
        "lean3_proofs_are_equal": (
            "lean3", "(Pi (P : (Sort 0)) -> (Pi (h : P) -> (Pi (k : P) -> (Eq P h k))))"
                    " := (fn (P : (Sort 0)) => (fn (h : P) => (fn (k : P) => (proof_irrel P h k))))", True),
        "lean3_quotient_computes": (
            "lean3", "(Eq Nat (Quot_lift (n. Nat_zero) (x. y. r. (refl Nat_zero))"
                    " (Quot_mk (x. y. (Eq Nat x y)) (Nat_succ Nat_zero))) Nat_zero) := (refl Nat_zero)", True),
        "lean4_universe_in_itself": ("lean4", "(Sort 1) := (Sort 1)", False),
        "lean4_universe_in_the_next": ("lean4", "(Sort 2) := (Sort 1)", True),
        "lean4_is_not_cumulative": ("lean4", "(Sort 2) := Nat", False),
        "lean4_predicative_type": ("lean4", "(Sort 1) := (Pi (A : (Sort 1)) -> A)", False),
        "lean4_impredicative_prop": ("lean4", "(Sort 0) := (Pi (A : (Sort 1)) -> (Pi (P : (Sort 0)) -> P))", True),
        "lean4_no_witness_from_exists": (
            "lean4", "(Pi (e : (Nonempty Nat)) -> Nat)"
                    " := (fn (e : (Nonempty Nat)) => (Nonempty_elim (x. x) e))", False),
        "lean4_choice": ("lean4", "(Pi (e : (Nonempty Nat)) -> Nat) := (fn (e : (Nonempty Nat)) => (choice e))", True),
        "lean4_proofs_are_equal": (
            "lean4", "(Pi (P : (Sort 0)) -> (Pi (h : P) -> (Pi (k : P) -> (Eq P h k))))"
                    " := (fn (P : (Sort 0)) => (fn (h : P) => (fn (k : P) => (proof_irrel P h k))))", True),
        "lean4_quotient_computes": (
            "lean4", "(Eq Nat (Quot_lift (n. Nat_zero) (x. y. r. (refl Nat_zero))"
                    " (Quot_mk (x. y. (Eq Nat x y)) (Nat_succ Nat_zero))) Nat_zero) := (refl Nat_zero)", True),
        # where LEAN3 and LEAN4 differ
        "lean3_pair_eta": (
            "lean3", "(Pi (A : (Sort 1)) -> (Pi (p : (Prod A A)) -> (Eq (Prod A A) (Prod_mk A A (Prod_rec (q. A) (a. b. a) p) (Prod_rec (q. A) (a. b. b) p)) p)))"
                     " := (fn (A : (Sort 1)) => (fn (p : (Prod A A)) => (refl p)))", False),
        "lean3_quotient_of_a_proposition": (
            "lean3", "(Sort 0)"
                     " := (Quot False (x. y. (Eq False x y)))", True),
        "lean3_recursion_on_acc": (
            "lean3", "(Pi (h : (Acc Nat (x. y. (Eq Nat (Nat_succ x) y)) Nat_zero)) -> Nat)"
                     " := (fn (h : (Acc Nat (x. y. (Eq Nat (Nat_succ x) y)) Nat_zero)) => (Acc_rec (x. Nat) (x. k. i. Nat_zero) h))", True),
        "lean3_acc_rec_computes": (
            "lean3", "(Eq Nat (Acc_rec (x. Nat) (x. k. i. (Nat_succ Nat_zero)) (Acc_intro Nat (x. y. False) Nat_zero (fn (y : Nat) => (fn (r : False) => (False_rec (Acc Nat (x. y. False) y) r))))) (Nat_succ Nat_zero))"
                     " := (refl (Nat_succ Nat_zero))", True),
        "lean3_and_rec_on_a_variable": (
            "lean3", "(Pi (h : (And (Eq Nat Nat_zero Nat_zero) (Eq Nat Nat_zero Nat_zero))) -> (Eq Nat (And_rec Nat (p. q. Nat_zero) h) Nat_zero))"
                     " := (fn (h : (And (Eq Nat Nat_zero Nat_zero) (Eq Nat Nat_zero Nat_zero))) => (refl Nat_zero))", False),
        "lean4_pair_eta": (
            "lean4", "(Pi (A : (Sort 1)) -> (Pi (p : (Prod A A)) -> (Eq (Prod A A) (Prod_mk A A (Prod_fst p) (Prod_snd p)) p)))"
                     " := (fn (A : (Sort 1)) => (fn (p : (Prod A A)) => (refl p)))", True),
        "lean4_quotient_of_a_proposition": (
            "lean4", "(Sort 0)"
                     " := (Quot False (x. y. (Eq False x y)))", False),
        "lean4_recursion_on_acc": (
            "lean4", "(Pi (h : (Acc Nat (x. y. (Eq Nat (Nat_succ x) y)) Nat_zero)) -> Nat)"
                     " := (fn (h : (Acc Nat (x. y. (Eq Nat (Nat_succ x) y)) Nat_zero)) => (Acc_rec (x. Nat) (x. k. i. Nat_zero) h))", False),
        "lean4_and_rec_on_a_variable": (
            "lean4", "(Pi (h : (And (Eq Nat Nat_zero Nat_zero) (Eq Nat Nat_zero Nat_zero))) -> (Eq Nat (And_rec Nat (p. q. Nat_zero) h) Nat_zero))"
                     " := (fn (h : (And (Eq Nat Nat_zero Nat_zero) (Eq Nat Nat_zero Nat_zero))) => (refl Nat_zero))", True),
    }

    def text(self, name):
        with open(os.path.join(REPO_DIR, "program", "obt", name + ".obt"), encoding="ascii") as f:
            return f.read()

    def test_files_are_accepted(self):
        for name in ("rocq", "lean3", "lean4"):
            with self.subTest(name):
                _, blocks = check(self.text(name))
                self.assertEqual([(b["block"], b["problem"]) for b in blocks if b["problem"]], [])
                self.assertIn("one_plus_one", [b["block"] for b in blocks])

    def test_cases(self):
        for name in ("rocq", "lean3", "lean4"):
            cases = {k: (text, accepted) for k, (file, text, accepted) in self.CASES.items() if file == name}
            _, blocks = check(self.text(name) + "\n".join(f"Thm {k} : {text} ;" for k, (text, _) in cases.items()))
            problems = {b["block"]: b["problem"] for b in blocks}
            for k, (_, accepted) in cases.items():
                with self.subTest(k):
                    self.assertEqual(problems[k] is None, accepted, problems[k])

    def test_lean3_and_lean4_differ_only_where_they_say(self):
        """Each file is complete in itself; a rule that both have is written in the same way in both."""
        def blocks(name):
            text = re.sub(r"(?m)^[ \t]*#.*\n", "", self.text(name))
            return {b.split()[1]: b.strip() for b in re.split(r"\n\s*\n", text) if b.split() and b.split()[0] in ("Type", "Const", "Axm")}
        three, four = blocks("lean3"), blocks("lean4")
        differ = {name for name in three.keys() | four.keys() if three.get(name) != four.get(name)}
        self.assertEqual(differ, {"And", "Prod", "Prod_rec", "Subtype", "Subtype_val", "Subtype_property", "Acc_rec", "Quot"})

    def test_the_rules_are_those_of_the_article(self):
        """Every symbol that a rule of the file introduces is in the article on the rules."""
        for name in ("rocq", "lean3", "lean4", "hott", "dihott", "antt", "hiobtt", "cuagda", "simplextt",
                     "isabelle",
                     "metamath"):
            source = re.sub(r"\d$", "", name)      # LEAN3 and LEAN4 have one source, lean_rules.tex
            with open(os.path.join(REPO_DIR, "docs", "reference", "rules", source + "_rules.tex"), encoding="utf-8") as f:
                article = f.read().replace("\\_", "_")
            declared = re.findall(r"^Type (\w+)", self.text(name), re.M)
            for symbol in declared:
                with self.subTest(f"{name}: {symbol}"):
                    self.assertIn(f"\\code{{{symbol}}}", article)
            with self.subTest(f"{name}: names of the rules"):
                self.assertIn(r"\rulenames{" + re.sub(r"\d$", r"\\leanversion", name) + "}", article)

    def test_the_names_of_the_rules_in_the_articles(self):
        """tools/rule_names_tex.ML names each rule of a type once, by its place."""
        subprocess.run(["poly", "-q", "--error-exit", "--use", "../tools/rule_names_tex.ML"], cwd=os.path.join(REPO_DIR, "program"),
                       stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, check=True, timeout=100)
        folder = os.path.join(REPO_DIR, "docs", "reference", "rules", "rule_names")
        for file in sorted(os.listdir(folder)):
            with self.subTest(file), open(os.path.join(folder, file), encoding="utf-8") as f:
                lines = f.read().splitlines()
                names = [re.match(r"\\rulename\{((?:\\_|\w)+\.(?:form|intro|elim|comp|uniq)(?:\.\d+)?)\}\{.", line)[1] for line in lines]
                self.assertTrue(names)
                self.assertEqual(len(names), len(set(names)))
        with open(os.path.join(folder, "hott.tex"), encoding="utf-8") as f:
            hott = f.read()
        for line in (r"\rulename{Sum.intro.1}{(inl A B a) : (Sum A B)}", r"\rulename{Sum.elim}{(ind\_Sum C c d e) : (C e)}",
                     r"\rulename{Sum.comp.2}{(ind\_Sum C c d (inr A B b)) =COMP= (d b)}"):
            self.assertIn(line + "\n", hott)


class CasesAfterText:
    """CASES is checked after `text`, the text of a theory file: name -> (type and term, is it accepted)."""

    def test_cases(self):
        _, blocks = check(self.text + "\n".join(f"Thm {k} : {text} ;" for k, (text, _) in self.CASES.items()))
        problems = {b["block"]: b["problem"] for b in blocks}
        for k, (_, accepted) in self.CASES.items():
            with self.subTest(k):
                self.assertEqual(problems[k] is None, accepted, problems[k])


class TestHoTT(CasesAfterText, unittest.TestCase):
    """program/obt/hott.obt: univalence is its only axiom, and function extensionality is proved from it."""

    PATH = "(Pi (A : (U 0)) -> (Pi (a : A) -> (Pi (p : (Id A a a)) -> (Id (Id A a a) p (refl a)))))"
    CASES = {
        "universe_in_itself": ("(U 0) := (U 0)", False),
        "universe_in_the_next": ("(U 1) := (U 0)", True),
        "type_in_the_next_universe": ("(U 1) := Nat", True),
        "no_way_down": ("(Pi (A : (U 1)) -> (U 0)) := (fn (A : (U 1)) => A)", False),
        "predicative": ("(U 0) := (Pi (A : (U 0)) -> A)", False),
        # a loop is not eliminated by path induction: this would contradict univalence
        "loops_are_not_trivial": (PATH + " := (fn (A : (U 0)) => (fn (a : A) => (fn (p : (Id A a a)) =>"
                                  " (ind_Id (x. y. q. (Id (Id A x x) q (refl x))) (x. (refl (refl x))) p))))", False),
        "equal_values_do_not_compute_to_equal_functions": (
            "(Pi (f : (Pi (n : Nat) -> Nat)) -> (Pi (g : (Pi (n : Nat) -> Nat)) ->"
            " (Pi (h : (Pi (n : Nat) -> (Id Nat (f n) (g n)))) -> (Id (Pi (n : Nat) -> Nat) f g))))"
            " := (fn (f : (Pi (n : Nat) -> Nat)) => (fn (g : (Pi (n : Nat) -> Nat)) =>"
            " (fn (h : (Pi (n : Nat) -> (Id Nat (f n) (g n)))) => (refl f))))", False),
        "pairs_are_not_unique_by_computing": (
            "(Pi (p : (Sigma (x : Nat) * Nat)) -> (Id (Sigma (x : Nat) * Nat)"
            " (pair (x. Nat) (fst Nat (x. Nat) p) (snd Nat (x. Nat) p)) p))"
            " := (fn (p : (Sigma (x : Nat) * Nat)) => (refl p))", False),
    }

    @classmethod
    def setUpClass(cls):
        with open(os.path.join(REPO_DIR, "program", "obt", "hott.obt"), encoding="ascii") as f:
            cls.text = f.read()

    def test_the_file_is_accepted_and_univalence_is_its_axiom(self):
        _, blocks = check(self.text)
        self.assertEqual([(b["block"], b["problem"]) for b in blocks if b["problem"]], [])
        self.assertIn(("funext", "theorem"), [(b["block"], b["kind"]) for b in blocks])
        self.assertEqual(re.findall(r"^Axm (\w+)", self.text, re.M), ["univalence"])

    def test_funext_needs_univalence(self):
        """Without the axiom the same proof is refused."""
        i = self.text.index("Axm univalence")
        _, blocks = check(self.text[:i] + self.text[self.text.index("# ==== function extensionality"):])
        refused = [b["block"] for b in blocks if b["problem"]]
        self.assertEqual(refused, ["post_equiv", "functions_to_contractible", "funext"])


class TestDIHoTT(unittest.TestCase):
    """program/obt/dihott.obt: HoTT with a directed interval; excluded middle contradicts it."""

    # A graph is no category: "from every x there is exactly one edge", assumed of all graphs, fails for one point without edges.
    ONE_EDGE_FROM_EVERY_POINT = """
Axm one_edge (A : (U 0)) (E : (Pi (x : A) -> (Pi (y : A) -> (U 0)))) (x : A) : (isContr (Sigma (y : A) * ((E x) y))) ;
Thm absurd : Empty
  := (ind_Sigma (z. Empty) (y. e. e)
       (center (Sigma (y : Unit) * Empty) (one_edge Unit (fn (x : Unit) => (fn (y : Unit) => Empty)) star))) ;
"""

    @classmethod
    def setUpClass(cls):
        def read(name):
            with open(os.path.join(REPO_DIR, "program", "obt", name), encoding="ascii") as f:
                return f.read()
        cls.own = read("dihott.obt")
        cls.text = read("hott.obt") + cls.own.replace('use "hott.obt";', "")

    def problems(self, text):
        return {b["block"]: b["problem"] for b in check(text)[1] if b["problem"]}

    def test_the_file_is_accepted_with_these_axioms(self):
        self.assertEqual(self.problems(self.text), {})
        self.assertEqual(re.findall(r"^Axm (\w+)", self.own, re.M),
                         ["leq_isProp", "leq_refl", "leq_trans", "leq_antisym", "leq_first", "leq_last", "ends_differ",
                          "leq_total", "nat_discrete"])

    def test_no_excluded_middle_needs_a_discrete_type(self):
        """Without nat_discrete the interval could be a type with two points, and the proof is refused."""
        self.assertEqual(set(self.problems(self.text.replace("Axm nat_discrete : (isDiscrete Nat) ;", ""))), {"no_excluded_middle"})

    def test_one_edge_from_every_point_is_absurd(self):
        self.assertEqual(self.problems(self.text + self.ONE_EDGE_FROM_EVERY_POINT), {})


class TestAnTT(CasesAfterText, unittest.TestCase):
    """program/obt/antt.obt: paths are lines, and neither function extensionality nor ua needs an axiom."""

    CASES = {
        "universe_in_itself": ("(U 0) := (U 0)", False),
        "universes_are_not_cumulative": ("(U 1) := Nat", False),
        "predicative": ("(U 0) := (Pi (A : (U 0)) -> A)", False),
        "the_interval_is_no_small_type": ("(U 0) := I", False),
        "an_extent_is_no_small_type": ("(U 0) := (Sub Nat top (p. zero))", False),
        "the_ends_of_a_line_count": ("(Path (i. Nat) zero (suc zero)) := (line (i. zero))", False),
        "the_ends_are_not_equal": ("(Holds (eq i0 i1)) := tt", False),
        "the_loop_is_not_constant": ("(Path (i. (Path (i. Circle) base base)) (line (i. (loop i))) (line (i. base)))"
                                     " := (line (j. (line (i. (loop i)))))", False),
        # coe along a data type computes, along a type in general it does not
        "coe_at_nat": ("(Path (i. Nat) (coe (z. Nat) i0 i1 zero) zero) := (line (i. zero))", True),
        "coe_is_not_the_identity": ("(Pi (A : (U 0)) -> (Pi (a : A) -> (Path (i. A) (coe (z. A) i0 i1 a) a)))"
                                    " := (fn (A : (U 0)) => (fn (a : A) => (line (i. a))))", False),
        # a composition starts in an element that agrees with the tubes
        "open_box": ("Nat := (hcom Nat i0 i1 top (z. p. zero) (in_s top zero))", True),
        "a_composition_over_no_distance_is_its_start": ("(Path (i. Nat) (hcom Nat i0 i0 (eq i0 i1) (z. p. zero) (in_s (eq i0 i1) zero)) zero)"
                                                        " := (line (i. zero))", True),
        "box_that_does_not_close": ("Nat := (hcom Nat i0 i1 top (z. p. zero) (in_s top (suc zero)))", False),
        "cases_that_agree": ("Nat := (split Nat top top (p. zero) (q. (in_s top zero)) tt)", True),
        "cases_that_do_not_agree": ("Nat := (split Nat top top (p. zero) (q. (in_s top (suc zero))) tt)", False),
        "transport_along_ua": ("(Pi (e : (Equiv Nat Nat)) -> (Path (i. Nat) ((transport 1 0 (U 0) (X. X) Nat Nat (ua 0 Nat Nat e)) zero)"
                               " ((fun Nat Nat e) zero))) := (fn (e : (Equiv Nat Nat)) => (line (i. ((fun Nat Nat e) zero))))", True),
    }

    @classmethod
    def setUpClass(cls):
        with open(os.path.join(REPO_DIR, "program", "obt", "antt.obt"), encoding="ascii") as f:
            cls.text = f.read()

    def test_the_file_is_accepted_and_has_no_axiom(self):
        _, blocks = check(self.text)
        self.assertEqual([(b["block"], b["problem"]) for b in blocks if b["problem"]], [])
        kinds = {b["block"]: b["kind"] for b in blocks}
        self.assertEqual([kinds.get("funext"), kinds.get("ua_beta")], ["theorem", "theorem"])
        self.assertEqual(re.findall(r"^Axm (\w+)", self.text, re.M), [])


class TestHiObTT(CasesAfterText, unittest.TestCase):
    """program/obt/hiobtt.obt: equality computes by the form of the type; path induction and ua are no axioms."""

    CASES = {
        "universe_in_itself": ("(U 0) := (U 0)", False),
        "universes_are_not_cumulative": ("(U 1) := Nat", False),
        "predicative": ("(U 0) := (Pi (A : (U 0)) -> A)", False),
        "different_numbers": ("(Id Nat zero (suc zero)) := (refl Nat zero)", False),
        "equality_of_pairs_is_a_pair": (
            "(Id (Sigma (x : Nat) * Nat) (pair (x. Nat) zero zero) (pair (x. Nat) zero zero))"
            " := (pair (e. (Id Nat zero zero)) (refl Nat zero) (refl Nat zero))", True),
        "pairs_with_different_second_parts": (
            "(Id (Sigma (x : Nat) * Nat) (pair (x. Nat) zero zero) (pair (x. Nat) zero (suc zero)))"
            " := (pair (e. (Id Nat zero (suc zero))) (refl Nat zero) (refl Nat zero))", False),
        "equality_of_functions_is_a_function": (
            "(Id (Pi (x : Nat) -> Nat) (fn (x : Nat) => (suc x)) (fn (x : Nat) => (suc x)))"
            " := (fn (d : (Eqs Nat)) => (suc_eq (end0 d) (end1 d) (between d)))", True),
        "different_functions": (
            "(Id (Pi (x : Nat) -> Nat) (fn (x : Nat) => x) (fn (x : Nat) => (suc x))) := (fn (d : (Eqs Nat)) => (between d))", False),
        "ap_of_the_successor": (
            "(Id (Id Nat (suc zero) (suc zero)) (ap Nat (x. Nat) (x. (suc x)) (eq Nat zero zero (refl Nat zero))) (refl Nat (suc zero)))"
            " := (refl (Id Nat (suc zero) (suc zero)) (refl Nat (suc zero)))", True),
        # refl at a universe computes to refl_type, and a family, a function and an equality take it to refl as well
        "ap_type_at_a_universe": (
            "(Pi (A : (Pi (x : (U 0)) -> (U 0))) -> (Id (Id (U 0) (A Nat) (A Nat)) (ap_type (U 0) (x. (A x)) (cube (refl_type (U 0)) Nat Nat (refl_type Nat))) (refl_type (A Nat))))"
            " := (fn (A : (Pi (x : (U 0)) -> (U 0))) => (refl (Id (U 0) (A Nat) (A Nat)) (refl_type (A Nat))))", True),
        "ap_at_a_universe": (
            "(Pi (A : (Pi (x : (U 0)) -> (U 0))) -> (Pi (f : (Pi (x : (U 0)) -> (A x))) -> (Id (Id (A Nat) (f Nat) (f Nat)) (ap (U 0) (x. (A x)) (x. (f x)) (cube (refl_type (U 0)) Nat Nat (refl_type Nat))) (refl (A Nat) (f Nat)))))"
            " := (fn (A : (Pi (x : (U 0)) -> (U 0))) => (fn (f : (Pi (x : (U 0)) -> (A x))) => (refl (Id (A Nat) (f Nat) (f Nat)) (refl (A Nat) (f Nat)))))", True),
        "ap_Id_at_a_universe": (
            "(Id (Id (U 1) (Id (U 0) Nat Nat) (Id (U 0) Nat Nat)) (ap_Id (refl_type (U 0)) (cube (refl_type (U 0)) Nat Nat (refl_type Nat)) (cube (refl_type (U 0)) Nat Nat (refl_type Nat))) (refl_type (Id (U 0) Nat Nat)))"
            " := (refl (Id (U 1) (Id (U 0) Nat Nat) (Id (U 0) Nat Nat)) (refl_type (Id (U 0) Nat Nat)))", True),
        # transport along refl computes at the numbers, along a type in general it does not
        "transport_at_nat": ("(Id Nat (trr (refl_type Nat) (suc zero)) (suc zero)) := (refl Nat (suc zero))", True),
        "transport_is_not_the_identity": (
            "(Pi (A : (U 0)) -> (Pi (a : A) -> (Id A (trr (refl_type A) a) a))) := (fn (A : (U 0)) => (fn (a : A) => (refl A a)))", False),
        "a_lift_goes_from_the_element": (
            "(Pi (A : (U 0)) -> (Pi (a : A) -> (Id A a (trr (refl_type A) a))))"
            " := (fn (A : (U 0)) => (fn (a : A) => (liftr (refl_type A) a)))", True),
        "transport_along_ua": (
            "(Pi (f : (Pi (x : Nat) -> Nat)) -> (Pi (e : (isEquiv 0 Nat Nat f)) -> (Id Nat (trr (ua 0 Nat Nat f e) zero) (f zero))))"
            " := (fn (f : (Pi (x : Nat) -> Nat)) => (fn (e : (isEquiv 0 Nat Nat f)) => (refl Nat (f zero))))", True),
        "ua_needs_an_equivalence": (
            "(Pi (f : (Pi (x : Nat) -> Nat)) -> (Id (U 0) Nat Nat)) := (fn (f : (Pi (x : Nat) -> Nat)) => (ua 0 Nat Nat f f))", False),
    }

    @classmethod
    def setUpClass(cls):
        with open(os.path.join(REPO_DIR, "program", "obt", "hiobtt.obt"), encoding="ascii") as f:
            cls.text = f.read()

    def test_the_file_is_accepted_and_has_no_axiom(self):
        _, blocks = check(self.text)
        self.assertEqual([(b["block"], b["problem"]) for b in blocks if b["problem"]], [])
        kinds = {b["block"]: b["kind"] for b in blocks}
        self.assertEqual([kinds.get("funext"), kinds.get("J_refl"), kinds.get("ua_beta")], ["theorem"] * 3)
        self.assertEqual(re.findall(r"^Axm (\w+)", self.text, re.M), [])


class TestCuAgda(CasesAfterText, unittest.TestCase):
    """program/obt/cuagda.obt: paths are lines, transp and hcomp compute, and ua comes from Glue types."""

    CASES = {
        "universe_in_itself": ("(Set 0) := (Set 0)", False),
        "universes_are_not_cumulative": ("(Set 1) := Nat", False),
        "predicative": ("(Set 0) := (Pi (A : (Set 0)) -> A)", False),
        "the_interval_is_no_small_type": ("(Set 0) := I", False),
        "a_partial_type_is_no_small_type": ("(Set 0) := (Sub Nat i1 (o. zero))", False),
        "the_ends_of_a_line_count": ("(Path Nat zero (suc zero)) := (line (i. zero))", False),
        "zero_is_not_one": ("(IsOne i0) := itIsOne", False),
        "de_morgan": ("(IsOne (neg (meet i0 i1))) := itIsOne", True),
        "a_point_and_its_reversal": ("(Path S1 base base) := (line (i. (loop (meet i (neg i)))))", True),
        "the_loop_is_not_constant": ("(Path (Path S1 base base) (line (i. (loop i))) (line (i. base)))"
                                     " := (line (j. (line (i. (loop i)))))", False),
        # transport along a data type computes, along a type in general it does not
        "transport_at_nat": ("(Path Nat (transport_line (i. Nat) (suc zero)) (suc zero)) := (line (i. (suc zero)))", True),
        "transport_is_not_the_identity": (
            "(Pi (A : (Set 0)) -> (Pi (a : A) -> (Path A (transport_line (i. A) a) a)))"
            " := (fn (A : (Set 0)) => (fn (a : A) => (line (i. a))))", False),
        "transp_on_i1_is_the_identity": (
            "(Pi (A : (Set 0)) -> (Pi (a : A) -> (Path A (to_end (i. A) i1 a) a)))"
            " := (fn (A : (Set 0)) => (fn (a : A) => (line (i. a))))", True),
        # an open box starts in an element that agrees with its sides
        "open_box": ("(Path Nat (hcomp Nat i1 (i. o. zero) (inS i1 zero)) zero) := (line (i. zero))", True),
        "box_that_does_not_close": ("Nat := (hcomp Nat i1 (i. o. zero) (inS i1 (suc zero)))", False),
        "nothing_to_agree_with": ("Nat := (hcomp Nat i0 (i. o. zero) (in_empty (o. zero) (suc zero)))", True),
        "a_line_that_is_not_constant": (
            "(Pi (p : (Path (Set 0) Nat S1)) -> S1)"
            " := (fn (p : (Path (Set 0) Nat S1)) => (transp (i. (at (i. (Set 0)) Nat S1 p i)) i1 (const_i0 (i. (at (i. (Set 0)) Nat S1 p i))) zero))", False),
        "transport_along_ua": (
            "(Pi (e : (Equiv Nat Nat)) -> (Path Nat ((transport 0 Nat Nat (ua 0 Nat Nat e)) zero) ((fun Nat Nat e) zero)))"
            " := (fn (e : (Equiv Nat Nat)) => (line (i. ((fun Nat Nat e) zero))))", True),
    }

    @classmethod
    def setUpClass(cls):
        with open(os.path.join(REPO_DIR, "program", "obt", "cuagda.obt"), encoding="ascii") as f:
            cls.text = f.read()

    def test_the_file_is_accepted_and_has_no_axiom(self):
        _, blocks = check(self.text)
        self.assertEqual([(b["block"], b["problem"]) for b in blocks if b["problem"]], [])
        kinds = {b["block"]: b["kind"] for b in blocks}
        self.assertEqual([kinds.get("funExt"), kinds.get("J_refl"), kinds.get("ua_beta")], ["theorem"] * 3)
        self.assertEqual(re.findall(r"^Axm (\w+)", self.text, re.M), [])


class TestIsabelle(unittest.TestCase):
    """program/obt/isabelle.obt: Pure and HOL have different types, and what is an axiom and what is a theorem."""

    REP_ABS = "ind nat (fn (n : nat) => (Rep_Nat n)) (fn (i : ind) => (Abs_Nat i)) Nat_set"
    CASES = {
        "types_in_themselves": ("(Typ hol) := (Typ hol)", False),
        "prop_is_a_type_of_pure": ("(Typ top) := prop", True),
        "prop_is_no_type_of_hol": ("(Typ hol) := prop", False),
        "functions_between_types_of_hol": ("(Typ hol) := (fun bool nat)", True),
        "functions_into_prop_are_not_in_hol": ("(Typ hol) := (fun bool prop)", False),
        "pure_equality_of_propositions": ("prop := (Pure_eq (Trueprop True) (Trueprop True))", True),
        "hol_equality_of_propositions": ("bool := (eq (Trueprop True) (Trueprop True))", False),
        "a_formula_is_no_proposition": ("True := TrueI", False),
        "no_self_application": ("(fun bool bool) := (fn (x : bool) => (Not (x x)))", False),
        "no_quantifier_over_types": ("prop := (Pure_all (fn (a : (Typ hol)) => (Trueprop True)))", False),
        "a_formula_equal_to_true_by_computing": ("(Trueprop (eq True (Not False))) := (refl bool True)", False),
        "beta": ("(Pure_eq ((fn (x : nat) => (Suc x)) Zero_nat) (Suc Zero_nat)) := (reflexive (Suc Zero_nat))", True),
        "an_individual_is_no_number": ("nat := Zero_Rep", False),
        "type_definition_without_an_element": (f"(Trueprop (type_definition {REP_ABS})) := typedef_nat", False),
    }

    @classmethod
    def setUpClass(cls):
        with open(os.path.join(REPO_DIR, "program", "obt", "isabelle.obt"), encoding="ascii") as f:
            cls.text = f.read()

    def problems(self, text):
        _, blocks = check(text)
        return {b["block"]: b["problem"] for b in blocks if b["problem"]}

    def test_the_file_is_accepted_and_iffI_is_a_theorem(self):
        _, blocks = check(self.text)
        self.assertEqual([(b["block"], b["problem"]) for b in blocks if b["problem"]], [])
        kinds = {b["block"]: b["kind"] for b in blocks}
        for name in ("iffI", "excluded_middle", "triv_forall_equality", "nat_induct", "Suc_not_Zero"):
            self.assertEqual(kinds.get(name), "theorem", name)

    def test_what_needs_an_axiom(self):
        """Without the axiom the theorem is refused, so the axiom is what proves it."""
        for axiom, theorem in (("True_or_False", "iffI"), ("someI", "someI_ex"), ("typedef_nat", "type_definition_nat"),
                               ("Suc_Rep_not_Zero_Rep", "Suc_not_Zero")):
            with self.subTest(axiom):
                without, removed = re.subn(rf"(?ms)^Axm {axiom}\b.*?;\n", "", self.text)
                self.assertEqual(removed, 1)
                self.assertIn(theorem, self.problems(without))

    def test_cases(self):
        problems = self.problems(self.text + "\n".join(f"Thm {k} : {text} ;" for k, (text, _) in self.CASES.items()))
        for k, (_, accepted) in self.CASES.items():
            with self.subTest(k):
                self.assertEqual(k not in problems, accepted, problems.get(k))

    def test_the_axioms_are_those_of_the_article(self):
        with open(os.path.join(REPO_DIR, "docs", "reference", "rules", "isabelle_rules.tex"), encoding="utf-8") as f:
            article = f.read().replace("\\_", "_")
        for axiom in re.findall(r"^Axm (\w+)", self.text, re.M):
            with self.subTest(axiom):
                self.assertIn(f"\\ab{{{axiom}}}", article)


class TestMetamath(unittest.TestCase):
    """program/obt/metamath.obt: nothing binds a variable, and $d is a premise that has to be proved."""

    CASES = {
        "a_variable_is_not_disjoint_from_itself": ("(x : Setvar) : (Disjoint x x)", "(sym x)", False),
        "two_variables_need_a_condition": ("(x : Setvar) (y : Setvar) : (Disjoint (cv x) y)", "(sym (d_cv y))", False),
        "two_variables_with_a_condition": ("(x : Setvar) (y : Setvar) (d : (Disjoint y x)) : (Disjoint (cv x) y)",
                                           "(sym (d_cv d))", True),
        "a_condition_goes_through_formulas": (
            "(ph : Wff) (x : Setvar) (d : (Disjoint x ph)) : (Disjoint x (wi ph ph))", "(d_wi d d)", True),
        # x occurs in A. x ph, so it is not disjoint from it, although it is not free in it
        "a_quantified_variable_counts": (
            "(ph : Wff) (x : Setvar) (d : (Disjoint x ph)) : (Disjoint x (wal ph x))", "(d_wal d d)", False),
        "ax_5_with_its_condition": (
            "(ph : Wff) (x : Setvar) (d : (Disjoint ph x)) : (Proof (wi ph (wal ph x)))", "(ax_5 ph x d)", True),
        "ax_5_for_another_formula": (
            "(ph : Wff) (x : Setvar) (d : (Disjoint ph x)) : (Proof (wi (weq x x) (wal (weq x x) x)))",
            "(ax_5 (weq x x) x d)", False),
        "the_name_of_a_quantified_variable_counts": (
            "(x : Setvar) (y : Setvar) (h : (Proof (wal (weq x x) x))) : (Proof (wal (weq y y) y))", "h", False),
        "a_formula_is_no_class": ("(ph : Wff) : Class", "ph", False),
        "a_definition_does_not_unfold": (
            "(ph : Wff) (ps : Wff) (h : (Proof (wo ph ps))) : (Proof (wi (wn ph) ps))", "h", False),
        "a_dummy_variable": (
            "(ph : Wff) (h : (Proof ph)) : (Proof ph)", "(dummy setvar (also ph none) (y. a. h))", True),
        "a_dummy_variable_stays_inside": (
            "(x : Setvar) (y : Setvar) : (Disjoint x y)", "(dummy setvar (also x none) (z. a. (apart_first a)))", False),
        "substitution_under_a_quantifier": (
            "(x : Setvar) : (Proof (wi (wal (weq x x) x) (wal (weq x x) x)))", "(id (wal (weq x x) x))", True),
    }

    @classmethod
    def setUpClass(cls):
        with open(os.path.join(REPO_DIR, "program", "obt", "metamath.obt"), encoding="ascii") as f:
            cls.text = f.read()

    def test_the_file_is_accepted(self):
        _, blocks = check(self.text)
        self.assertEqual([(b["block"], b["problem"]) for b in blocks if b["problem"]], [])
        kinds = {b["block"]: b["kind"] for b in blocks}
        self.assertEqual([kinds.get("id"), kinds.get("alrimiv"), kinds.get("equid")], ["theorem"] * 3)

    def test_the_axioms_are_those_of_the_article(self):
        with open(os.path.join(REPO_DIR, "docs", "reference", "rules", "metamath_rules.tex"), encoding="utf-8") as f:
            section = f.read().split("\\section{The axioms}")[1].split("\\section{Theorems}")[0]
        article = {n.replace("\\_", "_") for n in re.findall(r"^\\code\{([^}]*)\} & ", section, re.M)}
        self.assertEqual(set(re.findall(r"^Axm (\w+)", self.text, re.M)), article)

    def test_every_constructor_has_its_rule_of_disjointness(self):
        constructors = re.findall(r"^Const (c\w+|w\w+) ", self.text, re.M)
        self.assertIn("wal", constructors)
        self.assertEqual(set(re.findall(r"^Const d_(\w+) ", self.text, re.M)), set(constructors))

    def test_cases(self):
        _, blocks = check(self.text + "\n".join(f"Schema {k} {statement} := {proof} ;"
                                                for k, (statement, proof, _) in self.CASES.items()))
        problems = {b["block"]: b["problem"] for b in blocks}
        for k, (_, _, accepted) in self.CASES.items():
            with self.subTest(k):
                self.assertEqual(problems[k] is None, accepted, problems[k])


class TestForallAndPi(unittest.TestCase):
    """mktd3_types.obt: Forall for a family of propositions, Pi for a family of types."""

    # name -> (theorem, accepted)
    CASES = {
        "forall_is_a_proposition": ("prop := (Forall (P : prop) -> P)", True),
        "pi_is_not_a_proposition": ("prop := (Pi (P : prop) -> P)", False),
        "forall_needs_propositions": ("prop := (Forall (x : Class) -> Class)", False),
        "and_of_propositions": ("(Pi (P : prop) -> prop) := (fn (P : prop) => (And (h : P) * P))", True),
        "sigma_is_not_a_proposition": ("(Pi (P : prop) -> prop) := (fn (P : prop) => (Sigma (h : P) * P))", False),
        "and_needs_propositions": ("prop := (And (x : Class) * (Forall (P : prop) -> P))", False),
        "exists_is_a_proposition": ("prop := (Exists (x : Class) * (Forall (P : prop) -> P))", True),
        "exists_from_a_witness": (
            "(Forall (Q : (Pi (x : Class) -> prop)) -> (Forall (a : Class) -> (Forall (h : (Q a)) -> (Exists (x : Class) * (Q x)))))"
            " := (fn (Q : (Pi (x : Class) -> prop)) => (fn (a : Class) => (fn (h : (Q a)) =>"
            " (fn (C : prop) => (fn (k : (Forall (x : Class) -> (Forall (h : (Q x)) -> C))) => (k a h))))))", True),
        "exists_by_its_introduction": (
            "(Forall (Q : (Pi (x : Class) -> prop)) -> (Forall (a : Class) -> (Forall (h : (Q a)) -> (Exists (x : Class) * (Q x)))))"
            " := (fn (Q : (Pi (x : Class) -> prop)) => (fn (a : Class) => (fn (h : (Q a)) => (exists_intro (x. (Q x)) a h))))", True),
        "exists_by_its_elimination": (
            "(Forall (Q : (Pi (x : Class) -> prop)) -> (Forall (e : (Exists (x : Class) * (Q x))) -> (Exists (y : Class) * (Q y))))"
            " := (fn (Q : (Pi (x : Class) -> prop)) => (fn (e : (Exists (x : Class) * (Q x))) =>"
            " (exists_elim (x. h. (exists_intro (y. (Q y)) x h)) e)))", True),
        "exists_elim_gives_no_witness": (
            "(Pi (e : (Exists (x : Class) * (Forall (P : prop) -> P))) -> Class)"
            " := (fn (e : (Exists (x : Class) * (Forall (P : prop) -> P))) => (exists_elim (x. h. x) e))", False),
        "sigma_uniqueness": (
            "(Forall (p : (Sigma (x : Class) * Class)) -> (Id (Sigma (x : Class) * Class) (pair (x. Class) (fst p) (snd p)) p))"
            " := (fn (p : (Sigma (x : Class) * Class)) => (refl p))", True),
        "exists_uniqueness": (
            "(Forall (Q : (Pi (x : Class) -> prop)) -> (Forall (e : (Exists (x : Class) * (Q x))) ->"
            " (Id (Exists (x : Class) * (Q x)) (exists_elim (x. h. (exists_intro (y. (Q y)) x h)) e) e)))"
            " := (fn (Q : (Pi (x : Class) -> prop)) => (fn (e : (Exists (x : Class) * (Q x))) => (refl e)))", True),
        "exists_gives_no_witness": (
            "(Pi (e : (Exists (x : Class) * (Forall (P : prop) -> P))) -> Class)"
            " := (fn (e : (Exists (x : Class) * (Forall (P : prop) -> P))) => (fst e))", False),
        "large_type_in_itself": ("(LargeType 0) := (LargeType 0)", False),
        "large_type_in_the_next": ("(LargeType 1) := (LargeType 0)", True),
        "large_types_are_not_cumulative": ("(LargeType 2) := Class", False),
        "small_type_in_itself": ("(SmallType 0) := (SmallType 0)", False),
        "small_type_is_large": ("(LargeType 0) := (SmallType 3)", True),
        "class_is_not_small": ("(SmallType 0) := Class", False),
        "class_is_not_of_level_0": ("(LargeType 0) := Class", False),
        "class_is_of_level_1": ("(LargeType 1) := Class", True),
        "a_large_type_is_not_small": ("(Pi (A : (LargeType 0)) -> (SmallType 0)) := (fn (A : (LargeType 0)) => A)", False),
        "a_small_type_is_a_large_one": ("(Pi (A : (SmallType 0)) -> (LargeType 0)) := (fn (A : (SmallType 0)) => A)", True),
        "a_proposition_is_a_small_type": ("(Pi (P : prop) -> (SmallType 0)) := (fn (P : prop) => P)", True),
        "a_small_type_is_not_a_proposition": ("(Pi (A : (SmallType 0)) -> prop) := (fn (A : (SmallType 0)) => A)", False),
        "lists_of_numbers_are_small": ("(SmallType 0) := (Pi (x : Nat) -> (Sum (List Nat) (Tree prop)))", True),
        "all_types_of_one_level": ("(LargeType 0) := (Pi (A : (LargeType 0)) -> A)", False),
        "all_types_of_one_level_are_in_the_next": ("(LargeType 1) := (Pi (A : (LargeType 0)) -> A)", True),
        "all_propositions_about_types": ("prop := (Forall (A : (LargeType 3)) -> (Forall (x : A) -> (Id A x x)))", True),
        "a_number_is_not_a_level": ("(Pi (n : Nat) -> (LargeType 1)) := (fn (n : Nat) => (LargeType n))", False),
        "nat_uniqueness": (
            "(Forall (n : Nat) -> (Id Nat (nat_rec (k. Nat) 0 (k. h. (succ h)) n) n)) := (fn (n : Nat) => (refl n))", True),
        "nat_uniqueness_needs_the_constructors": (
            "(Forall (n : Nat) -> (Id Nat (nat_rec (k. Nat) 1 (k. h. (succ h)) n) n)) := (fn (n : Nat) => (refl n))", False),
        "id_uniqueness": (
            "(Forall (x : Class) -> (Forall (y : Class) -> (Forall (e : (Id Class x y)) ->"
            " (Id (Id Class x y) (transport Class (z. (Id Class x z)) x y e (refl x)) e))))"
            " := (fn (x : Class) => (fn (y : Class) => (fn (e : (Id Class x y)) => (refl e))))", True),
        "sum_uniqueness": (
            "(Forall (s : (Sum Nat Class)) -> (Id (Sum Nat Class)"
            " (sum_rec (w. (Sum Nat Class)) (a. (inl Nat Class a)) (b. (inr Nat Class b)) s) s))"
            " := (fn (s : (Sum Nat Class)) => (refl s))", True),
        "list_uniqueness": (
            "(Forall (t : (List Nat)) -> (Id (List Nat) (list_rec (w. (List Nat)) (nil Nat) (a. t. h. (cons Nat a h)) t) t))"
            " := (fn (t : (List Nat)) => (refl t))", True),
        "tree_uniqueness_keeps_the_sides": (
            "(Forall (t : (Tree Nat)) -> (Id (Tree Nat) (tree_rec (w. (Tree Nat)) (a. (leaf Nat a)) (l. r. h. k. (branch Nat k h)) t) t))"
            " := (fn (t : (Tree Nat)) => (refl t))", False),
        "pairs_of_classes": ("(Pi (x : Class) -> (Sigma (y : Class) * Class)) := (fn (x : Class) => (pair (y. Class) x x))", True),
        "a_proof_of_and": ("(Forall (P : prop) -> (Forall (h : P) -> (And (k : P) * P)))"
                           " := (fn (P : prop) => (fn (h : P) => (pair (k. P) h h)))", True),
        "a_proof_is_a_function": ("(Forall (P : prop) -> (Forall (h : P) -> P)) := (fn (P : prop) => (fn (h : P) => h))", True),
        "a_function_into_a_type": ("(Pi (x : Class) -> Class) := (fn (x : Class) => x)", True),
        "an_applied_proof": (
            "(Forall (P : prop) -> (Forall (h : P) -> P))"
            " := (fn (P : prop) => (fn (h : P) => ((fn (k : P) => k) h)))", True),
        "an_applied_predicate": (
            "(Forall (A : (Pi (x : Class) -> prop)) -> (Forall (x : Class) -> (Forall (h : (A x)) -> (A x))))"
            " := (fn (A : (Pi (x : Class) -> prop)) => (fn (x : Class) => (fn (h : (A x)) => h)))", True),
        "a_proof_does_not_have_a_pi_type_by_another_name": (
            "(Forall (P : prop) -> (Forall (f : (Forall (h : P) -> P)) -> (Pi (h : P) -> P)))"
            " := (fn (P : prop) => (fn (f : (Forall (h : P) -> P)) => f))", False),
    }

    def test_cases(self):
        with open(os.path.join(REPO_DIR, "program", "mktd3", "theories", "mktd3_types.obt"), encoding="ascii") as f:
            types = f.read()
        _, blocks = check(types + "\n".join(f"Thm {k} : {text} ;" for k, (text, _) in self.CASES.items()))
        problems = {b["block"]: b["problem"] for b in blocks}
        self.assertEqual([b for b in blocks if b["kind"] == "rule" and b["problem"]], [])
        for k, (_, accepted) in self.CASES.items():
            with self.subTest(k):
                self.assertEqual(problems[k] is None, accepted, problems[k])


class TestPedestalTerms(unittest.TestCase):
    """mktd3_types.obt and term_to_obt.ML: what the pedestal types, the rules of the file type in the same way."""

    def test_every_type_former(self):
        path = lambda *parts: sml_string(os.path.join(REPO_DIR, *parts))
        _, out, err = polyml.run_polyml(f"""{polyml.build_nbg_load_preamble()}
            PolyML.use {path("program", "mktd3", "theories", "term_to_obt.ML")};
            PolyML.use {path("tests", "obt_pedestal_terms.ML")};""", timeout=110)
        written = [t.split("\nval ")[0] for t in out.split("@@")[1:]]
        self.assertGreater(len(written), 10, out[-2000:] + err)
        with open(os.path.join(REPO_DIR, "program", "mktd3", "theories", "mktd3_types.obt"), encoding="ascii") as f:
            _, blocks = check(f.read() + "\n" + "\n".join(written))
        self.assertEqual([(b["block"], b["problem"]) for b in blocks if b["problem"]], [])
        self.assertEqual(len([b for b in blocks if b["kind"] == "theorem"]), len(written))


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
        files = theory_files.Files()
        self.text = files.whole(TYPES) + "\n" + files.whole(os.path.join(STD, "string.obt"))

    def test_the_text_is_unchanged(self):
        self.assertEqual(view_obt.terminal(view_obt.lines_of(self.text, False), False, False), self.text)
        painted = view_obt.terminal(view_obt.lines_of(self.text, False), True, False)
        self.assertEqual(re.sub(r"\033\[[\d;]*m", "", painted), self.text)
        page = view_obt.page(view_obt.lines_of(self.text, False), "text.obt", True)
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
        self.assertEqual({w for w, r in roles.items() if "type" in r}, {"Pi", "Sigma", "Nat", "Sum", "Id", "Bool", "Bit", "UChar8", "List", "String"})

    def test_links(self):
        """A name links to its declaration, also in a used file whose page stands beside it."""
        with tempfile.TemporaryDirectory() as work:
            texts = {"a/nat.obt": "Type Nat\n  Formation\n    Nat : type ;\n  Introduction\n    0 : Nat ;\n    (n : Nat) |- (succ n) : Nat ;\nEnd ;\n",
                     "b/one.obt": 'use "../a/nat.obt";\nThm one : Nat := (succ 0) ;\nThm same (Nat0 : Nat) : Nat := one ;\n'}
            for name, text in texts.items():
                os.makedirs(os.path.join(work, os.path.dirname(name)))
                with open(os.path.join(work, name), "w", encoding="ascii") as f:
                    f.write(text)
            self.assertEqual(view_obt.declarations(texts["a/nat.obt"]), {"Nat": 1, "0": 5, "succ": 6})
            path, text = os.path.join(work, "b/one.obt"), texts["b/one.obt"]
            lines = view_obt.lines_of(text, True)
            page = view_obt.page(lines, "one.obt", True, None, view_obt.links_of(path, text, True))
            self.assertIn('use &quot;<a href="../a/nat.html">../a/nat.obt</a>&quot;;', page)
            self.assertIn('<span class="theorem">Thm</span> <span class="name">one</span>', page)
            self.assertIn('(</span><a href="../a/nat.html#L6">succ</a>', page)
            self.assertIn('<a href="#L2">one</a>', page)
            self.assertNotIn(">Nat0</a>", page)
            self.assertNotIn("nat.html", view_obt.page(lines, "one.obt", True, None, view_obt.links_of(path, text, False)))

    def test_long_file_has_several_pages(self):
        blocks = [f"# about t{i}\nThm t{i} : A\n  := (f\n\n t{i - 1 if i else 0}) ;\n" + "\n" * (i % 2) for i in range(12)]
        text = 'use "other.obt";\n' + "".join(blocks)
        links = view_obt.linked(text, {name: f"#L{line}" for name, line in view_obt.declarations(text).items()})
        self.assertEqual([name for name, _ in view_obt.pages(text, "one", None, links)], ["one.html"])
        with mock.patch.object(view_obt, "PART_LIMIT", 1500):
            pages = view_obt.pages(text, "one", None, links)
        self.assertGreater(len(pages), 2)
        self.assertEqual([name for name, _ in pages], ["one.html"] + [f"one-{n}.html" for n in range(2, len(pages) + 1)])
        ids = {name: re.findall(r'<span id="L(\d+)">', page) for name, page in pages}
        self.assertEqual([int(n) for here in ids.values() for n in here], list(range(1, text.count("\n") + (not text.endswith("\n")) + 1)))
        starts = json.loads(re.search(r'<script id="line-parts" type="application/json">(.*?)</script>', pages[0][1])[1])
        self.assertEqual(starts, [int(here[0]) for here in ids.values()])
        source = text.split("\n")
        for start in starts[1:]:
            self.assertRegex(source[start - 1], "^# about")      # a block is not cut, and its comment stays with it
        for name, page in pages:
            for other, line in re.findall(r'href="([^"#]*)#L(\d+)"', page):
                self.assertIn(line, ids[other or name])

    def test_text_with_special_characters(self):
        lines = view_obt.lines_of("# <script>alert(1)</script> \033[2J\n", True)
        self.assertNotIn("<script>", view_obt.page(lines, "<b>.obt", True))
        self.assertNotIn("\033", view_obt.terminal(lines, False, True))

    def test_fragments_are_the_text_of_the_file(self):
        """Pages of systems with a theory file show the proofs as written, with symbols."""
        for name in ("zfct", "mktd1b", "rocq", "lean3", "lean4", "hott", "dihott", "antt", "hiobtt", "cuagda", "simplextt",
                     "isabelle",
                     "metamath", "std/pairs"):
            path = os.path.join(REPO_DIR, "program", "obt", name + ".obt")
            with open(path, encoding="utf-8") as f, tempfile.TemporaryDirectory() as out:
                source = f.read()
                words = {symbol: word for word, symbol in view_obt.SYMBOLS.items()}
                view_obt.fragments(source, out)
                shown = {}
                for file in os.listdir(out):
                    with open(os.path.join(out, file), encoding="utf-8") as g:
                        text = html.unescape(re.sub(r"<[^>]+>", "", g.read()))
                        shown[file[:-5]] = re.sub("|".join(words), lambda m: words[m[0]], text)
            self.assertEqual(sorted(shown), sorted("Thm_" + n for n in re.findall(r"^(?:Thm|Schema) (\S+)", source, re.M)))
            one_line = lambda s: " ".join(s.split())
            for proof in shown.values():
                self.assertIn(":= " + one_line(proof) + " ;", one_line(source))

    def test_command(self):
        run = [sys.executable, os.path.join(REPO_DIR, "tools", "file_commands.py"), "view"]
        library_file = os.path.join(STD, "nat.obt")
        with tempfile.TemporaryDirectory() as work:
            target = os.path.join(work, "page.html")
            for arguments in ([library_file, "--html", target], ["--html", target, library_file]):
                written = subprocess.run(run + arguments, text=True, capture_output=True, timeout=100)
                self.assertEqual(written.returncode, 0, written.stderr)
                self.assertTrue(os.path.isfile(target))
                os.remove(target)
        shown = subprocess.run(run + [library_file], text=True, capture_output=True, timeout=100)
        self.assertEqual(shown.returncode, 0, shown.stderr)
        self.assertIn("⊢", shown.stdout)
        self.assertNotIn("\033", shown.stdout)


if __name__ == "__main__":
    unittest.main()
