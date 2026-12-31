#!/usr/bin/env python3
"""The program written from a theory file computes what the type checker proves
(program/obt/obt_extract.ML, examples/obt/programs.obt)."""

import os
import re
import subprocess
import sys
import tempfile
import unittest

REPO_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
sys.path.insert(0, REPO_DIR)
from tools import theory_files  # noqa: E402
from tools.sml_utils import sml_string  # noqa: E402
OBT_DIR = os.path.join(REPO_DIR, "program", "obt")


NAT = "Type Nat Formation Nat : type ; Introduction 0 : Nat ; (n : Nat) |- (succ n) : Nat ; End ; "
PLUS = ("Const plus (m : Nat) (n : Nat) |- (plus m n) : Nat ; Computation (n : Nat) |- (plus 0 n) =COMP= n : Nat ; "
        "(m : Nat) (n : Nat) |- (plus (succ m) n) =COMP= (succ (plus m n)) : Nat ; End ; ")


def run_sml(body: str) -> str:
    with tempfile.TemporaryDirectory() as tmp:
        script = f"""
        PolyML.use "{os.path.join(OBT_DIR, 'obt_type_checker.ML')}";
        PolyML.use "{os.path.join(OBT_DIR, 'obt_runtime.ML')}";
        PolyML.use "{os.path.join(OBT_DIR, 'obt_extract.ML')}";
        val path = "{os.path.join(tmp, 'p.sml')}";
        fun extract text terms =
          let val code = ObtExtract.program "P" (ObtTypeChecker.read text) terms
              val out = TextIO.openOut path
          in TextIO.output (out, code); TextIO.closeOut out; PolyML.use path end;
        {body}
        """
        res = subprocess.run(["poly", "-q", "--error-exit", "--maxheap", "3300"], input=script, capture_output=True,
                             text=True, timeout=110)
        return res.stdout + res.stderr


BOOL = "Type Bool Formation Bool : type ; Introduction true : Bool ; false : Bool ; End ; "
BOX = "Type Box (A : type) Formation (Box A) : type ; Introduction (a : A) |- (box a) : (Box A) ; End ; "
CYCLE = ("Type T Formation T : type ; Introduction z : T ; (n : T) |- (s n) : T ; "
         "Computation (n : T) |- (s (s (s n))) =COMP= n : T ; End ; ")
FOR_ONE_TYPE = "Const f (A : type) (x : %s) |- (f x) : Nat ; Computation (x : Nat) |- (f %s) =COMP= 1 : Nat ; (x : Bool) |- (f %s) =COMP= 2 : Nat ; End ;"
F = "Const f (x : %s) |- (f x) : Nat ; Computation %s End ;"
# Computation rules, with a part of the message if `extract` refuses them (obt_left_sides.ML), or None. test_obt_fixpoint.py and
# test_obt_programs.py use them too.
LEFT_SIDES = [(NAT + BOOL + BOX + text, words) for text, words in [
    # the type of the argument decides, and no argument shows it; with the type as an argument it does
    (FOR_ONE_TYPE % ("A", "x", "x"), "f: the rule for (f x) is not for every type"),
    (FOR_ONE_TYPE % ("(Box A)", "(box x)", "(box x)"), "f: the rule for (f (box x)) is not for every type"),
    ("Const f (A : type) (x : A) |- (f A x) : Nat ; Computation (x : Nat) |- (f Nat x) =COMP= 1 : Nat ; "
     "(x : Bool) |- (f Bool x) =COMP= 2 : Nat ; End ;", None),
    ("Const f (A : type) (x : (Box A)) |- (f x) : Nat ; Computation (A : type) (x : A) |- (f (box x)) =COMP= 1 : Nat ; End ;", None),
    # an argument computes, to a value for which the rules say something else, nothing, or the same
    ("Const k (x : Nat) |- (k x) : Nat ; Computation (k 0) =COMP= 0 : Nat ; End ; "
     + F % ("Nat", "(n : Nat) |- (f (k n)) =COMP= (succ n) : Nat ;"), "an argument of (f (k 0)) computes"),
    (CYCLE + F % ("T", "(f z) =COMP= 0 : Nat ; (n : T) |- (f (s n)) =COMP= (succ (f n)) : Nat ;"), "an argument of (f (s (s (s n)))) computes"),
    # the message names two premises n and n1
    (CYCLE + "Const g (m : T) (n : T) |- (g m n) : Nat ; Computation (n : T) |- (g z n) =COMP= 0 : Nat ; "
     "(m : T) (n : T) |- (g (s m) n) =COMP= (succ (g m n)) : Nat ; End ;", "an argument of (g (s (s (s n))) n1) computes"),
    (CYCLE + F % ("T", "(f z) =COMP= 0 : Nat ; (f (s z)) =COMP= 1 : Nat ; (f (s (s z))) =COMP= 2 : Nat ;"), None),
]]


class TestObtExtract(unittest.TestCase):
    def test_values_agree_with_proved_equations(self):
        """Every theorem (Id A t v) that the type checker proves: the program gives t and v the same value."""
        path = os.path.join(REPO_DIR, "examples", "obt", "programs.obt")
        out = run_sml(f"""
        val text = {sml_string(theory_files.Files().whole(path))};
        val blocks = ObtTypeChecker.read text;
        val failed = List.filter (fn v => isSome (#problem v)) (ObtTypeChecker.checkBlocks blocks);
        val equations = List.mapPartial
          (fn ObtTypeChecker.TheoremBlock (n, ObtTypeChecker.Sym ("Id", [_, ([], t), ([], v)]), _) => SOME (n, t, v) | _ => NONE) blocks;
        val _ = extract text (List.concat (List.map (fn (n, t, v) => [(n ^ "<", t), (n ^ ">", v)]) equations));
        fun pairs (a :: b :: rest) = (a, b) :: pairs rest | pairs _ = [];
        val _ = print ("REJECTED=" ^ Int.toString (length failed) ^ "\\n");
        val _ = print ("EQUATIONS=" ^ Int.toString (length equations) ^ "\\n");
        val _ = List.app (fn ((l, t), (_, v)) =>
          let val (a, b) = (ObtRuntime.show (t ()), ObtRuntime.show (v ()))
          in print ((if a = b then "AGREE " else "DIFFER ") ^ l ^ " " ^ a ^ " " ^ b ^ "\\n") end) (pairs P.values);
        """)
        self.assertIn("REJECTED=0", out, out)
        self.assertNotIn("EQUATIONS=0", out, out)
        self.assertNotIn("DIFFER", out, out)
        self.assertIn("AGREE", out, out)

    def test_the_functions_of_the_library_are_recognized(self):
        """program/obt/std/: a program computes these functions on unbounded integers and machine bytes."""
        text = theory_files.Files().whole(os.path.join(OBT_DIR, "std", "sml.obt"))
        out = run_sml(f"""
        val known = ObtExtract.recognized (ObtExtract.definitions (ObtTypeChecker.read {sml_string(text)}));
        val _ = List.app (fn (name, kind) => print ("KNOWN " ^ name ^ " " ^ kind ^ "\\n")) known;
        """)
        known = dict(line.split()[1:] for line in out.splitlines() if line.startswith("KNOWN "))
        expected = {"eqNat": "eq", "lt": "lt", "minus": "minus", "plus": "plus", "times": "times", "ord8": "ord8", "chr8": "chr8",
                    "eqString": "eqString", "fromCodes": "fromCodes", "charString": "charString", "join": "join", "pack": "pack"}
        self.assertEqual({name: known.get(name) for name in expected}, expected, out)

    def test_a_repeated_premise_tests_equality(self):
        text = ("Type N Formation N : type ; Introduction z : N ; (n : N) |- (s n) : N ; End ; "
                "Const m (a : N) (b : N) |- (m a b) : N ; Computation (a : N) |- (m a a) =COMP= a : N ; End ;")
        out = run_sml(f"""
        val z = ObtTypeChecker.Sym ("z", []);
        val one = ObtTypeChecker.Sym ("s", [([], z)]);
        val _ = extract {sml(text)} [("same", ObtTypeChecker.Sym ("m", [([], one), ([], one)])),
                                    ("different", ObtTypeChecker.Sym ("m", [([], z), ([], one)]))];
        val _ = List.app (fn (l, v) => print ("VALUE " ^ l ^ " = " ^ ObtRuntime.show (v ()) ^ "\\n")) P.values;
        """)
        self.assertIn("VALUE same = (s z)", out, out)
        self.assertIn("VALUE different = (m z (s z))", out, out)

    def test_a_type_can_be_data_and_an_unused_argument_may_not_end(self):
        """[WHY] decision mktd3/number-types and #8455: types cannot all be erased, and arguments are computed lazily."""
        text = ("Type N Formation N : type ; Introduction 0 : N ; (n : N) |- (succ n) : N ; End ; "
                "Type B Formation B : type ; Introduction true : B ; false : B ; End ; "
                "Const code (A : type) |- (code A) : N ; Computation (code N) =COMP= 1 : N ; (code B) =COMP= 2 : N ; End ; "
                "Const ite (c : B) (a : N) (b : N) |- (ite c a b) : N ; Computation (a : N) (b : N) |- (ite true a b) =COMP= a : N ; "
                "(a : N) (b : N) |- (ite false a b) =COMP= b : N ; End ; "
                "Const loop (n : N) |- (loop n) : N ; Computation (n : N) |- (loop n) =COMP= (loop n) : N ; End ;")
        out = run_sml(f"""
        fun S (f, args) = ObtTypeChecker.Sym (f, List.map (fn a => ([], a)) args);
        val zero = S ("0", []);
        val _ = print ("REJECTED=" ^ Int.toString (length (List.filter (fn v => isSome (#problem v)) (ObtTypeChecker.checkBlocks (ObtTypeChecker.read {sml(text)})))) ^ "\\n");
        val _ = extract {sml(text)} [("n", S ("code", [S ("N", [])])), ("b", S ("code", [S ("B", [])])),
                                    ("lazy", S ("ite", [S ("true", []), zero, S ("loop", [zero])]))];
        val _ = List.app (fn (l, v) => print ("VALUE " ^ l ^ " = " ^ ObtRuntime.show (v ()) ^ "\\n")) P.values;
        """)
        for line in ("REJECTED=0", "VALUE n = 1", "VALUE b = 2", "VALUE lazy = 0"):
            self.assertIn(line, out, out)

    def test_a_rule_that_asks_for_an_unused_name_is_refused(self):
        path = os.path.join(OBT_DIR, "lean4.obt")
        out = run_sml(f"""
        val text = {sml_string(theory_files.Files().whole(path))};
        val _ = (ObtExtract.program "P" (ObtTypeChecker.read text) []; print "EXTRACTED\\n")
                handle ObtExtract.ExtractError m => print ("REFUSED " ^ m ^ "\\n");
        """)
        self.assertIn("REFUSED the argument of C on the left side is not its bound names", out, out)

    def test_a_rule_that_the_program_would_apply_differently_is_refused(self):
        """The type checker accepts each file. The program looks at the form of the arguments only, and at their values, so
        without the refusal it would give another value than the type checker, or none (program/obt/obt_left_sides.ML)."""
        body = "".join(f'PolyML.use "{os.path.join(OBT_DIR, name)}";\n' for name in ("obt_files.ML", "obt_warnings.ML", "obt_left_sides.ML"))
        for i, (text, _) in enumerate(LEFT_SIDES):
            body += f"""
            val blocks = ObtTypeChecker.read {sml_string(text)};
            val _ = List.app (fn v => case #problem v of SOME p => print ("REJECTED {i} " ^ p ^ "\\n") | NONE => ()) (ObtTypeChecker.checkBlocks blocks);
            val _ = List.app (fn {{ function, problem }} => print ("PROBLEM {i} " ^ function ^ ": " ^ problem ^ "\\n")) (ObtLeftSides.problems [] blocks);
            val _ = print "DONE {i}\\n";
            """
        out = run_sml(body)
        lines = out.splitlines()
        self.assertNotIn("REJECTED", out, out)
        for i, (text, words) in enumerate(LEFT_SIDES):
            with self.subTest(text):
                self.assertIn(f"DONE {i}", lines, out[-3000:])
                found = [line for line in lines if line.startswith(f"PROBLEM {i} ")]
                if words is None:
                    self.assertEqual(found, [])
                else:
                    self.assertTrue(any(words in line for line in found), found)

    def test_arithmetic_on_integers_agrees_with_its_rules(self):
        """eq, lt, minus, plus and times with the rules of obt_extract.ML compute on integers; the same rules
        in another order are not recognized and compute by the rules: the values are the same."""
        nat = "Type Nat Formation Nat : type ; Introduction 0 : Nat ; (n : Nat) |- (succ n) : Nat ; End ; "
        boolean = "Type Bool Formation Bool : type ; Introduction true : Bool ; false : Bool ; End ; "
        def const(name, res, rules):
            return (f"Const {name} (m : Nat) (n : Nat) |- ({name} m n) : {res} ; Computation "
                    + " ".join(re.sub(r"\bf\b", name, r) for r in rules) + " End ; ")
        eq = ["(f 0 0) =COMP= true : Bool ;", "(n : Nat) |- (f 0 (succ n)) =COMP= false : Bool ;",
              "(m : Nat) |- (f (succ m) 0) =COMP= false : Bool ;",
              "(m : Nat) (n : Nat) |- (f (succ m) (succ n)) =COMP= (f m n) : Bool ;"]
        lt = ["(n : Nat) |- (f 0 (succ n)) =COMP= true : Bool ;", "(f 0 0) =COMP= false : Bool ;",
              "(m : Nat) |- (f (succ m) 0) =COMP= false : Bool ;",
              "(m : Nat) (n : Nat) |- (f (succ m) (succ n)) =COMP= (f m n) : Bool ;"]
        minus = ["(m : Nat) |- (f m 0) =COMP= m : Nat ;", "(k : Nat) |- (f 0 (succ k)) =COMP= 0 : Nat ;",
                 "(m : Nat) (k : Nat) |- (f (succ m) (succ k)) =COMP= (f m k) : Nat ;"]
        plus = ["(n : Nat) |- (f 0 n) =COMP= n : Nat ;",
                "(m : Nat) (n : Nat) |- (f (succ m) n) =COMP= (succ (f m n)) : Nat ;"]
        times = ["(n : Nat) |- (f 0 n) =COMP= 0 : Nat ;",
                 "(m : Nat) (n : Nat) |- (f (succ m) n) =COMP= (plus n (f m n)) : Nat ;"]
        text = nat + boolean + "".join(
            const(n, res, rules) + const(n + "R", res, rules[::-1])
            for n, res, rules in [("eq", "Bool", eq), ("lt", "Bool", lt), ("minus", "Nat", minus), ("plus", "Nat", plus), ("times", "Nat", times)])
        out = run_sml(f"""
        val text = {sml(text)};
        val blocks = ObtTypeChecker.read text;
        val failed = List.filter (fn v => isSome (#problem v)) (ObtTypeChecker.checkBlocks blocks);
        val _ = print ("REJECTED=" ^ Int.toString (length failed) ^ "\\n");
        val code = ObtExtract.program "P" blocks [];
        val _ = print ("NATIVE=" ^ Int.toString (length (List.filter (String.isSubstring "case native")
                         (String.fields (fn c => c = #"\\n") code))) ^ "\\n");
        open ObtTypeChecker;
        fun num 0 = Sym ("0", []) | num k = Sym ("succ", [([], num (k - 1))]);
        val stuck = Sym ("x", []);
        val args = List.concat (List.tabulate (9, fn m => List.tabulate (9, fn n => (num m, num n)))) @ [(stuck, num 2), (num 2, stuck)];
        val terms = List.concat (List.map (fn f => List.map (fn (a, b) =>
                      ("(" ^ f ^ " " ^ show a ^ " " ^ show b ^ ")", Sym (f, [([], a), ([], b)]), Sym (f ^ "R", [([], a), ([], b)]))) args)
                      ["eq", "lt", "minus", "plus", "times"]);
        val _ = extract text (List.concat (List.map (fn (l, t, u) => [(l, t), (l, u)]) terms));
        fun pairs (a :: b :: rest) = (a, b) :: pairs rest | pairs _ = [];
        val _ = List.app (fn ((l, t), (_, u)) =>
          let val (a, b) = (ObtRuntime.show (t ()), ObtRuntime.show (u ()))
          in print ("VALUE " ^ l ^ "|" ^ a ^ "|" ^ b ^ "\\n") end) (pairs P.values);
        """)
        self.assertIn("REJECTED=0", out, out)
        self.assertIn("NATIVE=5", out, out)
        values = [line[6:].split("|") for line in out.splitlines() if line.startswith("VALUE ")]
        self.assertEqual(len(values), 5 * (81 + 2), out)
        for label, ours, rules in values:
            f = label[1:].split()[0]
            self.assertEqual(ours, rules.replace(f + "R", f), label)

    def test_multiplication_looks_at_the_arguments_that_its_rules_look_at(self):
        """0 times an argument that does not end is 0; a large product is computed at once; the same rules
        with another addition, or with the arguments of the addition exchanged, are not recognized."""
        def times(name, right):
            return (f"Const {name} (m : Nat) (n : Nat) |- ({name} m n) : Nat ; Computation (n : Nat) |- ({name} 0 n) =COMP= 0 : Nat ; "
                    f"(m : Nat) (n : Nat) |- ({name} (succ m) n) =COMP= {right} : Nat ; End ; ")
        text = (NAT + PLUS + times("times", "(plus n (times m n))")
                + "Const add (m : Nat) (n : Nat) |- (add m n) : Nat ; Computation (m : Nat) (n : Nat) |- (add m n) =COMP= (plus m n) : Nat ; End ; "
                + times("timesA", "(add n (timesA m n))") + times("timesB", "(plus (timesB m n) n)")
                + "Const loop (n : Nat) |- (loop n) : Nat ; Computation (n : Nat) |- (loop n) =COMP= (loop (succ n)) : Nat ; End ; "
                "abbrevTerm k1 : Nat := (times 1000 1000) ; abbrevTerm k2 : Nat := (times k1 k1) ; abbrevTerm big : Nat := (times k2 k2) ; "
                "abbrevTerm zero : Nat := (times 0 (loop 0)) ; abbrevTerm same : Nat := (plus (timesA 6 7) (timesB 6 7)) ;")
        out = run_sml(f"""
        val text = {sml(text)};
        val _ = print ("REJECTED=" ^ Int.toString (length (List.filter (isSome o #problem) (ObtTypeChecker.checkBlocks (ObtTypeChecker.read text)))) ^ "\\n");
        val _ = print ("KINDS=" ^ String.concatWith "," (List.map (fn (g, k) => g ^ ":" ^ k)
                         (ObtExtract.recognized (ObtExtract.definitions (ObtTypeChecker.read text)))) ^ "\\n");
        val _ = extract text (List.map (fn n => (n, ObtTypeChecker.Sym (n, []))) ["zero", "big", "same"]);
        val _ = List.app (fn (l, v) => print ("VALUE " ^ l ^ " = " ^ ObtRuntime.show (v ()) ^ "\\n")) P.values;
        """)
        self.assertIn("REJECTED=0", out, out)
        self.assertIn("KINDS=times:times,plus:plus\n", out, out)
        self.assertIn("VALUE zero = 0\n", out, out)
        self.assertIn(f"VALUE big = {10 ** 24}\n", out, out)
        self.assertIn("VALUE same = 84\n", out, out)

    def test_numbers_are_no_machine_values_when_succ_has_rules(self):
        """With (succ (succ (succ n))) = n the sum 2 + 2 is 1 by the rules of plus, not 4."""
        text = ("Const succ (n : Nat) |- (succ n) : Nat ; Computation (n : Nat) |- (succ (succ (succ n))) =COMP= n : Nat ; End ; "
                + PLUS + "abbrevTerm sum : Nat := (plus 2 2) ;")
        out = run_sml(f"""
        val _ = extract {sml(text)} [("sum", ObtTypeChecker.Sym ("sum", []))];
        val _ = List.app (fn (l, v) => print ("VALUE " ^ l ^ " = " ^ ObtRuntime.show (v ()) ^ "\\n")) P.values;
        """)
        self.assertIn("VALUE sum = 1\n", out, out)

    def test_a_shared_argument_is_computed_once(self):
        """pow n uses its argument by two rules that give it as their value: were it computed for each of them,
        (pow 200) would take 2^200 steps. Through two more functions: a premise in another position."""
        text = (NAT + PLUS + "Const id (n : Nat) |- (id n) : Nat ; Computation (n : Nat) |- (id n) =COMP= n : Nat ; End ; "
                "Const dup (n : Nat) |- (dup n) : Nat ; Computation (n : Nat) |- (dup n) =COMP= (plus (id n) (id n)) : Nat ; End ; "
                "Const pow (n : Nat) |- (pow n) : Nat ; Computation (pow 0) =COMP= 1 : Nat ; (n : Nat) |- (pow (succ n)) =COMP= (dup (pow n)) : Nat ; End ; "
                "Const pick (m : Nat) (n : Nat) |- (pick m n) : Nat ; Computation (n : Nat) |- (pick 0 n) =COMP= n : Nat ; "
                "(m : Nat) (n : Nat) |- (pick (succ m) n) =COMP= (plus (id n) (pick m n)) : Nat ; End ; "
                "Const tri (n : Nat) |- (tri n) : Nat ; Computation (tri 0) =COMP= 1 : Nat ; (n : Nat) |- (tri (succ n)) =COMP= (pick 2 (tri n)) : Nat ; End ;")
        out = run_sml(f"""
        fun num 0 = ObtTypeChecker.Sym ("0", []) | num k = ObtTypeChecker.Sym ("succ", [([], num (k - 1))]);
        val _ = extract {sml(text)} [("pow", ObtTypeChecker.Sym ("pow", [([], num 200)])), ("tri", ObtTypeChecker.Sym ("tri", [([], num 100)]))];
        val _ = List.app (fn (l, v) => print ("VALUE " ^ l ^ " = " ^ ObtRuntime.show (v ()) ^ "\\n")) P.values;
        """)
        self.assertIn(f"VALUE pow = {2 ** 200}\n", out, out)
        self.assertIn(f"VALUE tri = {3 ** 100}\n", out, out)

    def test_a_program_with_an_entry_holds_what_the_entry_needs(self):
        """programOf writes the definitions that the entry reaches, in the order of the file, with the same
        native functions; a rule that is no pattern does not matter where it is not needed."""
        text = (NAT + PLUS + "Const times (m : Nat) (n : Nat) |- (times m n) : Nat ; Computation (n : Nat) |- (times 0 n) =COMP= 0 : Nat ; "
                "(m : Nat) (n : Nat) |- (times (succ m) n) =COMP= (plus n (times m n)) : Nat ; End ; "
                "Type T Computation (C (y : Nat) : type) (m : Nat) |- (E (y. (C 0)) m) =COMP= m : Nat ; End ; "
                "Thm six : Nat := (times 2 3) ; Thm other : Nat := six ; Schema sch (n : Nat) : Nat := (plus n n) ;")
        out = run_sml(f"""
        val blocks = ObtTypeChecker.read {sml(text)};
        val six = [("six", ObtTypeChecker.Sym ("six", []))];
        fun names code = List.filter (fn w => String.isPrefix "s_" w andalso not (String.isSuffix "'" w))
          (List.mapPartial (fn l => case String.tokens (fn c => c = #" ") l of ("fun" :: w :: _) => SOME w | ("and" :: w :: _) => SOME w | _ => NONE)
             (String.fields (fn c => c = #"\\n") code));
        val _ = List.app (fn (e, ts) => print ("NAMES " ^ String.concatWith "," (names (ObtExtract.programOf e "P" blocks ts)) ^ "\\n"))
                  [(["six"], []), ([], six), (["plus"], []), (["none"], []), (["other", "sch"], [])];
        val code = ObtExtract.programOf ["six"] "P" blocks six;
        val _ = print ("NATIVE=" ^ Bool.toString (String.isSubstring "case native \\"times\\"" code) ^ "\\n");
        val _ = ObtExtract.program "P" blocks six handle ObtExtract.ExtractError m => (print ("REFUSED " ^ m ^ "\\n"); "");
        val _ = ObtExtract.programOf ["E"] "P" blocks six handle ObtExtract.ExtractError m => (print ("REFUSED " ^ m ^ "\\n"); "");
        val out = TextIO.openOut path;
        val _ = (TextIO.output (out, code); TextIO.closeOut out; PolyML.use path);
        val _ = List.app (fn (l, v) => print ("VALUE " ^ l ^ " = " ^ ObtRuntime.show (v ()) ^ "\\n")) P.values;
        """)
        self.assertEqual([l for l in out.splitlines() if l.startswith("NAMES")],
                         ["NAMES s_plus,s_times,s_six"] * 2 + ["NAMES s_plus", "NAMES ", "NAMES s_plus,s_times,s_six,s_other,s_sch"], out)
        self.assertIn("NATIVE=true", out, out)
        self.assertEqual(out.count("REFUSED the argument of C"), 2, out)
        self.assertIn("VALUE six = 6\n", out, out)

    def test_bytes_and_strings_on_machine_values_agree_with_their_rules(self):
        """ord8, chr8, eqName and nameLt of obt_type_checker.obt compute on bytes and strings; the same functions with
        their rules in another order, or with another andb, are not recognized: the values are the same."""
        with open(os.path.join(OBT_DIR, "obt_type_checker.obt"), encoding="utf-8") as f:
            source = f.read()
        text = source[:source.index("Const explode ")] + re.search(r"^Const nameLt .*?^End ;\n", source, re.S | re.M).group(0)
        # copies whose name ends in R: other rules for andb and bitValue, so nothing that uses them is recognized
        names = ["andb", "bitValue", "shiftIn", "ord8", "bitOf", "below", "chr8", "eqBytes", "eqName", "ite", "orb", "bytesLt", "nameLt"]
        copies = []
        for name in ["andb", "ite", "bitValue", "shiftIn", "ord8", "bitOf", "below", "chr8", "eqBytes", "eqName", "orb", "nameLt"]:
            block = re.search(r"^Const " + name + r" .*?^End ;\n", text, re.S | re.M).group(0)
            if name in ("andb", "ite", "bitValue", "orb"):  # the two rules exchanged
                lines = block.splitlines()
                lines[2], lines[3] = lines[3], lines[2]
                block = "\n".join(lines) + "\n"
            copies.append(re.sub(r"\b(" + "|".join(names) + r")\b", r"\1R", block))
        text += "".join(copies) + r"""
        Const firstByte (s : String) |- (firstByte s) : (Option UChar8) ;
          Computation
            (firstByte (implode (nil UChar8))) =COMP= (none UChar8) : (Option UChar8) ;
            (u : UChar8) (l : (List UChar8)) |- (firstByte (implode (cons UChar8 u l))) =COMP= (some UChar8 u) : (Option UChar8) ;
        End ;
        Const highBit (u : UChar8) |- (highBit u) : Bit ;
          Computation
            (a : Bit) (b : Bit) (c : Bit) (d : Bit) (e : Bit) (f : Bit) (g : Bit) (h : Bit)
              |- (highBit (uchar8 a b c d e f g h)) =COMP= a : Bit ;
        End ;
        Const twin (s : String) (t : String) |- (twin s t) : Bool ;
          Computation (s : String) |- (twin s s) =COMP= true : Bool ;
        End ;
        """
        self.assertNotIn("codes", text)
        out = run_sml(f"""
        val text = {sml(text).replace(chr(10), chr(92) + "n")};
        val blocks = ObtTypeChecker.read text;
        val failed = List.filter (fn v => isSome (#problem v)) (ObtTypeChecker.checkBlocks blocks);
        val _ = print ("REJECTED=" ^ Int.toString (length failed) ^ "\\n");
        val _ = print ("KINDS=" ^ String.concatWith "," (List.map #1 (ObtExtract.recognized (ObtExtract.definitions blocks))) ^ "\\n");
        open ObtTypeChecker;
        fun num 0 = Sym ("0", []) | num k = Sym ("succ", [([], num (k - 1))]);
        fun app (f, ts) = Sym (f, List.map (fn t => ([], t)) ts);
        fun bits k = List.map (fn w => Sym (if (k div w) mod 2 = 1 then "b1" else "b0", [])) [128, 64, 32, 16, 8, 4, 2, 1];
        fun byte k = app ("uchar8", bits k);
        val byteT = Sym ("UChar8", []);
        fun list s = List.foldr (fn (c, l) => app ("cons", [byteT, byte (ord c), l])) (app ("nil", [byteT])) (explode s);
        fun string s = app ("implode", [list s]);
        (* the same string, not written as a literal: ite chooses the list of its bytes *)
        fun made s = app ("implode", [app ("ite", [app ("List", [byteT]), Sym ("true", []), list s, list ""])]);
        fun two (l, t, u) = [(l, t), (l, u)];
        val stuck = Sym ("x", []);
        val codes = List.tabulate (256, fn k => k);
        val ords = List.concat (List.map (fn k => two ("ord" ^ Int.toString k, app ("ord8", [byte k]), app ("ord8R", [byte k]))) codes);
        val chrs = List.concat (List.map (fn k => two ("chr" ^ Int.toString k, app ("chr8", [num k]), app ("chr8R", [num k]))) (codes @ [256, 300]));
        val texts = ["", "a", "b", "ab", "abc", "\\"q\\\\\\n", "\\200\\255"];
        fun pairsOf (f, g) = List.concat (List.map (fn s => List.concat (List.map (fn t =>
          two ("eq", app ("eqName", [f s, g t]), app ("eqNameR", [f s, g t]))
          @ two ("lt", app ("nameLt", [f s, g t]), app ("nameLtR", [f s, g t]))) texts)) texts);
        val forms =
          two ("apart", app ("firstByte", [string "ab"]), app ("firstByte", [made "ab"]))
          @ two ("bit", app ("highBit", [byte 200]), app ("highBit", [app ("chr8", [num 200])]))
          @ two ("twin", app ("twin", [string "ab", made "ab"]), Sym ("true", []))
          @ two ("others", app ("twin", [string "ab", made "ac"]), app ("twin", [made "ab", string "ac"]))
          @ two ("stuck", app ("eqName", [stuck, string "a"]), app ("eqNameR", [stuck, string "a"]));
        val terms = ords @ chrs @ pairsOf (string, string) @ pairsOf (string, made) @ pairsOf (made, string) @ pairsOf (made, made) @ forms;
        val code = ObtExtract.program "P" blocks [("lit", string "a\\"\\n\\200")];
        val _ = print ("LITERAL=" ^ Bool.toString (String.isSubstring "S \\"a\\\\034\\\\010\\\\200\\"" code) ^ "\\n");
        val _ = extract text terms;
        fun pairs (a :: b :: rest) = (a, b) :: pairs rest | pairs _ = [];
        val _ = List.app (fn ((l, t), (_, u)) =>
          print ("VALUE|" ^ l ^ "|" ^ ObtRuntime.show (t ()) ^ "|" ^ ObtRuntime.show (u ()) ^ "\\n")) (pairs P.values);
        """)
        self.assertIn("REJECTED=0", out, out[-3000:])
        self.assertIn("LITERAL=true", out, out[-3000:])
        kinds = re.search(r"KINDS=(.*)", out).group(1).split(",")
        self.assertEqual(sorted(kinds), sorted(["eqNat", "lt", "minus", "plus", "andb", "ite", "bitValue", "shiftIn", "ord8",
                                                "bitOf", "below", "chr8", "eqBytes", "eqName", "orb", "bytesLt", "nameLt", "append"]))
        values = [line.split("|")[1:] for line in out.splitlines() if line.startswith("VALUE|")]
        self.assertEqual(len(values), 256 + 258 + 2 * 4 * 49 + 5, out[-3000:])
        for label, ours, rules in values:
            self.assertEqual(ours, rules.replace("eqNameR", "eqName"), label)
        self.assertEqual([ours for label, ours, _ in values if label == "eq"].count("true"), 4 * 7)
        self.assertEqual([ours for label, ours, _ in values if label == "lt"].count("true"), 4 * 21)


    def test_the_string_of_computed_codes_is_a_machine_string(self):
        """fromCodes and charString of obt_type_checker.obt give a string at once if the codes are computed; codes that are
        not are left for later, so a list that does not end is no obstacle; a code above 255 goes by the rules."""
        with open(os.path.join(OBT_DIR, "obt_type_checker.obt"), encoding="utf-8") as f:
            source = f.read()
        text = source[:source.index("Const isIn ")] + """
        Const from (n : Nat) |- (from n) : (List Nat) ;
          Computation (n : Nat) |- (from n) =COMP= (cons Nat n (from n)) : (List Nat) ;
        End ;
        Const firstByte (s : String) |- (firstByte s) : (Option UChar8) ;
          Computation
            (firstByte (implode (nil UChar8))) =COMP= (none UChar8) : (Option UChar8) ;
            (u : UChar8) (l : (List UChar8)) |- (firstByte (implode (cons UChar8 u l))) =COMP= (some UChar8 u) : (Option UChar8) ;
        End ;
        abbrevTerm word : String := (fromCodes (cons Nat 97 (cons Nat 255 (nil Nat)))) ;
        abbrevTerm empty : String := (fromCodes (nil Nat)) ;
        abbrevTerm one : String := (charString 98) ;
        abbrevTerm later : String := (fromCodes (cons Nat (plus 90 7) (nil Nat))) ;
        abbrevTerm large : String := (fromCodes (cons Nat 300 (nil Nat))) ;
        abbrevTerm endless : (Option UChar8) := (firstByte (fromCodes (from 97))) ;
        abbrevTerm equal : Bool := (eqName (fromCodes (cons Nat (plus 90 7) (nil Nat))) "a") ;
        """
        names = ["word", "empty", "one", "later", "large", "endless", "equal"]
        out = run_sml(f"""
        val text = {sml(text).replace(chr(10), chr(92) + "n")};
        val _ = print ("REJECTED=" ^ Int.toString (length (List.filter (isSome o #problem) (ObtTypeChecker.checkBlocks (ObtTypeChecker.read text)))) ^ "\\n");
        val _ = extract text (List.map (fn n => (n, ObtTypeChecker.Sym (n, []))) {str(names).replace("'", '"')});
        fun form (ObtRuntime.S _) = "S" | form (ObtRuntime.C ("implode", _)) = "list" | form v = ObtRuntime.show v;
        val _ = List.app (fn (l, v) => print ("VALUE " ^ l ^ " = " ^ form (v ()) ^ "\\n")) P.values;
        val _ = print ("SAME=" ^ Bool.toString (ObtRuntime.same (ObtRuntime.now (#2 (List.nth (P.values, 0)) ()), ObtRuntime.now (ObtRuntime.S "a\\255"))) ^ "\\n");
        """)
        self.assertIn("REJECTED=0", out, out[-3000:])
        a = "(some UChar8 (uchar8 b0 b1 b1 b0 b0 b0 b0 b1))"
        self.assertEqual([l[6:] for l in out.splitlines() if l.startswith("VALUE ")],
                         ["word = S", "empty = S", "one = S", "later = list", "large = list", "endless = " + a, "equal = true"], out[-3000:])
        self.assertIn("SAME=true", out, out[-3000:])


def sml(s: str) -> str:
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"') + '"'


if __name__ == "__main__":
    unittest.main()
