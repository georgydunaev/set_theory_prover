#!/usr/bin/env python3
"""The program written from a theory file computes what the checker proves
(program/obt/obt_extract.ML, examples/obt/programs.obt)."""

import os
import re
import subprocess
import tempfile
import unittest

REPO_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
OBT_DIR = os.path.join(REPO_DIR, "program", "obt")


def run_sml(body: str) -> str:
    with tempfile.TemporaryDirectory() as tmp:
        script = f"""
        PolyML.use "{os.path.join(OBT_DIR, 'obt_checker.ML')}";
        PolyML.use "{os.path.join(OBT_DIR, 'obt_runtime.ML')}";
        PolyML.use "{os.path.join(OBT_DIR, 'obt_extract.ML')}";
        fun extract text terms =
          let val code = ObtExtract.program "P" (ObtChecker.read text) terms
              val out = TextIO.openOut "{os.path.join(tmp, 'p.sml')}"
          in TextIO.output (out, code); TextIO.closeOut out; PolyML.use "{os.path.join(tmp, 'p.sml')}" end;
        {body}
        """
        res = subprocess.run(["poly", "-q", "--maxheap", "3300"], input=script, capture_output=True,
                             text=True, timeout=110)
        return res.stdout + res.stderr


class TestObtExtract(unittest.TestCase):
    def test_values_agree_with_proved_equations(self):
        """Every theorem (Id A t v) that the checker proves: the program gives t and v the same value."""
        path = os.path.join(REPO_DIR, "examples", "obt", "programs.obt")
        out = run_sml(f"""
        val text = let val f = TextIO.openIn "{path}" in TextIO.inputAll f before TextIO.closeIn f end;
        val blocks = ObtChecker.read text;
        val failed = List.filter (fn v => isSome (#problem v)) (ObtChecker.checkBlocks blocks);
        val equations = List.mapPartial
          (fn ObtChecker.TheoremBlock (n, ObtChecker.Sym ("Id", [_, ([], t), ([], v)]), _) => SOME (n, t, v) | _ => NONE) blocks;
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

    def test_a_repeated_premise_tests_equality(self):
        text = ("Type N Formation N : type ; Introduction z : N ; (n : N) |- (s n) : N ; End ; "
                "Const m (a : N) (b : N) |- (m a b) : N ; Computation (a : N) |- (m a a) =COMP= a : N ; End ;")
        out = run_sml(f"""
        val z = ObtChecker.Sym ("z", []);
        val one = ObtChecker.Sym ("s", [([], z)]);
        val _ = extract {sml(text)} [("same", ObtChecker.Sym ("m", [([], one), ([], one)])),
                                    ("different", ObtChecker.Sym ("m", [([], z), ([], one)]))];
        val _ = List.app (fn (l, v) => print ("VALUE " ^ l ^ " = " ^ ObtRuntime.show (v ()) ^ "\\n")) P.values;
        """)
        self.assertIn("VALUE same = (s z)", out, out)
        self.assertIn("VALUE different = (m z (s z))", out, out)

    def test_a_rule_that_asks_for_an_unused_name_is_refused(self):
        path = os.path.join(OBT_DIR, "lean.obt")
        out = run_sml(f"""
        val text = let val f = TextIO.openIn "{path}" in TextIO.inputAll f before TextIO.closeIn f end;
        val _ = (ObtExtract.program "P" (ObtChecker.read text) []; print "EXTRACTED\\n")
                handle ObtExtract.ExtractError m => print ("REFUSED " ^ m ^ "\\n");
        """)
        self.assertIn("REFUSED the argument of C on the left side is not its bound names", out, out)

    def test_arithmetic_on_integers_agrees_with_its_rules(self):
        """eq, lt, minus and plus with the rules of obt_extract.ML compute on integers; the same rules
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
        text = nat + boolean + "".join(
            const(n, res, rules) + const(n + "R", res, rules[::-1])
            for n, res, rules in [("eq", "Bool", eq), ("lt", "Bool", lt), ("minus", "Nat", minus), ("plus", "Nat", plus)])
        out = run_sml(f"""
        val text = {sml(text)};
        val blocks = ObtChecker.read text;
        val failed = List.filter (fn v => isSome (#problem v)) (ObtChecker.checkBlocks blocks);
        val _ = print ("REJECTED=" ^ Int.toString (length failed) ^ "\\n");
        val code = ObtExtract.program "P" blocks [];
        val _ = print ("NATIVE=" ^ Int.toString (length (List.filter (String.isSubstring "case native")
                         (String.fields (fn c => c = #"\\n") code))) ^ "\\n");
        open ObtChecker;
        fun num 0 = Sym ("0", []) | num k = Sym ("succ", [([], num (k - 1))]);
        val stuck = Sym ("x", []);
        val args = List.concat (List.tabulate (9, fn m => List.tabulate (9, fn n => (num m, num n)))) @ [(stuck, num 2), (num 2, stuck)];
        val terms = List.concat (List.map (fn f => List.map (fn (a, b) =>
                      ("(" ^ f ^ " " ^ show a ^ " " ^ show b ^ ")", Sym (f, [([], a), ([], b)]), Sym (f ^ "R", [([], a), ([], b)]))) args)
                      ["eq", "lt", "minus", "plus"]);
        val _ = extract text (List.concat (List.map (fn (l, t, u) => [(l, t), (l, u)]) terms));
        fun pairs (a :: b :: rest) = (a, b) :: pairs rest | pairs _ = [];
        val _ = List.app (fn ((l, t), (_, u)) =>
          let val (a, b) = (ObtRuntime.show (t ()), ObtRuntime.show (u ()))
          in print ("VALUE " ^ l ^ "|" ^ a ^ "|" ^ b ^ "\\n") end) (pairs P.values);
        """)
        self.assertIn("REJECTED=0", out, out)
        self.assertIn("NATIVE=4", out, out)
        values = [line[6:].split("|") for line in out.splitlines() if line.startswith("VALUE ")]
        self.assertEqual(len(values), 4 * (81 + 2), out)
        for label, ours, rules in values:
            f = label[1:].split()[0]
            self.assertEqual(ours, rules.replace(f + "R", f), label)


def sml(s: str) -> str:
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"') + '"'


if __name__ == "__main__":
    unittest.main()
