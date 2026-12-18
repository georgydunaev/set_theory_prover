#!/usr/bin/env python3
"""The program written from a theory file computes what the checker proves
(program/obt/obt_extract.ML, examples/obt/programs.obt)."""

import os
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


def sml(s: str) -> str:
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"') + '"'


if __name__ == "__main__":
    unittest.main()
