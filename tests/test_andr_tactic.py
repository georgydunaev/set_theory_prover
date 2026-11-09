#!/usr/bin/env python3
"""
tests/test_andr_tactic.py — Regression test for TKT-001 (AndR).

Covers both the source-level wiring and the live Poly/ML behaviour of the
right-conjunction introduction rule:

  A |- A     A |- A
  -----------------
      A |- A /\\ A

The test also verifies that:
  * the exported proof object is `Prf_id (PAndR_prf (p1, p2))`,
  * the `AndR_tac` tactic produces the two expected subgoals and validates
    them back into the conjunction goal,
  * mismatched antecedents and mismatched theories are rejected with
    `excErr`,
  * no stale `raise (exc "wiwiwi")` stub remains in the active checker or
    its historical mirrors.
"""

import os
import subprocess
import sys
import unittest

REPO_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
PROGRAM_DIR = os.path.join(REPO_DIR, "program")
TOOLS_DIR = os.path.join(REPO_DIR, "tools")


class TestAndRTactic(unittest.TestCase):
    def test_source_wiring_and_no_stale_stub(self):
        newchecker_dir = os.path.join(PROGRAM_DIR, "newchecker")
        if os.path.isdir(newchecker_dir):
            content = ""
            for fname in ("05_rules.ML", "07_theorems.ML"):
                with open(os.path.join(newchecker_dir, fname), "r", encoding="utf-8", errors="ignore") as fp:
                    content += fp.read() + "\n"
        else:
            newchecker = os.path.join(PROGRAM_DIR, "newchecker.ML")
            with open(newchecker, "r", encoding="utf-8", errors="ignore") as fp:
                content = fp.read()

        self.assertNotIn('raise (exc "wiwiwi")', content)
        self.assertNotIn('raise (excErr "wiwiwi")', content)
        self.assertIn(
            "val AndR = app o app (AndR_Stmt_Expression,AndR_prf);", content
        )
        self.assertIn('assert_same_theories "AndR" wau1 wau2;', content)
        self.assertNotIn("UNFINISHED!!! ***)\nfun AndR_Stmt_Expression", content)

        mirrors = [
            os.path.join(PROGRAM_DIR, "demo_newchecker.ML"),
            os.path.join(
                PROGRAM_DIR,
                "DEPRECATED",
                "newchecker_discontinued_higherorderversion.ML",
            ),
            os.path.join(
                PROGRAM_DIR, "approaches", "early_checker_prototype", "checker.ML"
            ),
        ]
        for path in mirrors:
            with open(path, "r", encoding="utf-8", errors="ignore") as fp:
                text = fp.read()
            self.assertNotIn("wiwiwi", text, f"stale AndR stub in {path}")

    def test_andr_statement_proof_and_tactic_in_polyml(self):
        sys.path.insert(0, TOOLS_DIR)
        from run_ml_safe import get_poly_bin

        poly_bin = get_poly_bin()
        self.assertIsNotNone(poly_bin)

        sml_script = r"""
PolyML.use "newchecker.ML";

(* Keep the statement constructor before `open Thm` shadows its name with
   the Thm getter. *)
val mkStmt = Stmt_Expression;
open Thm;

val A = Top;

(* A |- A, used twice for the ticket's  A |- A /\ A  case. *)
val thA = Ident Fau A;
val th = AndR thA thA;

val _ = case Stmt_Expression th of
    EInject (HA (ApStmt (_, g, f))) =>
      (case g of
         EInject (Ctx_t2Expre_tmp (XCtx [x])) =>
           if x = A andalso f = Fm_EQuote (And A A) then ()
           else raise Fail "AndR produced the wrong context or conclusion"
       | _ => raise Fail "AndR produced a malformed context")
  | _ => raise Fail "AndR produced a malformed statement";

val _ = case prf th of
    Prf_id (PAndR_prf (_, _)) => ()
  | _ => raise Fail "AndR did not produce PAndR_prf";

(* The tactical interface must split the conjunction into two goals and
   reconstruct the same statement from the two premises. *)
val goal = mkStmt Fau (Ctx_EQuote (XCtx [A])) (Fm_EQuote (And A A));
val (goals, validate) = AndR_tac goal;
val _ = if List.length goals = 2 then ()
        else raise Fail "AndR_tac did not produce exactly two subgoals";
val thTac = validate [thA, thA];
val _ = case Stmt_Expression thTac of
    EInject (HA (ApStmt (_, _, f))) =>
      if f = Fm_EQuote (And A A) then ()
      else raise Fail "AndR_tac validation produced the wrong conclusion"
  | _ => raise Fail "AndR_tac produced a malformed statement";

(* Different antecedents must be rejected rather than silently combined. *)
val rejected =
  (AndR (Ident Fau A) (Ident Fau Bot); false)
  handle excErr _ => true;
val _ = if rejected then ()
        else raise Fail "AndR accepted premises with different contexts";

(* Same antecedent, different theory: the theory guard must reject it. *)
val thQau = Ident (EInject (HI IpQau)) A;
val rejectedTheory =
  (AndR thA thQau; false)
  handle excErr _ => true;
val _ = if rejectedTheory then ()
        else raise Fail "AndR accepted premises from different theories";

print "[ANDR_TKT_001_VERIFIED]\n";
OS.Process.exit OS.Process.success;
"""
        proc = subprocess.run(
            [poly_bin, "-q", "--error-exit"],
            input=sml_script,
            cwd=PROGRAM_DIR,
            capture_output=True,
            text=True,
            timeout=180,
        )
        self.assertEqual(
            proc.returncode,
            0,
            "Poly/ML AndR verification failed:\n"
            f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}",
        )
        self.assertIn("[ANDR_TKT_001_VERIFIED]", proc.stdout)


if __name__ == "__main__":
    unittest.main()
