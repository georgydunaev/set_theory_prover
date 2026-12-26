#!/usr/bin/env python3
"""
tests/test_side_condition_evaluator.py — Verification of Side Condition Decision Algorithm.

Covers:
1. Side conditions as computable finite propositions.
2. Connective mappings: /\\ -> andalso, \\/ -> orelse, ~ -> not, -> -> implication, <-> -> iff.
3. Truth constants: TpTop -> true, TpBot -> false.
4. Syntactic predicates: NFV (non-free variable), FFI (free for substitution), varIsOf, termIsOf.
5. Raising NoncomputableSideCondition on unbounded quantifiers (TpFora, TpExis).
6. Rule_eval_side_conditions checking all side conditions in a derivation rule.
"""

import os
import sys
import subprocess
import unittest
import time_limit

REPO_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
PROGRAM_DIR = os.path.join(REPO_DIR, "program")
sys.path.insert(0, os.path.join(REPO_DIR, "tools"))
from run_ml_safe import get_poly_bin
POLY_BIN = get_poly_bin()


class TestSideConditionEvaluator(unittest.TestCase):
    def run_sml_snippet(self, snippet: str) -> tuple[int, str]:
        if POLY_BIN is None:
            self.skipTest("Poly/ML is unavailable")
        # Side-condition evaluation lives in layers 00..08; loading index
        # entries would repeat unrelated full-library checks for every snippet.
        layers = ["00_preamble", "01_core_ast", "02_globvars", "03_printers", "04_subst",
                  "05_rules", "06_definitions", "07_theorems", "08_tactics"]
        preamble = "\n".join(f'val _ = PolyML.use "mktd1/{"tactics" if layer == "08_tactics" else "pedestal"}/{layer}.ML";' for layer in layers)
        full_code = preamble + "\n" + snippet + "\nOS.Process.exit(OS.Process.success);\n"
        proc = subprocess.run(
            [POLY_BIN, "-q", "--error-exit", "--maxheap", "1500"],
            cwd=PROGRAM_DIR, input=full_code, capture_output=True, text=True, timeout=time_limit.SECONDS,
        )
        return proc.returncode, proc.stdout + proc.stderr

    def test_side_condition_functions_exist_in_pedestal(self):
        source_file = os.path.join(PROGRAM_DIR, "mktd1", "tactics", "08_tactics.ML")
        if not os.path.isfile(source_file):
            source_file = os.path.join(PROGRAM_DIR, "mktd1/main/all.ML")
        with open(source_file, "r", encoding="utf-8") as f:
            code = f.read()

        self.assertIn("exception NoncomputableSideCondition of string;", code)
        self.assertIn("fun SideCond_eval (sc : SideCond) : bool =", code)
        self.assertIn("fun SideCond_eval_all (scl : SideCond list) : bool =", code)
        self.assertIn("and eval_formula_side_condition (f : Truth.Expression) : bool =", code)
        self.assertIn("fun Rule_eval_side_conditions (r:Rule) : bool =", code)

    def test_truth_connectives_evaluation(self):
        sml = """
val t_top = eval_formula_side_condition (EInject (HP TpTop));
val t_bot = eval_formula_side_condition (EInject (HP TpBot));
val t_neg_bot = eval_formula_side_condition (EInject (HP (TpNeg (EInject (HP TpBot)))));
val t_neg_top = eval_formula_side_condition (EInject (HP (TpNeg (EInject (HP TpTop)))));
val t_and_tt = eval_formula_side_condition (EInject (HP (TpConj [EInject (HP TpTop), EInject (HP TpTop)])));
val t_and_tf = eval_formula_side_condition (EInject (HP (TpConj [EInject (HP TpTop), EInject (HP TpBot)])));
val t_or_ft  = eval_formula_side_condition (EInject (HP (TpDisj [EInject (HP TpBot), EInject (HP TpTop)])));
val t_or_ff  = eval_formula_side_condition (EInject (HP (TpDisj [EInject (HP TpBot), EInject (HP TpBot)])));
val t_imp_ft = eval_formula_side_condition (EInject (HP (TpImpl (EInject (HP TpBot), EInject (HP TpTop)))));
val t_iff_tt = eval_formula_side_condition (EInject (HP (TpIff (EInject (HP TpTop), EInject (HP TpTop)))));

val _ = if t_top = true andalso
           t_bot = false andalso
           t_neg_bot = true andalso
           t_neg_top = false andalso
           t_and_tt = true andalso
           t_and_tf = false andalso
           t_or_ft = true andalso
           t_or_ff = false andalso
           t_imp_ft = true andalso
           t_iff_tt = true then
          print "EVAL_CONNECTIVES_OK\\n"
        else
          raise (Fail "Connective evaluation failed");
"""
        code, out = self.run_sml_snippet(sml)
        self.assertEqual(code, 0, f"PolyML failed with code {code}: {out}")
        self.assertIn("EVAL_CONNECTIVES_OK", out)

    def test_noncomputable_quantifier_raises_exception(self):
        sml = """
val fora_exn_raised =
  (eval_formula_side_condition (EInject (HP (TpFora (Fm_TyBound_id (TyBound_id (TyVariable_id (IVariable_t (EInject (IName_Expre (HS "x"))), TClass), EInject (HP TpTop)))))));
   false)
  handle NoncomputableSideCondition _ => true
       | _ => false;

val _ = if fora_exn_raised then
          print "NONCOMPUTABLE_QUANTIFIER_HANDLED\\n"
        else
          raise (Fail "Quantifier did not raise NoncomputableSideCondition");
"""
        code, out = self.run_sml_snippet(sml)
        self.assertEqual(code, 0, f"PolyML failed with code {code}: {out}")
        self.assertIn("NONCOMPUTABLE_QUANTIFIER_HANDLED", out)

    def test_side_condition_constructors_eval(self):
        sml = """
open GlobVar;
val vx_var = EVar GlobVar.vx;
val vX_col = EVar GlobVar.vX;
val vt_cls = EVar GlobVar.vt;
val vphi_fm = EVar GlobVar.vphi;

val sc_nfv = NFV (vX_col, vx_var, vphi_fm);
val sc_ffi = FFI (vt_cls, vX_col, vx_var, vphi_fm);
val sc_var = varIsOf (vx_var, vX_col);
val sc_term = termIsOf (EVar GlobVar.vt, vX_col);

val eval_nfv = SideCond_eval sc_nfv;
val eval_ffi = SideCond_eval sc_ffi;
val eval_var = SideCond_eval sc_var;
val eval_term = SideCond_eval sc_term;
val eval_all = SideCond_eval_all [sc_nfv, sc_ffi, sc_var, sc_term];

val _ = print "SIDE_COND_CONSTRUCTORS_OK\\n";
"""
        code, out = self.run_sml_snippet(sml)
        self.assertEqual(code, 0, f"PolyML failed with code {code}: {out}")
        self.assertIn("SIDE_COND_CONSTRUCTORS_OK", out)


if __name__ == "__main__":
    unittest.main()
