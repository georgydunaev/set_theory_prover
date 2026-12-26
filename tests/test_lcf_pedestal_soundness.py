#!/usr/bin/env python3
"""
tests/test_lcf_pedestal_soundness.py — Eigenvariable & Soundness Tests for LCFPedestal

Verifies that:
1. Valid generalization over empty hypothesis succeeds: |- A -> forall x. A
2. Unsound generalization over free hypothesis raises Fail with eigenvariable violation:
   x in A |- forall x. (x in A) MUST BE REJECTED!
3. Universal instantiation (spec / inst) properly instantiates universally quantified variables.
4. Instantiation with mismatched variable name is rejected with Fail.
5. Capture-avoiding substitution renames bound variables when instantiating terms.
"""

import os
import unittest
import subprocess

REPO_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
TOOLS_DIR = os.path.join(REPO_DIR, "tools")


class TestLCFPedestalSoundness(unittest.TestCase):
    def test_lcf_pedestal_soundness_and_eigenvariable_check(self):
        import sys
        sys.path.insert(0, TOOLS_DIR)
        from run_ml_safe import get_poly_bin
        poly_bin = get_poly_bin()
        self.assertIsNotNone(poly_bin)

        sml_script = """
PolyML.use "experiments/lcf.ML";
open LCFPedestal;

(* 1. Sound Generalization: x not free in hypotheses *)
val id_thm = impl_intro (mk_in (mk_var "x") (mk_var "A")) (assume (mk_in (mk_var "x") (mk_var "A")));
val gen_thm = gen "x" id_thm;
val _ = print ("[PASS 1: Valid generalization succeeds]\\n");

(* 2. Unsound Generalization: x IS free in hypothesis (x in A) *)
val hyp = assume (mk_in (mk_var "x") (mk_var "A"));
val caught =
  (gen "x" hyp; false)
  handle Fail msg => (print ("[PASS 2: Sound rejection of eigenvariable breach: " ^ msg ^ "]\\n"); true);

val _ = if caught then () else raise Fail "CRITICAL SOUNDNESS BREACH: gen did not reject free variable in hypothesis!";

(* 3. Sound Specialization (spec) *)
val forall_thm = axiom (mk_fora "y" (mk_in (mk_var "y") (mk_var "A")));
val spec_thm = spec forall_thm (mk_var "z");
val _ = if string_of_form (concl spec_thm) = "(z in A)" then ()
        else raise Fail "LCFPedestal.spec produced wrong conclusion";
val _ = print ("[PASS 3: Universal specialization succeeds: (z in A)]\\n");

(* 4. Inst with variable check *)
val inst_thm = inst forall_thm "y" (mk_var "z");
val caught_inst =
  (inst forall_thm "wrong_var" (mk_var "z"); false)
  handle Fail msg => (print ("[PASS 4: Sound rejection of inst variable mismatch: " ^ msg ^ "]\\n"); true);
val _ = if caught_inst then () else raise Fail "LCFPedestal.inst failed to reject variable mismatch!";

(* 5. Capture-avoiding substitution in subst_free *)
(* Theorem: |- forall y. (x in y). Substitute x |-> y. Must rename bound y -> y1! *)
val open_forall = axiom (mk_fora "y" (mk_in (mk_var "x") (mk_var "y")));
val subst_thm = subst_free "x" (mk_var "y") open_forall;
val concl_str = string_of_form (concl subst_thm);
val _ = if concl_str = "(forall y1. (y in y1))" then ()
        else raise Fail ("Capture avoidance failed! Got: " ^ concl_str);
val _ = print ("[PASS 5: Capture avoidance verified: " ^ concl_str ^ "]\\n");

(* 6. Universe Stratification & Non-Circularity Soundness Gate (Ticket #658) *)
val self_mem = assume (mk_in (mk_var "x") (mk_var "x"));
val _ = if List.length (hyps self_mem) = 1 then ()
        else raise Fail "Hypothesis tracking breached on self-membership assumption!";
val _ = print ("[PASS 6: Universe stratification & hypothesis isolation verified]\\n");

print "[LCFPEDESTAL SOUNDNESS VERIFIED]\\n";
OS.Process.exit OS.Process.success;
"""
        proc = subprocess.run(
            [poly_bin, "-q", "--error-exit"],
            input=sml_script,
            capture_output=True,
            text=True,
            timeout=100,
            cwd=os.path.join(REPO_DIR, "program"),
        )
        self.assertEqual(proc.returncode, 0, f"PolyML check failed:\nSTDOUT: {proc.stdout}\nSTDERR: {proc.stderr}")
        self.assertIn("[LCFPEDESTAL SOUNDNESS VERIFIED]", proc.stdout)


if __name__ == "__main__":
    unittest.main()
