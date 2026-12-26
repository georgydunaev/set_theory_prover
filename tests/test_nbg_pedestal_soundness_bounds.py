#!/usr/bin/env python3
"""
tests/test_nbg_pedestal_soundness_bounds.py

Regression tests for the NBG/MK pedestal's sort boundaries and the Dunaev pair
foundation:

  1. Dunaev Tagged Pair injectivity for arbitrary classes:
       [A, B]_D = [C, D]_D -> A = C /\\ B = D
     This is exactly the property that Kuratowski pairs lose when a component
     is a proper class.
  2. A proper class (specifically `ON`) cannot instantiate a SetSort
     quantifier (`ETApp`) or be packed into a SetSort existential (`EPack`).
  3. The surface compiler rejects the same illegal SetSort instantiations of
     `ON` for the right reason (not a parser error).
  4. NBG_Predicative comprehension rejects bound ClassSort quantifiers while
     SetSort quantifiers are accepted; MK_Impredicative accepts both.

Tickets: 693 (negative ON tests), 7442 (comprehension quantifier bounds),
7510 (strict Dunaev pair foundation).
"""

import os
import subprocess
import sys
import tempfile
import unittest

REPO_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
PROGRAM_DIR = os.path.join(REPO_DIR, "program")
TOOLS_DIR = os.path.join(REPO_DIR, "tools")

sys.path.insert(0, TOOLS_DIR)
from run_ml_safe import get_poly_bin  # noqa: E402


class TestNBGPedestalSoundnessBounds(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.poly_bin = get_poly_bin()
        if cls.poly_bin is None:
            raise unittest.SkipTest("PolyML binary is not available")

    def run_sml(self, script: str, timeout: int = 100) -> subprocess.CompletedProcess:
        proc = subprocess.run(
            [self.poly_bin, "-q", "--error-exit", "--eval", script],
            stdin=subprocess.DEVNULL,
            capture_output=True,
            text=True,
            timeout=timeout,
            cwd=PROGRAM_DIR,
        )
        self.assertEqual(
            proc.returncode,
            0,
            f"PolyML failed:\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}",
        )
        return proc

    def test_dunaev_pair_injectivity_pedestal_proof(self):
        script = f"""
use "{os.path.join(PROGRAM_DIR, 'shared', 'libs', 'unicodedefs.ML')}";
use "{os.path.join(PROGRAM_DIR, 'shared', 'libs', 'system_names.ML')}";
use "{os.path.join(PROGRAM_DIR, 'mktd3/surface/proof_expressions.ML')}";
use "{os.path.join(PROGRAM_DIR, 'mktd3/surface/proof_expression_tactics.ML')}";
open ProofExpressions;
open ProofExpressionTactics;

val ty = typeCheck [] proofDOPairInjectivity;
val rendered = typeToString ty;
val _ = print ("DUNAEV_INJECTIVITY_TYPE:" ^ rendered ^ "\\n");

val pAB = CDOPair (FVar "A", FVar "B");
val pCD = CDOPair (FVar "C", FVar "D");
val expected =
  TPi ("A", ClassSort,
    TPi ("B", ClassSort,
      TPi ("C", ClassSort,
        TPi ("D", ClassSort,
          TArrow (TEq (pAB, pCD), TProd (TEq (FVar "A", FVar "C"), TEq (FVar "B", FVar "D")))))));
val _ =
  if alphaEqType (ty, expected) then print "DUNAEV_INJECTIVITY_ALPHA_EQ_OK\\n"
  else raise Fail ("Type mismatch:\\n  actual:   " ^ typeToString ty ^ "\\n  expected: " ^ typeToString expected);

OS.Process.exit OS.Process.success;
"""
        proc = self.run_sml(script)
        self.assertIn("DUNAEV_INJECTIVITY_TYPE:", proc.stdout)
        self.assertIn("DUNAEV_INJECTIVITY_ALPHA_EQ_OK", proc.stdout)

    def test_proper_class_on_cannot_instantiate_set_quantifiers(self):
        script = f"""
use "{os.path.join(PROGRAM_DIR, 'shared', 'libs', 'unicodedefs.ML')}";
use "{os.path.join(PROGRAM_DIR, 'shared', 'libs', 'system_names.ML')}";
use "{os.path.join(PROGRAM_DIR, 'mktd3/surface/proof_expressions.ML')}";
open ProofExpressions;

(* ETApp: (forall (x:Set). x = x) cannot be instantiated with ON. *)
val setInst = ETApp (ETLam ("x", SetSort, ERefl (FVar "x")), COn);
val setBlocked =
  (typeCheck [] setInst; false)
  handle TypeError msg => String.isSubstring "Sort violation in ETApp" msg;

(* EPack: ON cannot be packed as an existential witness of sort Set. *)
val packOn = EPack (COn, ERefl COn, TSigma ("y", SetSort, TEq (FVar "y", COn)));
val packBlocked =
  (typeCheck [] packOn; false)
  handle TypeError msg => String.isSubstring "Sort violation in EPack" msg;

val _ =
  if setBlocked andalso packBlocked then print "ON_SORT_GUARDS_OK\\n"
  else raise Fail ("ON escaped the SetSort boundary: ETApp=" ^ Bool.toString setBlocked ^
                   ", EPack=" ^ Bool.toString packBlocked);

OS.Process.exit OS.Process.success;
"""
        proc = self.run_sml(script)
        self.assertIn("ON_SORT_GUARDS_OK", proc.stdout)

    def test_surface_compiler_rejects_on_set_instantiations(self):
        sources = {
            "on_set": (
                "theory MKTD3;\n"
                "theorem bad_on_set : forall (x:Set). x = x =\n"
                "  tapp(Lam (z:Set) => refl(z), ON);"
            ),
            "on_pack": (
                "theory MKTD3;\n"
                "theorem bad_on_pack : exists (y:Set). y = ON =\n"
                "  pack(ON, refl(ON), exists (y:Set). y = ON);"
            ),
        }
        for name, src in sources.items():
            escaped = src.replace("\\", "\\\\").replace('"', '\\"').replace("\n", "\\n")
            script = f"""
use "{os.path.join(PROGRAM_DIR, 'shared', 'libs', 'unicodedefs.ML')}";
use "{os.path.join(PROGRAM_DIR, 'shared', 'libs', 'system_names.ML')}";
use "{os.path.join(PROGRAM_DIR, 'mktd3/surface/proof_expressions.ML')}";
use "{os.path.join(PROGRAM_DIR, 'mktd3/surface/proof_expression_reader.ML')}";
open ProofExpressions;
open ProofExpressionReader;

val result = compileSurfaceString "{escaped}";
val _ =
  case result of
    SurfaceCompileFailure msg =>
      if String.isSubstring "Sort violation" msg then print "REJECTED_FOR_SORT_REASON\\n"
      else raise Fail ("Wrong rejection reason: " ^ msg)
  | SurfaceCompileSuccess _ => raise Fail "Illegal SetSort instantiation was accepted";

OS.Process.exit OS.Process.success;
"""
            proc = self.run_sml(script)
            self.assertIn(
                "REJECTED_FOR_SORT_REASON",
                proc.stdout,
                f"Surface case {name} was not rejected for the expected sort reason",
            )

    def test_closedness_gate_rejects_free_class_variables(self):
        """A theorem statement with a free class variable must not compile.

        `Y` below is a free class variable; the CLI gate rejects the open
        theorem statement to ensure theorems are closed formulas.
        """
        src = """
theory MKTD3;
theorem bad_free_class : Y = Y =
  refl(Y);
"""
        with tempfile.NamedTemporaryFile("w", suffix=".mktd3", delete=False, encoding="utf-8") as f:
            f.write(src)
            path = f.name
        try:
            proc = subprocess.run(
                [sys.executable, "tools/file_commands.py", "compile", path, "--json"],
                cwd=REPO_DIR,
                capture_output=True,
                text=True,
                timeout=120,
            )
        finally:
            os.unlink(path)
        self.assertNotEqual(proc.returncode, 0, "Open theorem was accepted by the CLI")
        self.assertIn("free class variables", proc.stderr + proc.stdout)

    def test_unclassified_free_variable_cannot_instantiate_set_quantifiers(self):
        """Unclassified free variables in open terms cannot instantiate Set quantifiers or pack into Set existentials (Ticket #7575)."""
        script = f"""
use "{os.path.join(PROGRAM_DIR, 'shared', 'libs', 'unicodedefs.ML')}";
use "{os.path.join(PROGRAM_DIR, 'shared', 'libs', 'system_names.ML')}";
use "{os.path.join(PROGRAM_DIR, 'mktd3/surface/proof_expressions.ML')}";
open ProofExpressions;

(* ETApp with unclassified free variable Y *)
val setInst = ETApp (ETLam ("x", SetSort, ERefl (FVar "x")), FVar "Y");
val appBlocked =
  (typeCheck [] setInst; false)
  handle TypeError msg => String.isSubstring "Sort violation in ETApp" msg;

(* EPack with unclassified free variable Y *)
val setPack = EPack (FVar "Y", ERefl (FVar "Y"), TSigma ("y", SetSort, TEq (FVar "y", FVar "Y")));
val packBlocked =
  (typeCheck [] setPack; false)
  handle TypeError msg => String.isSubstring "Sort violation in EPack" msg;

val _ =
  if appBlocked andalso packBlocked then print "UNCLASSIFIED_FREE_VAR_REJECTED_OK\\n"
  else raise Fail "Unclassified free variable was unsoundly accepted as a SetSort witness";

OS.Process.exit OS.Process.success;
"""
        proc = self.run_sml(script)
        self.assertIn("UNCLASSIFIED_FREE_VAR_REJECTED_OK", proc.stdout)

    def test_comprehension_quantifier_bounds_nbg_vs_mk(self):
        script = f"""
use "{os.path.join(PROGRAM_DIR, 'shared', 'libs', 'unicodedefs.ML')}";
use "{os.path.join(PROGRAM_DIR, 'shared', 'libs', 'system_names.ML')}";
use "{os.path.join(PROGRAM_DIR, 'mktd3/surface/proof_expressions.ML')}";
open ProofExpressions;

val phiSet = TPi ("z", SetSort, TIn (FVar "z", FVar "A"));
val phiClass = TPi ("Z", ClassSort, TIn (FVar "Z", FVar "A"));
val setCompr = EAxCompr ("x", phiSet, FVar "x");
val classCompr = EAxCompr ("x", phiClass, FVar "x");

(* SetSort-bounded comprehension is allowed in Stage I NBG. *)
val setComprType = typeCheckWithTheory NBG_Predicative [] setCompr;

(* ClassSort-bounded comprehension is rejected in Stage I NBG ... *)
val nbgRejects =
  (typeCheckWithTheory NBG_Predicative [] classCompr; false)
  handle TypeError msg => String.isSubstring "Predicative Comprehension violation" msg;

(* ... but accepted in Stage II MK. *)
val mkAccepts =
  (typeCheckWithTheory MK_Impredicative [] classCompr; true)
  handle TypeError _ => false;

val _ =
  if nbgRejects andalso mkAccepts then print "COMPREHENSION_BOUNDS_OK\\n"
  else raise Fail ("Comprehension bounds failed: NBG rejected=" ^ Bool.toString nbgRejects ^
                   ", MK accepted=" ^ Bool.toString mkAccepts);

OS.Process.exit OS.Process.success;
"""
        proc = self.run_sml(script)
        self.assertIn("COMPREHENSION_BOUNDS_OK", proc.stdout)


if __name__ == "__main__":
    unittest.main()
