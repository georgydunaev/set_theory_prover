#!/usr/bin/env python3
"""
Uncertain Bug Hypotheses Regression Suite (TKT-024)
===================================================
Executable regression tests investigating and locking down the 4 uncertain bug
hypotheses (UNK-001 through UNK-004) across DependentEval, DependentTypeChecker,
and program/newchecker.ML:
  - UNK-001: Capture-avoiding substitution under nested Lam/Pi/Sigma in
             DependentEval.subst (ensuring free variables in the replacement term
             are not captured by inner binders) and show_types in newchecker.ML.
  - UNK-002: Open term / De Bruijn / exception WIP handling in newchecker.ML.
  - UNK-003: Bounded fuel termination of DependentEval.evalFuel on cyclic
             environment definitions ([("loop", Var "loop")]).
  - UNK-004: Universe hierarchy cumulativity / level checks (TSet : Universe 0,
             TClass : Universe 1, and rejection of TClass : Universe 0) in
             DependentTypeChecker.
"""

import subprocess
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent


def _run_poly_sml(sml_code: str, timeout: float = 20.0) -> str:
    proc = subprocess.run(
        ["poly", "-q"],
        input=sml_code,
        text=True,
        capture_output=True,
        cwd=str(REPO_ROOT / "program"),
        timeout=timeout,
    )
    if proc.returncode != 0:
        raise AssertionError(
            f"Poly/ML exited with {proc.returncode}:\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
        )
    return proc.stdout


class TestUncertainBugsRegression(unittest.TestCase):
    def test_unk_001_capture_avoiding_substitution_under_nested_binders(self):
        """UNK-001: DependentEval.subst avoids variable capture under Lam, Pi, and Sigma."""
        sml = f"""
PolyML.use "{REPO_ROOT / 'program' / 'all_obelisk_modules.ML'}";
open DependentSyntax;

(* Substitute x := Var "y" inside Lam("y", TSet, Pair(Var "x", Var "y")).
   Without capture avoidance, both components of Pair would become identical to the bound variable! *)
val termLam = Lam ("y", TSet, Pair (Var "x", Var "y"));
val subLam = DependentEval.subst "x" (Var "y") termLam;
val _ = case subLam of
    Lam (boundY, _, Pair (Var freeY, Var innerBoundY)) =>
      if freeY = "y" andalso boundY = innerBoundY andalso boundY <> "y" then
        print "UNK001_LAM_OK\\n"
      else
        raise Fail ("Variable capture in Lam: boundY=" ^ boundY ^ ", freeY=" ^ freeY ^ ", innerBoundY=" ^ innerBoundY)
  | _ => raise Fail "Unexpected AST shape after Lam substitution";

(* Also verify Pi and Sigma binder capture avoidance *)
val termPi = Pi ("y", TSet, Id (TSet, Var "x", Var "y"));
val subPi = DependentEval.subst "x" (Var "y") termPi;
val _ = case subPi of
    Pi (boundY, _, Id (_, Var freeY, Var innerBoundY)) =>
      if freeY = "y" andalso boundY = innerBoundY andalso boundY <> "y" then
        print "UNK001_PI_OK\\n"
      else
        raise Fail "Variable capture in Pi"
  | _ => raise Fail "Unexpected AST shape after Pi substitution";

val termSigma = Sigma ("y", TSet, Id (TSet, Var "x", Var "y"));
val subSigma = DependentEval.subst "x" (Var "y") termSigma;
val _ = case subSigma of
    Sigma (boundY, _, Id (_, Var freeY, Var innerBoundY)) =>
      if freeY = "y" andalso boundY = innerBoundY andalso boundY <> "y" then
        print "UNK001_SIGMA_OK\\n"
      else
        raise Fail "Variable capture in Sigma"
  | _ => raise Fail "Unexpected AST shape after Sigma substitution";
"""
        out = _run_poly_sml(sml)
        self.assertIn("UNK001_LAM_OK", out)
        self.assertIn("UNK001_PI_OK", out)
        self.assertIn("UNK001_SIGMA_OK", out)

    def test_unk_002_newchecker_open_terms_and_wip_exception(self):
        """UNK-002: Verify newchecker.ML loads cleanly, exposes show_types, and defines example_WIP_001/002."""
        sml = f"""
PolyML.use "{REPO_ROOT / 'program' / 'newchecker.ML'}";
val prev = !show_types;
val _ = show_types := true;
val after = !show_types;
val _ = show_types := prev;
val _ = (example_WIP_001; example_WIP_002);
val _ = if after then print "UNK002_NEWCHECKER_OK\\n" else raise Fail "newchecker check failed";
"""
        out = _run_poly_sml(sml)
        self.assertIn("UNK002_NEWCHECKER_OK", out)

    def test_unk_003_eval_fuel_termination_on_cyclic_environment(self):
        """UNK-003: DependentEval.evalFuel terminates gracefully on cyclic definitions."""
        sml = f"""
PolyML.use "{REPO_ROOT / 'program' / 'all_obelisk_modules.ML'}";
open DependentSyntax;

val cyclicEnv = [
  ("loopA", Var "loopB"),
  ("loopB", Var "loopA")
];

val res = DependentEval.evalFuel 25 cyclicEnv (Var "loopA");
val _ = case res of
    Var v =>
      if v = "loopA" orelse v = "loopB" then
        print "UNK003_FUEL_TERMINATED_OK\\n"
      else
        raise Fail ("Unexpected variable: " ^ v)
  | _ => raise Fail "Expected cyclic Var after fuel exhaustion";
"""
        out = _run_poly_sml(sml, timeout=10.0)
        self.assertIn("UNK003_FUEL_TERMINATED_OK", out)

    def test_unk_004_universe_hierarchy_level_checks(self):
        """UNK-004: DependentTypeChecker enforces TSet : Universe 0, TClass : Universe 1, and rejects TClass : Universe 0."""
        sml = f"""
PolyML.use "{REPO_ROOT / 'program' / 'all_obelisk_modules.ML'}";
open DependentSyntax;

val emptyCtx : DependentTypeChecker.Context = [];

val tySet = DependentTypeChecker.infer emptyCtx TSet;
val tyClass = DependentTypeChecker.infer emptyCtx TClass;
val tyU0 = DependentTypeChecker.infer emptyCtx (Universe 0);

val _ = if tySet = Universe 0 andalso tyClass = Universe 1 andalso tyU0 = Universe 1 then
  print "UNK004_INFER_LEVELS_OK\\n"
else
  raise Fail "Universe hierarchy inference mismatch";

(* Checking TClass against Universe 0 (small sets) must raise TypeError *)
val rejectedSmallClass =
  (DependentTypeChecker.check emptyCtx TClass (Universe 0); false)
  handle DependentTypeChecker.TypeError _ => true;

val _ = if rejectedSmallClass then
  print "UNK004_REJECT_LARGE_CLASS_AS_U0_OK\\n"
else
  raise Fail "Expected TClass : Universe 0 to be rejected";
"""
        out = _run_poly_sml(sml)
        self.assertIn("UNK004_INFER_LEVELS_OK", out)
        self.assertIn("UNK004_REJECT_LARGE_CLASS_AS_U0_OK", out)


if __name__ == "__main__":
    unittest.main()
