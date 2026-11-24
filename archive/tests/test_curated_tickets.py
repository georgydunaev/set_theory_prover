#!/usr/bin/env python3
"""
tests/test_curated_tickets.py — Consolidated regressions for the curated
TKT-001..TKT-020 audit.

The individual ticket files live in `tickets/` and `settickets/`.  This module
keeps executable evidence for the fixes that are easiest to regress:

* TKT-002/003/004/005/006/008 — active kernel substitution, free-variable
  analysis, and `checkPlus`;
* TKT-007 — Cut/ImplL/OrL/And1L/And2L and their theory guards;
* TKT-011 — equality transitivity;
* TKT-012 — de Bruijn shifting, capture avoidance, bounded normalization;
* TKT-013 — the Standard ML topological sort;
* TKT-014/015/018 — capture-avoiding substitution, neutral normal forms, and
  escaped string printing;
* TKT-016 — no conflicting top-level `main` in the active entry modules.
"""

import os
import re
import subprocess
import sys
import unittest

REPO_DIR = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
PROGRAM_DIR = os.path.join(REPO_DIR, "program")
LIBS_DIR = os.path.join(PROGRAM_DIR, "libs")
TOOLS_DIR = os.path.join(REPO_DIR, "tools")


def _poly_bin():
    sys.path.insert(0, TOOLS_DIR)
    from run_ml_safe import get_poly_bin

    poly_bin = get_poly_bin()
    if poly_bin is None:
        raise unittest.SkipTest("Poly/ML is not installed")
    return poly_bin


def _run_poly(script, cwd, marker, timeout=240):
    proc = subprocess.run(
        [_poly_bin(), "-q", "--error-exit"],
        input=script,
        cwd=cwd,
        capture_output=True,
        text=True,
        timeout=timeout,
    )
    if proc.returncode != 0 or marker not in proc.stdout:
        raise AssertionError(
            "Poly/ML verification failed:\n"
            f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
        )
    return proc


KERNEL_SCRIPT = r"""
PolyML.use "newchecker.ML";

val x = IVariable_t (EInject (IName_Expre (HS "x")));
val y = IVariable_t (EInject (IName_Expre (HS "y")));
val z = IVariable_t (EInject (IName_Expre (HS "z")));
val vaY = EInject (HLO (VClass (CEwVar y)));
val ssz = ssz_cons [] [RSubst (x, vaY)] Nat.zero;

(* TKT-003: a binder shadows its typed variable during substitution. *)
val body = EInject (HP (TpEq (CEwVar x, CEwVar y)));
val fora = EInject (HP (TpFora (Fm_TyBound_id (TyBound_id (
  TyVariable_id (x, TClass), body)))));
val rFora = Truth.Expression.simSubst ssz fora;
val _ = case rFora of
    SOME r => if Truth_Expression_eq r fora then ()
              else raise Fail "shadowed binder was rewritten"
  | NONE => raise Fail "shadowed binder substitution failed";

(* A different binder must not block substitution. *)
val body2 = EInject (HP (TpEq (CEwVar x, CEwVar z)));
val uniq = EInject (HP (TpUniq (Fm_TyBound_id (TyBound_id (
  TyVariable_id (z, TClass), body2)))));
val expectedUniq = EInject (HP (TpUniq (Fm_TyBound_id (TyBound_id (
  TyVariable_id (z, TClass),
  EInject (HP (TpEq (CEwVar y, CEwVar z))))))));
val _ = case Truth.Expression.simSubst ssz uniq of
    SOME r => if Truth_Expression_eq r expectedUniq then ()
              else raise Fail "non-conflicting binder substitution wrong"
  | NONE => raise Fail "non-conflicting binder substitution failed";

(* TKT-004 & Issue #1: isFree is total for families, class objects, and proofs (VTyVa retired). *)
val ifz = isFree_cons [] (TyVariable_id (x, TClass)) Nat.zero;
val vfam = EInject (HLO (VFamily (EInject FE_Id)));
val bFam = Large.Obj.Expression.isFree ifz vfam;
val bX = Large.Obj.Expression.isFree ifz (EInject (HLO (VClass (CEwVar x))));
val bY = Large.Obj.Expression.isFree ifz (EInject (HLO (VClass (CEwVar y))));
val pX = Prf_isFree ifz (Prf_id (PA0_prf x));
val pY = Prf_isFree ifz (Prf_id (PA0_prf y));
val _ = if (not bFam) andalso bX andalso (not bY)
           andalso pX andalso (not pY) then ()
        else raise Fail "isFree traversal is wrong or raised";

(* TKT-008: checkPlus verifies A0 and rejects PCheat as untrusted. *)
val ((stmtA0, _), _) = ThmWithPrf.checkPlus 0 (Prf_id (PA0_prf x)) 0;
val expectedA0 = A0_Stmt_Expression x;
val _ = if Stmt.Expression.dStr dStr_init stmtA0
           = Stmt.Expression.dStr dStr_init expectedA0 then ()
        else raise Fail "checkPlus rejected a valid A0 proof";
val ctx0 = EInject (Ctx_t2Expre_tmp (XCtx []));
val top = EInject (HP TpTop);
val cheatStmt = EInject (HA (ApStmt (Fau, ctx0, EInject (HQuote top))));
val _ = (let val _ = ThmWithPrf.checkPlus 0
                         (Prf_id (PCheat_prf cheatStmt)) 0
         in raise Fail "checkPlus accepted PCheat_prf" end)
        handle excErr _ => ();

(* The public derive/check/cheat path must reject the same placeholder. *)
val _ = (let val _ = ThmWithPrf.derive (Prf_id (PCheat_prf cheatStmt))
         in raise Fail "derive accepted PCheat_prf" end)
        handle excErr _ => ();
val _ = (let val _ = ThmWithPrf.check (Prf_id (PCheat_prf cheatStmt))
         in raise Fail "check accepted PCheat_prf" end)
        handle excErr _ => ();
val _ = (let val _ = ThmWithPrf.cheat Fau ctx0 (EInject (HQuote top))
         in raise Fail "cheat produced a theorem" end)
        handle excErr _ => ();

(* Unsupported legacy constructor must fail explicitly, not with Match. *)
val _ = (let val _ = ThmWithPrf.derive (Prf_id (PHenkin_prf (Prf_id (PA0_prf x))))
         in raise Fail "derive accepted PHenkin_prf" end)
        handle excErr _ => ();

(* TKT-002: substitution through every core set constructor. *)
fun checkClass name actual expected =
  case actual of
    SOME a => if Class_Expression_eq a expected then ()
              else raise Fail ("wrong substitution for " ^ name)
  | NONE => raise Fail ("substitution returned NONE for " ^ name);

val cx = CEwVar x;
val cy = CEwVar y;
val pairCases = [
  ("CpImage", CpImage), ("CpUPair", CpUPair), ("CpOPair", CpOPair),
  ("CpValOf", CpValOf), ("CpBinUnion", CpBinUnion), ("CpBinInter", CpBinInter)
];
val _ = List.app (fn (name, mk) =>
  checkClass name
    (Class.Expression.simSubst ssz (EInject (HC (mk (cx, cy)))))
    (EInject (HC (mk (cy, cy))))) pairCases;
val pIn = EInject (HP (TpIn (cx, cy)));
val _ = checkClass "CpIf"
  (Class.Expression.simSubst ssz (EInject (HC (CpIf (pIn, cx, cy)))))
  (EInject (HC (CpIf (EInject (HP (TpIn (cy, cy))), cy, cy))));
val _ = checkClass "EIf"
  (Class.Expression.simSubst ssz (EIf (pIn, cx, cy)))
  (EIf (EInject (HP (TpIn (cy, cy))), cy, cy));

(* TKT-005: context substitution rewrites the active representation. *)
val ctxIn = EInject (Ctx_t2Expre_tmp (XCtx [pIn]));
val ctxExp = EInject (Ctx_t2Expre_tmp (XCtx [EInject (HP (TpIn (cy, cy)))]));
val _ = case Ctx.Expression.simSubst ssz ctxIn of
    SOME c => if Ctx.Expression.dStr dStr_init c
                 = Ctx.Expression.dStr dStr_init ctxExp then ()
              else raise Fail "context substitution did not rewrite"
  | NONE => raise Fail "context substitution failed";

(* TKT-003: the type binder shadows its typed variable in isFree. *)
val bndX = Fm_TyBound_id (TyBound_id (TyVariable_id (x, TClass), pIn));
val bndZ = Fm_TyBound_id (TyBound_id (TyVariable_id (z, TClass), pIn));
val freeX = Truth.Expression.isFree ifz (EInject (HP (TpFora bndX)));
val freeZ = Truth.Expression.isFree ifz (EInject (HP (TpFora bndZ)));
val _ = if (not freeX) andalso freeZ then ()
        else raise Fail "Fm_TyBound_isFree shadowing is wrong";

(* TKT-006: rank-1 antiquotation substitution is a safe identity. *)
val ant = EAnti (EInject (HQuote pIn));
val _ = case Truth.Expression.simSubst ssz ant of
    SOME a => if Truth_Expression_eq a ant then ()
              else raise Fail "EAnti substitution corrupted the payload"
  | NONE => raise Fail "EAnti substitution failed";

(* TKT-007: Cut/ImplL/OrL/And1L/And2L and theory guards. *)
val fA = EInject (HP TpTop);
val fB = EInject (HP TpBot);
val fC = EInject (HP (TpNeg fA));
val fD = EInject (HP (TpNeg fB));
val efA = EInject (HQuote fA);
val efB = EInject (HQuote fB);
val efC = EInject (HQuote fC);

fun stmt thy ctx concl =
  EInject (HA (ApStmt (thy, EInject (Ctx_t2Expre_tmp (XCtx ctx)), concl)));
fun same name actual expected =
  if Stmt.Expression.dStr dStr_init actual
     = Stmt.Expression.dStr dStr_init expected then ()
  else raise Fail ("wrong result for " ^ name);
fun expect_theory_error name thunk =
  (let val _ = thunk () in raise Fail (name ^ " accepted mismatch") end)
  handle excErr msg =>
    if String.isSubstring "different theories" msg
       orelse String.isSubstring "Different theories" msg then ()
    else raise Fail (name ^ " reported the wrong error: " ^ msg);

val cut1 = stmt Fau [fD] efA;
val cut2 = stmt Fau [fA, fD] efC;
val _ = same "Cut" (Cut_Stmt_Expression cut1 cut2) (stmt Fau [fD, fD] efC);
val il1 = stmt Fau [] efA;
val il2 = stmt Fau [fB] efC;
val _ = same "ImplL" (ImplL_Stmt_Expression il1 il2)
  (stmt Fau [EInject (HP (TpImpl (fA, fB)))] efC);
val or1 = stmt Fau [fA] efC;
val or2 = stmt Fau [fB] efC;
val _ = same "OrL" (OrL_Stmt_Expression or1 or2)
  (stmt Fau [EInject (HP (TpOr (fA, fB)))] efC);
val _ = same "And1L" (And1L_Stmt_Expression efB or1)
  (stmt Fau [EInject (HP (TpAnd (fA, fB)))] efC);
val _ = same "And2L" (And2L_Stmt_Expression efA or2)
  (stmt Fau [EInject (HP (TpAnd (fA, fB)))] efC);
val _ = expect_theory_error "Cut" (fn () =>
  Cut_Stmt_Expression (stmt Fau [] efA) (stmt Tau [fA] efC));
val _ = expect_theory_error "ImplL" (fn () =>
  ImplL_Stmt_Expression (stmt Fau [] efA) (stmt Tau [fB] efC));
val _ = expect_theory_error "OrL" (fn () =>
  OrL_Stmt_Expression (stmt Fau [fA] efC) (stmt Tau [fB] efC));

print "[CURATED_KERNEL_OK]\n";
OS.Process.exit OS.Process.success;
"""


LANG_SCRIPT = r"""
fun paren s = "(" ^ s ^ ")";
PolyML.use "colors";
PolyML.use "../approaches/lambda_calculus_strings/lang.ML";
PolyML.use "../approaches/lambda_calculus_strings/equality.ML";

(* TKT-014: preserve binder types and alpha-rename to avoid capture. *)
val tyU = UNIT;
val tyB = BOOL;
val u2 : Expr = abs (("q", tyB), var ("q", tyB));
val r2 = substitute ("x", tyU) (var ("x", tyU) : Expr) u2;
val _ = if Expr_toString r2 = Expr_toString u2 then ()
        else raise Fail "substitute corrupted the binder type";
val xc : Expr = var ("y", tyU);
val uc : Expr = abs (("y", tyU), var ("x", tyU));
val rc = substitute ("x", tyU) xc uc;
val _ = case rc of
    abs (("y'0", t), var ("y", t')) =>
      if t = tyU andalso t' = tyU then ()
      else raise Fail "capture avoidance produced wrong types"
  | _ => raise Fail "capture avoidance did not alpha-rename the binder";
val xn : Expr = con (String "v");
val un : Expr = abs (("q", tyB), app (var ("x", tyU), var ("q", tyB)));
val rn = substitute ("x", tyU) xn un;
val _ = case rn of
    abs ((_, t), app (con (String "v"), var ("q", t'))) =>
      if t = tyB andalso t' = tyB then () else raise Fail "ordinary substitution wrong"
  | _ => raise Fail "ordinary substitution did not fire";

(* TKT-015: neutral applications are normal forms, not crashes. *)
val neutral : Expr = app (var ("f", tyU), var ("x", tyU));
val _ = case computeG neutral of
    app (var ("f", _), var ("x", _)) => ()
  | _ => raise Fail "computeG did not preserve a neutral term";

(* TKT-018: strings are printed with their value and escaped. *)
val printed = Term_toString (String "a\"b");
val _ = if String.isPrefix "\"" printed
           andalso String.isSuffix "\"" printed
           andalso String.isSubstring "a\\\"b" printed then ()
        else raise Fail ("string literal printed incorrectly: " ^ printed);

(* TKT-011: transitivity accepts equal endpoints and rejects mismatches. *)
val _ = (Eq.trans (Eq.refl 1) (Eq.refl 1); ())
        handle _ => raise Fail "Eq.trans rejected equal endpoints";
val _ = ((Eq.trans (Eq.refl 1) (Eq.refl 2); raise Fail "Eq.trans accepted mismatch")
         handle excErr msg =>
           if String.isSubstring "common endpoint" msg then ()
           else raise Fail ("Eq.trans raised the wrong exception: " ^ msg)
              | _ => raise Fail "Eq.trans raised a non-excErr exception");

print "[CURATED_LANG_OK]\n";
OS.Process.exit OS.Process.success;
"""


DEBRUJIN_SCRIPT = r"""
PolyML.use "../approaches/early_checker_prototype/debrujin.ML";

fun idx (Var n) = Nat.toInt n | idx _ = ~1;
fun body (Lam b) = b | body _ = raise Fail "expected a lambda";

(* TKT-012: (lambda y. lambda x. y) x must not capture the free x. *)
val r = normalize_bounded 100
  (App (Lam (Lam (Var one))) (Var zero));
val _ = if idx (body r) = 1 then ()
        else raise Fail "de Bruijn substitution captured a free variable";
val r2 = normalize_bounded 100 (App id (Var zero));
val _ = if idx r2 = 0 then ()
        else raise Fail "ordinary beta reduction is wrong";
val sh = shift_exp 1 0 (Var zero);
val _ = case sh of
    Var n => if Nat.toInt n = 1 then () else raise Fail "shift amount wrong"
  | _ => raise Fail "shift changed the term shape";
(* Omega is normalized only with bounded fuel; loading must not hang. *)
val omega = App (Lam (App (Var zero) (Var zero)))
               (Lam (App (Var zero) (Var zero)));
val _ = ignore (normalize_bounded 50 omega);

print "[CURATED_DEBRUJIN_OK]\n";
OS.Process.exit OS.Process.success;
"""


TOPO_SCRIPT = r"""
PolyML.use "topological.ML";
val xs = toposort ();
val _ = if List.length xs = 15 andalso List.length (rev_unique xs) = 15 then ()
        else raise Fail "toposort returned the wrong number of unique nodes";
print "[CURATED_TOPO_OK]\n";
OS.Process.exit OS.Process.success;
"""


class TestCuratedTickets(unittest.TestCase):
    def test_active_entrypoints_have_no_conflicting_main(self):
        for relpath in ("newchecker.ML", "demo_newchecker.ML"):
            with open(os.path.join(PROGRAM_DIR, relpath), encoding="utf-8",
                      errors="ignore") as fp:
                text = fp.read()
            active_text = re.sub(r"\(\*.*?\*\)", "", text, flags=re.S)
            self.assertIsNone(
                re.search(r"(?m)^fun main\s*\(", active_text),
                f"{relpath} still defines a top-level main()",
            )
        with open(os.path.join(PROGRAM_DIR, "newchecker.ML"), encoding="utf-8",
                  errors="ignore") as fp:
            self.assertIn("structure NewChecker = struct", fp.read())
        with open(os.path.join(PROGRAM_DIR, "demo_newchecker.ML"), encoding="utf-8",
                  errors="ignore") as fp:
            self.assertIn("structure DemoNewChecker = struct", fp.read())
        with open(os.path.join(LIBS_DIR, "main.ML"), encoding="utf-8") as fp:
            main_text = fp.read()
        self.assertIn("structure LibsMain = struct", main_text)
        self.assertNotRegex(main_text, r"(?m)^fun main\s*\(")

    def test_kernel_tickets_002_008(self):
        _run_poly(KERNEL_SCRIPT, PROGRAM_DIR, "[CURATED_KERNEL_OK]")

    def test_language_and_equality_tickets_011_015_018(self):
        _run_poly(LANG_SCRIPT, LIBS_DIR, "[CURATED_LANG_OK]")

    def test_debrujin_and_topological_tickets_012_013(self):
        _run_poly(DEBRUJIN_SCRIPT, LIBS_DIR, "[CURATED_DEBRUJIN_OK]")
        _run_poly(TOPO_SCRIPT, LIBS_DIR, "[CURATED_TOPO_OK]")


if __name__ == "__main__":
    unittest.main()
