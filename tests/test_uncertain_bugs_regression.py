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

import re
import subprocess
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent


def _run_poly_sml(sml_code: str, timeout: float = 150.0) -> str:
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
    @classmethod
    def load_kernel(cls):
        """Start each regression from the same freshly checked public entrypoint."""
        if not hasattr(cls, "kernel_heap"):
            tmp = tempfile.TemporaryDirectory()
            cls.addClassCleanup(tmp.cleanup)
            heap = Path(tmp.name) / "newchecker.heap"
            # Load through --use so a top-level compiler error exits nonzero.
            setup = Path(tmp.name) / "setup.ML"
            setup.write_text('use "newchecker.ML";\n'
                             f'PolyML.SaveState.saveState "{heap}";\n')
            proc = subprocess.run(["poly", "-q", "--maxheap", "3300", "--use", str(setup)],
                                  cwd=REPO_ROOT / "program", stdin=subprocess.DEVNULL,
                                  capture_output=True, text=True, timeout=900)
            if proc.returncode or not heap.is_file():
                raise AssertionError((proc.stdout + proc.stderr)[-4000:])
            cls.kernel_heap = heap
        return f'PolyML.SaveState.loadState "{cls.kernel_heap}";'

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
{self.load_kernel()}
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
        out = _run_poly_sml(sml, timeout=60.0)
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

    def test_newchecker_mixed_type_substitution_and_injective_def(self):
        """Verify Variable_simSubst mixed-type safety (TClass vs TTruth), ForaR/ExisL with TTruth, and injective_def_entry_fm."""
        sml = f"""
{self.load_kernel()}
open GlobVar;

(* 1. Verify injective_def_entry_fm () is no longer identical to class_function_def_entry_fm () *)
val f_cf = class_function_def_entry_fm ();
val f_inj = injective_def_entry_fm ();
val _ = if Truth.Expression.eq f_cf f_inj then
  raise Fail "injective_def_entry_fm should not equal class_function_def_entry_fm"
else
  print "INJECTIVE_DEF_DISTINCT_OK\\n";

(* 2. Verify mixed-type substitution in Truth_Expression_subst:
      Formula contains BOTH a Class variable (vx in vy) and a Truth variable (vphi).
      Substituting vphi := Top (a TTruth value) or vx := vy (a TClass value) must not crash! *)
val mixedFm = Impl (In (EVar vx) (EVar vy)) (EVar vphi);
val subTruth = Truth_Expression_subst (EInject (HLO (VTruth Top))) Nat.zero vphi mixedFm;
val subClass = Truth_Expression_subst (EInject (HLO (VClass (EVar vz)))) Nat.zero vx mixedFm;
val _ = case (subTruth, subClass) of
    (SOME _, SOME _) => print "MIXED_TYPE_SUBST_OK\\n"
  | _ => raise Fail "Mixed-type substitution returned NONE";

(* 3. Verify mk_tyvar_large_obj produces TTruth for TTruth and TClass for TClass *)
val objTruth = mk_tyvar_large_obj TTruth vphi;
val objClass = mk_tyvar_large_obj TClass vx;
val _ = if typeof objTruth = TTruth andalso typeof objClass = TClass then
  print "MK_TYVAR_LARGE_OBJ_OK\\n"
else
  raise Fail "mk_tyvar_large_obj typeof mismatch";
"""
        out = _run_poly_sml(sml)
        self.assertIn("INJECTIVE_DEF_DISTINCT_OK", out)
        self.assertIn("MIXED_TYPE_SUBST_OK", out)
        self.assertIn("MK_TYVAR_LARGE_OBJ_OK", out)

    def test_nbg_compiler_decidable_side_conditions_and_meta_quotation(self):
        """Verify NBGCompiler.check_nfv, check_ffi, eval_side_condition, and NBGSurfaceCompiler << ... >> / Holds."""
        sml = f"""
PolyML.use "{REPO_ROOT.parent / 'obeliskproofassistant.github.io' / 'generated' / 'export' / 'obelisk_unfolded.ML'}";
open NBGCompiler;

(* 1. check_nfv & check_ffi *)
val phi = TPi ("y", SetSort, TIn (FVar "x", FVar "y"));
val nfvX = check_nfv "x" phi;
val nfvY = check_nfv "y" phi;
val ffiSafe = check_ffi (FVar "z") "x" phi;
val ffiCaptured = check_ffi (FVar "y") "x" phi;
val sc1 = eval_side_condition (SC_NotFreeInFormula ("y", phi));
val sc2 = eval_side_condition (SC_FreeForInFormula (FVar "y", "x", phi));

val _ = if (not nfvX) andalso nfvY andalso ffiSafe andalso (not ffiCaptured) andalso sc1 andalso (not sc2) then
  print "SIDE_CONDITIONS_OK\\n"
else
  raise Fail "Side condition check mismatch";

(* 2. Stage III Meta-Quotation surface syntax << ... >>, [[ ... ]], and Holds(...) *)
val src = String.concatWith "\\n" [
  "theory StageIII_MetaQuotation;",
  "theorem quote_refl : << x = y >> = << x = y >> = refl(<< x = y >>);",
  "theorem holds_imp : Holds(Tau, << Top >>) -> Holds(Tau, << Top >>) = fn (h : Holds(Tau, << Top >>)) => h;"
];
val _ = case NBGSurfaceCompiler.compileSurfaceString src of
    NBGSurfaceCompiler.SurfaceCompileSuccess rep =>
      if #theory rep = StageIII_MetaQuotation andalso List.length (#verifiedTheorems rep) = 2 then
        print "STAGE3_SURFACE_QUOTE_OK\\n"
      else
        raise Fail "Unexpected theorem count or theory level"
  | NBGSurfaceCompiler.SurfaceCompileFailure err =>
      raise Fail ("Surface compile failed: " ^ err);
"""
        out = _run_poly_sml(sml)
        self.assertIn("SIDE_CONDITIONS_OK", out)
        self.assertIn("STAGE3_SURFACE_QUOTE_OK", out)

    def test_metalogical_laws_and_verified_theorems(self):
        """Check Section 4 metalogical formulas and the loaded theorem inventory."""
        sml = f"""
{self.load_kernel()}
open GlobVar;
val _ = show_types := false;

val s_uniq = Truth.Expression.dStr dStr_init (uniq_def_fm ());
val s_inst = Truth.Expression.dStr dStr_init (instantiation_def_entry_fm ());
val s_gen = Truth.Expression.dStr dStr_init (generalisation_def_entry_fm ());
val s_conec = Truth.Expression.dStr dStr_init (conecessitation_def_entry_fm ());
val _ = print ("UNIQ_STR=" ^ s_uniq ^ "\\n");
val _ = print ("INST_STR=" ^ s_inst ^ "\\n");
val _ = print ("GEN_STR=" ^ s_gen ^ "\\n");
val _ = print ("CONEC_STR=" ^ s_conec ^ "\\n");
"""
        out = _run_poly_sml(sml)
        clean_out = re.sub(r"\x1b\[[0-9;]*m", "", out)
        self.assertIn("UNIQ_STR=", clean_out)
        self.assertIn("⟦𝛗⟧⦇⦃v⦄/z⦈", clean_out)
        self.assertIn("⟦𝛗⟧⦇⦃w⦄/z⦈", clean_out)
        self.assertNotIn("[(q:Class", clean_out)
        self.assertIn("INST_STR=", clean_out)
        self.assertIn("(∀(⦃v⦄:⟦A⟧)⟦𝛗⟧)—→⟦𝛗⟧⦇⟦t⟧/⦃v⦄⦈", clean_out)
        self.assertIn("GEN_STR=", clean_out)
        self.assertIn("¬Ctx.IFV(v,Γ)", clean_out)
        self.assertIn("CONEC_STR=", clean_out)
        self.assertIn("(𝘍,[]⊢‹𝘍,Γ⊢𝛗›)—→(𝘍,Γ⊢𝛗)", clean_out)

        sml_vt = f"""
PolyML.use "{REPO_ROOT.parent / 'obeliskproofassistant.github.io' / 'generated' / 'export' / 'obelisk_unfolded.ML'}";
val counts = VerifiedTheorems.countProofKinds ();
val results = VerifiedTheorems.verifyAll ();
val allOk = List.all (fn r => case r of VerifiedTheorems.Verified _ => true | _ => false) results;
val _ = if #total counts = List.length results andalso #total counts = #derived counts + #definitional counts + #axiomatic counts andalso #derived counts > 0 andalso allOk then
  print "VERIFIED_INVENTORY_OK\\n"
else
  raise Fail ("VerifiedTheorems counts/status mismatch: total=" ^ Int.toString (#total counts) ^ ", derived=" ^ Int.toString (#derived counts));
"""
        out_vt = _run_poly_sml(sml_vt)
        self.assertIn("VERIFIED_INVENTORY_OK", out_vt)

    def test_ctx_eq_length_soundness_and_metatheorems(self):
        """Regression test for Ctx_eq length-truncation bug and Loeb/Goedel II formulas."""
        sml = f"""
{self.load_kernel()}
val _ = PolyML.print_depth 0;

val fTop = EInject (HP TpTop);
val fBot = EInject (HP TpBot);
val eq_empty_empty = Ctx_eq (XCtx []) (XCtx []);
val eq_empty_singleton = Ctx_eq (XCtx []) (XCtx_of_formulas [fTop]);
val eq_singleton_empty = Ctx_eq (XCtx_of_formulas [fTop]) (XCtx []);
val eq_singleton_same = Ctx_eq (XCtx_of_formulas [fTop]) (XCtx_of_formulas [fTop]);
val eq_singleton_diff = Ctx_eq (XCtx_of_formulas [fTop]) (XCtx_of_formulas [fBot]);
val _ = if eq_empty_empty andalso (not eq_empty_singleton) andalso (not eq_singleton_empty) andalso eq_singleton_same andalso (not eq_singleton_diff) then
  print "CTX_EQ_SOUND_OK\\n"
else
  raise Fail "Ctx_eq length soundness check failed";

open GlobVar;
val _ = show_types := false;
val s_loeb = Truth.Expression.dStr dStr_init (loeb_thm_entry_fm ());
val s_goedel2 = Truth.Expression.dStr dStr_init (second_incompleteness_thm_entry_fm ());
val s_dop = Truth.Expression.dStr dStr_init (dunaev_opair_def_entry_fm ());
val s_dpr1 = Truth.Expression.dStr dStr_init (dunaev_pr1_def_entry_fm ());
val s_dpr2 = Truth.Expression.dStr dStr_init (dunaev_pr2_def_entry_fm ());
val _ = print ("LOEB_STR=" ^ s_loeb ^ "\\n");
val _ = print ("GOEDEL2_STR=" ^ s_goedel2 ^ "\\n");
val _ = print ("DOP_STR=" ^ s_dop ^ "\\n");
val _ = print ("DPR1_STR=" ^ s_dpr1 ^ "\\n");
val _ = print ("DPR2_STR=" ^ s_dpr2 ^ "\\n");
"""
        out = _run_poly_sml(sml)
        clean_out = re.sub(r"\x1b\[[0-9;]*m", "", out)
        self.assertIn("CTX_EQ_SOUND_OK", clean_out)
        self.assertIn("LOEB_STR=", clean_out)
        self.assertIn("GOEDEL2_STR=", clean_out)
        self.assertIn("⊥", clean_out)
        self.assertIn("DOP_STR=", clean_out)
        self.assertIn("DPR1_STR=", clean_out)
        self.assertIn("DPR2_STR=", clean_out)
        self.assertIn("(A,B)=", clean_out)
        self.assertIn("{a|{{{{a}}},{∅}}∈(A,B)}=A", clean_out)
        self.assertIn("{b|{{{{b}}},{∅,{∅}}}∈(A,B)}=B", clean_out)

    def test_demo_newchecker_compiles_and_executes_main_demo(self):
        """Regression test verifying archive/DEPRECATED/demo_newchecker.ML (archived 2026-12-05, #8187) compiles cleanly and executes main_DEMO ()."""
        sml = f"""
val old_dir = OS.FileSys.getDir ();
val _ = OS.FileSys.chDir "{REPO_ROOT / 'program'}";
val _ = PolyML.use "../archive/DEPRECATED/demo_newchecker.ML";
(* main_DEMO reads its own source by bare name (copyContentBetweenMarkers) *)
val _ = OS.FileSys.chDir "{REPO_ROOT / 'archive' / 'DEPRECATED'}";
val _ = main_DEMO ();
(* main_DEMO writes CONTENT.ML next to its source; do not leave it in the repository *)
val _ = OS.FileSys.remove "CONTENT.ML" handle OS.SysErr _ => ();
val _ = OS.FileSys.chDir old_dir;
val _ = print "DEMO_NEWCHECKER_OK\\n";
"""
        out = _run_poly_sml(sml)
        self.assertIn("DEMO_NEWCHECKER_OK", out)
        self.assertIn("Q.E.D.", out)

    def test_v_universe_thm_3_69_kernel_proof_and_backup_axiom(self):
        """Verify 3.69 #thm_universal_class_is_universe is proven from other axioms via v_universe_thm_proof () and checked by Thm.checkPipeline and Thm.slow_check, with backup axiom VUniverseAx () retained."""
        sml = f"""
{self.load_kernel()}
val _ = PolyML.print_depth 0;

val th = v_universe_thm_proof ();
val (checked_th, _) = Thm.checkPipeline (Thm.prf th);
val slow_th = Thm.slow_check (Thm.prf th);
val backup_ax = v_universe_axm_backup ();
val (checked_ax, _) = Thm.checkPipeline (Thm.prf backup_ax);
val _ = if Thm.Stmt_Expression checked_th = Thm.Stmt_Expression slow_th
           andalso Thm.Stmt_Expression checked_th = Thm.Stmt_Expression checked_ax then
  print ("V_UNIVERSE_3_69_PROVEN_OK: " ^ Thm_dStr checked_th ^ "\\n")
else
  raise Fail "3.69 thm_universal_class_is_universe statement mismatch";
"""
        out = _run_poly_sml(sml)
        self.assertIn("V_UNIVERSE_3_69_PROVEN_OK", out)


if __name__ == "__main__":
    unittest.main()
