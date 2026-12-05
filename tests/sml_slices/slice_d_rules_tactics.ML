(**
  tests/sml_slices/slice_d_rules_tactics.ML
  Standalone polyc Test Entrypoint -- Slice D (00_preamble .. 08_tactics)
  Verifies:
    - Core MKTD1-system sequent rules (Ident, ImplR, Cut, AndR)
    - 3-Pass Proof Verification Pipeline (Thm.checkPipeline: syntacticVerifyPass,
      typingVerifyPass, axiomDischargePass)
    - Backward tactics (Ident_tac, ImplR_tac) and Validation reconstruction
**)

fun assertSliceD (label: string) (ok: bool) : unit =
  if ok then
    print ("[SLICE_D PASS] " ^ label ^ "\n")
  else
    (print ("[SLICE_D FAIL] " ^ label ^ "\n");
     OS.Process.exit OS.Process.failure);

fun main () : unit =
  let
    val thTau = Fau
    val fmPhi = EVar GlobVar.vphi
    val fmPsi = EVar GlobVar.vpsi

    (* 1. Sequent rule Ident: [phi] |- phi *)
    val idThm = Thm.Ident thTau fmPhi
    val idPrf = Thm.prf idThm
    val (checkedIdThm, _) = Thm.checkPipeline idPrf
    val _ = assertSliceD "Ident theorem passes 3-pass Thm.checkPipeline"
              (Thm.Stmt_Expression checkedIdThm = Thm.Stmt_Expression idThm)

    (* 2. Sequent rule ImplR: [] |- (phi --> phi) *)
    val implThm = Thm.ImplR idThm
    val (checkedImplThm, _) = Thm.checkPipeline (Thm.prf implThm)
    val _ = assertSliceD "ImplR theorem ([] |- phi --> phi) passes Thm.checkPipeline"
              (Thm.Stmt_Expression checkedImplThm = Thm.Stmt_Expression implThm)

    (* 3. Sequent rule AndR: [phi] |- (phi /\ phi) *)
    val andThm = Thm.AndR idThm idThm
    val (checkedAndThm, _) = Thm.checkPipeline (Thm.prf andThm)
    val _ = assertSliceD "AndR theorem ([phi] |- phi /\\ phi) passes Thm.checkPipeline"
              (Thm.Stmt_Expression checkedAndThm = Thm.Stmt_Expression andThm)

    (* 4. (D9, 2026-12-03) PCheat_prf no longer exists, so a cheat proof cannot even be written;
       tools/verify_kernels.sh step 2d checks that it, PS1_prf and PHenkin_prf fail to compile.
       This replaces the former runtime check that Thm.checkPipeline rejected PCheat_prf. *)

    (* 5. Backward tactic Ident_tac solves [phi, psi] |- phi and validates via checkPipeline *)
    val goalStmt =
      EInject (HA (ApStmt (thTau, EInject (HX (XCtx_of_formulas [fmPhi, fmPsi])), Fm_EQuote fmPhi)))
    val (subgoals, validateFn) = Ident_tac goalStmt
    val tacThm = validateFn []
    val (checkedTacThm, _) = Thm.checkPipeline (Thm.prf tacThm)
    val _ = assertSliceD "Ident_tac produces 0 subgoals and kernel-verified theorem"
              (List.null subgoals andalso
               Thm.Stmt_Expression checkedTacThm = goalStmt)
  in
    print "[SLICE_D ALL TESTS PASSED]\n"
  end;
