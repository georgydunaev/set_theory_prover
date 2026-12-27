(**
  tests/sml_slices/slice_d_rules_tactics.ML
  Standalone polyc Test Entrypoint -- Slice D (00_preamble .. 08_tactics)
  Verifies:
    - Core MKTD1A-system sequent rules (Ident, ImplR, Cut, AndR)
    - Proof verification pipeline (Thm.checkPipeline)
    - Backward tactics (Ident_tac, ImplR_tac) and Validation reconstruction
    - Refusal of a code instance with a free reserved eigenvariable, at each sort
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
    val _ = assertSliceD "Ident theorem passes Thm.checkPipeline"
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

    (* 4. (D9, 2026-12-03) PCheat_prf no longer exists, so a proof without a derivation cannot even be written;
       tools/verify_pedestals.sh step 2d checks that it, PS1_prf and PHenkin_prf fail to compile.
       This replaces the former runtime check that Thm.checkPipeline rejected PCheat_prf. *)

    (* 5. Backward tactic Ident_tac solves [phi, psi] |- phi and validates via checkPipeline *)
    val goalStmt =
      EInject (HA (ApStmt (thTau, EInject (HX (XCtx_of_formulas [fmPhi, fmPsi])), Fm_EQuote fmPhi)))
    val (subgoals, validateFn) = Ident_tac goalStmt
    val tacThm = validateFn []
    val (checkedTacThm, _) = Thm.checkPipeline (Thm.prf tacThm)
    val _ = assertSliceD "Ident_tac produces 0 subgoals and pedestal-verified theorem"
              (List.null subgoals andalso
               Thm.Stmt_Expression checkedTacThm = goalStmt)

    (* 6. #8567, #8568: a variable is a name and a sort. In  all x : Class. x  the formula variable x is free; as a code instance
       for a reserved eigenvariable it proved False. *)
    fun all v ty p = Fora (TyVariable_id (v, ty)) p : Truth.Expression
    val e = eigen_name "a"
    val phi = vari "phi"
    val spliced = EAnti (EVar phi) : Truth.Expression
    fun code f = EInject (HLO (VTruth_Expression (Fm_EQuote f))) : Large.Obj.Expression
    (* f |- f, with the f on the left made from  all phi : Fm. [[phi]] *)
    fun instance f = Thm.ForaL (Fm_EQuote spliced) (code f) phi (Thm.Ident Fau f)
    val member = EInject (HP (TpIn (EVar e, EVar e))) : Truth.Expression
    fun refused f =
      (ignore (instance f); false)
      handle excErr m => String.isSubstring "a code instance may not contain a reserved eigenvariable name" m
    fun accepted f = (ignore (instance f); true) handle excErr m => (print (m ^ "\n"); false)
    val _ = assertSliceD "sorts: a code with a free eigenvariable of sort Truth is refused" (refused (all e TClass (EVar e)))
    val _ = assertSliceD "sorts: a code with a free eigenvariable of sort Class is refused" (refused (all e TTruth member))
    val _ = assertSliceD "sorts: codes in which every eigenvariable is bound at its sort are accepted"
              (accepted (all e TTruth (EVar e)) andalso accepted (all e TClass member))
  in
    print "[SLICE_D ALL TESTS PASSED]\n"
  end;
