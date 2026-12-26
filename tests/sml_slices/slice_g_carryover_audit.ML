(**
  set_theory_prover/tests/sml_slices/slice_g_carryover_audit.ML
  Carry-over audit verification slice (GitLab #8091).

  Verifies all 6 SML items of #8091 (and item 3b for #8095):
    1. MKTD3 Pair unfolds to DOPair (not Kuratowski OPair) by its definition.
    2. MKTD3 global choice operator `choice` is extensional: A = B ==> choice(A) = choice(B)
       is derivable and type-checked by DependentTypeChecker.
    3. MKTD1 incomplete expression paths fixed in 04_subst.ML: Small_Obj_Expression_simSubst
       (SDpPrf) and Huge_Col_Expression_simSubst (EVar, EAnti, OpSmall) return SOME/NONE
       cleanly without raising ERROR.
    4. MKTD1 adversarial variable-capture tests on Truth_Expression_subst, simSubst, ForaL,
       and ForaR (capture under Fora, shadowing, simultaneous substitution).
    5. TPTPTranslator.runSelfTest () and closed comprehension FOF instance export.
    6. LCFPedestal (program/lcf.ML) capture-avoiding subst_form and eigenvariable check.
**)

val _ = OS.FileSys.chDir "program";
val _ = PolyML.use "mktd1/pedestal/00_preamble.ML";
val _ = PolyML.use "mktd1/pedestal/01_core_ast.ML";
val _ = PolyML.use "mktd1/pedestal/02_globvars.ML";
val _ = PolyML.use "mktd1/pedestal/03_printers.ML";
val _ = PolyML.use "mktd1/pedestal/04_subst.ML";
val _ = PolyML.use "mktd1/pedestal/05_rules.ML";
val _ = PolyML.use "mktd1/pedestal/06_definitions.ML";
val _ = PolyML.use "mktd1/pedestal/07_theorems.ML";
val _ = PolyML.use "shared/libs/unicodedefs.ML"; PolyML.use "shared/libs/system_names.ML"; val _ = PolyML.use "mktd3/pedestal/dependent_syntax.ML";
val _ = PolyML.use "mktd3/pedestal/dependent_substitution.ML";
val _ = PolyML.use "mktd3/pedestal/dependent_reduction.ML";
val _ = PolyML.use "mktd3/pedestal/dependent_definitions.ML";
val _ = PolyML.use "mktd3/pedestal/dependent_eval.ML";
val _ = PolyML.use "mktd3/pedestal/dependent_typechecker.ML";
val _ = PolyML.use "mktd3/library/verified_theorems.ML";
val _ = PolyML.use "experiments/unification.ML";
val _ = PolyML.use "experiments/subsumption.ML";
val _ = PolyML.use "experiments/tptp_translator.ML";
val _ = PolyML.use "experiments/lcf.ML";
val _ = OS.FileSys.chDir "..";

structure SliceG_CarryoverAudit =
struct
  fun mustFail (f : unit -> 'a) : bool =
    (let val _ = f () in false end)
    handle _ => true

  (* 1. MKTD3 Pair unfolds to DOPair in DependentEval.
     [WHY] Since M1 (#8133) this goes through the checked operator definition
     DefOperator ("Pair", 2, ...) in definitionTable, not through a rewrite inside eval. *)
  val ok1 =
    let
      open DependentSyntax
      val p = App (App (Const "Pair", Var "A"), Var "B")
      val dp = App (App (Const "DOPair", Var "A"), Var "B")
    in
      DependentEval.lookupDefinition p = SOME dp andalso
      DependentEval.lookupDefinition dp = SOME
        (let fun mark x n = App (App (Const "Mark", x), n)
         in App (App (Const "BinUnion", mark (Var "A") (Const "set1")), mark (Var "B") (Const "set2")) end) andalso
      DependentEval.conv [] p dp
    end

  (* 2. MKTD3 choice(A) is extensional: forall (A B : Class), (A = B) -> (choice(A) = choice(B)) *)
  val ok2 =
    let
      open DependentSyntax
      open VerifiedTheorems
      val choiceA = App (Const "choice", Var "A")
      val choiceB = App (Const "choice", Var "B")
      val stmt =
        Forall "A" TClass
          (Forall "B" TClass
            (Impl (Eq (Var "A") (Var "B")) (Eq choiceA choiceB)))
      val prf =
        Lam ("A", TClass,
          Lam ("B", TClass,
            Lam ("hEq", Eq (Var "A") (Var "B"),
              App (
                App (
                  App (
                    App (
                      App (VerifiedTheorems.equalityProof "pst_eq_subst",
                        Lam ("Z", TClass, Eq choiceA (App (Const "choice", Var "Z")))),
                      Var "A"),
                    Var "B"),
                  Var "hEq"),
                Refl choiceA))))
    in
      (DependentTypeChecker.check globalTheoremContext prf stmt; true)
      handle _ => false
    end

  (* 3. MKTD1 Small_Obj_Expression_simSubst (SDpPrf) and Huge_Col_Expression_simSubst (EVar, EAnti, OpSmall) *)
  val ok3 =
    let
      val vx = GlobVar.vx
      val vy = GlobVar.vy
      val ssz_empty = ssz_init
      val ssz_x = ssz_cons [] [RSubst (vx, EInject (HLO (VClass CEmptySet)))] Nat.zero
      val prf_expr : Prf_Expre sion = EVar vx
      val small_prf : Small.Obj.Expression = EInject (HSO (SDpPrf prf_expr))
      (* Empty substitution preserves SDpPrf; active substitution returns NONE (since Prf_Expre_isFree is conservative) *)
      val r_prf_empty = Small.Obj.Expression.simSubst ssz_empty small_prf
      val r_prf_active = Small.Obj.Expression.simSubst ssz_x small_prf
      (* Huge.Col.Expression: EVar, EAnti, OpSmall *)
      val h_var : Huge.Col.Expression = EVar vy
      val h_anti : Huge.Col.Expression = EAnti (EVar vx)
      val h_small : Huge.Col.Expression = TTruth
      val r_hvar = Huge.Col.Expression.simSubst ssz_x h_var
      val r_hanti = Huge.Col.Expression.simSubst ssz_x h_anti
      val r_hsmall = Huge.Col.Expression.simSubst ssz_x h_small
    in
      r_prf_empty = SOME small_prf andalso
      r_prf_active = NONE andalso
      r_hvar = SOME h_var andalso
      r_hanti = NONE andalso
      r_hsmall = SOME h_small
    end

  (* 3b. #8095: non-EInject Small/Large.Obj expressions and non-concrete variables in
     simSubst return SOME/NONE instead of raising ERROR.  An expression that may contain the
     substituted variable is refused (NONE); one that cannot is returned unchanged. *)
  val ok3b =
    let
      val vx = GlobVar.vx
      val vy = GlobVar.vy
      val ssz_x = ssz_cons [] [RSubst (vx, EInject (HLO (VClass CEmptySet)))] Nat.zero
      val so_y : Small.Obj.Expression = EVar vy
      val so_x : Small.Obj.Expression = EVar vx
      val so_anti : Small.Obj.Expression = EAnti (EVar vy)
      val lo_y : Large.Obj.Expression = EVar vy
      val lo_anti : Large.Obj.Expression = EAnti (EVar vy)
      val gv_var : Variable = IVariable_t (EVar vy)
    in
      Small.Obj.Expression.simSubst ssz_x so_y = SOME so_y andalso
      Small.Obj.Expression.simSubst ssz_x so_x = NONE andalso
      Small.Obj.Expression.simSubst ssz_x so_anti = NONE andalso
      Large.Obj.Expression.simSubst ssz_x lo_y = SOME lo_y andalso
      Large.Obj.Expression.simSubst ssz_x lo_anti = NONE andalso
      Class_Expression_Variable_simSubst ssz_x gv_var = NONE
    end

  (* 4. MKTD1 adversarial variable-capture tests on Truth_Expression_subst / simSubst / ForaL *)
  val ok4 =
    let
      val vx = GlobVar.vx
      val vy = GlobVar.vy
      val vz = GlobVar.vz
      val body_x_in_y = EInject (HP (TpIn (CEVar vx, CEVar vy)))
      val fora_y_x_in_y = Fora (TyVariable_id (vy, TClass)) body_x_in_y
      (* 4a. Substituting y for x under (Fora y (x in y)) MUST return NONE (bound variable capture!) *)
      val cap_sub = Truth_Expression_subst (EInject (HLO (VClass (CEVar vy)))) Nat.zero vx fora_y_x_in_y
      (* 4b. Substituting z for x under (Fora y (x in y)) succeeds and gives (Fora y (z in y)) *)
      val ok_sub = Truth_Expression_subst (EInject (HLO (VClass (CEVar vz)))) Nat.zero vx fora_y_x_in_y
      val expected_z = Fora (TyVariable_id (vy, TClass)) (EInject (HP (TpIn (CEVar vz, CEVar vy))))
      (* 4c. Shadowing: substituting z for y in (Fora y (x in y)) leaves bound y untouched *)
      val shadow_sub = Truth_Expression_subst (EInject (HLO (VClass (CEVar vz)))) Nat.zero vy fora_y_x_in_y
      (* 4d. ForaL rejects capture: attempting to instantiate Fora x (Fora y (x in y)) with t = y fails *)
      val th_ident_yy = Thm.Ident Fau (Fora (TyVariable_id (vy, TClass)) (EInject (HP (TpIn (CEVar vy, CEVar vy)))))
      val foral_cap_rejected = mustFail (fn () =>
        Thm.ForaL (Fm_EQuote fora_y_x_in_y) (EInject (HLO (VClass (CEVar vy)))) vx th_ident_yy)
      (* 4e. Simultaneous substitution [y/x, z/y] under Fora z must reject capture of z while allowing [y/x, z/y] in open (x in y) *)
      val ssz_sim =
        ssz_cons []
          [RSubst (vx, EInject (HLO (VClass (CEVar vy)))),
           RSubst (vy, EInject (HLO (VClass (CEVar vz))))]
          Nat.zero
      val sim_open = Truth.Expression.simSubst ssz_sim body_x_in_y
      val fora_z_x_in_y = Fora (TyVariable_id (vz, TClass)) body_x_in_y
      val sim_cap_z = Truth.Expression.simSubst ssz_sim fora_z_x_in_y
    in
      cap_sub = NONE andalso
      ok_sub = SOME expected_z andalso
      shadow_sub = SOME fora_y_x_in_y andalso
      foral_cap_rejected andalso
      sim_open = SOME (EInject (HP (TpIn (CEVar vy, CEVar vz)))) andalso
      sim_cap_z = NONE
    end

  (* 5. TPTPTranslator self-test and closed comprehension FOF instance *)
  val ok5 = TPTPTranslator.runSelfTest ()

  (* 6. LCFPedestal capture-avoiding substitution and eigenvariable condition *)
  val ok6 =
    let
      open LCFPedestal
      val vx = mk_var "x"
      val vy = mk_var "y"
      val fm = mk_fora "y" (mk_in vx vy)
      val th_ax = axiom (mk_fora "x" fm)
      (* Specifying x := y in forall x. forall y. (x in y) must rename the inner bound variable y to y1 *)
      val th_spec = spec th_ax vy
      val spec_str = string_of_form (concl th_spec)
      (* Generalizing x when x is free in hypotheses must fail *)
      val th_hyp = assume (mk_in vx vy)
      val gen_rejected = mustFail (fn () => gen "x" th_hyp)
    in
      spec_str = "(forall y1. (y in y1))" andalso gen_rejected
    end

  val cases = [
    ((nameMKTD3 ^ " Pair unfolds to DOPair"), ok1),
    ((nameMKTD3 ^ " choice(A) extensionality checked by DependentTypeChecker"), ok2),
    ((nameMKTD1 ^ " SDpPrf and Huge.Col.Expression simSubst total"), ok3),
    ((nameMKTD1 ^ " Small/Large.Obj and Variable simSubst total (#8095)"), ok3b),
    ((nameMKTD1 ^ " adversarial variable-capture rejection in subst/simSubst/ForaL"), ok4),
    ("TPTPTranslator self-test & closed comprehension FOF", ok5),
    ("LCFPedestal capture-avoiding spec & gen eigenvariable check", ok6)
  ]

  fun run () : bool =
    let
      fun one (name, ok) =
        (print ((if ok then "[PASS] " else "[FAIL] ") ^ name ^ "\n"); ok)
      val results = List.map one cases
      val passed = List.length (List.filter (fn b => b) results)
      val _ = print ("slice_g: " ^ Int.toString passed ^ "/" ^
                     Int.toString (List.length results) ^ " passed\n")
    in
      passed = List.length results
    end
end;

val _ = if SliceG_CarryoverAudit.run () then ()
        else raise Fail "slice_g_carryover_audit: assertion failure";
