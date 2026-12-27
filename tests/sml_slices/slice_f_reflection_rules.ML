(**
  set_theory_prover/tests/sml_slices/slice_f_reflection_rules.ML
  MKTD1A-system reflection-rule and Fm_0 stratification negative-test slice (GitLab #8090).

  Run from the repository root:
    poly -q --maxheap 2000 --use tests/sml_slices/slice_f_reflection_rules.ML </dev/null
  Exits with status 1 (uncaught Fail) if any assertion fails.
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
val _ = PolyML.use "mktd1/tactics/08_tactics.ML";
val _ = OS.FileSys.chDir "..";

structure SliceF_ReflectionRules =
struct
  fun mustFail (f : unit -> 'a) : bool =
    (let val _ = f () in false end)
    handle _ => true

  val vx = GlobVar.vx
  val vy = GlobVar.vy
  val lvx = vx
  val ectx = Ctx_EQuote (XCtx [])
  val fm_x_in_x = EInject (HP (TpIn (CEVar vx, CEVar vx)))

  (* 1. Positive: Omnis reflects (F, [] |- Top) into (F, [] |- Holds(F, [] |- Top)),
        and Credo recovers (F, [] |- Top) when the outer theory is F and outer context is []. *)
  val th_top = A13 ectx
  val th_omnis = Thm.Omnis th_top
  val th_credo = Thm.Credo th_omnis
  val ok1 = (Thm.Stmt_Expression th_credo = Thm.Stmt_Expression th_top)

  (* 2. Negative: Credo must reject non-empty outer context (blocks deriving Holds(S) --> S
        via ImplR (Credo (Ident Fau (FHolds S)))). *)
  val stmt_top = Thm.Stmt_Expression th_top
  val fm_holds_top = FHolds stmt_top
  val th_ident_holds_in_ctx = Thm.Ident Fau fm_holds_top
  val ok2 = mustFail (fn () => Thm.Credo th_ident_holds_in_ctx)

  (* 3. Negative: Credo must reject outer theory Tau <> Fau even when context is empty. *)
  val th_ident_tau = Thm.Ident Tau fm_holds_top
  (* Discharge hypothesis in Tau using ImplR, or test Credo directly on a Tau theorem:
     Ident Tau fm_holds_top has theory Tau; ImplR gives (Tau, [] |- Holds(S) --> Holds(S)). *)
  val th_tau_empty_ctx = Thm.ImplR th_ident_tau
  val ok3 = mustFail (fn () => Thm.Credo th_tau_empty_ctx)

  (* 4. Negative: Credo must reject a theorem in Fau with empty context whose conclusion is not TpHolds. *)
  val ok4 = mustFail (fn () => Thm.Credo th_top)

  (* 5. Negative: the instance of the comprehension axiom at TpHolds must be refused: by the tactic, and by
        Thm.check and Thm.slow_check on a proof term that contains the ForaL step. *)
  val bphi_holds = ClassBound vx fm_holds_top
  val compr_at_holds =
    case Thm.Stmt_Expression (Thm.ComprElimAx_closed vx) of
      EInject (HA (ApStmt (_, _, EInject (HQuote (EInject (HP (TpFora (Fm_TyBound_id (TyBound_id (TyVariable_id (v, _), B)))))))))) =>
        Prf_id (PForaL_prf (Fm_EQuote B, EInject (HLO (VTruth_Expression (Fm_EQuote fm_holds_top))), v,
                            Prf_id (PIdent_prf (Fau, Top))))
    | _ => raise Fail "ComprElimAx_closed: shape"
  val ok5a = mustFail (fn () => ComprIff bphi_holds)
  val ok5b = mustFail (fn () => Thm.check compr_at_holds)
  val ok5c = mustFail (fn () => Thm.slow_check compr_at_holds)

  (* 6. Negative: ForaR must reject generalizing a variable y that occurs free inside the quoted
        formula of TpHolds, or when TpHolds contains an antiquoted formula EAnti. *)
  val stmt_with_x = EInject (HA (ApStmt (Fau, ectx, Fm_EQuote fm_x_in_x)))
  val fm_holds_with_x = FHolds stmt_with_x
  val th_holds_imp = Thm.ImplR (Thm.Ident Fau fm_holds_with_x)
  (* Attempting to generalize vx with eigenvariable vy <> vx fails because Truth_Expression_subst
     does not substitute inside the conclusion fm_x_in_x of a statement inside Holds (D1: conservative rule kept). *)
  val ok6a = mustFail (fn () =>
    Thm.ForaR (Fm_EQuote (Impl fm_holds_with_x fm_holds_with_x)) vy vx TClass th_holds_imp)

  (* A formula letter inside TpHolds: under D1 the slot holds the code variable x bare (x : Fm);
     x occurs free in it, so ForaR must reject generalizing over x. *)
  val anti_fm : Truth.Expression.Expression = EVar vx
  val stmt_anti = EInject (HA (ApStmt (Fau, ectx, anti_fm)))
  val fm_holds_anti = FHolds stmt_anti
  val th_anti_imp = Thm.ImplR (Thm.Ident Fau fm_holds_anti)
  val ok6b = mustFail (fn () =>
    Thm.ForaR (Fm_EQuote (Impl fm_holds_anti fm_holds_anti)) vx vx TClass th_anti_imp)

  (* 7. Negative: ForaL must reject substituting a distinct class term (CEmptySet) into a variable
        occurring only inside the quoted conclusion of TpHolds. *)
  val th_ident_holds_x = Thm.Ident Fau fm_holds_with_x
  val ok7 = mustFail (fn () =>
    Thm.ForaL (Fm_EQuote fm_holds_with_x) (EInject (HLO (VClass CEmptySet))) vx th_ident_holds_x)

  (* Exercise the same statement traversal that formula substitution uses in Holds.
     An uncaught Match is a test failure, even in a case expecting refusal. *)
  val empty_subst = ssz_cons [] [] Nat.zero
  val class_value = EInject (HLO (VClass CEmptySet))
  val active_subst = ssz_cons [] [RSubst (vx, class_value)] Nat.zero
  val indirect_statements : Stmt.Expression list =
    [EVar vx, EAnti (EVar vx), EEval (EVar vx), EIf (FTop, stmt_top, stmt_top),
     ELOS (EInject (HLO (VSmall_Obj (EInject (HSO (SDpStmt stmt_top)))))),
     ELet (stmt_top, class_value, vx), ESubst (stmt_top, class_value, vx)]
  fun preserves_empty stmt =
    Truth.Expression.simSubst empty_subst (FHolds stmt) = SOME (FHolds stmt)
  fun refuses_active stmt =
    Truth.Expression.simSubst active_subst (FHolds stmt) = NONE

  fun holdsWith theory context = FHolds (AStmt_Expression (theory, context, Fm_EQuote FTop))
  fun withSubst state formula = Truth.Expression.simSubst state formula
  fun smallObject v = EInject (HLO (VSmall_Obj (EInject (HSO v))))
  val ctx_value = smallObject (SDpCtx ectx)
  val theory_subst = ssz_cons [] [RSubst (vx, EInject (HLO (VTheory Tau)))] Nat.zero
  val ctx_subst = ssz_cons [] [RSubst (vx, ctx_value)] Nat.zero
  val conditional_ctx = EIf (fm_x_in_x, ectx, Ctx_EQuote (XCtx [Fm_EQuote FTop]))
  val conditional_theory = EIf (fm_x_in_x, Fau, Tau)
  val computed_name = IVariable_t (EVar vy)
  val unknown_target = ssz_cons [] [RSubst (computed_name, ctx_value)] Nat.zero
  val cases = [
    ("a context variable in Holds cannot silently keep the value being replaced",
     withSubst ctx_subst (holdsWith Fau (EVar vx)) = NONE),
    ("concrete slot variables distinct from the target are preserved",
     let val f = holdsWith (EVar vy) (EVar vy)
     in withSubst active_subst f = SOME f end),
    ("a theory variable is replaced by a theory (#8239)",
     withSubst theory_subst (holdsWith (EVar vx) ectx) = SOME (holdsWith Tau ectx)),
    ("a theory variable is not replaced by an object of another sort",
     withSubst active_subst (holdsWith (EVar vx) ectx) = NONE),
    ("computed slot and target names require the identity substitution",
     withSubst active_subst (holdsWith Fau (EVar computed_name)) = NONE andalso
     withSubst unknown_target (holdsWith Fau (EVar vx)) = NONE),
    ("a conditional theory or context inside Holds cannot hide the target",
     withSubst active_subst (holdsWith conditional_theory ectx) = NONE andalso
     withSubst active_subst (holdsWith Fau conditional_ctx) = NONE),
    ("the empty substitution preserves conditional sequent slots",
     let val f = holdsWith conditional_theory conditional_ctx
     in withSubst empty_subst f = SOME f end),
    ("empty substitution preserves indirect statements inside Holds",
     List.all preserves_empty indirect_statements),
    ("active substitution into an unsupported statement inside Holds returns NONE",
     List.all refuses_active indirect_statements),
    ("active substitution preserves a literal sequent with no target",
     Truth.Expression.simSubst active_subst (FHolds stmt_top) = SOME (FHolds stmt_top)),
    ("Omnis + Credo round-trip in (F, [])", ok1),
    ("Credo rejects non-empty outer context", ok2),
    ("Credo rejects theory Tau <> Fau", ok3),
    ("Credo rejects non-TpHolds conclusion", ok4),
    ("ComprIff rejects TpHolds formula", ok5a),
    ("Thm.check rejects ComprElimAx at TpHolds", ok5b),
    ("Thm.slow_check rejects ComprElimAx at TpHolds", ok5c),
    ("ForaR rejects renaming inside quoted TpHolds conclusion", ok6a),
    ("ForaR rejects a formula letter inside TpHolds", ok6b),
    ("ForaL rejects instantiating inside quoted TpHolds conclusion", ok7)
  ]

  fun run () : bool =
    let
      fun one (name, ok) =
        (print ((if ok then "[PASS] " else "[FAIL] ") ^ name ^ "\n"); ok)
      val results = List.map one cases
      val passed = List.length (List.filter (fn b => b) results)
      val _ = print ("slice_f: " ^ Int.toString passed ^ "/" ^
                     Int.toString (List.length results) ^ " passed\n")
    in
      passed = List.length results
    end
end;

val _ = if SliceF_ReflectionRules.run () then ()
        else raise Fail "slice_f_reflection_rules: assertion failure";
