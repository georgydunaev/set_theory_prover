(* ========================================================================== *)
(* program/types/universe_definitions.ML                                      *)
(*                                                                            *)
(* HOL4-Inspired Safe Conservative Definitions for Grothendieck Universe      *)
(* and 1-Level-Deep Universe-Related Symbols in Variant 1 (newchecker.ML)     *)
(*                                                                            *)
(* All universe-related definitions (DefUniversalClass, DefSubclass,          *)
(* DefTransitiveClass, DefPowerClass, DefCardLess, DefHereditaryClass,        *)
(* DefPowerfulClass, DefPairfulClass, DefTightClass, DefUnorderedPair,        *)
(* DefInductiveClass, DefOmega, DefGrothendieckUniverse) are safely           *)
(* registered via the opaque KernelDefinitions :> KERNEL_DEFINITIONS          *)
(* structure, avoiding Prf_p constructor bloat while enforcing HOL4           *)
(* conservative extension checks (distinct variables, LHS variable            *)
(* completeness, FV(RHS) c= FV(LHS), and non-circularity).                    *)
(* ========================================================================== *)

(* 1. 3.05 DefUniversalClass: V = {x | Top} *)
val def_universal_class_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_class_definition {
      name = "DefUniversalClass",
      params = [],
      extra_bound = [LVariable_id vx],
      lhs = fn _ => EInject (HC CpSets),
      rhs = fn _ => fn [lvx] =>
        EInject (HC (CpKappa (Fm_LBound_id (LBound_id (lvx, EInject (HP TpTop))))))
       | _ => raise (excErr "DefUniversalClass: arity mismatch")
    }
  end;

fun universal_class_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_universal_class_cert;

(* 2. 3.06 DefSubclass: forall (X:Class) (Y:Class), (X c= Y) <-> forall (a:Class), ((a in X) -> (a in Y)) *)
val def_subclass_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_pred_definition {
      name = "DefSubclass",
      params = [LVariable_id vX, LVariable_id vY],
      extra_bound = [LVariable_id va],
      lhs = fn [X, Y] => EInject (HP (TpSub (X, Y)))
             | _ => raise (excErr "DefSubclass: arity mismatch"),
      rhs = fn [X, Y] => (fn [LVariable_id a] =>
        Fora (TyVariable_id (a, TClass))
          (EInject (HP (TpImpl (
            EInject (HP (TpIn (EVar a, X))),
            EInject (HP (TpIn (EVar a, Y)))
          ))))
       | _ => raise (excErr "DefSubclass: extra_bound mismatch"))
       | _ => raise (excErr "DefSubclass: params mismatch")
    }
  end;

(* 3. 3.15 DefTransitiveClass: forall (A:Class), (A transitive) <-> forall (B:Class), ((B in A) -> (B c= A)) *)
val def_transitive_class_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_pred_definition {
      name = "DefTransitiveClass",
      params = [LVariable_id vA],
      extra_bound = [LVariable_id vB],
      lhs = fn [A] => EInject (HP (TpTrans A))
             | _ => raise (excErr "DefTransitiveClass: arity mismatch"),
      rhs = fn [A] => (fn [LVariable_id B] =>
        Fora (TyVariable_id (B, TClass))
          (EInject (HP (TpImpl (
            EInject (HP (TpIn (EVar B, A))),
            EInject (HP (TpSub (EVar B, A)))
          ))))
       | _ => raise (excErr "DefTransitiveClass: extra_bound mismatch"))
       | _ => raise (excErr "DefTransitiveClass: params mismatch")
    }
  end;

fun trans_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_transitive_class_cert;

(* 4. 3.16 DefPowerClass: forall (K:Class), Pow(K) = {x | x c= K} *)
val def_power_class_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_class_definition {
      name = "DefPowerClass",
      params = [LVariable_id vK],
      extra_bound = [LVariable_id vx],
      lhs = fn [K] => EInject (HC (CpPower K))
             | _ => raise (excErr "DefPowerClass: arity mismatch"),
      rhs = fn [K] => (fn [LVariable_id x] =>
        EInject (HC (CpKappa (Fm_LBound_id (LBound_id (
          LVariable_id x,
          EInject (HP (TpSub (EVar x, K)))
        )))))
       | _ => raise (excErr "DefPowerClass: extra_bound mismatch"))
       | _ => raise (excErr "DefPowerClass: params mismatch")
    }
  end;

(* 5. 3.42 DefCardLess: forall (A:Class) (B:Class), (A < B) <-> ~(B <= A) *)
val def_card_less_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_pred_definition {
      name = "DefCardLess",
      params = [LVariable_id vA, LVariable_id vB],
      extra_bound = [],
      lhs = fn [A, B] => EInject (HP (TpLess (A, B)))
             | _ => raise (excErr "DefCardLess: arity mismatch"),
      rhs = fn [A, B] => (fn _ =>
        EInject (HP (TpNeg (EInject (HP (TpLessEq (B, A)))))))
       | _ => raise (excErr "DefCardLess: params mismatch")
    }
  end;

(* 6. 3.44 DefHereditaryClass:
      forall (A:Class), (A Hereditary) <-> forall (B:Class), ((B in A) -> forall (X:Class), ((X c= B) -> (X in A))) *)
val def_hereditary_class_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_pred_definition {
      name = "DefHereditaryClass",
      params = [LVariable_id vA],
      extra_bound = [LVariable_id vB, LVariable_id vX],
      lhs = fn [A] => EInject (HP (TpHereditary A))
             | _ => raise (excErr "DefHereditaryClass: arity mismatch"),
      rhs = fn [A] => (fn [LVariable_id B, LVariable_id X] =>
        Fora (TyVariable_id (B, TClass))
          (EInject (HP (TpImpl (
            EInject (HP (TpIn (EVar B, A))),
            Fora (TyVariable_id (X, TClass))
              (EInject (HP (TpImpl (
                EInject (HP (TpSub (EVar X, EVar B))),
                EInject (HP (TpIn (EVar X, A)))
              ))))
          ))))
       | _ => raise (excErr "DefHereditaryClass: extra_bound mismatch"))
       | _ => raise (excErr "DefHereditaryClass: params mismatch")
    }
  end;

fun hereditary_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_hereditary_class_cert;

(* 7. 3.45 DefPowerfulClass:
      forall (U:Class), (U Powerful) <-> forall (B:Class), ((B in U) -> (Pow(B) in U)) *)
val def_powerful_class_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_pred_definition {
      name = "DefPowerfulClass",
      params = [LVariable_id vU],
      extra_bound = [LVariable_id vB],
      lhs = fn [U] => EInject (HP (TpPowerful U))
             | _ => raise (excErr "DefPowerfulClass: arity mismatch"),
      rhs = fn [U] => (fn [LVariable_id B] =>
        Fora (TyVariable_id (B, TClass))
          (EInject (HP (TpImpl (
            EInject (HP (TpIn (EVar B, U))),
            EInject (HP (TpIn (EInject (HC (CpPower (EVar B))), U)))
          ))))
       | _ => raise (excErr "DefPowerfulClass: extra_bound mismatch"))
       | _ => raise (excErr "DefPowerfulClass: params mismatch")
    }
  end;

fun powerful_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_powerful_class_cert;

(* 8. 3.46 DefPairfulClass:
      forall (U:Class), (U Pairful) <-> forall (A:Class) (B:Class), (((A in U) /\ (B in U)) -> ({A,B} in U)) *)
val def_pairful_class_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_pred_definition {
      name = "DefPairfulClass",
      params = [LVariable_id vU],
      extra_bound = [LVariable_id vA, LVariable_id vB],
      lhs = fn [U] => EInject (HP (TpPairful U))
             | _ => raise (excErr "DefPairfulClass: arity mismatch"),
      rhs = fn [U] => (fn [LVariable_id A, LVariable_id B] =>
        Fora (TyVariable_id (A, TClass))
          (Fora (TyVariable_id (B, TClass))
            (EInject (HP (TpImpl (
              EInject (HP (TpAnd (
                EInject (HP (TpIn (EVar A, U))),
                EInject (HP (TpIn (EVar B, U)))
              ))),
              EInject (HP (TpIn (EInject (HC (CpUPair (EVar A, EVar B))), U)))
            )))))
       | _ => raise (excErr "DefPairfulClass: extra_bound mismatch"))
       | _ => raise (excErr "DefPairfulClass: params mismatch")
    }
  end;

fun pairful_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_pairful_class_cert;

(* 9. 3.47 DefTightClass:
      forall (U:Class), (U Tight) <-> forall (B:Class), ((B c= U) -> ((B < U) <-> (B in U))) *)
val def_tight_class_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_pred_definition {
      name = "DefTightClass",
      params = [LVariable_id vU],
      extra_bound = [LVariable_id vB],
      lhs = fn [U] => EInject (HP (TpTight U))
             | _ => raise (excErr "DefTightClass: arity mismatch"),
      rhs = fn [U] => (fn [LVariable_id B] =>
        Fora (TyVariable_id (B, TClass))
          (EInject (HP (TpImpl (
            EInject (HP (TpSub (EVar B, U))),
            EInject (HP (TpIff (
              EInject (HP (TpLess (EVar B, U))),
              EInject (HP (TpIn (EVar B, U)))
            )))
          ))))
       | _ => raise (excErr "DefTightClass: extra_bound mismatch"))
       | _ => raise (excErr "DefTightClass: params mismatch")
    }
  end;

fun tight_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_tight_class_cert;

(* 10. 3.49 DefUnorderedPair:
       forall (a:Class) (b:Class), {a, b} = {x | (x = a) \/ (x = b)} *)
val def_upair_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_class_definition {
      name = "DefUnorderedPair",
      params = [LVariable_id va, LVariable_id vb],
      extra_bound = [LVariable_id vx],
      lhs = fn [a, b] => EInject (HC (CpUPair (a, b)))
             | _ => raise (excErr "DefUnorderedPair: arity mismatch"),
      rhs = fn [a, b] => (fn [LVariable_id x] =>
        EInject (HC (CpKappa (mkka x (EInject (HP (TpOr (
          EInject (HP (TpEq (EVar x, a))),
          EInject (HP (TpEq (EVar x, b)))
        )))))))
       | _ => raise (excErr "DefUnorderedPair: extra_bound mismatch"))
       | _ => raise (excErr "DefUnorderedPair: params mismatch")
    }
  end;

(* 11. 3.50 DefNaturalNumberModels:
       forall (M:Class), NatModel(M) <-> ((emptyset in M) /\ forall (n:Class), ((n in M) -> ((n U {n}) in M))) *)
val def_natural_number_models_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_pred_definition {
      name = "DefNaturalNumberModels",
      params = [LVariable_id vM],
      extra_bound = [LVariable_id vn],
      lhs = fn [M] => EInject (HP (TpSymbol ("NatModel", false, [EInject (HLO (VClass M))])))
             | _ => raise (excErr "DefNaturalNumberModels: arity mismatch"),
      rhs = fn [M] => (fn [LVariable_id n] =>
        EInject (HP (TpAnd (
          EInject (HP (TpIn (eEmptySet, M))),
          Fora (TyVariable_id (n, TClass))
            (EInject (HP (TpImpl (
              EInject (HP (TpIn (EVar n, M))),
              EInject (HP (TpIn (
                EInject (HC (CpBinUnion (EVar n, EInject (HC (CpSingleton (EVar n)))))),
                M
              )))
            ))))
        )))
       | _ => raise (excErr "DefNaturalNumberModels: extra_bound mismatch"))
       | _ => raise (excErr "DefNaturalNumberModels: params mismatch")
    }
  end;

fun natural_number_models_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_natural_number_models_cert;

(* 12. 3.55 DefInductiveClass:
       forall (X:Class), (X Ind) <-> ((emptyset in X) /\ forall (a:Class), ((a in X) -> ((a U {a}) in X))) *)
val def_inductive_class_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_pred_definition {
      name = "DefInductiveClass",
      params = [LVariable_id vX],
      extra_bound = [LVariable_id va],
      lhs = fn [X] => EInject (HP (TpInd X))
             | _ => raise (excErr "DefInductiveClass: arity mismatch"),
      rhs = fn [X] => (fn [LVariable_id a] =>
        EInject (HP (TpAnd (
          EInject (HP (TpIn (eEmptySet, X))),
          Fora (TyVariable_id (a, TClass))
            (EInject (HP (TpImpl (
              EInject (HP (TpIn (EVar a, X))),
              EInject (HP (TpIn (
                EInject (HC (CpBinUnion (EVar a, EInject (HC (CpSingleton (EVar a)))))),
                X
              )))
            ))))
        )))
       | _ => raise (excErr "DefInductiveClass: extra_bound mismatch"))
       | _ => raise (excErr "DefInductiveClass: params mismatch")
    }
  end;

fun ind_def_entry_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_inductive_class_cert;

(* 12. 3.56 DefOmega:
       forall (x:Class), ((x in omega) <-> forall (Q:Class), ((Q Ind) -> (x in Q))) *)
val def_omega_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_membership_class_definition {
      name = "DefOmega",
      params = [],
      elem_var = LVariable_id vx,
      extra_bound = [LVariable_id vQ],
      lhs_class = fn _ => eOmega,
      rhs = fn _ => fn elem_term => (fn [LVariable_id Q] =>
        Fora (TyVariable_id (Q, TClass))
          (EInject (HP (TpImpl (
            EInject (HP (TpInd (EVar Q))),
            EInject (HP (TpIn (elem_term, EVar Q)))
          ))))
       | _ => raise (excErr "DefOmega: extra_bound mismatch"))
    }
  end;

fun omega_def_entry_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_omega_cert;

(* 13. 3.68 DefGrothendieckUniverse:
       forall (U:Class), (U universe) <->
         (((omega in U) /\ (((U transitive) /\ (U Hereditary)) /\ ((U Powerful) /\ (U Tight)))) /\ (U Pairful)) *)
val def_grothendieck_universe_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_pred_definition {
      name = "DefGrothendieckUniverse",
      params = [LVariable_id vU],
      extra_bound = [],
      lhs = fn [U] => EInject (HP (TpUniverse U))
             | _ => raise (excErr "DefGrothendieckUniverse: arity mismatch"),
      rhs = fn [U] => (fn _ =>
        let
          val kon =
            EInject (HP (TpAnd (
              EInject (HP (TpIn (eOmega, U))),
              EInject (HP (TpAnd (
                EInject (HP (TpAnd (
                  EInject (HP (TpTrans U)),
                  EInject (HP (TpHereditary U))
                ))),
                EInject (HP (TpAnd (
                  EInject (HP (TpPowerful U)),
                  EInject (HP (TpTight U))
                )))
              )))
            )))
        in
          EInject (HP (TpAnd (kon, EInject (HP (TpPairful U)))))
        end)
       | _ => raise (excErr "DefGrothendieckUniverse: params mismatch")
    }
  end;

fun universe_def_entry_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_grothendieck_universe_cert;

(* 14. 3.69 #ThmUniversalClassIsUniverse:
       Formula (V universe) and its formal kernel proof from the conservative
       definitions above and foundational NBG/MK axioms. *)
fun v_universe_thm_entry_fm () : Truth.Expression =
  let
    open GlobVar
  in
    EInject (HP (TpUniverse (EInject (HC CpSets))))
  end;

val (
  v_universe_lemma_in_v_to_set,
  v_universe_lemma_set_to_in_v,
  v_universe_lemma_1_omega_in_v,
  v_universe_lemma_2_transitive,
  v_universe_lemma_3_hereditary,
  v_universe_lemma_4_powerful,
  v_universe_lemma_5_tight,
  v_universe_lemma_6_pairful,
  v_universe_def_inst,
  v_universe_thm,
  v_universe_axm_backup
) =
  let
    open GlobVar
    val _ = mute ()
    val lvX = LVariable_id vX
    val lvY = LVariable_id vY
    val lvU = LVariable_id vU
    fun lo_class c = EInject (HLO (VClass c))
    fun ctx1 f = Ctx_EQuote (XCtx [f])
    fun def_to_elim (th_iff: Thm) : Thm -> Thm =
      impl_to_infer (iff_elim_right_I th_iff)
    fun iff_intro_empty (A: Truth.Expression) (B: Truth.Expression) (th_ab: Thm) (th_ba: Thm) : Thm =
      impl_to_infer (iff_elim1 A B) (AndR th_ab th_ba)

    (* 0. Characterization of V: forall (x:Class), ((x in V) -> (x set)) and forall (x:Class), ((x set) -> (x in V)) *)
    val b_top = LBound_id (LVariable_id vx, Top)
    val kappa_top = CKappa (Fm_LBound_id b_top)
    val th_v_def = Thm.KernelDef def_universal_class_cert [LVariable_id vx]
    val th_lis_1 = inst (lo_class eSets) (LeftInSoundAx lvX lvY (LVariable_id vz))
    val th_lis_2 = inst (lo_class kappa_top) th_lis_1
    val th_forall_z_iff = MP th_v_def th_lis_2
    val th_x_in_v_iff_kappa = inst (lo_class ctx) th_forall_z_iff
    val th_x_in_kappa_iff = ComprAx b_top

    val fm_x_in_v = In ctx eSets
    val fm_x_set = Set ctx
    val c_x_in_v = ctx1 fm_x_in_v
    val c_x_set = ctx1 fm_x_set

    val s1 = def_to_elim (Weak c_x_in_v th_x_in_v_iff_kappa) (Ident Fau fm_x_in_v)
    val s2 = def_to_elim (Weak c_x_in_v th_x_in_kappa_iff) s1
    val s3 = and_elim1_I s2
    val th_in_v_to_set = ForaR (Fm_EQuote (Impl fm_x_in_v fm_x_set)) vx vx TClass (ImplR s3)

    val s4 = AndR (Ident Fau fm_x_set) (Weak c_x_set (A13 ectx))
    val s5 = def_to_intro (Weak c_x_set th_x_in_kappa_iff) s4
    val s6 = def_to_intro (Weak c_x_set th_x_in_v_iff_kappa) s5
    val th_set_to_in_v = ForaR (Fm_EQuote (Impl fm_x_set fm_x_in_v)) vx vx TClass (ImplR s6)

    fun in_v_to_set_at (t: Class.Expression) : Thm = inst (lo_class t) th_in_v_to_set
    fun set_to_in_v_at (t: Class.Expression) : Thm = inst (lo_class t) th_set_to_in_v

    (* 1. (omega in V) *)
    val th_1_omega_in_v = MP (OmegaSetAx ()) (set_to_in_v_at eOmega)

    (* 2. (V transitive) *)
    val fm_a_in_B = In cta ctB
    val fm_a_in_V = In cta eSets
    val c_a_in_B = ctx1 fm_a_in_B
    val t1 = ExisR (Fm_EQuote (In cta ctY)) (lo_class ctB) vY (Ident Fau fm_a_in_B)
    val t2 = def_to_intro (Weak c_a_in_B (inst (lo_class cta) (SetDef lva lvY))) t1
    val t3 = MP t2 (Weak c_a_in_B (set_to_in_v_at cta))
    val t4 = ForaR (Fm_EQuote (Impl fm_a_in_B fm_a_in_V)) va va TClass (ImplR t3)
    val th_sub_BV_def = inst (lo_class eSets) (inst (lo_class ctB) (Thm.KernelDef def_subclass_cert [lvX, lvY, lva]))
    val t5 = def_to_intro th_sub_BV_def t4
    val fm_B_in_V = In ctB eSets
    val fm_B_sub_V = Sub ctB eSets
    val t6 = ForaR (Fm_EQuote (Impl fm_B_in_V fm_B_sub_V)) vB vB TClass (ImplR (Weak (ctx1 fm_B_in_V) t5))
    val th_2_transitive = def_to_intro (inst (lo_class eSets) (Thm.KernelDef def_transitive_class_cert [lvA, lvB])) t6

    (* 3. (V Hereditary) *)
    val fm_X_sub_B = Sub ctX ctB
    val fm_X_in_V = In ctX eSets
    val c_XB = Ctx_EQuote (XCtx [fm_X_sub_B, fm_B_in_V])
    val h1 = InCtx (ctx1 fm_B_in_V) (Ident Fau fm_X_sub_B)
    val h2 = Weak (ctx1 fm_X_sub_B) (Ident Fau fm_B_in_V)
    val h3 = MP h2 (Weak c_XB (in_v_to_set_at ctB))
    val h4 = AndR h1 h3
    val th_hered_XB = inst (lo_class ctB) (inst (lo_class ctX) (HeredityAx lvA lvY))
    val h5 = MP h4 (Weak c_XB th_hered_XB)
    val h6 = MP h5 (Weak c_XB (set_to_in_v_at ctX))
    val h7 = ForaR (Fm_EQuote (Impl fm_X_sub_B fm_X_in_V)) vX vX TClass (ImplR h6)
    val h8 = ImplR h7
    val fm_hered_B = Impl fm_B_in_V (Fora (TyVariable_id (vX, TClass)) (Impl fm_X_sub_B fm_X_in_V))
    val h9 = ForaR (Fm_EQuote fm_hered_B) vB vB TClass h8
    val th_3_hereditary = def_to_intro (inst (lo_class eSets) (Thm.KernelDef def_hereditary_class_cert [lvA, lvB, lvX])) h9

    (* 4. (V Powerful) *)
    val powB = Power ctB
    val fm_powB_in_V = In powB eSets
    val c_B_in_V = ctx1 fm_B_in_V
    val p1 = MP (Ident Fau fm_B_in_V) (Weak c_B_in_V (in_v_to_set_at ctB))
    val p2 = MP p1 (Weak c_B_in_V (PowSetAx ctB))
    val p3 = MP p2 (Weak c_B_in_V (set_to_in_v_at powB))
    val p4 = ForaR (Fm_EQuote (Impl fm_B_in_V fm_powB_in_V)) vB vB TClass (ImplR p3)
    val th_4_powerful = def_to_intro (inst (lo_class eSets) (Thm.KernelDef def_powerful_class_cert [lvU, lvB])) p4

    (* 5. (V Tight) *)
    val fm_B_less_V = EInject (HP (TpLess (ctB, eSets)))
    val th_sl_B = inst (lo_class ctB) (SizeLimAx lvX)
    val th_co_BV = inst (lo_class eSets) (inst (lo_class ctB) (CardLessOrderAx lvX lvY))
    val c_B_less_V = ctx1 fm_B_less_V
    val tg1 = def_to_intro (Weak c_B_less_V th_co_BV) (Ident Fau fm_B_less_V)
    val tg2 = def_to_intro (Weak c_B_less_V th_sl_B) tg1
    val th_less_to_in = ImplR tg2
    val tg3 = def_to_elim (Weak c_B_in_V th_sl_B) (Ident Fau fm_B_in_V)
    val tg4 = def_to_elim (Weak c_B_in_V th_co_BV) tg3
    val th_in_to_less = ImplR tg4
    val th_less_iff_in = iff_intro_empty fm_B_less_V fm_B_in_V th_less_to_in th_in_to_less
    val tg5 = ImplR (Weak (ctx1 fm_B_sub_V) th_less_iff_in)
    val fm_tight_B = Impl fm_B_sub_V (Iff fm_B_less_V fm_B_in_V)
    val tg6 = ForaR (Fm_EQuote fm_tight_B) vB vB TClass tg5
    val th_5_tight = def_to_intro (inst (lo_class eSets) (Thm.KernelDef def_tight_class_cert [lvU, lvB])) tg6

    (* 6. (V Pairful) *)
    val upair_AB = EInject (HC (CpUPair (ctA, ctB)))
    val fm_A_in_V = In ctA eSets
    val fm_AB_in_V = And fm_A_in_V fm_B_in_V
    val fm_upair_in_V = In upair_AB eSets
    val c_AB_in_V = ctx1 fm_AB_in_V
    val pf_id = Ident Fau fm_AB_in_V
    val pf_A_in_V = and_elim1_I pf_id
    val pf_B_in_V = and_elim2_I pf_id
    val pf_A_set = MP pf_A_in_V (Weak c_AB_in_V (in_v_to_set_at ctA))
    val pf_B_set = MP pf_B_in_V (Weak c_AB_in_V (in_v_to_set_at ctB))
    val pf_AB_set = AndR pf_A_set pf_B_set
    val th_pair_set_AB = inst (lo_class ctB) (inst (lo_class ctA) (PairSetAx lvX lvY))
    val pf_upair_set = MP pf_AB_set (Weak c_AB_in_V th_pair_set_AB)
    val pf_upair_in_V = MP pf_upair_set (Weak c_AB_in_V (set_to_in_v_at upair_AB))
    val pf_impl = ImplR pf_upair_in_V
    val fm_pf_B = Impl fm_AB_in_V fm_upair_in_V
    val pf_fora_B = ForaR (Fm_EQuote fm_pf_B) vB vB TClass pf_impl
    val fm_pf_AB = Fora (TyVariable_id (vB, TClass)) fm_pf_B
    val pf_fora_AB = ForaR (Fm_EQuote fm_pf_AB) vA vA TClass pf_fora_B
    val th_6_pairful = def_to_intro (inst (lo_class eSets) (Thm.KernelDef def_pairful_class_cert [lvU, lvA, lvB])) pf_fora_AB

    (* Combine the 6 conjuncts into Universe(V) via 3.68 DefGrothendieckUniverse *)
    val th_23 = AndR th_2_transitive th_3_hereditary
    val th_45 = AndR th_4_powerful th_5_tight
    val th_2345 = AndR th_23 th_45
    val th_12345 = AndR th_1_omega_in_v th_2345
    val th_all6 = AndR th_12345 th_6_pairful
    val th_univ_def_V = inst (lo_class eSets) (Thm.KernelDef def_grothendieck_universe_cert [lvU])
    val th_v_univ = def_to_intro th_univ_def_V th_all6

    (* Verify through the 3-pass proof pipeline & slow_check at load time *)
    val (checked_thm, _) = Thm.checkPipeline (Thm.prf th_v_univ)
    val slow_checked_thm = Thm.slow_check (Thm.prf th_v_univ)
    val expected_stmt = Stmt_Expression Fau ectx (Fm_EQuote (v_universe_thm_entry_fm ()))
    val _ =
      if Thm.Stmt_Expression checked_thm = expected_stmt andalso
         Thm.Stmt_Expression slow_checked_thm = expected_stmt then ()
      else raise Fail "Kernel proof check failed for 3.69 ThmUniversalClassIsUniverse"
    val th_axm_backup = VUniverseAx ()
    val _ = unmute ()
  in
    (fn () => th_in_v_to_set,
     fn () => th_set_to_in_v,
     fn () => th_1_omega_in_v,
     fn () => th_2_transitive,
     fn () => th_3_hereditary,
     fn () => th_4_powerful,
     fn () => th_5_tight,
     fn () => th_6_pairful,
     fn () => th_univ_def_V,
     fn () => th_v_univ,
     fn () => th_axm_backup)
  end;

fun v_universe_thm_proof () : Thm = v_universe_thm ();

(* 15. 3.35 DefSemiSingleton:
       forall (s:Class), (s semi-singleton) <-> forall (x:Class) (y:Class), (((x in s) /\ (y in s)) -> (x = y)) *)
val def_semi_singleton_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_pred_definition {
      name = "DefSemiSingleton",
      params = [LVariable_id vs],
      extra_bound = [LVariable_id vx, LVariable_id vy],
      lhs = fn [s] => EInject (HP (TpSymbol ("semi-singleton", true, [EInject (HLO (VClass s))])))
             | _ => raise (excErr "DefSemiSingleton: arity mismatch"),
      rhs = fn [s] => (fn [LVariable_id x, LVariable_id y] =>
        Fora (TyVariable_id (x, TClass))
          (Fora (TyVariable_id (y, TClass))
            (EInject (HP (TpImpl (
              EInject (HP (TpAnd (
                EInject (HP (TpIn (EVar x, s))),
                EInject (HP (TpIn (EVar y, s)))
              ))),
              EInject (HP (TpEq (EVar x, EVar y)))
            )))))
       | _ => raise (excErr "DefSemiSingleton: extra_bound mismatch"))
       | _ => raise (excErr "DefSemiSingleton: params mismatch")
    }
  end;

fun semi_singleton_def_entry_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_semi_singleton_cert;

(* 16. 3.36 DefSemiSingletonSubclass:
       forall (s:Class) (A:Class), (s sss A) <-> (((s semi-singleton) /\ (s c= A))) *)
val def_sss_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_pred_definition {
      name = "DefSemiSingletonSubclass",
      params = [LVariable_id vs, LVariable_id vA],
      extra_bound = [],
      lhs = fn [s, A] => EInject (HP (TpSymbol ("sss", true, [EInject (HLO (VClass s)), EInject (HLO (VClass A))])))
             | _ => raise (excErr "DefSemiSingletonSubclass: arity mismatch"),
      rhs = fn [s, A] => (fn _ =>
        EInject (HP (TpAnd (
          EInject (HP (TpSymbol ("semi-singleton", true, [EInject (HLO (VClass s))]))),
          EInject (HP (TpSub (s, A)))
        ))))
       | _ => raise (excErr "DefSemiSingletonSubclass: params mismatch")
    }
  end;

fun sss_def_entry_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_sss_cert;

(* 17. DefIsSet: forall (B:Class), (B set) <-> exists (x:Class), (B in x) *)
val def_set_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_pred_definition {
      name = "DefIsSet",
      params = [LVariable_id vB],
      extra_bound = [LVariable_id vx],
      lhs = fn [B] => EInject (HP (TpSet B))
             | _ => raise (excErr "DefIsSet: arity mismatch"),
      rhs = fn [B] => (fn [LVariable_id x] =>
        Exis (TyVariable_id (x, TClass))
          (EInject (HP (TpIn (B, EVar x))))
       | _ => raise (excErr "DefIsSet: extra_bound mismatch"))
       | _ => raise (excErr "DefIsSet: params mismatch")
    }
  end;

fun set_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_set_cert;

(* 18. DefClassEq: forall (A:Class) (B:Class), (A = B) <-> ((A c= B) /\ (B c= A)) *)
val def_classeq_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_pred_definition {
      name = "DefClassEq",
      params = [LVariable_id vA, LVariable_id vB],
      extra_bound = [],
      lhs = fn [A, B] => EInject (HP (TpEq (A, B)))
             | _ => raise (excErr "DefClassEq: arity mismatch"),
      rhs = fn [A, B] => (fn _ =>
        EInject (HP (TpAnd (
          EInject (HP (TpSub (A, B))),
          EInject (HP (TpSub (B, A)))
        )))
       | _ => raise (excErr "DefClassEq: extra_bound mismatch"))
       | _ => raise (excErr "DefClassEq: params mismatch")
    }
  end;

fun classeq_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_classeq_cert;

(* 19. DefSingleton: forall (a:Class), {a} = {x | x = a} *)
val def_singleton_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_class_definition {
      name = "DefSingleton",
      params = [LVariable_id va],
      extra_bound = [LVariable_id vx],
      lhs = fn [a] => EInject (HC (CpSingleton a))
             | _ => raise (excErr "DefSingleton: arity mismatch"),
      rhs = fn [a] => (fn [LVariable_id x] =>
        EInject (HC (CpKappa (Fm_LBound_id (LBound_id (
          LVariable_id x,
          EInject (HP (TpEq (EVar x, a)))
        )))))
       | _ => raise (excErr "DefSingleton: extra_bound mismatch"))
       | _ => raise (excErr "DefSingleton: params mismatch")
    }
  end;

fun singleton_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_singleton_cert;

(* 20. DefBinaryUnion: forall (A:Class) (B:Class), (A u B) = {x | (x in A) \/ (x in B)} *)
val def_binunion_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_class_definition {
      name = "DefBinaryUnion",
      params = [LVariable_id vA, LVariable_id vB],
      extra_bound = [LVariable_id vx],
      lhs = fn [A, B] => EInject (HC (CpBinUnion (A, B)))
             | _ => raise (excErr "DefBinaryUnion: arity mismatch"),
      rhs = fn [A, B] => (fn [LVariable_id x] =>
        EInject (HC (CpKappa (Fm_LBound_id (LBound_id (
          LVariable_id x,
          EInject (HP (TpOr (
            EInject (HP (TpIn (EVar x, A))),
            EInject (HP (TpIn (EVar x, B)))
          )))
        )))))
       | _ => raise (excErr "DefBinaryUnion: extra_bound mismatch"))
       | _ => raise (excErr "DefBinaryUnion: params mismatch")
    }
  end;

fun binunion_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_binunion_cert;

(* 21. DefBinaryInter: forall (A:Class) (B:Class), (A n B) = {x | (x in A) /\ (x in B)} *)
val def_bininter_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_class_definition {
      name = "DefBinaryInter",
      params = [LVariable_id vA, LVariable_id vB],
      extra_bound = [LVariable_id vx],
      lhs = fn [A, B] => EInject (HC (CpBinInter (A, B)))
             | _ => raise (excErr "DefBinaryInter: arity mismatch"),
      rhs = fn [A, B] => (fn [LVariable_id x] =>
        EInject (HC (CpKappa (Fm_LBound_id (LBound_id (
          LVariable_id x,
          EInject (HP (TpAnd (
            EInject (HP (TpIn (EVar x, A))),
            EInject (HP (TpIn (EVar x, B)))
          )))
        )))))
       | _ => raise (excErr "DefBinaryInter: extra_bound mismatch"))
       | _ => raise (excErr "DefBinaryInter: params mismatch")
    }
  end;

fun bininter_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_bininter_cert;

(* 22. DefIsSingleton: forall (s:Class), (s singleton) <-> exists! (x:Class), (x in s) *)
val def_is_singleton_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_pred_definition {
      name = "DefIsSingleton",
      params = [LVariable_id vs],
      extra_bound = [LVariable_id vx],
      lhs = fn [s] => EInject (HP (TpSingleton s))
             | _ => raise (excErr "DefIsSingleton: arity mismatch"),
      rhs = fn [s] => (fn [LVariable_id x] =>
        EInject (HP (TpExisUniq (Fm_TyBound_id (TyBound_id (
          TyVariable_id (x, TClass),
          EInject (HP (TpIn (EVar x, s)))
        )))))
       | _ => raise (excErr "DefIsSingleton: extra_bound mismatch"))
       | _ => raise (excErr "DefIsSingleton: params mismatch")
    }
  end;

fun is_singleton_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_is_singleton_cert;

(* 23. DefFlat: forall (A:Class), (A flat) <-> forall (x:Class), ((x in A) -> (x set)) *)
val def_flat_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_pred_definition {
      name = "DefFlat",
      params = [LVariable_id vA],
      extra_bound = [LVariable_id vx],
      lhs = fn [A] => EInject (HP (TpFlat A))
             | _ => raise (excErr "DefFlat: arity mismatch"),
      rhs = fn [A] => (fn [LVariable_id x] =>
        Fora (TyVariable_id (x, TClass))
          (EInject (HP (TpImpl (
            EInject (HP (TpIn (EVar x, A))),
            EInject (HP (TpSet (EVar x)))
          ))))
       | _ => raise (excErr "DefFlat: extra_bound mismatch"))
       | _ => raise (excErr "DefFlat: params mismatch")
    }
  end;

fun flat_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_flat_cert;

(* 24. DefFamily: forall (A:Class), (A family) <-> forall (x:Class), ((x in A) -> exists (y:Class), (x in y)) *)
val def_family_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_pred_definition {
      name = "DefFamily",
      params = [LVariable_id vA],
      extra_bound = [LVariable_id vx, LVariable_id vy],
      lhs = fn [A] => EInject (HP (TpFamily A))
             | _ => raise (excErr "DefFamily: arity mismatch"),
      rhs = fn [A] => (fn [LVariable_id x, LVariable_id y] =>
        Fora (TyVariable_id (x, TClass))
          (EInject (HP (TpImpl (
            EInject (HP (TpIn (EVar x, A))),
            Exis (TyVariable_id (y, TClass))
              (EInject (HP (TpIn (EVar x, EVar y))))
          ))))
       | _ => raise (excErr "DefFamily: extra_bound mismatch"))
       | _ => raise (excErr "DefFamily: params mismatch")
    }
  end;

fun family_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_family_cert;

(* 25. DefClassFunction: forall (F:Class), (F class_function) <-> forall (x:Class) (y:Class) (z:Class),
       (((x, y) in F /\ (x, z) in F) -> (y = z)) *)
val def_class_function_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_pred_definition {
      name = "DefClassFunction",
      params = [LVariable_id vF],
      extra_bound = [LVariable_id vx, LVariable_id vy, LVariable_id vz],
      lhs = fn [F] => EInject (HP (TpClassFunc F))
             | _ => raise (excErr "DefClassFunction: arity mismatch"),
      rhs = fn [F] => (fn [LVariable_id x, LVariable_id y, LVariable_id z] =>
        Fora (TyVariable_id (x, TClass))
          (Fora (TyVariable_id (y, TClass))
            (Fora (TyVariable_id (z, TClass))
              (EInject (HP (TpImpl (
                EInject (HP (TpAnd (
                  EInject (HP (TpIn (EInject (HC (CpOPair (EVar x, EVar y))), F))),
                  EInject (HP (TpIn (EInject (HC (CpOPair (EVar x, EVar z))), F)))
                ))),
                EInject (HP (TpEq (EVar y, EVar z)))
              ))))))
       | _ => raise (excErr "DefClassFunction: extra_bound mismatch"))
       | _ => raise (excErr "DefClassFunction: params mismatch")
    }
  end;

fun class_function_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_class_function_cert;

(* 26. DefInjective: forall (F:Class), (F injective) <-> forall (x:Class) (y:Class) (z:Class),
       (((x, z) in F /\ (y, z) in F) -> (x = y)) *)
val def_injective_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_pred_definition {
      name = "DefInjective",
      params = [LVariable_id vF],
      extra_bound = [LVariable_id vx, LVariable_id vy, LVariable_id vz],
      lhs = fn [F] => EInject (HP (TpInjective F))
             | _ => raise (excErr "DefInjective: arity mismatch"),
      rhs = fn [F] => (fn [LVariable_id x, LVariable_id y, LVariable_id z] =>
        Fora (TyVariable_id (x, TClass))
          (Fora (TyVariable_id (y, TClass))
            (Fora (TyVariable_id (z, TClass))
              (EInject (HP (TpImpl (
                EInject (HP (TpAnd (
                  EInject (HP (TpIn (EInject (HC (CpOPair (EVar x, EVar z))), F))),
                  EInject (HP (TpIn (EInject (HC (CpOPair (EVar y, EVar z))), F)))
                ))),
                EInject (HP (TpEq (EVar x, EVar y)))
              ))))))
       | _ => raise (excErr "DefInjective: extra_bound mismatch"))
       | _ => raise (excErr "DefInjective: params mismatch")
    }
  end;

fun injective_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_injective_cert;

(* 27. DefFunction: forall (F:Class), (F func) <-> ((F class_function) /\ (F set)) *)
val def_function_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_pred_definition {
      name = "DefFunction",
      params = [LVariable_id vF],
      extra_bound = [],
      lhs = fn [F] => EInject (HP (TpFunc F))
             | _ => raise (excErr "DefFunction: arity mismatch"),
      rhs = fn [F] => (fn _ =>
        EInject (HP (TpAnd (
          EInject (HP (TpClassFunc F)),
          EInject (HP (TpSet F))
        )))
       | _ => raise (excErr "DefFunction: extra_bound mismatch"))
       | _ => raise (excErr "DefFunction: params mismatch")
    }
  end;

fun function_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_function_cert;

(* 28. DefSetValued: forall (F:Class), (F set_valued) <-> forall (x:Class), ((x in dom(F)) -> (F(x) set)) *)
val def_set_valued_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_pred_definition {
      name = "DefSetValued",
      params = [LVariable_id vF],
      extra_bound = [LVariable_id vx],
      lhs = fn [F] => EInject (HP (TpSetValued F))
             | _ => raise (excErr "DefSetValued: arity mismatch"),
      rhs = fn [F] => (fn [LVariable_id x] =>
        Fora (TyVariable_id (x, TClass))
          (EInject (HP (TpImpl (
            EInject (HP (TpIn (EVar x, EInject (HC (CpDom F))))),
            EInject (HP (TpSet (EInject (HC (CpValOf (F, EVar x))))))
          ))))
       | _ => raise (excErr "DefSetValued: extra_bound mismatch"))
       | _ => raise (excErr "DefSetValued: params mismatch")
    }
  end;

fun set_valued_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_set_valued_cert;


