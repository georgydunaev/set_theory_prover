(* ========================================================================== *)
(* program/types/universe_definitions.ML                                      *)
(*                                                                            *)
(* HOL4-Inspired Safe Conservative Definitions for All 52 Definitions in      *)
(* Obelisk MKTD1-system / MKTD1-prover (MKTD1-framework, MKTD1-theory).       *)
(*                                                                            *)
(* Every definitional entry in program/types/entries.ML (Sections 3 and 4)    *)
(* is certified and registered via the opaque KernelDefinitions :>            *)
(* KERNEL_DEFINITIONS structure (defined in newchecker/06_definitions.ML),    *)
(* enforcing conservative extension checks (distinct variables, LHS variable  *)
(* completeness, FV(RHS) c= FV(LHS), closedness, and non-circularity) while   *)
(* routing all kernel definition proof steps through PKernelDef_prf.          *)
(*                                                                            *)
(* Note: The 4 foundational certificates def_set_cert ("def_is_set"),           *)
(* def_subclass_cert ("def_subclass"), def_classeq_cert ("def_class_eq"), and    *)
(* def_power_class_cert ("def_power_class") are registered at the bottom of     *)
(* newchecker/06_definitions.ML so they are available to 07_theorems.ML and   *)
(* 09_entries.ML before types/ is loaded.                                     *)
(* ========================================================================== *)

(* -------------------------------------------------------------------------- *)
(* 1. Re-export formula accessors for the 4 core certificates registered      *)
(*    in newchecker/06_definitions.ML                                         *)
(* -------------------------------------------------------------------------- *)

fun set_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_set_cert;

fun isSet_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_set_cert;

(* def_subclass:
   forall (X:Class) (Y:Class), (X c= Y) <-> forall (a:Class), ((a in X) -> (a in Y)) *)
fun subclass_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_subclass_cert;

(* def_class_eq:
   forall (A:Class) (B:Class), (A = B) <-> ((A c= B) /\ (B c= A)) *)
fun classeq_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_classeq_cert;

(* def_power_class:
   forall (K:Class), Pow(K) = {x | x c= K} *)
fun power_class_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_power_class_cert;

(* -------------------------------------------------------------------------- *)
(* 2. Section 3 Foundational Class & Set-Theoretic Definitions                *)
(* -------------------------------------------------------------------------- *)


fun isProper_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_proper_class_cert;


fun empty_set_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_empty_set_cert;


fun universal_class_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_universal_class_cert;


fun trans_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_transitive_class_cert;


fun ord_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_ordinal_class_cert;


fun on_def_entry_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_class_of_ordinals_cert;


fun unary_union_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_unary_union_cert;


fun unary_intersection_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_unary_intersection_cert;


fun big_domain_def_entry_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_big_domain_cert;

(* def_class_conditional:
   forall (Gamma:Ctx) (v:Variable) (psi:Fm) (A:Class) (B:Class),
     ~(v in FV(psi)) -> (W, Gamma |- (if psi then A else B fi) = {v | (psi /\ (v in A)) \/ (~psi /\ (v in B))}) *)
val def_class_conditional_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_general_definition {
      name = "def_class_conditional",
      bound_vars = [LVariable_id vGamma, LVariable_id vv, LVariable_id vpsi, LVariable_id vA, LVariable_id vB],
      body = fn [LVariable_id gGamma, LVariable_id gv, LVariable_id gpsi, LVariable_id gA, LVariable_id gB] =>
        let
          val varused = IVariable_t (EVar gv)
          val ant = EIf (EAnti (EVar gpsi), EVar gA, EVar gB)
          val fir = EInject (HP (TpAnd (EAnti (EVar gpsi), EInject (HP (TpIn (EVar varused, EVar gA))))))
          val sec = EInject (HP (TpAnd (EInject (HP (TpNeg (EAnti (EVar gpsi)))), EInject (HP (TpIn (EVar varused, EVar gB))))))
          val kon = EInject (HC (CpKappa (ClassBound varused (EInject (HP (TpOr (fir, sec)))))))
          val v_notin_FV_psi = EInject (HP (TpNeg (EInject (HP (TpIFV (EVar gv, EInject (HLT (VFm (EVar gpsi)))))))))
          val eq_stmt = EInject (HPEq (ant, kon))
          val localctx = EVar gGamma
          val holds_stmt = Holds (EInject (HA (ApStmt (Wau, localctx, Fm_EQuote eq_stmt))))
          val body_fm = Impl v_notin_FV_psi holds_stmt
        in
          Fora (TyVariable_id (gGamma, TCtx)) (
          Fora (TyVariable_id (gv, TVariable)) (
          Fora (TyVariable_id (gpsi, TTruth_Expression)) (
          Fora (TyVariable_id (gA, TClass)) (
          Fora (TyVariable_id (gB, TClass)) (
            body_fm
          )))))
        end
       | _ => raise (excErr "def_class_conditional: bound_vars mismatch")
    }
  end;

fun class_if_then_else_def_entry_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_class_conditional_cert;

(* The conditionals over types (thm_simple_conditional_true/_false, thm_dependent_conditional_true/
   _false) are theorems derived from rule IfDef since 2026-12-05 (#8183): types/type_conditionals.ML. *)


fun value_def_entry_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_value_at_arg_cert;


fun image_def_entry_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_relational_image_cert;


fun is_singleton_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_is_singleton_cert;

val is_singleton_def_entry_fm = is_singleton_def_fm;


val _ = KernelDefinitions.register_alias "def_set_valued" def_set_valued_cert;

fun set_valued_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_set_valued_cert;

val is_set_valued_def_entry_fm = set_valued_def_fm;


fun has_concentrated_def_entry_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_has_concentrated_cert;


val _ = KernelDefinitions.register_alias "def_flat" def_flat_cert;

fun flat_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_flat_cert;

val flat_def_entry_fm = flat_def_fm;


fun family_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_family_cert;

val family_def_entry_fm = family_def_fm;


fun class_function_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_class_function_cert;

val class_function_def_entry_fm = class_function_def_fm;


fun injective_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_injective_cert;

val injective_def_entry_fm = injective_def_fm;

fun class_injection_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_class_injection_cert;

(* def_set_function (with backward-compatible alias "def_function"):
   forall (f:Class), (f function) <-> ((f class-function) /\ (f set)) *)
val def_function_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_pred_definition {
      name = "def_set_function",
      params = [LVariable_id vf],
      extra_bound = [],
      lhs = fn [f] => EInject (HPFunc f)
             | _ => raise (excErr "def_set_function: arity mismatch"),
      rhs = fn [f] => (fn _ =>
        EInject (HP (TpAnd (
          EInject (HPClassFunc f),
          EInject (HPSet f)
        )))
       | _ => raise (excErr "def_set_function: extra_bound mismatch"))
       | _ => raise (excErr "def_set_function: params mismatch")
    }
  end;

val _ = KernelDefinitions.register_alias "def_function" def_function_cert;

fun function_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_function_cert;

val function_def_entry_fm = function_def_fm;

(* def_semi_singleton:
   forall (s:Class), (s semi-singleton) <-> forall (x:Class) (y:Class), (((x in s) /\ (y in s)) -> (x = y)) *)
val def_semi_singleton_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_pred_definition {
      name = "def_semi_singleton",
      params = [LVariable_id vs],
      extra_bound = [LVariable_id vx, LVariable_id vy],
      lhs = fn [s] => EInject (HP (TpSymbol ("semi-singleton", true, [EInject (HLO (VClass s))])))
             | _ => raise (excErr "def_semi_singleton: arity mismatch"),
      rhs = fn [s] => (fn [LVariable_id x, LVariable_id y] =>
        Fora (TyVariable_id (x, TClass))
          (Fora (TyVariable_id (y, TClass))
            (EInject (HP (TpImpl (
              EInject (HP (TpAnd (
                EInject (HP (TpIn (EVar x, s))),
                EInject (HP (TpIn (EVar y, s)))
              ))),
              EInject (HPEq (EVar x, EVar y))
            )))))
       | _ => raise (excErr "def_semi_singleton: extra_bound mismatch"))
       | _ => raise (excErr "def_semi_singleton: params mismatch")
    }
  end;

fun semi_singleton_def_entry_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_semi_singleton_cert;

(* def_semi_singleton_subclass:
   forall (s:Class) (A:Class), (s sss A) <-> (((s semi-singleton) /\ (s c= A))) *)
val def_sss_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_pred_definition {
      name = "def_semi_singleton_subclass",
      params = [LVariable_id vs, LVariable_id vA],
      extra_bound = [],
      lhs = fn [s, A] => EInject (HP (TpSymbol ("sss", true, [EInject (HLO (VClass s)), EInject (HLO (VClass A))])))
             | _ => raise (excErr "def_semi_singleton_subclass: arity mismatch"),
      rhs = fn [s, A] => (fn _ =>
        EInject (HP (TpAnd (
          EInject (HP (TpSymbol ("semi-singleton", true, [EInject (HLO (VClass s))]))),
          EInject (HPSub (s, A))
        ))))
       | _ => raise (excErr "def_semi_singleton_subclass: params mismatch")
    }
  end;

fun sss_def_entry_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_sss_cert;

(* thm_sigma_model: [WHY] an object-level statement, proved in types/family_models.ML
   (thm_3_38_sigma_model); not an unchecked postulate since 2026-11-28, so this is a plain formula.
   Dependent Sum (Sigma-Type) Model over a family (Foundations ch. 130) *)
fun sigma_model_def_entry_fm () : Truth.Expression =
  let
    open GlobVar
  in
    (fn {name = _ : string, bound_vars, body} => body bound_vars) {
      name = "thm_sigma_model",
      bound_vars = [LVariable_id vF, LVariable_id vx, LVariable_id vy, LVariable_id vs, LVariable_id va, LVariable_id vb],
      body = fn [LVariable_id gB, LVariable_id gx, LVariable_id gy, LVariable_id gs, LVariable_id ga, LVariable_id gb] =>
        Fora (TyVariable_id (gB, TClass))
        (
        Fora (TyVariable_id (gx, TClass))
        (
        Fora (TyVariable_id (gy, TClass))
        (
        EInject (HP (TpImpl
        (
          EInject (HPFamily (EVar gB))
        ,
          EInject (HP (TpIff
          (
            EInject (HP (TpAnd
            (
              EInject (HP (TpIn (EVar gx, EInject (CHDom (EVar gB)))))
            ,
              EInject (HP (TpIn (EVar gy, EInject (CHValOf (EVar gB, EVar gx)))))
            )))
          ,
            EInject (HP (TpIn
            (
              EInject (CHOPair (EVar gx, EVar gy))
            ,
              EInject (HC (CpKappa
              (ClassBound gs (Exis (TyVariable_id (ga, TClass))
                (Exis (TyVariable_id (gb, TClass))
                (EInject (HP (TpAnd
                (
                  EInject (HPEq (EVar gs, EInject (CHOPair (EVar ga, EVar gb))))
                ,
                  EInject (HP (TpAnd
                  (
                    EInject (HP (TpIn (EVar ga, EInject (CHDom (EVar gB)))))
                  ,
                    EInject (HP (TpIn (EVar gb, EInject (CHValOf (EVar gB, EVar ga)))))
                  )))
                )))))))))
            )))
          )))
        )))
        )))
       | _ => raise (excErr "thm_sigma_model: bound_vars mismatch")
    }
  end;


(* thm_pi_predicate_model removed 2026-12-10: superseded by thm_dependent_product_characterization
   (f in Pi(B) <-> f function /\ Dom(f) = Dom(B) /\ FamIn(f, B)), proved in set_images.ML. *)


fun lesseq_def_entry_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_card_lesseq_cert;


fun card_def_entry_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_cardinality_cert;


fun less_def_entry_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_card_less_cert;


fun hereditary_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_hereditary_class_cert;


fun powerful_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_powerful_class_cert;


fun pairful_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_pairful_class_cert;


fun tight_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_tight_class_cert;


val _ = KernelDefinitions.register_alias "def_singleton" def_singleton_cert;

fun singleton_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_singleton_cert;

val singleton_def_entry_fm = singleton_def_fm;


fun upair_def_entry_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_upair_cert;

(* def_natural_number_models:
   forall (M:Class), NatModel(M) <-> ((emptyset in M) /\ forall (n:Class), ((n in M) -> (Succ(n) in M))) *)
val def_natural_number_models_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_pred_definition {
      name = "def_natural_number_models",
      params = [LVariable_id vM],
      extra_bound = [LVariable_id vn],
      lhs = fn [M] => EInject (HP (TpSymbol ("NatModel", false, [EInject (HLO (VClass M))])))
             | _ => raise (excErr "def_natural_number_models: arity mismatch"),
      rhs = fn [M] => (fn [LVariable_id n] =>
        EInject (HP (TpAnd (
          EInject (HP (TpIn (eEmptySet, M))),
          Fora (TyVariable_id (n, TClass))
            (EInject (HP (TpImpl (
              EInject (HP (TpIn (EVar n, M))),
              EInject (HP (TpIn (ord_succ_of (EVar n), M)))
            ))))
        )))
       | _ => raise (excErr "def_natural_number_models: extra_bound mismatch"))
       | _ => raise (excErr "def_natural_number_models: params mismatch")
    }
  end;

fun natural_number_models_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_natural_number_models_cert;

fun mark_def_entry_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_mark_cert;

(* def_kuratowski_pair:
   forall (a:Class) (b:Class), opairK(a, b) = {{a, a}, {a, b}} *)
val def_kuratowski_pair_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_class_definition {
      name = "def_kuratowski_pair",
      params = [LVariable_id va, LVariable_id vb],
      extra_bound = [],
      lhs = fn [a, b] => EInject (HC (CpSymbol ("opairK", false, [EInject (HLO (VClass a)), EInject (HLO (VClass b))])))
             | _ => raise (excErr "def_kuratowski_pair: arity mismatch"),
      rhs = fn [a, b] => (fn _ =>
        EInject (CHUPair (
          EInject (CHUPair (a, a)),
          EInject (CHUPair (a, b))
        )))
       | _ => raise (excErr "def_kuratowski_pair: params mismatch")
    }
  end;

fun kuratowsky_opair_def_entry_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_kuratowski_pair_cert;


fun binunion_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_binunion_cert;

val binary_union_def_entry_fm = binunion_def_fm;


val _ = KernelDefinitions.register_alias "def_binary_inter" def_bininter_cert;

fun bininter_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_bininter_cert;

val binary_inter_def_entry_fm = bininter_def_fm;


fun ind_def_entry_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_inductive_class_cert;


fun omega_def_entry_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_omega_cert;

(* def_is_cardinal:
   forall (C:Class), (C cardinal) <-> exists (K:Class), (|K| = C) *)
val def_is_cardinal_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_pred_definition {
      name = "def_is_cardinal",
      params = [LVariable_id vC],
      extra_bound = [LVariable_id vK],
      lhs = fn [C] => EInject (HPCard C)
             | _ => raise (excErr "def_is_cardinal: arity mismatch"),
      rhs = fn [C] => (fn [LVariable_id K] =>
        Exis (TyVariable_id (K, TClass))
          (EInject (HPEq (EInject (CHCard (EVar K)), C)))
       | _ => raise (excErr "def_is_cardinal: extra_bound mismatch"))
       | _ => raise (excErr "def_is_cardinal: params mismatch")
    }
  end;

fun isCard_def_entry_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_is_cardinal_cert;


fun class_preuniverse_def_entry_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_class_preuniverse_cert;


fun class_universe_def_entry_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_class_universe_cert;


fun dunaev_opair_def_entry_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_dunaev_opair_cert;

(* -------------------------------------------------------------------------- *)
(* 3. Section 4 Metalogical Definitions                                       *)
(* -------------------------------------------------------------------------- *)

(* axm_meta_instantiation:
   Universal instantiation schema on the metalevel *)
val def_meta_instantiation_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_general_definition {
      name = "axm_meta_instantiation",
      bound_vars = [LVariable_id vA, LVariable_id vG, LVariable_id vphi, LVariable_id vt, LVariable_id vv],
      body = fn [LVariable_id gA, LVariable_id gG, LVariable_id gphi, LVariable_id gt, LVariable_id gv] =>
        let
          val quantifiertypeA = EAnti (EVar gA)
          val evaltypeA = EEval (EVar gA)
          val quantifiertypeA_Expression = addexpr evaltypeA
        in
          Fora (TyVariable_id (gA, TType)) (
          Fora (TyVariable_id (gG, TCtx_Expression)) (
          Fora (TyVariable_id (gphi, TTruth_Expression)) (
          Fora (TyVariable_id (gt, quantifiertypeA_Expression)) (
          Fora (TyVariable_id (gv, TVariable)) (
            Holds (EInject (HA (ApStmt (
              Wau,
              EAnti (EVar gG),
              Fm_EQuote (
                Impl
                  (Fora (TyVariable_id (IVariable_t (EVar gv), quantifiertypeA)) (EAnti (EVar gphi)))
                  (ESubst (
                    EAnti (EVar gphi),
                    EInject (HLO (VClass (EAnti (EVar gt)))),
                    (* [WHY] v : Variable, so the bound variable is IVariable_t (EVar v), as in the
                       binder above (displayed as the variable-name brackets around v); an EAnti here
                       would antiquote a Variable, which is not a Variable.Expression. *)
                    IVariable_t (EVar gv)
                  ))
              )
            ))))
          )))))
        end
       | _ => raise (excErr "axm_meta_instantiation: bound_vars mismatch")
    }
  end;

fun instantiation_def_entry_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_meta_instantiation_cert;

(* axm_meta_generalisation:
   Context-indexed generalisation rule on the metalevel with context freshness side condition *)
val def_meta_generalisation_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_general_definition {
      name = "axm_meta_generalisation",
      bound_vars = [LVariable_id vA, LVariable_id vGamma, LVariable_id vphi, LVariable_id vv],
      body = fn [LVariable_id gA, LVariable_id gGamma, LVariable_id gphi, LVariable_id gv] =>
        let
          val localctx = EVar gGamma
          val f000 =
            EInject (HP (TpNeg (
              EInject (HP (TpCtxIFV (
                EVar gv,
                EInject (HLO (VSmall_Obj (EInject (HSO (SDpCtx (EVar gGamma))))))
              )))
            )))
          val f001 =
            Holds (EInject (HA (ApStmt (Wau, localctx, EVar gphi)))) (* D1 (PLAN_7): 'phi : Fm' stands bare in a slot *)
          val f002 =
            Holds (EInject (HA (ApStmt (Wau, localctx, Fm_EQuote (
              Fora (TyVariable_id (IVariable_t (EVar gv), EAnti (EVar gA))) (EAnti (EVar gphi))
            )))))
        in
          Fora (TyVariable_id (gA, TType)) (
          Fora (TyVariable_id (gGamma, TCtx)) (
          Fora (TyVariable_id (gphi, TTruth_Expression)) (
          Fora (TyVariable_id (gv, TVariable)) (
            Impl f000 (Impl f001 f002)
          ))))
        end
       | _ => raise (excErr "axm_meta_generalisation: bound_vars mismatch")
    }
  end;

fun generalisation_def_entry_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_meta_generalisation_cert;

fun generalisation_def_entry_show () = (
  let
    open GlobVar
    val show_types_saved = !show_types
    val _ = (show_types := (!demo_show_types))
    val f : Truth.Expression = generalisation_def_entry_fm ()
    val _ = Truth.Expression.show f
    val _ = print_endl ""
    val _ = print_endl (
      "(A theory " ^ s_wau ^ " is assumed here to contain only formulas without free variables, so the variable x has no free occurences in any formula of a set of formulas [|Dec(Theory.Expression)(W)|]. (Strictly: even if the type is different from X?) )"
    )
    val _ = (show_types := show_types_saved)
  in
    ()
  end
);

(* axm_meta_conecessitation:
   Co-necessitation rule for the non-r.e. theory of the intended model F *)
val def_meta_conecessitation_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_general_definition {
      name = "axm_meta_conecessitation",
      bound_vars = [LVariable_id vGamma, LVariable_id vphi],
      body = fn [LVariable_id gGamma, LVariable_id gphi] =>
        let
          val localctx = EVar gGamma
          val inner_stmt =
            EInject (HP (TpHolds (
              EInject (HA (ApStmt (EInject (HI IpFau), localctx, EVar gphi))) (* D1 (PLAN_7): 'phi : Fm' stands bare in a slot *)
            )))
          val ant =
            EInject (HP (TpHolds (
              EInject (HA (ApStmt (EInject (HI IpFau), empctx, Fm_EQuote inner_stmt)))
            )))
          val kon = inner_stmt
        in
          Fora (TyVariable_id (gGamma, TCtx))
            (Fora (TyVariable_id (gphi, TTruth_Expression))
              (EInject (HP (TpImpl (ant, kon)))))
        end
       | _ => raise (excErr "axm_meta_conecessitation: bound_vars mismatch")
    }
  end;

fun conecessitation_def_entry_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_meta_conecessitation_cert;

fun conecessitation_def_entry_show () = (
  let
    open GlobVar
    val show_types_saved = !show_types
    val _ = (show_types := (!demo_show_types))
    val f : Truth.Expression = conecessitation_def_entry_fm ()
    val _ = Truth.Expression.show f
    val _ = print_endl ""
    val _ = print_endl (
      "If a formula < " ^ s_fau ^ "," ^ s_context_variable ^ s_derives ^ sphi ^ "> is derived in " ^ s_fau ^ " from the empty context, then the formula " ^ sphi ^ " is derived in " ^ s_fau ^ " from the context " ^ s_context_variable ^ "."
    )
    val _ = (show_types := show_types_saved)
  in
    ()
  end
);

(* def_at_most_one_binder:
   Quantifier "unique" (at most one, !z. phi) on the metalevel.
   [WHY] #8112 (external report 2026-11-28): the former statement bound fixed names x, y on the
   right-hand side, which capture free x, y of phi: for phi = <not (x = y)> it is false. Now the
   names v, w are metavariables with side conditions: v and w are different names (v is not
   free in the formula w = w), and neither occurs free in phi. Checked in SML before the change. *)
val def_uniq_binder_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_general_definition {
      name = "def_at_most_one_binder",
      bound_vars = [LVariable_id vphi, LVariable_id vv, LVariable_id vw],
      body = fn [LVariable_id gphi, LVariable_id gv, LVariable_id gw] =>
        let
          val nv = IVariable_t (EVar gv)
          val nw = IVariable_t (EVar gw)
          val phi = EAnti (EVar gphi)
          (* explicit substitution of the bound variable z, as before *)
          fun inst n = ESubst (phi, EInject (HLO (VClass (EVar n))), vz)
          fun not_ifv_phi g =
            EInject (HP (TpNeg (EInject (HP (TpIFV (EVar g, EInject (HLT (VFm (EVar gphi)))))))))
          val v_ne_w =
            EInject (HP (TpNeg (EInject (HP (TpIFV (EVar gv,
              EInject (HLT (VFm (Fm_EQuote (EInject (HPEq (EVar nw, EVar nw))))))))))))
          val side = EInject (HP (TpAnd (v_ne_w, EInject (HP (TpAnd (not_ifv_phi gv, not_ifv_phi gw))))))
          val ant = EInject (HP (TpBinder ("AtMostOne", Fm_TyBound_id (TyBound_id (TyVariable_id (vz, TClass), phi)))))
          val kon =
            Fora (TyVariable_id (nv, TClass)) (Fora (TyVariable_id (nw, TClass))
              (EInject (HP (TpImpl (EInject (HP (TpAnd (inst nv, inst nw))),
                                    EInject (HPEq (EVar nv, EVar nw)))))))
        in
          Fora (TyVariable_id (gphi, TTruth_Expression))
            (Fora (TyVariable_id (gv, TVariable)) (Fora (TyVariable_id (gw, TVariable))
              (EInject (HP (TpImpl (side, EInject (HP (TpIff (ant, kon)))))))))
        end
       | _ => raise (excErr "def_at_most_one_binder: bound_vars mismatch")
    }
  end;

fun uniq_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_uniq_binder_cert;

(* def_exists_unique_binder:
   Quantifier "exists and unique" (exists! x. phi) on the metalevel *)
val def_exis_uniq_binder_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_general_definition {
      name = "def_exists_unique_binder",
      bound_vars = [LVariable_id vphi, LVariable_id vx],
      body = fn [LVariable_id gphi, LVariable_id gx] =>
        let
          val ant =
            EInject (HP (TpBinder ("ExistsUnique", 
              Fm_TyBound_id (TyBound_id (TyVariable_id (gx, TClass), EAnti (EVar gphi)))
            )))
          val kon1 =
            EInject (HP (TpExis (
              Fm_TyBound_id (TyBound_id (TyVariable_id (gx, TClass), EAnti (EVar gphi)))
            )))
          val kon2 =
            EInject (HP (TpBinder ("AtMostOne", 
              Fm_TyBound_id (TyBound_id (TyVariable_id (gx, TClass), EAnti (EVar gphi)))
            )))
          val kon = EInject (HP (TpAnd (kon1, kon2)))
          val f_iff_part = EInject (HP (TpIff (ant, kon)))
        in
          Fora (TyVariable_id (gphi, TTruth_Expression))
            (EInject (HP (TpHolds (
              EInject (HA (ApStmt (EInject (HI IpTau), empctx, Fm_EQuote f_iff_part)))
            ))))
        end
       | _ => raise (excErr "def_exists_unique_binder: bound_vars mismatch")
    }
  end;

fun exis_uniq_def_entry_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_exis_uniq_binder_cert;

(* -------------------------------------------------------------------------- *)
(* 4. #thm_universal_class_is_class_universe:                                      *)
(*    Formula (V class-universe) and its formal kernel proof from the conservative  *)
(*    definitions above and foundational NBG/MK axioms.                       *)
(* -------------------------------------------------------------------------- *)

fun v_universe_thm_entry_fm () : Truth.Expression =
  let
    open GlobVar
  in
    EInject (HPClassUniverse (EInject (CHSets)))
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
  v_universe_thm
) =
  let
    open GlobVar
    val _ = mute ()
    val lvX = LVariable_id vX
    val lvY = LVariable_id vY
    val lvU = LVariable_id vU
    fun lo_class c = EInject (HLO (VClass c))
    fun ctx1 f = Ctx_EQuote (XCtx_of_formulas [f])
    fun def_to_elim (th_iff: Thm) : Thm -> Thm =
      impl_to_infer (iff_elim_right_I th_iff)
    fun iff_intro_empty (A: Truth.Expression) (B: Truth.Expression) (th_ab: Thm) (th_ba: Thm) : Thm =
      impl_to_infer (iff_elim1 A B) (AndR th_ab th_ba)

    (* 0. Characterization of V: forall (x:Class), ((x in V) -> (x set)) and forall (x:Class), ((x set) -> (x in V)) *)
    val b_top = (ClassBound vx Top)
    val kappa_top = CKappa (b_top)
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
    val c_XB = Ctx_EQuote (XCtx_of_formulas [fm_X_sub_B, fm_B_in_V])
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
    val fm_B_less_V = EInject (HPLess (ctB, eSets))
    val th_sl_B = inst (lo_class ctB) (SizeLimAx lvX)
    val th_co_BV = inst (lo_class eSets) (inst (lo_class ctB) (CardLessOrderAx lvX lvY))
    val c_B_less_V = ctx1 fm_B_less_V
    val tg1 = def_to_intro (Weak c_B_less_V th_co_BV) (Ident Fau fm_B_less_V)
    val tg2 = def_to_intro (Weak c_B_less_V th_sl_B) tg1
    val th_less_to_in = ImplR tg2
    val th_in_to_less = inst (lo_class ctB) thm_set_less_than_universal_class
    val th_less_iff_in = iff_intro_empty fm_B_less_V fm_B_in_V th_less_to_in th_in_to_less
    val tg5 = ImplR (Weak (ctx1 fm_B_sub_V) th_less_iff_in)
    val fm_tight_B = Impl fm_B_sub_V (Iff fm_B_less_V fm_B_in_V)
    val tg6 = ForaR (Fm_EQuote fm_tight_B) vB vB TClass tg5
    val th_5_tight = def_to_intro (inst (lo_class eSets) (Thm.KernelDef def_tight_class_cert [lvU, lvB])) tg6

    (* 6. (V Pairful) *)
    val upair_AB = EInject (CHUPair (ctA, ctB))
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

    (* Combine the 6 conjuncts into (V class-universe) via def_class_preuniverse and def_class_universe *)
    val th_23 = AndR th_2_transitive th_3_hereditary
    val th_45 = AndR th_4_powerful th_5_tight
    val th_2345 = AndR th_23 th_45
    val th_pre5 = AndR th_2345 th_6_pairful
    val th_preuniv_def_V = inst (lo_class eSets) (Thm.KernelDef def_class_preuniverse_cert [lvU])
    val th_v_preuniv = def_to_intro th_preuniv_def_V th_pre5
    val th_all6 = AndR th_1_omega_in_v th_v_preuniv
    val th_univ_def_V = inst (lo_class eSets) (Thm.KernelDef def_class_universe_cert [lvU])
    val th_v_univ = def_to_intro th_univ_def_V th_all6

    (* Verify through the 3-pass proof pipeline & slow_check at load time *)
    val (checked_thm, _) = Thm.checkPipeline (Thm.prf th_v_univ)
    val slow_checked_thm = Thm.slow_check (Thm.prf th_v_univ)
    val expected_stmt = Stmt_Expression Fau ectx ((v_universe_thm_entry_fm ()))
    val _ =
      if Thm.Stmt_Expression checked_thm = expected_stmt andalso
         Thm.Stmt_Expression slow_checked_thm = expected_stmt then ()
      else raise Fail "Kernel proof check failed for thm_universal_class_is_class_universe"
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
     fn () => th_v_univ)
  end;

fun v_universe_thm_proof () : Thm = v_universe_thm ();

(* -------------------------------------------------------------------------- *)
(* 5. General Grothendieck Universe Introduction & Projection Helpers         *)
(*    (Applicable to any class expression U : Class.Expression)               *)
(* -------------------------------------------------------------------------- *)

fun def_to_elim (th_iff : Thm) : Thm -> Thm =
  impl_to_infer (iff_elim_right_I th_iff);

fun preuniverse_def_at (U : Class.Expression) : Thm =
  let
    open GlobVar
    val lvU = LVariable_id vU
    val loU = EInject (HLO (VClass U))
  in
    inst loU (Thm.ClassPreuniverseDef lvU)
  end;

fun universe_def_at (U : Class.Expression) : Thm =
  let
    open GlobVar
    val lvU = LVariable_id vU
    val loU = EInject (HLO (VClass U))
  in
    inst loU (Thm.ClassUniverseDef lvU)
  end;

fun universe_elim_all6 (U : Class.Expression) (th_univ : Thm) : Thm =
  def_to_elim (Weak (ctx_of th_univ) (universe_def_at U)) th_univ;

fun universe_elim_omega_in (U : Class.Expression) (th_univ : Thm) : Thm =
  and_elim1_I (universe_elim_all6 U th_univ);

fun universe_elim_preuniverse (U : Class.Expression) (th_univ : Thm) : Thm =
  and_elim2_I (universe_elim_all6 U th_univ);

fun preuniverse_elim_all5 (U : Class.Expression) (th_pre : Thm) : Thm =
  def_to_elim (Weak (ctx_of th_pre) (preuniverse_def_at U)) th_pre;

fun universe_elim_all5 (U : Class.Expression) (th_univ : Thm) : Thm =
  preuniverse_elim_all5 U (universe_elim_preuniverse U th_univ);

fun universe_elim_transitive (U : Class.Expression) (th_univ : Thm) : Thm =
  and_elim1_I (and_elim1_I (and_elim1_I (universe_elim_all5 U th_univ)));

fun universe_elim_hereditary (U : Class.Expression) (th_univ : Thm) : Thm =
  and_elim2_I (and_elim1_I (and_elim1_I (universe_elim_all5 U th_univ)));

fun universe_elim_powerful (U : Class.Expression) (th_univ : Thm) : Thm =
  and_elim1_I (and_elim2_I (and_elim1_I (universe_elim_all5 U th_univ)));

fun universe_elim_tight (U : Class.Expression) (th_univ : Thm) : Thm =
  and_elim2_I (and_elim2_I (and_elim1_I (universe_elim_all5 U th_univ)));

fun universe_elim_pairful (U : Class.Expression) (th_univ : Thm) : Thm =
  and_elim2_I (universe_elim_all5 U th_univ);

fun universe_elim_transitive_unfolded (U : Class.Expression) (th_univ : Thm) : Thm =
  let
    open GlobVar
    val loU = EInject (HLO (VClass U))
    val th_tr = universe_elim_transitive U th_univ
    val th_def = inst loU (Thm.TransDef (LVariable_id vA) (LVariable_id vB))
  in
    def_to_elim (Weak (ctx_of th_tr) th_def) th_tr
  end;

fun universe_elim_hereditary_unfolded (U : Class.Expression) (th_univ : Thm) : Thm =
  let
    open GlobVar
    val loU = EInject (HLO (VClass U))
    val th_he = universe_elim_hereditary U th_univ
    val th_def = inst loU (Thm.HereditaryDef (LVariable_id vA) (LVariable_id vB) (LVariable_id vX))
  in
    def_to_elim (Weak (ctx_of th_he) th_def) th_he
  end;

fun universe_elim_powerful_unfolded (U : Class.Expression) (th_univ : Thm) : Thm =
  let
    open GlobVar
    val loU = EInject (HLO (VClass U))
    val th_pw = universe_elim_powerful U th_univ
    val th_def = inst loU (Thm.PowerfulDef (LVariable_id vU) (LVariable_id vB))
  in
    def_to_elim (Weak (ctx_of th_pw) th_def) th_pw
  end;

fun universe_elim_tight_unfolded (U : Class.Expression) (th_univ : Thm) : Thm =
  let
    open GlobVar
    val loU = EInject (HLO (VClass U))
    val th_tg = universe_elim_tight U th_univ
    val th_def = inst loU (Thm.TightDef (LVariable_id vU) (LVariable_id vB))
  in
    def_to_elim (Weak (ctx_of th_tg) th_def) th_tg
  end;

fun universe_tight_indexed_union_closure
  (U : Class.Expression)
  (I : Class.Expression)
  (F : Class.Expression)
  (th_univ : Thm) : Thm =
  let
    val indexed_union = EInject (CHUnion (EInject (CHImage (F, I))))
    val lo_indexed_union = EInject (HLO (VClass indexed_union))
  in
    inst lo_indexed_union (universe_elim_tight_unfolded U th_univ)
  end;

fun universe_elim_pairful_unfolded (U : Class.Expression) (th_univ : Thm) : Thm =
  let
    open GlobVar
    val loU = EInject (HLO (VClass U))
    val th_pf = universe_elim_pairful U th_univ
    val th_def = inst loU (Thm.PairfulDef (LVariable_id vU) (LVariable_id vA) (LVariable_id vB))
  in
    def_to_elim (Weak (ctx_of th_pf) th_def) th_pf
  end;

fun universe_intro
  (U : Class.Expression)
  (th_omega_in : Thm)
  (th_transitive : Thm)
  (th_hereditary : Thm)
  (th_powerful : Thm)
  (th_tight : Thm)
  (th_pairful : Thm) : Thm =
  let
    val th_23 = AndR th_transitive th_hereditary
    val th_45 = AndR th_powerful th_tight
    val th_2345 = AndR th_23 th_45
    val th_pre5 = AndR th_2345 th_pairful
    val th_pre = def_to_intro (Weak (ctx_of th_pre5) (preuniverse_def_at U)) th_pre5
    val th_all6 = AndR th_omega_in th_pre
  in
    def_to_intro (Weak (ctx_of th_all6) (universe_def_at U)) th_all6
  end;

(* -------------------------------------------------------------------------- *)
(* 6. Explicit Kernel-Checked Grothendieck Universe Theorems for Arbitrary U  *)
(*    (Both sequent-context forms [U class-universe] |- P(U) and closed universal   *)
(*     implication forms |- forall (U:Class), ((U class-universe) -> P(U)),         *)
(*     verified at load time via Thm.checkPipeline and Thm.slow_check)        *)
(* -------------------------------------------------------------------------- *)

val (
  u_universe_ctx_omega_in_thm,
  u_universe_ctx_transitive_thm,
  u_universe_ctx_hereditary_thm,
  u_universe_ctx_powerful_thm,
  u_universe_ctx_tight_thm,
  u_universe_ctx_pairful_thm,
  u_universe_ctx_transitive_unfolded_thm,
  u_universe_ctx_hereditary_unfolded_thm,
  u_universe_ctx_powerful_unfolded_thm,
  u_universe_ctx_tight_unfolded_thm,
  u_universe_ctx_pairful_unfolded_thm,
  u_universe_ctx_roundtrip_thm,
  forall_u_universe_omega_in_thm,
  forall_u_universe_transitive_thm,
  forall_u_universe_hereditary_thm,
  forall_u_universe_powerful_thm,
  forall_u_universe_tight_thm,
  forall_u_universe_pairful_thm,
  forall_u_universe_transitive_unfolded_thm,
  forall_u_universe_hereditary_unfolded_thm,
  forall_u_universe_powerful_unfolded_thm,
  forall_u_universe_tight_unfolded_thm,
  forall_u_universe_pairful_unfolded_thm
) =
  let
    open GlobVar
    val _ = mute ()
    val ctU : Class.Expression = EVar vU
    val fm_u_univ : Truth.Expression = EInject (HPClassUniverse ctU)
    val th_hyp_u : Thm = Ident Fau fm_u_univ

    (* 6a. Context-sequents [(U class-universe)] |- P(U) *)
    val th_ctx_omega = universe_elim_omega_in ctU th_hyp_u
    val th_ctx_trans = universe_elim_transitive ctU th_hyp_u
    val th_ctx_hered = universe_elim_hereditary ctU th_hyp_u
    val th_ctx_power = universe_elim_powerful ctU th_hyp_u
    val th_ctx_tight = universe_elim_tight ctU th_hyp_u
    val th_ctx_pairf = universe_elim_pairful ctU th_hyp_u

    (* 6b. Context-sequents with unfolded conservative definitions of each property *)
    val th_ctx_trans_unf = universe_elim_transitive_unfolded ctU th_hyp_u
    val th_ctx_hered_unf = universe_elim_hereditary_unfolded ctU th_hyp_u
    val th_ctx_power_unf = universe_elim_powerful_unfolded ctU th_hyp_u
    val th_ctx_tight_unf = universe_elim_tight_unfolded ctU th_hyp_u
    val th_ctx_pairf_unf = universe_elim_pairful_unfolded ctU th_hyp_u

    (* 6c. Round-trip reconstruction [(U class-universe)] |- (U class-universe) via universe_intro *)
    val th_ctx_roundtrip =
      universe_intro ctU
        th_ctx_omega th_ctx_trans th_ctx_hered th_ctx_power th_ctx_tight th_ctx_pairf

    (* Helper to close [(U class-universe)] |- C(U) into |- forall (U:Class), ((U class-universe) -> C(U)) *)
    fun close_forall_u (th_in_ctx : Thm) : Thm =
      let
        val th_impl = ImplR th_in_ctx
        val fm_impl =
          case Thm.Stmt_Expression th_impl of
            EInject (HA (ApStmt (_, _, f))) => Fm_Unquote f
          | _ => raise Fail "close_forall_u: unexpected statement shape"
      in
        ForaR (Fm_EQuote fm_impl) vU vU TClass th_impl
      end

    (* 6d. Closed universal theorems |- forall (U:Class), ((U class-universe) -> P(U)) *)
    val th_fa_omega = close_forall_u th_ctx_omega
    val th_fa_trans = close_forall_u th_ctx_trans
    val th_fa_hered = close_forall_u th_ctx_hered
    val th_fa_power = close_forall_u th_ctx_power
    val th_fa_tight = close_forall_u th_ctx_tight
    val th_fa_pairf = close_forall_u th_ctx_pairf
    val th_fa_trans_unf = close_forall_u th_ctx_trans_unf
    val th_fa_hered_unf = close_forall_u th_ctx_hered_unf
    val th_fa_power_unf = close_forall_u th_ctx_power_unf
    val th_fa_tight_unf = close_forall_u th_ctx_tight_unf
    val th_fa_pairf_unf = close_forall_u th_ctx_pairf_unf

    (* 6e. Verify all 23 derivations through both Thm.checkPipeline and Thm.slow_check *)
    fun verify_thm (th : Thm) : unit =
      let
        val (checked, _) = Thm.checkPipeline (Thm.prf th)
        val slow_checked = Thm.slow_check (Thm.prf th)
      in
        if Thm.Stmt_Expression checked = Thm.Stmt_Expression th andalso
           Thm.Stmt_Expression slow_checked = Thm.Stmt_Expression th then ()
        else raise Fail "Grothendieck Universe general theorem verification failed"
      end

    val _ = List.app verify_thm [
      th_ctx_omega,
      th_ctx_trans,
      th_ctx_hered,
      th_ctx_power,
      th_ctx_tight,
      th_ctx_pairf,
      th_ctx_trans_unf,
      th_ctx_hered_unf,
      th_ctx_power_unf,
      th_ctx_tight_unf,
      th_ctx_pairf_unf,
      th_ctx_roundtrip,
      th_fa_omega,
      th_fa_trans,
      th_fa_hered,
      th_fa_power,
      th_fa_tight,
      th_fa_pairf,
      th_fa_trans_unf,
      th_fa_hered_unf,
      th_fa_power_unf,
      th_fa_tight_unf,
      th_fa_pairf_unf
    ]
    val _ = unmute ()
  in
    (fn () => th_ctx_omega,
     fn () => th_ctx_trans,
     fn () => th_ctx_hered,
     fn () => th_ctx_power,
     fn () => th_ctx_tight,
     fn () => th_ctx_pairf,
     fn () => th_ctx_trans_unf,
     fn () => th_ctx_hered_unf,
     fn () => th_ctx_power_unf,
     fn () => th_ctx_tight_unf,
     fn () => th_ctx_pairf_unf,
     fn () => th_ctx_roundtrip,
     fn () => th_fa_omega,
     fn () => th_fa_trans,
     fn () => th_fa_hered,
     fn () => th_fa_power,
     fn () => th_fa_tight,
     fn () => th_fa_pairf,
     fn () => th_fa_trans_unf,
     fn () => th_fa_hered_unf,
     fn () => th_fa_power_unf,
     fn () => th_fa_tight_unf,
     fn () => th_fa_pairf_unf)
  end;

(* -------------------------------------------------------------------------- *)
(* 7. Closed Kernel-Checked Theorem Witnesses for the 18 Named Conservative   *)
(*    Definition Rule Constructors in program/newchecker/07_theorems.ML       *)
(* -------------------------------------------------------------------------- *)

val (
  proper_class_def_thm,
  empty_set_def_thm,
  ord_def_thm,
  class_of_ordinals_def_thm,
  unary_union_def_thm,
  unary_inter_def_thm,
  big_domain_def_thm,
  singleton_set_def_thm,
  upair_def_thm,
  bin_union_def_thm,
  bin_inter_def_thm,
  ind_def_thm,
  omega_def_thm,
  card_lesseq_def_thm,
  cardinality_def_thm,
  card_less_def_thm,
  is_cardinal_def_thm,
  dunaev_opair_def_thm,
  v_from_ax_omega_in_thm,
  v_from_ax_transitive_thm,
  v_from_ax_hereditary_thm,
  v_from_ax_powerful_thm,
  v_from_ax_tight_thm,
  v_from_ax_pairful_thm,
  v_from_ax_transitive_unfolded_thm,
  v_from_ax_hereditary_unfolded_thm,
  v_from_ax_powerful_unfolded_thm,
  v_from_ax_tight_unfolded_thm,
  v_from_ax_pairful_unfolded_thm
) =
  let
    open GlobVar
    val _ = mute ()

    (* 7a. Instantiate each of the 18 named conservative definition rules *)
    val th_proper_def = Thm.ProperClassDef (LVariable_id vK)
    val th_empty_def = Thm.EmptySetDef (LVariable_id vx)
    val th_ord_def = Thm.OrdDef (LVariable_id vA) (LVariable_id vB)
    val th_on_def = Thm.ClassOfOrdinalsDef (LVariable_id vw)
    val th_uunion_def = Thm.UnaryUnionDef (LVariable_id vK) (LVariable_id vx) (LVariable_id vy)
    val th_uinter_def = Thm.UnaryInterDef (LVariable_id vK) (LVariable_id vx) (LVariable_id vy)
    val th_bigdom_def = Thm.BigDomainDef (LVariable_id vF) (LVariable_id vx) (LVariable_id vb)
    val th_sng_def = Thm.SingletonSetDef (LVariable_id va) (LVariable_id vx)
    val th_upair_def = Thm.UPairDef (LVariable_id va) (LVariable_id vb) (LVariable_id vx)
    val th_bunion_def = Thm.BinUnionDef (LVariable_id vA) (LVariable_id vB) (LVariable_id vx)
    val th_binter_def = Thm.BinInterDef (LVariable_id vA) (LVariable_id vB) (LVariable_id vx)
    val th_ind_def = Thm.IndDef (LVariable_id vX) (LVariable_id va)
    val th_omega_def = Thm.OmegaDef (LVariable_id vx) (LVariable_id vQ)
    val th_cle_def = Thm.CardLessEqDef (LVariable_id vA) (LVariable_id vB) (LVariable_id vf)
    val th_card_def = Thm.CardinalityDef (LVariable_id vK) (LVariable_id va)
    val th_clt_def = Thm.CardLessDef (LVariable_id vA) (LVariable_id vB)
    val th_iscard_def = Thm.IsCardinalDef (LVariable_id vC) (LVariable_id vK)
    val th_dopair_def = EqSubst.expanded_cached def_dunaev_opair_cert [LVariable_id vA, LVariable_id vB]

    (* 7b. Derive structural closure lemmas for V by instantiating universal
           Grothendieck Universe theorems at V and applying MP with the PROVED
           theorem (V class-universe) = v_universe_thm_proof () (thm_universal_class_is_class_universe). *)
    val th_v_ax = v_universe_thm_proof ()
    val lo_V = EInject (HLO (VClass eSets))
    val th_v_omega = MP th_v_ax (inst lo_V (forall_u_universe_omega_in_thm ()))
    val th_v_trans = MP th_v_ax (inst lo_V (forall_u_universe_transitive_thm ()))
    val th_v_hered = MP th_v_ax (inst lo_V (forall_u_universe_hereditary_thm ()))
    val th_v_power = MP th_v_ax (inst lo_V (forall_u_universe_powerful_thm ()))
    val th_v_tight = MP th_v_ax (inst lo_V (forall_u_universe_tight_thm ()))
    val th_v_pairf = MP th_v_ax (inst lo_V (forall_u_universe_pairful_thm ()))
    val th_v_trans_unf = MP th_v_ax (inst lo_V (forall_u_universe_transitive_unfolded_thm ()))
    val th_v_hered_unf = MP th_v_ax (inst lo_V (forall_u_universe_hereditary_unfolded_thm ()))
    val th_v_power_unf = MP th_v_ax (inst lo_V (forall_u_universe_powerful_unfolded_thm ()))
    val th_v_tight_unf = MP th_v_ax (inst lo_V (forall_u_universe_tight_unfolded_thm ()))
    val th_v_pairf_unf = MP th_v_ax (inst lo_V (forall_u_universe_pairful_unfolded_thm ()))

    (* 7c. Verify all 29 theorems (18 conservative definition witnesses + 11 V lemmas)
           at load time via both Thm.checkPipeline and Thm.slow_check *)
    fun verify_thm (th : Thm) : unit =
      let
        val (checked, _) = Thm.checkPipeline (Thm.prf th)
        val slow_checked = Thm.slow_check (Thm.prf th)
      in
        if Thm.Stmt_Expression checked = Thm.Stmt_Expression th andalso
           Thm.Stmt_Expression slow_checked = Thm.Stmt_Expression th then ()
        else raise Fail "Conservative definition witness or V structural lemma verification failed"
      end

    val _ = List.app verify_thm [
      th_proper_def,
      th_empty_def,
      th_ord_def,
      th_on_def,
      th_uunion_def,
      th_uinter_def,
      th_bigdom_def,
      th_sng_def,
      th_upair_def,
      th_bunion_def,
      th_binter_def,
      th_ind_def,
      th_omega_def,
      th_cle_def,
      th_card_def,
      th_clt_def,
      th_iscard_def,
      th_dopair_def,
      th_v_omega,
      th_v_trans,
      th_v_hered,
      th_v_power,
      th_v_tight,
      th_v_pairf,
      th_v_trans_unf,
      th_v_hered_unf,
      th_v_power_unf,
      th_v_tight_unf,
      th_v_pairf_unf
    ]
    val _ = unmute ()
  in
    (fn () => th_proper_def,
     fn () => th_empty_def,
     fn () => th_ord_def,
     fn () => th_on_def,
     fn () => th_uunion_def,
     fn () => th_uinter_def,
     fn () => th_bigdom_def,
     fn () => th_sng_def,
     fn () => th_upair_def,
     fn () => th_bunion_def,
     fn () => th_binter_def,
     fn () => th_ind_def,
     fn () => th_omega_def,
     fn () => th_cle_def,
     fn () => th_card_def,
     fn () => th_clt_def,
     fn () => th_iscard_def,
     fn () => th_dopair_def,
     fn () => th_v_omega,
     fn () => th_v_trans,
     fn () => th_v_hered,
     fn () => th_v_power,
     fn () => th_v_tight,
     fn () => th_v_pairf,
     fn () => th_v_trans_unf,
     fn () => th_v_hered_unf,
     fn () => th_v_power_unf,
     fn () => th_v_tight_unf,
     fn () => th_v_pairf_unf)
  end;

(* -------------------------------------------------------------------------- *)
(* 8. Conservative Ordinal Successor, Limit Ordinal, Normal Function, and     *)
(*    Veblen Fixed-Point Definitions and Kernel-Checked Theorem Witnesses     *)
(*    (MKTD1-system / TKT-044..TKT-046 Foundational Layer)                    *)
(* -------------------------------------------------------------------------- *)

(* [WHY] Proofs below work with a u {a}; the definitions say Succ(a) (operator 2026-12-10).
   DefGen.unfold and EqSubst.expanded_cached give their unfolding with Succ expanded. *)
val _ = EqSubst.register_abbreviation def_successor_cert;
val _ = List.app EqSubst.expand_on_unfold [def_inductive_class_cert, def_natural_number_models_cert];

fun set0_def_entry_fm () = KernelDefinitions.def_formula def_set0_cert;
fun set1_def_entry_fm () = KernelDefinitions.def_formula def_set1_cert;
fun set2_def_entry_fm () = KernelDefinitions.def_formula def_set2_cert;
fun successor_def_entry_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_successor_cert;

(* Limit ordinal classes include the empty ordinal. Normality and the hierarchy's
   nonzero limit clause keep their explicit nonemptiness condition. *)
val def_limit_ord_cert : KernelDefinitions.def_cert =
  let open GlobVar in
    KernelDefinitions.new_pred_definition {
      name = "def_limit_ordinal", params = [LVariable_id vA], extra_bound = [LVariable_id vB],
      lhs = fn [a] => EInject (HPLimitOrd a) | _ => raise (excErr "LimitOrd arity"),
      rhs = fn [a] => (fn [LVariable_id b] =>
        And (EInject (HPOrd a)) (Fora (TyVariable_id (b,TClass))
          (Impl (In (EVar b) a) (In (ord_succ_of (EVar b)) a)))
        | _ => raise (excErr "LimitOrd binder")) | _ => raise (excErr "LimitOrd argument")
    }
  end;
val _ = EqSubst.expand_on_unfold def_limit_ord_cert;

val def_nonempty_limit_ord_cert : KernelDefinitions.def_cert =
  let open GlobVar in
    KernelDefinitions.new_pred_definition {
      name = "def_nonempty_limit_ordinal_class", params = [LVariable_id vA], extra_bound = [],
      lhs = fn [a] => EInject (HP (TpSymbol ("NonemptyLimitOrd", false, [EInject (HLO (VClass a))])))
             | _ => raise (excErr "NonemptyLimitOrd arity"),
      rhs = fn [a] => (fn [] => And (FLimitOrd a) (Neg (Eq a eEmptySet))
                        | _ => raise (excErr "NonemptyLimitOrd binders"))
             | _ => raise (excErr "NonemptyLimitOrd argument")
    }
  end;

val def_normal_ord_func_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_pred_definition {
      name = "def_normal_ord_func",
      params = [LVariable_id vF],
      extra_bound = [LVariable_id vA, LVariable_id vB, LVariable_id vX],
      lhs = fn [F] => EInject (HP (TpSymbol ("NormalOrdFunc", false, [EInject (HLO (VClass F))])))
             | _ => raise (excErr "def_normal_ord_func: arity mismatch"),
      rhs = fn [F] => (fn [LVariable_id A, LVariable_id B, LVariable_id X] =>
        let
          fun val_F t = EInject (CHValOf (F, t))
          val fm_closure =
            Fora (TyVariable_id (A, TClass))
              (EInject (HP (TpImpl (
                EInject (HPOrd (EVar A)),
                EInject (HPOrd (val_F (EVar A)))
              ))))
          val fm_mono =
            Fora (TyVariable_id (A, TClass))
              (Fora (TyVariable_id (B, TClass))
                (EInject (HP (TpImpl (
                  EInject (HP (TpAnd (
                    EInject (HPOrd (EVar A)),
                    EInject (HP (TpAnd (
                      EInject (HPOrd (EVar B)),
                      EInject (HP (TpIn (EVar A, EVar B)))
                    )))
                  ))),
                  EInject (HP (TpIn (val_F (EVar A), val_F (EVar B))))
                )))))
          val fm_limit_X =
            EInject (HP (TpSymbol ("NonemptyLimitOrd", false, [EInject (HLO (VClass (EVar X)))])))
          val sup_F_X =
            EInject (CHUnion (EInject (CHImage (F, EVar X))))
          val fm_cont =
            Fora (TyVariable_id (X, TClass))
              (EInject (HP (TpImpl (
                fm_limit_X,
                EInject (HPEq (val_F (EVar X), sup_F_X))
              ))))
        in
          EInject (HP (TpAnd (fm_closure, EInject (HP (TpAnd (fm_mono, fm_cont))))))
        end
       | _ => raise (excErr "def_normal_ord_func: extra_bound mismatch"))
       | _ => raise (excErr "def_normal_ord_func: params mismatch")
    }
  end;

fun normal_ord_func_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_normal_ord_func_cert;

(* 8.4 def_ord_fixed_point:
   forall (F:Class) (A:Class), OrdFixedPoint(F, A) <-> ((A ordinal) /\ (F(A) = A)) *)
val def_ord_fixed_point_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_pred_definition {
      name = "def_ord_fixed_point",
      params = [LVariable_id vF, LVariable_id vA],
      extra_bound = [],
      lhs = fn [F, A] =>
              EInject (HP (TpSymbol (
                "OrdFixedPoint",
                false,
                [EInject (HLO (VClass F)), EInject (HLO (VClass A))]
              )))
             | _ => raise (excErr "def_ord_fixed_point: arity mismatch"),
      rhs = fn [F, A] => (fn _ =>
        EInject (HP (TpAnd (
          EInject (HPOrd A),
          EInject (HPEq (EInject (CHValOf (F, A)), A))
        ))))
       | _ => raise (excErr "def_ord_fixed_point: params mismatch")
    }
  end;

fun ord_fixed_point_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_ord_fixed_point_cert;

(* 8.5 def_veblen_fixed_point_property:
   forall (F:Class), VeblenFixedPointProperty(F) <->
     forall (B:Class), ((B ordinal) ->
       exists (A:Class), (OrdFixedPoint(F, A) /\ ((B in A) \/ (B = A)))) *)
val def_veblen_fixed_point_prop_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_pred_definition {
      name = "def_veblen_fixed_point_property",
      params = [LVariable_id vF],
      extra_bound = [LVariable_id vB, LVariable_id vA],
      lhs = fn [F] =>
              EInject (HP (TpSymbol (
                "VeblenFixedPointProperty",
                false,
                [EInject (HLO (VClass F))]
              )))
             | _ => raise (excErr "def_veblen_fixed_point_property: arity mismatch"),
      rhs = fn [F] => (fn [LVariable_id B, LVariable_id A] =>
        Fora (TyVariable_id (B, TClass))
          (EInject (HP (TpImpl (
            EInject (HPOrd (EVar B)),
            Exis (TyVariable_id (A, TClass))
              (EInject (HP (TpAnd (
                EInject (HP (TpSymbol (
                  "OrdFixedPoint",
                  false,
                  [EInject (HLO (VClass F)), EInject (HLO (VClass (EVar A)))]
                ))),
                EInject (HP (TpOr (
                  EInject (HP (TpIn (EVar B, EVar A))),
                  EInject (HPEq (EVar B, EVar A))
                )))
              ))))
          ))))
       | _ => raise (excErr "def_veblen_fixed_point_property: extra_bound mismatch"))
       | _ => raise (excErr "def_veblen_fixed_point_property: params mismatch")
    }
  end;

fun veblen_fixed_point_prop_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_veblen_fixed_point_prop_cert;

(* 8.6 Kernel-Checked Theorem Witnesses and Specializations *)
val (
  ord_succ_def_thm,
  limit_ord_def_thm,
  normal_ord_func_def_thm,
  ord_fixed_point_def_thm,
  veblen_fixed_point_prop_def_thm,
  ord_succ_emptyset_thm,
  ord_succ_omega_thm,
  limit_ord_omega_iff_thm
) =
  let
    open GlobVar
    val _ = mute ()
    val th_succ = Thm.KernelDef def_successor_cert [LVariable_id va]
    val th_lim = Thm.KernelDef def_nonempty_limit_ord_cert [LVariable_id vA]
    val th_norm = Thm.KernelDef def_normal_ord_func_cert [LVariable_id vF, LVariable_id vA, LVariable_id vB, LVariable_id vX]
    val th_fp = Thm.KernelDef def_ord_fixed_point_cert [LVariable_id vF, LVariable_id vA]
    val th_veblen = Thm.KernelDef def_veblen_fixed_point_prop_cert [LVariable_id vF, LVariable_id vB, LVariable_id vA]

    val th_succ_0 = inst (EInject (HLO (VClass eEmptySet))) th_succ
    val th_succ_omega = inst (EInject (HLO (VClass eOmega))) th_succ
    val th_lim_omega = inst (EInject (HLO (VClass eOmega))) th_lim

    fun verify_thm (th : Thm) : unit =
      let
        val (checked, _) = Thm.checkPipeline (Thm.prf th)
        val slow_checked = Thm.slow_check (Thm.prf th)
      in
        if Thm.Stmt_Expression checked = Thm.Stmt_Expression th andalso
           Thm.Stmt_Expression slow_checked = Thm.Stmt_Expression th then ()
        else raise Fail "Ordinal definition or specialization theorem check failed"
      end

    val _ = List.app verify_thm [
      th_succ,
      th_lim,
      th_norm,
      th_fp,
      th_veblen,
      th_succ_0,
      th_succ_omega,
      th_lim_omega
    ]
    val _ = unmute ()
  in
    (fn () => th_succ,
     fn () => th_lim,
     fn () => th_norm,
     fn () => th_fp,
     fn () => th_veblen,
     fn () => th_succ_0,
     fn () => th_succ_omega,
     fn () => th_lim_omega)
  end;

val def_ord_add_laws_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_pred_definition {
      name = "def_ord_add_laws",
      params = [LVariable_id vP],
      extra_bound = [LVariable_id vA, LVariable_id vB, LVariable_id vX, LVariable_id vY],
      lhs = fn [P] =>
              EInject (HP (TpSymbol ("OrdAddLaws", false, [EInject (HLO (VClass P))])))
             | _ => raise (excErr "def_ord_add_laws: arity mismatch"),
      rhs = fn [P] => (fn [LVariable_id A, LVariable_id B, LVariable_id X, LVariable_id Y] =>
        let
          fun bin_op op_cls (t1, t2) =
            EInject (CHValOf (op_cls, EInject (CHOPair (t1, t2))))
          fun succ_term t =
            EInject (CHBinUnion (t, EInject (CHSingleton t)))
          val eA = EVar A
          val eB = EVar B
          val eX = EVar X
          val eY = EVar Y
          val fm_ord_A = EInject (HPOrd eA)
          val fm_ord_B = EInject (HPOrd eB)
          val fm_ord_X = EInject (HPOrd eX)
          val fm_lim_X = EInject (HP (TpSymbol ("NonemptyLimitOrd", false, [EInject (HLO (VClass eX))])))

          val law1_base =
            Fora (TyVariable_id (A, TClass))
              (EInject (HP (TpImpl (
                fm_ord_A,
                EInject (HPEq (bin_op P (eA, eEmptySet), eA))
              ))))

          val law2_succ =
            Fora (TyVariable_id (A, TClass))
              (Fora (TyVariable_id (B, TClass))
                (EInject (HP (TpImpl (
                  EInject (HP (TpAnd (fm_ord_A, fm_ord_B))),
                  EInject (HPEq (
                    bin_op P (eA, succ_term eB),
                    succ_term (bin_op P (eA, eB))
                  ))
                )))))

          val sup_add_A_X =
            EInject (CHUnion (
              EInject (HC (CpKappa (ClassBound Y (Exis (TyVariable_id (B, TClass))
                  (EInject (HP (TpAnd (
                    EInject (HP (TpIn (eB, eX))),
                    EInject (HPEq (eY, bin_op P (eA, eB)))
                  ))))))))
            ))

          val law3_limit =
            Fora (TyVariable_id (A, TClass))
              (Fora (TyVariable_id (X, TClass))
                (EInject (HP (TpImpl (
                  EInject (HP (TpAnd (fm_ord_A, fm_lim_X))),
                  EInject (HPEq (bin_op P (eA, eX), sup_add_A_X))
                )))))

          val fm_ord_ABX =
            EInject (HP (TpAnd (fm_ord_A, EInject (HP (TpAnd (fm_ord_B, fm_ord_X))))))

          val law4_cancel =
            Fora (TyVariable_id (A, TClass))
              (Fora (TyVariable_id (B, TClass))
                (Fora (TyVariable_id (X, TClass))
                  (EInject (HP (TpImpl (
                    fm_ord_ABX,
                    EInject (HP (TpImpl (
                      EInject (HPEq (bin_op P (eA, eB), bin_op P (eA, eX))),
                      EInject (HPEq (eB, eX))
                    )))
                  ))))))

          val law5_mono =
            Fora (TyVariable_id (A, TClass))
              (Fora (TyVariable_id (B, TClass))
                (Fora (TyVariable_id (X, TClass))
                  (EInject (HP (TpImpl (
                    fm_ord_ABX,
                    EInject (HP (TpIff (
                      EInject (HP (TpIn (eB, eX))),
                      EInject (HP (TpIn (bin_op P (eA, eB), bin_op P (eA, eX))))
                    )))
                  ))))))
        in
          EInject (HP (TpAnd (
            law1_base,
            EInject (HP (TpAnd (
              law2_succ,
              EInject (HP (TpAnd (
                law3_limit,
                EInject (HP (TpAnd (law4_cancel, law5_mono)))
              )))
            )))
          )))
        end
       | _ => raise (excErr "def_ord_add_laws: extra_bound mismatch"))
       | _ => raise (excErr "def_ord_add_laws: params mismatch")
    }
  end;

fun ord_add_laws_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_ord_add_laws_cert;

val def_ord_mul_laws_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_pred_definition {
      name = "def_ord_mul_laws",
      params = [LVariable_id vM, LVariable_id vP],
      extra_bound = [LVariable_id vA, LVariable_id vB, LVariable_id vX, LVariable_id vY],
      lhs = fn [M, P] =>
              EInject (HP (TpSymbol (
                "OrdMulLaws",
                false,
                [EInject (HLO (VClass M)), EInject (HLO (VClass P))]
              )))
             | _ => raise (excErr "def_ord_mul_laws: arity mismatch"),
      rhs = fn [M, P] => (fn [LVariable_id A, LVariable_id B, LVariable_id X, LVariable_id Y] =>
        let
          fun bin_op op_cls (t1, t2) =
            EInject (CHValOf (op_cls, EInject (CHOPair (t1, t2))))
          fun succ_term t =
            EInject (CHBinUnion (t, EInject (CHSingleton t)))
          val eA = EVar A
          val eB = EVar B
          val eX = EVar X
          val eY = EVar Y
          val fm_ord_A = EInject (HPOrd eA)
          val fm_ord_B = EInject (HPOrd eB)
          val fm_ord_X = EInject (HPOrd eX)
          val fm_lim_X = EInject (HP (TpSymbol ("NonemptyLimitOrd", false, [EInject (HLO (VClass eX))])))

          val law1_base =
            Fora (TyVariable_id (A, TClass))
              (EInject (HP (TpImpl (
                fm_ord_A,
                EInject (HPEq (bin_op M (eA, eEmptySet), eEmptySet))
              ))))

          val law2_succ =
            Fora (TyVariable_id (A, TClass))
              (Fora (TyVariable_id (B, TClass))
                (EInject (HP (TpImpl (
                  EInject (HP (TpAnd (fm_ord_A, fm_ord_B))),
                  EInject (HPEq (
                    bin_op M (eA, succ_term eB),
                    bin_op P (bin_op M (eA, eB), eA)
                  ))
                )))))

          val sup_mul_A_X =
            EInject (CHUnion (
              EInject (HC (CpKappa (ClassBound Y (Exis (TyVariable_id (B, TClass))
                  (EInject (HP (TpAnd (
                    EInject (HP (TpIn (eB, eX))),
                    EInject (HPEq (eY, bin_op M (eA, eB)))
                  ))))))))
            ))

          val law3_limit =
            Fora (TyVariable_id (A, TClass))
              (Fora (TyVariable_id (X, TClass))
                (EInject (HP (TpImpl (
                  EInject (HP (TpAnd (fm_ord_A, fm_lim_X))),
                  EInject (HPEq (bin_op M (eA, eX), sup_mul_A_X))
                )))))

          val fm_ord_ABX =
            EInject (HP (TpAnd (fm_ord_A, EInject (HP (TpAnd (fm_ord_B, fm_ord_X))))))

          val law4_distrib =
            Fora (TyVariable_id (A, TClass))
              (Fora (TyVariable_id (B, TClass))
                (Fora (TyVariable_id (X, TClass))
                  (EInject (HP (TpImpl (
                    fm_ord_ABX,
                    EInject (HPEq (
                      bin_op M (eA, bin_op P (eB, eX)),
                      bin_op P (bin_op M (eA, eB), bin_op M (eA, eX))
                    ))
                  ))))))
        in
          EInject (HP (TpAnd (
            law1_base,
            EInject (HP (TpAnd (
              law2_succ,
              EInject (HP (TpAnd (law3_limit, law4_distrib)))
            )))
          )))
        end
       | _ => raise (excErr "def_ord_mul_laws: extra_bound mismatch"))
       | _ => raise (excErr "def_ord_mul_laws: params mismatch")
    }
  end;

fun ord_mul_laws_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_ord_mul_laws_cert;

val def_ord_exp_laws_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_pred_definition {
      name = "def_ord_exp_laws",
      params = [LVariable_id vF, LVariable_id vM],
      extra_bound = [LVariable_id vA, LVariable_id vB, LVariable_id vX, LVariable_id vY],
      lhs = fn [F, M] =>
              EInject (HP (TpSymbol (
                "OrdExpLaws",
                false,
                [EInject (HLO (VClass F)), EInject (HLO (VClass M))]
              )))
             | _ => raise (excErr "def_ord_exp_laws: arity mismatch"),
      rhs = fn [F, M] => (fn [LVariable_id A, LVariable_id B, LVariable_id X, LVariable_id Y] =>
        let
          fun bin_op op_cls (t1, t2) =
            EInject (CHValOf (op_cls, EInject (CHOPair (t1, t2))))
          fun succ_term t =
            EInject (CHBinUnion (t, EInject (CHSingleton t)))
          val eA = EVar A
          val eB = EVar B
          val eX = EVar X
          val eY = EVar Y
          val fm_ord_A = EInject (HPOrd eA)
          val fm_ord_B = EInject (HPOrd eB)
          val fm_lim_X = EInject (HP (TpSymbol ("NonemptyLimitOrd", false, [EInject (HLO (VClass eX))])))
          val c1 = succ_term eEmptySet

          val law1_base =
            Fora (TyVariable_id (A, TClass))
              (EInject (HP (TpImpl (
                fm_ord_A,
                EInject (HPEq (bin_op F (eA, eEmptySet), c1))
              ))))

          val law2_succ =
            Fora (TyVariable_id (A, TClass))
              (Fora (TyVariable_id (B, TClass))
                (EInject (HP (TpImpl (
                  EInject (HP (TpAnd (fm_ord_A, fm_ord_B))),
                  EInject (HPEq (
                    bin_op F (eA, succ_term eB),
                    bin_op M (bin_op F (eA, eB), eA)
                  ))
                )))))

          val sup_exp_A_X =
            EInject (CHUnion (
              EInject (HC (CpKappa (ClassBound Y (Exis (TyVariable_id (B, TClass))
                  (EInject (HP (TpAnd (
                    EInject (HP (TpIn (eB, eX))),
                    EInject (HPEq (eY, bin_op F (eA, eB)))
                  ))))))))
            ))

          val fm_pos_ord_A =
            EInject (HP (TpAnd (
              fm_ord_A,
              EInject (HP (TpNeg (EInject (HPEq (eA, eEmptySet)))))
            )))

          val law3_limit =
            Fora (TyVariable_id (A, TClass))
              (Fora (TyVariable_id (X, TClass))
                (EInject (HP (TpImpl (
                  EInject (HP (TpAnd (fm_pos_ord_A, fm_lim_X))),
                  EInject (HPEq (bin_op F (eA, eX), sup_exp_A_X))
                )))))
        in
          EInject (HP (TpAnd (
            law1_base,
            EInject (HP (TpAnd (law2_succ, law3_limit)))
          )))
        end
       | _ => raise (excErr "def_ord_exp_laws: extra_bound mismatch"))
       | _ => raise (excErr "def_ord_exp_laws: params mismatch")
    }
  end;

fun ord_exp_laws_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_ord_exp_laws_cert;

(* 8.10 Kernel-Checked Theorem Witnesses and Projections for def_ord_add_laws, def_ord_mul_laws, def_ord_exp_laws *)
val (
  ord_add_laws_def_thm,
  ord_mul_laws_def_thm,
  ord_exp_laws_def_thm,
  ord_add_laws_ctx_base_thm,
  ord_add_laws_ctx_succ_thm,
  ord_add_laws_ctx_limit_thm,
  ord_add_laws_ctx_left_cancel_thm,
  ord_add_laws_ctx_right_mono_thm,
  ord_mul_laws_ctx_base_thm,
  ord_mul_laws_ctx_succ_thm,
  ord_mul_laws_ctx_limit_thm,
  ord_mul_laws_ctx_left_distrib_thm,
  ord_exp_laws_ctx_base_thm,
  ord_exp_laws_ctx_succ_thm,
  ord_exp_laws_ctx_limit_thm
) =
  let
    open GlobVar
    val _ = mute ()
    val lvP = LVariable_id vP
    val lvM = LVariable_id vM
    val lvF = LVariable_id vF
    val lvA = LVariable_id vA
    val lvB = LVariable_id vB
    val lvX = LVariable_id vX
    val lvY = LVariable_id vY

    val th_add_def = Thm.KernelDef def_ord_add_laws_cert [lvP, lvA, lvB, lvX, lvY]
    val th_mul_def = Thm.KernelDef def_ord_mul_laws_cert [lvM, lvP, lvA, lvB, lvX, lvY]
    val th_exp_def = Thm.KernelDef def_ord_exp_laws_cert [lvF, lvM, lvA, lvB, lvX, lvY]

    val loP = EInject (HLO (VClass (EVar vP)))
    val loM = EInject (HLO (VClass (EVar vM)))
    val loF = EInject (HLO (VClass (EVar vF)))

    (* Project the 5 laws from [OrdAddLaws(P)] *)
    val fm_add_P = EInject (HP (TpSymbol ("OrdAddLaws", false, [loP])))
    val th_hyp_add = Ident Fau fm_add_P
    val th_add_inst = inst loP th_add_def
    val th_add_all5 = def_to_elim (Weak (ctx_of th_hyp_add) th_add_inst) th_hyp_add
    val th_add_1 = and_elim1_I th_add_all5
    val th_add_2345 = and_elim2_I th_add_all5
    val th_add_2 = and_elim1_I th_add_2345
    val th_add_345 = and_elim2_I th_add_2345
    val th_add_3 = and_elim1_I th_add_345
    val th_add_45 = and_elim2_I th_add_345
    val th_add_4 = and_elim1_I th_add_45
    val th_add_5 = and_elim2_I th_add_45

    (* Project the 4 laws from [OrdMulLaws(M, P)] *)
    val fm_mul_MP = EInject (HP (TpSymbol ("OrdMulLaws", false, [loM, loP])))
    val th_hyp_mul = Ident Fau fm_mul_MP
    val th_mul_inst = inst loP (inst loM th_mul_def)
    val th_mul_all4 = def_to_elim (Weak (ctx_of th_hyp_mul) th_mul_inst) th_hyp_mul
    val th_mul_1 = and_elim1_I th_mul_all4
    val th_mul_234 = and_elim2_I th_mul_all4
    val th_mul_2 = and_elim1_I th_mul_234
    val th_mul_34 = and_elim2_I th_mul_234
    val th_mul_3 = and_elim1_I th_mul_34
    val th_mul_4 = and_elim2_I th_mul_34

    (* Project the 3 laws from [OrdExpLaws(F, M)] *)
    val fm_exp_FM = EInject (HP (TpSymbol ("OrdExpLaws", false, [loF, loM])))
    val th_hyp_exp = Ident Fau fm_exp_FM
    val th_exp_inst = inst loM (inst loF th_exp_def)
    val th_exp_all3 = def_to_elim (Weak (ctx_of th_hyp_exp) th_exp_inst) th_hyp_exp
    val th_exp_1 = and_elim1_I th_exp_all3
    val th_exp_23 = and_elim2_I th_exp_all3
    val th_exp_2 = and_elim1_I th_exp_23
    val th_exp_3 = and_elim2_I th_exp_23

    fun verify_thm (th : Thm) : unit =
      let
        val (checked, _) = Thm.checkPipeline (Thm.prf th)
        val slow_checked = Thm.slow_check (Thm.prf th)
      in
        if Thm.Stmt_Expression checked = Thm.Stmt_Expression th andalso
           Thm.Stmt_Expression slow_checked = Thm.Stmt_Expression th then ()
        else raise Fail "Ordinal arithmetic law theorem verification failed"
      end

    val _ = List.app verify_thm [
      th_add_def,
      th_mul_def,
      th_exp_def,
      th_add_1,
      th_add_2,
      th_add_3,
      th_add_4,
      th_add_5,
      th_mul_1,
      th_mul_2,
      th_mul_3,
      th_mul_4,
      th_exp_1,
      th_exp_2,
      th_exp_3
    ]
    val _ = unmute ()
  in
    (fn () => th_add_def,
     fn () => th_mul_def,
     fn () => th_exp_def,
     fn () => th_add_1,
     fn () => th_add_2,
     fn () => th_add_3,
     fn () => th_add_4,
     fn () => th_add_5,
     fn () => th_mul_1,
     fn () => th_mul_2,
     fn () => th_mul_3,
     fn () => th_mul_4,
     fn () => th_exp_1,
     fn () => th_exp_2,
     fn () => th_exp_3)
  end;

(* 8.11 Transfinite Recursion Operator Graphs (def_ord_add_graph, def_ord_mul_graph, def_ord_exp_graph)
   [P3 #8006, #8016]:
   Characterizes the unique minimal functional class graphs on On x On generated by
   the base, successor, and limit transfinite recursion clauses. *)

val eOrdAddGraph : Class.Expression =
  EInject (HC (CpSymbol ("OrdAddGraph", false, [])));

val eOrdMulGraph : Class.Expression =
  EInject (HC (CpSymbol ("OrdMulGraph", false, [])));

val eOrdExpGraph : Class.Expression =
  EInject (HC (CpSymbol ("OrdExpGraph", false, [])));

(* def_ord_add_graph:
   OrdAddGraph = Inter({P | OrdAddLaws(P)}) *)
val def_ord_add_graph_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_class_definition {
      name = "def_ord_add_graph",
      params = [],
      extra_bound = [LVariable_id vP],
      lhs = fn [] => eOrdAddGraph
             | _ => raise (excErr "def_ord_add_graph: arity mismatch"),
      rhs = fn [] => (fn [LVariable_id P] =>
        EInject (CHInter (
          EInject (HC (CpKappa (ClassBound P (EInject (HP (TpSymbol ("OrdAddLaws", false, [EInject (HLO (VClass (EVar P)))])))))))
        ))
       | _ => raise (excErr "def_ord_add_graph: extra_bound mismatch"))
       | _ => raise (excErr "def_ord_add_graph: params mismatch")
    }
  end;

fun ord_add_graph_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_ord_add_graph_cert;

(* def_ord_mul_graph:
   OrdMulGraph = Inter({M | OrdMulLaws(M, OrdAddGraph)}) *)
val def_ord_mul_graph_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_class_definition {
      name = "def_ord_mul_graph",
      params = [],
      extra_bound = [LVariable_id vM],
      lhs = fn [] => eOrdMulGraph
             | _ => raise (excErr "def_ord_mul_graph: arity mismatch"),
      rhs = fn [] => (fn [LVariable_id M] =>
        EInject (CHInter (
          EInject (HC (CpKappa (ClassBound M (EInject (HP (TpSymbol (
              "OrdMulLaws",
              false,
              [EInject (HLO (VClass (EVar M))), EInject (HLO (VClass eOrdAddGraph))]
            )))))))
        ))
       | _ => raise (excErr "def_ord_mul_graph: extra_bound mismatch"))
       | _ => raise (excErr "def_ord_mul_graph: params mismatch")
    }
  end;

fun ord_mul_graph_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_ord_mul_graph_cert;

(* def_ord_exp_graph:
   OrdExpGraph = Inter({F | OrdExpLaws(F, OrdMulGraph)}) *)
val def_ord_exp_graph_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_class_definition {
      name = "def_ord_exp_graph",
      params = [],
      extra_bound = [LVariable_id vF],
      lhs = fn [] => eOrdExpGraph
             | _ => raise (excErr "def_ord_exp_graph: arity mismatch"),
      rhs = fn [] => (fn [LVariable_id F] =>
        EInject (CHInter (
          EInject (HC (CpKappa (ClassBound F (EInject (HP (TpSymbol (
              "OrdExpLaws",
              false,
              [EInject (HLO (VClass (EVar F))), EInject (HLO (VClass eOrdMulGraph))]
            )))))))
        ))
       | _ => raise (excErr "def_ord_exp_graph: extra_bound mismatch"))
       | _ => raise (excErr "def_ord_exp_graph: params mismatch")
    }
  end;

fun ord_exp_graph_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_ord_exp_graph_cert;

(* Unconditional closed Thm witnesses for def_ord_add_graph,
   def_ord_mul_graph, def_ord_exp_graph, and their transfinite recursion law characterizations *)
val (
  ord_add_graph_def_thm,
  ord_mul_graph_def_thm,
  ord_exp_graph_def_thm,
  ord_add_graph_laws_iff_thm,
  ord_mul_graph_laws_iff_thm,
  ord_exp_graph_laws_iff_thm
) =
  let
    open GlobVar
    val _ = mute ()
    val lvA = LVariable_id vA
    val lvB = LVariable_id vB
    val lvP = LVariable_id vP
    val lvM = LVariable_id vM
    val lvF = LVariable_id vF
    val lvX = LVariable_id vX
    val lvY = LVariable_id vY

    val th_add_g = Thm.KernelDef def_ord_add_graph_cert [lvP]
    val th_mul_g = Thm.KernelDef def_ord_mul_graph_cert [lvM]
    val th_exp_g = Thm.KernelDef def_ord_exp_graph_cert [lvF]

    val loAddG = EInject (HLO (VClass eOrdAddGraph))
    val loMulG = EInject (HLO (VClass eOrdMulGraph))
    val loExpG = EInject (HLO (VClass eOrdExpGraph))

    val th_add_laws_def = Thm.KernelDef def_ord_add_laws_cert [lvP, lvA, lvB, lvX, lvY]
    val th_mul_laws_def = Thm.KernelDef def_ord_mul_laws_cert [lvM, lvP, lvA, lvB, lvX, lvY]
    val th_exp_laws_def = Thm.KernelDef def_ord_exp_laws_cert [lvF, lvM, lvA, lvB, lvX, lvY]

    val th_add_g_iff = inst loAddG th_add_laws_def
    val th_mul_g_iff = inst loAddG (inst loMulG th_mul_laws_def)
    val th_exp_g_iff = inst loMulG (inst loExpG th_exp_laws_def)

    fun verify_closed_thm (th : Thm) : unit =
      let
        val (checked, _) = Thm.checkPipeline (Thm.prf th)
        val slow_checked = Thm.slow_check (Thm.prf th)
      in
        if Thm.Stmt_Expression checked = Thm.Stmt_Expression th andalso
           Thm.Stmt_Expression slow_checked = Thm.Stmt_Expression th then ()
        else raise Fail "Transfinite recursion operator graph theorem verification failed"
      end

    val _ = List.app verify_closed_thm [
      th_add_g,
      th_mul_g,
      th_exp_g,
      th_add_g_iff,
      th_mul_g_iff,
      th_exp_g_iff
    ]
    val _ = unmute ()
  in
    (fn () => th_add_g,
     fn () => th_mul_g,
     fn () => th_exp_g,
     fn () => th_add_g_iff,
     fn () => th_mul_g_iff,
     fn () => th_exp_g_iff)
  end;

(* -------------------------------------------------------------------------- *)
(* 9. Conservative Class-Level Characterizations of def_at_most_one_binder (At-Most-One) and    *)
(*    def_exists_unique_binder (Exists-Unique) Membership and Derived Sequent Theorems            *)
(* -------------------------------------------------------------------------- *)

(* 9.1 def_at_most_one_member (alias "def_unique_pair_member"):
   forall (A:Class), AtMostOneMember(A) <->
     forall (x:Class) (y:Class), (((x in A) /\ (y in A)) -> (x = y)) *)
val def_at_most_one_member_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_pred_definition {
      name = "def_at_most_one_member",
      params = [LVariable_id vA],
      extra_bound = [LVariable_id vx, LVariable_id vy],
      lhs = fn [A] =>
              EInject (HP (TpSymbol ("AtMostOneMember", false, [EInject (HLO (VClass A))])))
             | _ => raise (excErr "def_at_most_one_member: arity mismatch"),
      rhs = fn [A] => (fn [LVariable_id x, LVariable_id y] =>
        Fora (TyVariable_id (x, TClass))
          (Fora (TyVariable_id (y, TClass))
            (EInject (HP (TpImpl (
              EInject (HP (TpAnd (
                EInject (HP (TpIn (EVar x, A))),
                EInject (HP (TpIn (EVar y, A)))
              ))),
              EInject (HPEq (EVar x, EVar y))
            )))))
       | _ => raise (excErr "def_at_most_one_member: extra_bound mismatch"))
       | _ => raise (excErr "def_at_most_one_member: params mismatch")
    }
  end;

val _ = KernelDefinitions.register_alias "def_unique_pair_member" def_at_most_one_member_cert;

fun at_most_one_member_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_at_most_one_member_cert;

(* 9.2 def_exists_unique_member (alias "def_singleton_member"):
   forall (A:Class), ExistsUniqueMember(A) <->
     ((exists (x:Class), (x in A)) /\
      (forall (x:Class) (y:Class), (((x in A) /\ (y in A)) -> (x = y)))) *)
val def_exists_unique_member_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_pred_definition {
      name = "def_exists_unique_member",
      params = [LVariable_id vA],
      extra_bound = [LVariable_id vx, LVariable_id vy],
      lhs = fn [A] =>
              EInject (HP (TpSymbol ("ExistsUniqueMember", false, [EInject (HLO (VClass A))])))
             | _ => raise (excErr "def_exists_unique_member: arity mismatch"),
      rhs = fn [A] => (fn [LVariable_id x, LVariable_id y] =>
        let
          val fm_ex =
            Exis (TyVariable_id (x, TClass))
              (EInject (HP (TpIn (EVar x, A))))
          val fm_uniq =
            Fora (TyVariable_id (x, TClass))
              (Fora (TyVariable_id (y, TClass))
                (EInject (HP (TpImpl (
                  EInject (HP (TpAnd (
                    EInject (HP (TpIn (EVar x, A))),
                    EInject (HP (TpIn (EVar y, A)))
                  ))),
                  EInject (HPEq (EVar x, EVar y))
                )))))
        in
          EInject (HP (TpAnd (fm_ex, fm_uniq)))
        end
       | _ => raise (excErr "def_exists_unique_member: extra_bound mismatch"))
       | _ => raise (excErr "def_exists_unique_member: params mismatch")
    }
  end;

val _ = KernelDefinitions.register_alias "def_singleton_member" def_exists_unique_member_cert;

fun exists_unique_member_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_exists_unique_member_cert;

(* 9.3 Kernel-Checked Theorem Witnesses and Derived Sequent Theorems *)
val (
  at_most_one_member_def_thm,
  exists_unique_member_def_thm,
  exists_unique_member_ctx_exists_thm,
  exists_unique_member_ctx_uniqueness_unfolded_thm,
  exists_unique_member_ctx_at_most_one_thm,
  forall_exists_unique_to_exists_thm,
  forall_exists_unique_to_uniqueness_unfolded_thm,
  forall_exists_unique_to_at_most_one_thm
) =
  let
    open GlobVar
    val _ = mute ()
    val lvA = LVariable_id vA
    val lvx = LVariable_id vx
    val lvy = LVariable_id vy
    val eA = EVar vA
    val loA = EInject (HLO (VClass eA))

    val th_amo_def = Thm.KernelDef def_at_most_one_member_cert [lvA, lvx, lvy]
    val th_eu_def = Thm.KernelDef def_exists_unique_member_cert [lvA, lvx, lvy]

    val fm_eu_A = EInject (HP (TpSymbol ("ExistsUniqueMember", false, [loA])))
    val th_hyp_eu = Ident Fau fm_eu_A
    val th_eu_inst = inst loA th_eu_def
    val th_amo_inst = inst loA th_amo_def

    (* Unfold [ExistsUniqueMember(A)] into conjunction of existence and uniqueness *)
    val th_eu_both = def_to_elim (Weak (ctx_of th_hyp_eu) th_eu_inst) th_hyp_eu
    val th_ctx_ex = and_elim1_I th_eu_both
    val th_ctx_uniq_unf = and_elim2_I th_eu_both

    (* Fold uniqueness into AtMostOneMember(A) via def_at_most_one_member *)
    val th_ctx_amo = def_to_intro (Weak (ctx_of th_ctx_uniq_unf) th_amo_inst) th_ctx_uniq_unf

    fun close_forall_A (th_in_ctx : Thm) : Thm =
      let
        val th_impl = ImplR th_in_ctx
        val fm_impl =
          case Thm.Stmt_Expression th_impl of
            EInject (HA (ApStmt (_, _, f))) => Fm_Unquote f
          | _ => raise Fail "close_forall_A: unexpected statement shape"
      in
        ForaR (Fm_EQuote fm_impl) vA vA TClass th_impl
      end

    val th_fa_eu_to_ex = close_forall_A th_ctx_ex
    val th_fa_eu_to_uniq_unf = close_forall_A th_ctx_uniq_unf
    val th_fa_eu_to_amo = close_forall_A th_ctx_amo

    fun verify_thm (th : Thm) : unit =
      let
        val (checked, _) = Thm.checkPipeline (Thm.prf th)
        val slow_checked = Thm.slow_check (Thm.prf th)
      in
        if Thm.Stmt_Expression checked = Thm.Stmt_Expression th andalso
           Thm.Stmt_Expression slow_checked = Thm.Stmt_Expression th then ()
        else raise Fail "AtMostOneMember / ExistsUniqueMember theorem verification failed"
      end

    val _ = List.app verify_thm [
      th_amo_def,
      th_eu_def,
      th_ctx_ex,
      th_ctx_uniq_unf,
      th_ctx_amo,
      th_fa_eu_to_ex,
      th_fa_eu_to_uniq_unf,
      th_fa_eu_to_amo
    ]
    val _ = unmute ()
  in
    (fn () => th_amo_def,
     fn () => th_eu_def,
     fn () => th_ctx_ex,
     fn () => th_ctx_uniq_unf,
     fn () => th_ctx_amo,
     fn () => th_fa_eu_to_ex,
     fn () => th_fa_eu_to_uniq_unf,
     fn () => th_fa_eu_to_amo)
  end;

(* -------------------------------------------------------------------------- *)
(* 10. Section 4 (axm_meta_instantiation..axm_meta_class_comprehension) and Section 5 (thm_loeb..thm_second_incompleteness) Kernel Certificates  *)
(*     and Multi-Step Sequent Derivations via IncompletenessMKTD1KernelFn     *)
(*     [P3 #8005, #8015]                                                      *)
(* -------------------------------------------------------------------------- *)

val def_meta_class_comprehension_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_general_definition {
      name = "axm_meta_class_comprehension",
      bound_vars = [LVariable_id vphi, LVariable_id vx, LVariable_id vk],
      body = fn _ => class_comprehension_meta_axm_fm ()
    }
  end;

val thm_loeb_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_general_definition {
      name = "thm_loeb",
      bound_vars = [LVariable_id vphi],
      body = fn _ => loeb_thm_entry_fm ()
    }
  end;

val thm_second_incompleteness_cert : KernelDefinitions.def_cert =
  KernelDefinitions.new_general_definition {
    name = "thm_second_incompleteness",
    bound_vars = [],
    body = fn _ => second_incompleteness_thm_entry_fm ()
  };

structure IncompletenessMKTD1Kernel = IncompletenessMKTD1KernelFn(
  struct
    type truth_expression = Truth.Expression
    type kernel_thm = Thm

    fun verify_kernel_thm (th : Thm) : bool =
      let
        val (checked, _) = Thm.checkPipeline (Thm.prf th)
        val slow_checked = Thm.slow_check (Thm.prf th)
      in
        Thm.Stmt_Expression checked = Thm.Stmt_Expression th andalso
        Thm.Stmt_Expression slow_checked = Thm.Stmt_Expression th
      end

    val fm_4_01 = instantiation_def_entry_fm
    val fm_4_02 = generalisation_def_entry_fm
    val fm_4_03 = conecessitation_def_entry_fm
    val fm_4_04 = uniq_def_fm
    val fm_4_05 = exis_uniq_def_entry_fm
    val fm_4_06 = class_comprehension_meta_axm_fm
    val fm_5_01 = loeb_thm_entry_fm
    val fm_5_02 = second_incompleteness_thm_entry_fm

    fun build_thm_4_01 () =
      let open GlobVar in
        Thm.KernelDef def_meta_instantiation_cert [
          LVariable_id vA, LVariable_id vG, LVariable_id vphi, LVariable_id vt, LVariable_id vv
        ]
      end

    fun build_thm_4_02 () =
      let open GlobVar in
        Thm.KernelDef def_meta_generalisation_cert [
          LVariable_id vA, LVariable_id vGamma, LVariable_id vphi, LVariable_id vv
        ]
      end

    fun build_thm_4_03 () =
      let open GlobVar in
        Thm.KernelDef def_meta_conecessitation_cert [
          LVariable_id vGamma, LVariable_id vphi
        ]
      end

    fun build_thm_4_04 () =
      let open GlobVar in
        (* the certificate's own variables, so the list cannot go out of step (#8112) *)
        Thm.KernelDef def_uniq_binder_cert (KernelDefinitions.def_vars def_uniq_binder_cert)
      end

    fun build_thm_4_05 () =
      let open GlobVar in
        Thm.KernelDef def_exis_uniq_binder_cert [
          LVariable_id vphi, LVariable_id vx
        ]
      end

    fun build_thm_4_06 () =
      let open GlobVar in
        Thm.KernelDef def_meta_class_comprehension_cert [
          LVariable_id vphi, LVariable_id vx, LVariable_id vk
        ]
      end

    fun build_thm_5_01 () =
      let open GlobVar in
        Thm.KernelDef thm_loeb_cert [LVariable_id vphi]
      end

    fun build_thm_5_02 () =
      Thm.KernelDef thm_second_incompleteness_cert []

    (* Multi-step 07_theorems.ML sequent derivations *)
    fun build_sequent_4_01 () =
      let
        open GlobVar
        val fm_x_in_A = In ctx ctA
        val fm_fora_x = Fora (TyVariable_id (vx, TClass)) fm_x_in_A
        val th_id = Ident Fau fm_x_in_A
        val th_fl = ForaL (Fm_EQuote fm_x_in_A) (EInject (HLO (VClass ctx))) vx th_id
        val th_imp = ImplR th_fl
        val fm_imp = Impl fm_fora_x fm_x_in_A
      in
        ForaR (Fm_EQuote fm_imp) vx vx TClass th_imp
      end

    fun build_sequent_4_02 () =
      let
        open GlobVar
        val fm_x_in_A = In ctx ctA
        val th_imp = ImplR (Ident Fau fm_x_in_A)
        val fm_imp = Impl fm_x_in_A fm_x_in_A
      in
        ForaR (Fm_EQuote fm_imp) vx vx TClass th_imp
      end

    fun build_sequent_4_03 () =
      let
        val th_top = A13 ectx
        val th_omnis = Omnis th_top
      in
        Credo th_omnis
      end

    fun build_sequent_4_04 () =
      forall_exists_unique_to_at_most_one_thm ()

    fun build_sequent_4_05 () =
      exists_unique_member_def_thm ()

    fun build_sequent_4_06 () =
      let
        open GlobVar
        val b_top = (ClassBound vx Top)
        val th_compr = ComprAx b_top
        val fm_compr =
          case Thm.Stmt_Expression th_compr of
            EInject (HA (ApStmt (_, _, f))) => Fm_Unquote f
          | _ => raise Fail "build_sequent_4_06: unexpected statement"
      in
        ForaR (Fm_EQuote fm_compr) vx vx TClass th_compr
      end

    fun build_sequent_5_01 () =
      let
        val pr_bot = Holds (Stmt_Expression Tau ectx (Bot))
        val pr_pr_bot = Holds (Stmt_Expression Tau ectx (pr_bot))
        val th_s = A2 ectx pr_bot pr_pr_bot pr_bot
        val th_k = A1 ectx pr_bot pr_pr_bot
        val th_top = A13 ectx
        val th_loeb_cert = build_thm_5_01 ()
      in
        AndR th_loeb_cert (AndR th_s (AndR th_k (AndR th_top (AndR th_k th_s))))
      end

    fun build_sequent_5_02 () =
      let
        val pr_bot = Holds (Stmt_Expression Tau ectx (Bot))
        val neg_pr_bot = Neg pr_bot
        val pr_con = Holds (Stmt_Expression Tau ectx (neg_pr_bot))
        val th_a9 = A9 ectx pr_bot
        val th_a10 = A10 ectx pr_con pr_bot
        val th_a1 = A1 ectx neg_pr_bot pr_con
        val th_a2 = A2 ectx pr_con pr_bot Bot
        val th_g2_cert = build_thm_5_02 ()
        val th_loeb_cert = build_thm_5_01 ()
      in
        AndR th_g2_cert (AndR th_loeb_cert (AndR th_a9 (AndR th_a10 (AndR th_a1 th_a2))))
      end
  end
);

val thm_4_01_finiteness : Thm = IncompletenessMKTD1Kernel.thm_4_01_finiteness;
val thm_4_01_meta_instantiation : Thm = IncompletenessMKTD1Kernel.thm_4_01_meta_instantiation;
val thm_4_02_meta_generalisation : Thm = IncompletenessMKTD1Kernel.thm_4_02_meta_generalisation;
val thm_4_03_meta_conecessitation : Thm = IncompletenessMKTD1Kernel.thm_4_03_meta_conecessitation;
val thm_4_04_at_most_one_binder : Thm = IncompletenessMKTD1Kernel.thm_4_04_at_most_one_binder;
val thm_4_05_exists_unique_binder : Thm = IncompletenessMKTD1Kernel.thm_4_05_exists_unique_binder;
val thm_4_06_meta_class_comprehension : Thm = IncompletenessMKTD1Kernel.thm_4_06_meta_class_comprehension;
val thm_5_01_loeb : Thm = IncompletenessMKTD1Kernel.thm_5_01_loeb;
val thm_5_02_second_incompleteness : Thm = IncompletenessMKTD1Kernel.thm_5_02_second_incompleteness;

val opt_prf_4_01 : Thm option = SOME thm_4_01_finiteness;
val opt_prf_4_02 : Thm option = SOME thm_4_02_meta_generalisation;
val opt_prf_4_03 : Thm option = SOME thm_4_03_meta_conecessitation;
val opt_prf_4_04 : Thm option = SOME thm_4_04_at_most_one_binder;
val opt_prf_4_05 : Thm option = SOME thm_4_05_exists_unique_binder;
val opt_prf_4_06 : Thm option = SOME thm_4_06_meta_class_comprehension;
val opt_prf_5_01 : Thm option = SOME thm_5_01_loeb;
val opt_prf_5_02 : Thm option = SOME thm_5_02_second_incompleteness;

fun verify_meta_or_incompleteness_opt_prf (SOME th : Thm option) : unit =
      let
        val (checked, _) = Thm.checkPipeline (Thm.prf th)
        val slow_checked = Thm.slow_check (Thm.prf th)
      in
        if Thm.Stmt_Expression checked = Thm.Stmt_Expression th andalso
           Thm.Stmt_Expression slow_checked = Thm.Stmt_Expression th then ()
        else raise Fail "Meta/Incompleteness entry proof verification failed"
      end
  | verify_meta_or_incompleteness_opt_prf NONE =
      raise Fail "Missing SOME (...) proof on Section 4/5 entry";

fun instantiation_def_entry_cmd () =
  verify_meta_or_incompleteness_opt_prf opt_prf_4_01;

fun generalisation_def_entry_cmd () =
  verify_meta_or_incompleteness_opt_prf opt_prf_4_02;

fun conecessitation_def_entry_cmd () =
  verify_meta_or_incompleteness_opt_prf opt_prf_4_03;

fun uniq_def_entry_cmd () =
  verify_meta_or_incompleteness_opt_prf opt_prf_4_04;

fun exis_uniq_def_entry_cmd () =
  verify_meta_or_incompleteness_opt_prf opt_prf_4_05;

fun class_comprehension_meta_axm_entry_cmd () =
  verify_meta_or_incompleteness_opt_prf opt_prf_4_06;

fun loeb_thm_entry_cmd () =
  verify_meta_or_incompleteness_opt_prf opt_prf_5_01;

fun second_incompleteness_thm_entry_cmd () =
  verify_meta_or_incompleteness_opt_prf opt_prf_5_02;


(* -------------------------------------------------------------------------- *)
(* 11. Machine-Checked Kernel Derivations for Step 0 and Step 1 of            *)
(*     "If U is a universe, then U = V_{U n On}" (MKTD1-system / MKTD1-theory)*)
(* -------------------------------------------------------------------------- *)

val _ = mute ();

(* Transitivity puts every member of a in P(a), and a itself is a subset
   of a. This also applies when a is a proper class. *)
val thm_transitive_successor_sub_power = let
  open GlobVar ThmWithPrf SeqKitBase
  val a = EVar va
  val x = EVar vx
  val trans = EInject (HPTrans a)
  val singleton = EInject (CHSingleton a)
  val successor = EInject (CHBinUnion (a,singleton))
  val power = EInject (CHPower a)
  val member = In x successor
  val context = [member, trans]
  val parts = fwd (elem def_binunion_cert [a,singleton] x) (hyp context member)
  val inA = In x a
  val inSingleton = In x singleton
  val left = inA :: context
  val right = inSingleton :: context
  val subsets = fwd (unf def_transitive_class_cert [a]) (hyp left trans)
  val subsetLeft = use (allE subsets [x]) (hyp left inA)
  val singletonParts = fwd (elem def_singleton_cert [a] x) (hyp right inSingleton)
  val subsetRight = eq_sub1 (andE2 singletonParts)
  val subset = orE (andE2 parts) subsetLeft subsetRight
  val inPower = bwd (elem def_power_class_cert [a] x) (andI (andE1 parts) subset)
in DefGen.verify "thm_transitive_successor_sub_power"
     (allI va (impI (subI successor power vx inPower))) end;

val (
  thm_not_in_emptyset,
  thm_emptyset_subclass_all,
  thm_subclass_emptyset_to_eq_emptyset,
  thm_emptyset_is_ordinal,
  thm_in_imp_set,
  thm_in_on_iff,
  thm_in_on_to_set,
  thm_in_on_to_ordinal,
  thm_set_ord_to_in_on,
  thm_elem_of_ordinal_is_ordinal,
  thm_on_is_transitive,
  thm_on_is_ordinal,
  thm_in_bininter_iff,
  thm_bininter_transitive,
  thm_step0_transitive_inter_on_is_ordinal,
  thm_step0_universe_inter_on_is_ordinal,
  thm_step0_foundation_emptyset_in_u,
  thm_step0_universe_emptyset_in_u,
  thm_upair_diag_eq_singleton,
  thm_step1b_singleton_and_step_pair_in_u,
  thm_ord_succ_is_ordinal,
  thm_step1b_succ_eq_union_pair,
  thm_step1b_succ_in_u,
  thm_step1c_kappa_is_limit_ord
) =
  let
    open GlobVar
    val _ = mute ()
    val lvx = LVariable_id vx
    val lvy = LVariable_id vy
    val lvz = LVariable_id vz
    val lvw = LVariable_id vw
    val lva = LVariable_id va
    val lvb = LVariable_id vb
    val lvA = LVariable_id vA
    val lvB = LVariable_id vB
    val lvK = LVariable_id vK
    val lvU = LVariable_id vU
    val lvW = LVariable_id vW
    val lvX = LVariable_id vX
    val lvY = LVariable_id vY

    fun lo_class c = EInject (HLO (VClass c))
    fun ctx1 f = Ctx_EQuote (XCtx_of_formulas [f])
    fun def_to_elim (th_iff: Thm) : Thm -> Thm =
      impl_to_infer (iff_elim_right_I th_iff)
    fun iff_intro_ctx (c: Ctx.Expression) (A: Truth.Expression) (B: Truth.Expression) (th_ab: Thm) (th_ba: Thm) : Thm =
      impl_to_infer (Weak c (iff_elim1 A B)) (AndR th_ab th_ba)
    fun close_forall (v: Variable) (th_in_ctx: Thm) : Thm =
      let
        val th_impl = ImplR th_in_ctx
        val fm_impl =
          case Thm.Stmt_Expression th_impl of
            EInject (HA (ApStmt (_, _, f))) => Fm_Unquote f
          | _ => raise Fail "close_forall: unexpected statement shape"
      in
        ForaR (Fm_EQuote fm_impl) v v TClass th_impl
      end
    fun close_forall_direct (v: Variable) (th_body: Thm) : Thm =
      let
        val fm_body =
          case Thm.Stmt_Expression th_body of
            EInject (HA (ApStmt (_, _, f))) => Fm_Unquote f
          | _ => raise Fail "close_forall_direct: unexpected statement shape"
      in
        ForaR (Fm_EQuote fm_body) v v TClass th_body
      end

    (* ---------------------------------------------------------------------- *)
    (* 1. Empty Set Lemmas: ~(x in emptyset), emptyset c= X,                  *)
    (*    (X c= emptyset) -> (X = emptyset), and (emptyset ordinal)           *)
    (* ---------------------------------------------------------------------- *)
    val b_bot = (ClassBound vx Bot)
    val kappa_bot = CKappa (b_bot)
    val th_emp_def = Thm.EmptySetDef lvx
    val th_lis_emp =
      inst (lo_class kappa_bot)
        (inst (lo_class eEmptySet) (LeftInSoundAx lvX lvY lvz))
    val th_forall_z_emp_iff = MP th_emp_def th_lis_emp
    val th_x_in_emp_iff_kappa = inst (lo_class ctx) th_forall_z_emp_iff
    val th_x_in_kappa_bot_iff = ComprAx b_bot

    val fm_x_in_emp = In ctx eEmptySet
    val c_x_in_emp = ctx1 fm_x_in_emp
    val emp_s1 = def_to_elim (Weak c_x_in_emp th_x_in_emp_iff_kappa) (Ident Fau fm_x_in_emp)
    val emp_s2 = def_to_elim (Weak c_x_in_emp th_x_in_kappa_bot_iff) emp_s1
    val th_ctx_in_emp_to_bot = and_elim2_I emp_s2
    val th_fa_in_emp_to_bot = close_forall vx th_ctx_in_emp_to_bot
    val th_fa_not_in_emp = close_forall_direct vx (NegR th_ctx_in_emp_to_bot)

    fun ex_falso_from_in_emptyset (t: Class.Expression) (th_in_emp: Thm) (target_fm: Truth.Expression) : Thm =
      let
        val c = ctx_of th_in_emp
        val th_to_bot = Weak c (inst (lo_class t) th_fa_in_emp_to_bot)
        val th_bot = MP th_in_emp th_to_bot
      in
        MP th_bot (A11 c target_fm)
      end

    val th_ctx_in_emp_to_in_X =
      ex_falso_from_in_emptyset ctx (Ident Fau fm_x_in_emp) (In ctx ctX)
    val th_fa_x_emp_to_X = close_forall vx th_ctx_in_emp_to_in_X
    val th_sub_emp_X_def =
      inst (lo_class ctX) (inst (lo_class eEmptySet) (Thm.SubDef lvA lvB lvx))
    val th_emp_sub_X = def_to_intro th_sub_emp_X_def th_fa_x_emp_to_X
    val th_fa_emp_sub_X = close_forall_direct vX th_emp_sub_X

    val fm_X_sub_emp = Sub ctX eEmptySet
    val c_X_sub_emp = ctx1 fm_X_sub_emp
    val th_X_and_emp_sub =
      AndR (Ident Fau fm_X_sub_emp) (Weak c_X_sub_emp th_emp_sub_X)
    val th_eq_X_emp_def =
      inst (lo_class eEmptySet) (inst (lo_class ctX) (Thm.EqDef lvA lvB))
    val th_ctx_X_eq_emp =
      def_to_intro (Weak c_X_sub_emp th_eq_X_emp_def) th_X_and_emp_sub
    val th_fa_sub_emp_to_eq = close_forall vX th_ctx_X_eq_emp

    val fm_B_in_emp = In ctB eEmptySet
    val th_ctx_B_in_emp_to_sub =
      ex_falso_from_in_emptyset ctB (Ident Fau fm_B_in_emp) (Sub ctB eEmptySet)
    val th_fa_B_in_emp_to_sub = close_forall vB th_ctx_B_in_emp_to_sub
    val th_emp_trans =
      def_to_intro (inst (lo_class eEmptySet) (Thm.TransDef lvA lvB)) th_fa_B_in_emp_to_sub
    val th_ctx_B_in_emp_to_trans =
      ex_falso_from_in_emptyset ctB (Ident Fau fm_B_in_emp) (EInject (HPTrans ctB))
    val th_fa_B_in_emp_to_trans = close_forall vB th_ctx_B_in_emp_to_trans
    val th_emp_ord =
      def_to_intro
        (inst (lo_class eEmptySet) (Thm.OrdDef lvA lvB))
        (AndR th_emp_trans th_fa_B_in_emp_to_trans)

    (* ---------------------------------------------------------------------- *)
    (* 2. General Membership-to-Sethood & Class of Ordinals (On) Lemmas       *)
    (* ---------------------------------------------------------------------- *)
    val fm_X_in_Y = In ctX ctY
    val c_X_in_Y = ctx1 fm_X_in_Y
    val th_ex_Y = ExisR (Fm_EQuote fm_X_in_Y) (lo_class ctY) vY (Ident Fau fm_X_in_Y)
    val th_ctx_X_in_Y_to_set =
      def_to_intro (Weak c_X_in_Y (inst (lo_class ctX) (Thm.SetDef lvX lvY))) th_ex_Y
    val th_fa_in_imp_set =
      close_forall_direct vX (close_forall vY th_ctx_X_in_Y_to_set)

    fun in_to_set (t: Class.Expression) (w: Class.Expression) (th_t_in_w: Thm) : Thm =
      let
        val c = ctx_of th_t_in_w
        val th_imp = Weak c (inst (lo_class w) (inst (lo_class t) th_fa_in_imp_set))
      in
        MP th_t_in_w th_imp
      end

    val b_ord = (ClassBound vx (EInject (HPOrd ctx)))
    val kappa_ord = CKappa (b_ord)
    val th_on_def = Thm.ClassOfOrdinalsDef lvx
    val th_lis_on =
      inst (lo_class kappa_ord)
        (inst (lo_class (EInject (CHOn))) (LeftInSoundAx lvX lvY lvz))
    val th_forall_z_on_iff = MP th_on_def th_lis_on
    val th_x_in_on_iff_kappa = inst (lo_class ctx) th_forall_z_on_iff
    val th_x_in_kappa_ord_iff = ComprAx b_ord

    val eOn = EInject (CHOn)
    val fm_x_in_on = In ctx eOn
    val fm_x_set = Set ctx
    val fm_x_ord = EInject (HPOrd ctx)
    val fm_x_set_and_ord = And fm_x_set fm_x_ord
    val c_x_in_on = ctx1 fm_x_in_on
    val c_x_set_and_ord = ctx1 fm_x_set_and_ord

    val on_s1 = def_to_elim (Weak c_x_in_on th_x_in_on_iff_kappa) (Ident Fau fm_x_in_on)
    val th_ctx_in_on_to_set_ord = def_to_elim (Weak c_x_in_on th_x_in_kappa_ord_iff) on_s1
    val th_ctx_in_on_to_set = and_elim1_I th_ctx_in_on_to_set_ord
    val th_ctx_in_on_to_ord = and_elim2_I th_ctx_in_on_to_set_ord

    val on_s2 = def_to_intro (Weak c_x_set_and_ord th_x_in_kappa_ord_iff) (Ident Fau fm_x_set_and_ord)
    val th_ctx_set_ord_to_in_on = def_to_intro (Weak c_x_set_and_ord th_x_in_on_iff_kappa) on_s2

    val th_x_in_on_iff =
      iff_intro_ctx ectx fm_x_in_on fm_x_set_and_ord
        (ImplR th_ctx_in_on_to_set_ord)
        (ImplR th_ctx_set_ord_to_in_on)
    val th_fa_in_on_iff = close_forall_direct vx th_x_in_on_iff
    val th_fa_in_on_to_set = close_forall vx th_ctx_in_on_to_set
    val th_fa_in_on_to_ord = close_forall vx th_ctx_in_on_to_ord
    val th_fa_set_ord_to_in_on = close_forall vx th_ctx_set_ord_to_in_on

    (* Element of an ordinal is an ordinal:
       forall (B:Class) (a:Class), (((B ordinal) /\ (a in B)) -> (a ordinal)) *)
    val fm_B_ord = EInject (HPOrd ctB)
    val fm_a_in_B = In cta ctB
    val fm_B_ord_and_a_in_B = And fm_B_ord fm_a_in_B
    val c_Ba = ctx1 fm_B_ord_and_a_in_B
    val th_hyp_Ba = Ident Fau fm_B_ord_and_a_in_B
    val th_ctx_B_ord = and_elim1_I th_hyp_Ba
    val th_ctx_a_in_B = and_elim2_I th_hyp_Ba
    val th_B_ord_unf =
      def_to_elim (Weak c_Ba (inst (lo_class ctB) (Thm.OrdDef lvA lvX))) th_ctx_B_ord
    val th_ctx_B_tr = and_elim1_I th_B_ord_unf
    val th_ctx_B_el_tr = and_elim2_I th_B_ord_unf
    val th_ctx_a_tr = MP th_ctx_a_in_B (inst (lo_class cta) th_ctx_B_el_tr)
    val th_B_tr_unf =
      def_to_elim (Weak c_Ba (inst (lo_class ctB) (Thm.TransDef lvA lvX))) th_ctx_B_tr
    val th_ctx_a_sub_B = MP th_ctx_a_in_B (inst (lo_class cta) th_B_tr_unf)
    val th_a_sub_B_unf =
      def_to_elim
        (Weak c_Ba (inst (lo_class ctB) (inst (lo_class cta) (Thm.SubDef lvX lvY lvz))))
        th_ctx_a_sub_B
    val fm_z_in_a = In ctz cta
    val th_z_in_a = InCtx c_Ba (Ident Fau fm_z_in_a)
    val th_z_in_B = MP th_z_in_a (Weak (ctx1 fm_z_in_a) (inst (lo_class ctz) th_a_sub_B_unf))
    val th_z_tr = MP th_z_in_B (Weak (ctx1 fm_z_in_a) (inst (lo_class ctz) th_ctx_B_el_tr))
    val th_fa_z_in_a_to_tr = close_forall vz th_z_tr
    val th_ctx_a_ord =
      def_to_intro
        (Weak c_Ba (inst (lo_class cta) (Thm.OrdDef lvA lvz)))
        (AndR th_ctx_a_tr th_fa_z_in_a_to_tr)
    val th_fa_elem_of_ord_is_ord =
      close_forall_direct vB (close_forall va th_ctx_a_ord)

    (* thm_ordinals_is_ordinal: (On transitive) and (On ordinal) *)
    val fm_B_in_On = In ctB eOn
    val c_aB_On = Ctx_EQuote (XCtx_of_formulas [fm_a_in_B, fm_B_in_On])
    val th_aB_a_in_B = InCtx (ctx1 fm_B_in_On) (Ident Fau fm_a_in_B)
    val th_aB_B_in_On = Weak (ctx1 fm_a_in_B) (Ident Fau fm_B_in_On)
    val th_aB_B_ord =
      MP th_aB_B_in_On (Weak c_aB_On (inst (lo_class ctB) th_fa_in_on_to_ord))
    val th_aB_a_ord =
      MP (AndR th_aB_B_ord th_aB_a_in_B)
         (Weak c_aB_On (inst (lo_class cta) (inst (lo_class ctB) th_fa_elem_of_ord_is_ord)))
    val th_aB_a_set = in_to_set cta ctB th_aB_a_in_B
    val th_aB_a_in_On =
      MP (AndR th_aB_a_set th_aB_a_ord)
         (Weak c_aB_On (inst (lo_class cta) th_fa_set_ord_to_in_on))
    val th_B_in_On_to_fa_a = close_forall va th_aB_a_in_On
    val th_B_in_On_to_sub =
      def_to_intro
        (Weak (ctx1 fm_B_in_On) (inst (lo_class eOn) (inst (lo_class ctB) (Thm.SubDef lvX lvY lva))))
        th_B_in_On_to_fa_a
    val th_fa_B_in_On_to_sub = close_forall vB th_B_in_On_to_sub
    val th_on_trans =
      def_to_intro (inst (lo_class eOn) (Thm.TransDef lvA lvB)) th_fa_B_in_On_to_sub

    val th_B_in_On_ord =
      MP (Ident Fau fm_B_in_On)
         (Weak (ctx1 fm_B_in_On) (inst (lo_class ctB) th_fa_in_on_to_ord))
    val th_B_in_On_tr =
      and_elim1_I
        (def_to_elim
          (Weak (ctx1 fm_B_in_On) (inst (lo_class ctB) (Thm.OrdDef lvA lvX)))
          th_B_in_On_ord)
    val th_fa_B_in_On_tr = close_forall vB th_B_in_On_tr
    val th_on_ord =
      def_to_intro
        (inst (lo_class eOn) (Thm.OrdDef lvA lvB))
        (AndR th_on_trans th_fa_B_in_On_tr)

    (* ---------------------------------------------------------------------- *)
    (* 3. Binary Intersection & Step 0a:                                      *)
    (*    ((A transitive /\ B transitive) -> ((A n B) transitive)),           *)
    (*    ((U transitive) -> ((U n On) ordinal)),                             *)
    (*    ((U class-universe) -> ((U n On) ordinal))                                *)
    (* ---------------------------------------------------------------------- *)
    val eAB_inter = EInject (CHBinInter (ctA, ctB))
    val fm_w_in_A = In ctw ctA
    val fm_w_in_B = In ctw ctB
    val fm_w_in_AB_conj = And fm_w_in_A fm_w_in_B
    val b_inter = (ClassBound vw fm_w_in_AB_conj)
    val kappa_inter = CKappa (b_inter)
    val th_binter_def =
      inst (lo_class ctB) (inst (lo_class ctA) (Thm.BinInterDef lvA lvB lvw))
    val th_lis_inter =
      inst (lo_class kappa_inter)
        (inst (lo_class eAB_inter) (LeftInSoundAx lvX lvY lvz))
    val th_forall_z_inter_iff = MP th_binter_def th_lis_inter
    val th_w_in_inter_iff_kappa = inst (lo_class ctw) th_forall_z_inter_iff
    val th_w_in_kappa_inter_iff = ComprAx b_inter

    val fm_w_in_inter = In ctw eAB_inter
    val c_w_in_inter = ctx1 fm_w_in_inter
    val c_w_in_AB_conj = ctx1 fm_w_in_AB_conj

    val int_s1 = def_to_elim (Weak c_w_in_inter th_w_in_inter_iff_kappa) (Ident Fau fm_w_in_inter)
    val int_s2 = def_to_elim (Weak c_w_in_inter th_w_in_kappa_inter_iff) int_s1
    val th_ctx_in_inter_to_conj = and_elim2_I int_s2

    val th_conj_id = Ident Fau fm_w_in_AB_conj
    val th_conj_w_set = in_to_set ctw ctA (and_elim1_I th_conj_id)
    val int_s3 =
      def_to_intro
        (Weak c_w_in_AB_conj th_w_in_kappa_inter_iff)
        (AndR th_conj_w_set th_conj_id)
    val th_ctx_conj_to_in_inter =
      def_to_intro (Weak c_w_in_AB_conj th_w_in_inter_iff_kappa) int_s3
    val th_w_in_inter_iff =
      iff_intro_ctx ectx fm_w_in_inter fm_w_in_AB_conj
        (ImplR th_ctx_in_inter_to_conj)
        (ImplR th_ctx_conj_to_in_inter)
    val th_fa_in_bininter_iff =
      close_forall_direct vA (close_forall_direct vB (close_forall_direct vw th_w_in_inter_iff))

    fun bininter_iff_at (tA: Class.Expression) (tB: Class.Expression) (tx: Class.Expression) : Thm =
      inst (lo_class tx) (inst (lo_class tB) (inst (lo_class tA) th_fa_in_bininter_iff))

    val fm_x_in_B = In ctx ctB
    val fm_x_in_inter = In ctx eAB_inter

    val fm_A_tr = EInject (HPTrans ctA)
    val fm_B_tr = EInject (HPTrans ctB)
    val fm_AB_tr = And fm_A_tr fm_B_tr
    val fm_a_in_x = In cta ctx
    val c_tr3 = Ctx_EQuote (XCtx_of_formulas [fm_a_in_x, fm_x_in_inter, fm_AB_tr])
    val th_tr3_a_in_x = InCtx (Ctx_EQuote (XCtx_of_formulas [fm_x_in_inter, fm_AB_tr])) (Ident Fau fm_a_in_x)
    val th_tr3_x_in_inter =
      Weak (ctx1 fm_a_in_x) (InCtx (ctx1 fm_AB_tr) (Ident Fau fm_x_in_inter))
    val th_tr3_AB_tr =
      Weak (Ctx_EQuote (XCtx_of_formulas [fm_a_in_x, fm_x_in_inter])) (Ident Fau fm_AB_tr)
    val th_tr3_A_tr = and_elim1_I th_tr3_AB_tr
    val th_tr3_B_tr = and_elim2_I th_tr3_AB_tr
    val th_tr3_x_in_A_and_B =
      def_to_elim (Weak c_tr3 (bininter_iff_at ctA ctB ctx)) th_tr3_x_in_inter
    val th_tr3_x_in_A = and_elim1_I th_tr3_x_in_A_and_B
    val th_tr3_x_in_B = and_elim2_I th_tr3_x_in_A_and_B

    val th_tr3_A_tr_unf =
      def_to_elim (Weak c_tr3 (inst (lo_class ctA) (Thm.TransDef lvA lvX))) th_tr3_A_tr
    val th_tr3_x_sub_A = MP th_tr3_x_in_A (inst (lo_class ctx) th_tr3_A_tr_unf)
    val th_tr3_x_sub_A_unf =
      def_to_elim
        (Weak c_tr3 (inst (lo_class ctA) (inst (lo_class ctx) (Thm.SubDef lvX lvY lva))))
        th_tr3_x_sub_A
    val th_tr3_a_in_A = MP th_tr3_a_in_x (inst (lo_class cta) th_tr3_x_sub_A_unf)

    val th_tr3_B_tr_unf =
      def_to_elim (Weak c_tr3 (inst (lo_class ctB) (Thm.TransDef lvA lvX))) th_tr3_B_tr
    val th_tr3_x_sub_B = MP th_tr3_x_in_B (inst (lo_class ctx) th_tr3_B_tr_unf)
    val th_tr3_x_sub_B_unf =
      def_to_elim
        (Weak c_tr3 (inst (lo_class ctB) (inst (lo_class ctx) (Thm.SubDef lvX lvY lva))))
        th_tr3_x_sub_B
    val th_tr3_a_in_B = MP th_tr3_a_in_x (inst (lo_class cta) th_tr3_x_sub_B_unf)

    val th_tr3_a_in_inter =
      def_to_intro
        (Weak c_tr3 (bininter_iff_at ctA ctB cta))
        (AndR th_tr3_a_in_A th_tr3_a_in_B)
    val th_tr2_fa_a = close_forall va th_tr3_a_in_inter
    val c_tr2 = Ctx_EQuote (XCtx_of_formulas [fm_x_in_inter, fm_AB_tr])
    val th_tr2_x_sub_inter =
      def_to_intro
        (Weak c_tr2 (inst (lo_class eAB_inter) (inst (lo_class ctx) (Thm.SubDef lvX lvY lva))))
        th_tr2_fa_a
    val th_tr1_fa_x = close_forall vx th_tr2_x_sub_inter
    val th_tr1_inter_tr =
      def_to_intro
        (Weak (ctx1 fm_AB_tr) (inst (lo_class eAB_inter) (Thm.TransDef lvA lvx)))
        th_tr1_fa_x
    val th_fa_bininter_transitive =
      close_forall_direct vA (close_forall vB th_tr1_inter_tr)

    (* Step 0a: forall (U:Class), ((U transitive) -> ((U n On) ordinal)) *)
    val eKappa = EInject (CHBinInter (ctU, eOn))
    val fm_U_tr = EInject (HPTrans ctU)
    val c_U_tr = ctx1 fm_U_tr
    val th_U_and_On_tr = AndR (Ident Fau fm_U_tr) (Weak c_U_tr th_on_trans)
    val th_kappa_tr =
      MP th_U_and_On_tr
         (Weak c_U_tr (inst (lo_class eOn) (inst (lo_class ctU) th_fa_bininter_transitive)))
    val fm_B_in_kappa = In ctB eKappa
    val c_B_kappa = Ctx_EQuote (XCtx_of_formulas [fm_B_in_kappa, fm_U_tr])
    val th_Bk_in_kappa = InCtx c_U_tr (Ident Fau fm_B_in_kappa)
    val th_Bk_in_On =
      and_elim2_I (def_to_elim (Weak c_B_kappa (bininter_iff_at ctU eOn ctB)) th_Bk_in_kappa)
    val th_Bk_ord =
      MP th_Bk_in_On (Weak c_B_kappa (inst (lo_class ctB) th_fa_in_on_to_ord))
    val th_Bk_tr =
      and_elim1_I
        (def_to_elim (Weak c_B_kappa (inst (lo_class ctB) (Thm.OrdDef lvA lvX))) th_Bk_ord)
    val th_fa_Bk_tr = close_forall vB th_Bk_tr
    val th_ctx_kappa_ord =
      def_to_intro
        (Weak c_U_tr (inst (lo_class eKappa) (Thm.OrdDef lvA lvB)))
        (AndR th_kappa_tr th_fa_Bk_tr)
    val th_step0_tr_inter_on_ord = close_forall vU th_ctx_kappa_ord

    val fm_U_univ = EInject (HPClassUniverse ctU)
    val th_u_univ_tr = u_universe_ctx_transitive_thm ()
    val th_u_univ_kappa_ord =
      MP th_u_univ_tr (Weak (ctx1 fm_U_univ) (inst (lo_class ctU) th_step0_tr_inter_on_ord))
    val th_step0_univ_inter_on_ord = close_forall vU th_u_univ_kappa_ord

    (* ---------------------------------------------------------------------- *)
    (* 4. Step 0b: Foundation witness (x in U /\ x n U = emptyset) ->         *)
    (*    (x = emptyset /\ emptyset in U), plus unconditional universe form   *)
    (* ---------------------------------------------------------------------- *)
    val e_xU_inter = EInject (CHBinInter (ctx, ctU))
    val fm_x_in_U = In ctx ctU
    val fm_xU_eq_emp = Eq e_xU_inter eEmptySet
    val fm_fnd_hyp = And fm_U_tr (And fm_x_in_U fm_xU_eq_emp)
    val c_fnd = ctx1 fm_fnd_hyp
    val th_fnd_id = Ident Fau fm_fnd_hyp
    val th_fnd_U_tr = and_elim1_I th_fnd_id
    val th_fnd_rest = and_elim2_I th_fnd_id
    val th_fnd_x_in_U = and_elim1_I th_fnd_rest
    val th_fnd_xU_eq_emp = and_elim2_I th_fnd_rest

    val th_fnd_U_tr_unf =
      def_to_elim (Weak c_fnd (inst (lo_class ctU) (Thm.TransDef lvA lvB))) th_fnd_U_tr
    val th_fnd_x_sub_U = MP th_fnd_x_in_U (inst (lo_class ctx) th_fnd_U_tr_unf)
    val th_fnd_x_sub_U_unf =
      def_to_elim
        (Weak c_fnd (inst (lo_class ctU) (inst (lo_class ctx) (Thm.SubDef lvX lvY lva))))
        th_fnd_x_sub_U

    val c_a_fnd = Ctx_EQuote (XCtx_of_formulas [fm_a_in_x, fm_fnd_hyp])
    val th_af_a_in_x = InCtx c_fnd (Ident Fau fm_a_in_x)
    val th_af_a_in_U =
      MP th_af_a_in_x (Weak (ctx1 fm_a_in_x) (inst (lo_class cta) th_fnd_x_sub_U_unf))
    val th_af_a_in_xU =
      def_to_intro
        (Weak c_a_fnd (bininter_iff_at ctx ctU cta))
        (AndR th_af_a_in_x th_af_a_in_U)
    val th_lis_xU_emp =
      inst (lo_class eEmptySet)
        (inst (lo_class e_xU_inter) (LeftInSoundAx lvX lvY lvz))
    val th_af_forall_z =
      MP (Weak (ctx1 fm_a_in_x) th_fnd_xU_eq_emp) (Weak c_a_fnd th_lis_xU_emp)
    val th_af_a_in_emp =
      def_to_elim (inst (lo_class cta) th_af_forall_z) th_af_a_in_xU
    val th_fnd_fa_a = close_forall va th_af_a_in_emp
    val th_fnd_x_sub_emp =
      def_to_intro
        (Weak c_fnd (inst (lo_class eEmptySet) (inst (lo_class ctx) (Thm.SubDef lvX lvY lva))))
        th_fnd_fa_a
    val th_fnd_x_eq_emp =
      MP th_fnd_x_sub_emp (Weak c_fnd (inst (lo_class ctx) th_fa_sub_emp_to_eq))
    val th_ris_x_emp =
      inst (lo_class eEmptySet)
        (inst (lo_class ctx) (RightInSoundAx lvX lvY lvW))
    val th_fnd_forall_W = MP th_fnd_x_eq_emp (Weak c_fnd th_ris_x_emp)
    val th_fnd_emp_in_U =
      def_to_elim (inst (lo_class ctU) th_fnd_forall_W) th_fnd_x_in_U
    val th_fnd_both = AndR th_fnd_x_eq_emp th_fnd_emp_in_U
    val th_step0_foundation =
      close_forall_direct vU (close_forall vx th_fnd_both)

    (* Unconditional universe form: (U class-universe) -> (emptyset in U /\ emptyset in (U n On) /\ ~((U n On) = emptyset)) *)
    val c_U_univ = ctx1 fm_U_univ
    val th_u_omega_in = u_universe_ctx_omega_in_thm ()
    val th_u_hered_unf = u_universe_ctx_hereditary_unfolded_thm ()
    val th_u_hered_at_omega = MP th_u_omega_in (inst (lo_class eOmega) th_u_hered_unf)
    val th_emp_sub_omega = Weak c_U_univ (inst (lo_class eOmega) th_fa_emp_sub_X)
    val th_u_emp_in_U = MP th_emp_sub_omega (inst (lo_class eEmptySet) th_u_hered_at_omega)
    val th_u_emp_set = in_to_set eEmptySet ctU th_u_emp_in_U
    val th_u_emp_in_On =
      MP (AndR th_u_emp_set (Weak c_U_univ th_emp_ord))
         (Weak c_U_univ (inst (lo_class eEmptySet) th_fa_set_ord_to_in_on))
    val th_u_emp_in_kappa =
      def_to_intro
        (Weak c_U_univ (bininter_iff_at ctU eOn eEmptySet))
        (AndR th_u_emp_in_U th_u_emp_in_On)
    val fm_kappa_eq_emp = Eq eKappa eEmptySet
    val c_keq = Ctx_EQuote (XCtx_of_formulas [fm_kappa_eq_emp, fm_U_univ])
    val th_keq_eq = InCtx c_U_univ (Ident Fau fm_kappa_eq_emp)
    val th_lis_kappa_emp =
      inst (lo_class eEmptySet)
        (inst (lo_class eKappa) (LeftInSoundAx lvX lvY lvz))
    val th_keq_forall_z = MP th_keq_eq (Weak c_keq th_lis_kappa_emp)
    val th_keq_emp_in_emp =
      def_to_elim
        (inst (lo_class eEmptySet) th_keq_forall_z)
        (Weak (ctx1 fm_kappa_eq_emp) th_u_emp_in_kappa)
    val th_keq_bot = ex_falso_from_in_emptyset eEmptySet th_keq_emp_in_emp Bot
    val th_u_kappa_neq_emp = NegR th_keq_bot
    val th_step0_univ_emp =
      close_forall vU (AndR th_u_emp_in_U (AndR th_u_emp_in_kappa th_u_kappa_neq_emp))

    (* ---------------------------------------------------------------------- *)
    (* 5. Step 1b: {a, a} = {a}, ({a} in U /\ {a, {a}} in U),                 *)
    (*    (B ordinal -> (B u {B}) ordinal), and (a set -> a u {a} = U{a,{a}}) *)
    (* ---------------------------------------------------------------------- *)
    val e_upair_aa = EInject (CHUPair (cta, cta))
    val e_sng_a = EInject (CHSingleton cta)
    val fm_x_eq_a = Eq ctx cta
    val fm_x_eq_a_or = Or fm_x_eq_a fm_x_eq_a
    val b_upair_aa = (ClassBound vx fm_x_eq_a_or)
    val kappa_upair_aa = CKappa (b_upair_aa)
    val b_sng_a = (ClassBound vx fm_x_eq_a)
    val kappa_sng_a = CKappa (b_sng_a)

    val th_upair_aa_def = inst (lo_class cta) (inst (lo_class cta) (Thm.UPairDef lva lvb lvx))
    val th_lis_upair_aa =
      inst (lo_class kappa_upair_aa)
        (inst (lo_class e_upair_aa) (LeftInSoundAx lvX lvY lvz))
    val th_x_in_upair_aa_iff_kappa =
      inst (lo_class ctx) (MP th_upair_aa_def th_lis_upair_aa)
    val th_x_in_kappa_upair_aa_iff = ComprAx b_upair_aa

    val th_sng_a_def = inst (lo_class cta) (Thm.SingletonSetDef lva lvx)
    val th_lis_sng_a =
      inst (lo_class kappa_sng_a)
        (inst (lo_class e_sng_a) (LeftInSoundAx lvX lvY lvz))
    val th_x_in_sng_a_iff_kappa =
      inst (lo_class ctx) (MP th_sng_a_def th_lis_sng_a)
    val th_x_in_kappa_sng_a_iff = ComprAx b_sng_a

    val fm_x_in_upair_aa = In ctx e_upair_aa
    val fm_x_in_sng_a = In ctx e_sng_a
    val c_in_up = ctx1 fm_x_in_upair_aa
    val c_in_sng = ctx1 fm_x_in_sng_a

    val up_s1 = def_to_elim (Weak c_in_up th_x_in_upair_aa_iff_kappa) (Ident Fau fm_x_in_upair_aa)
    val up_s2 = def_to_elim (Weak c_in_up th_x_in_kappa_upair_aa_iff) up_s1
    val th_up_x_set = and_elim1_I up_s2
    val th_up_or = and_elim2_I up_s2
    val th_or_to_eq = ImplR (OrL (Ident Fau fm_x_eq_a) (Ident Fau fm_x_eq_a))
    val th_up_eq = MP th_up_or (Weak c_in_up th_or_to_eq)
    val up_s3 = def_to_intro (Weak c_in_up th_x_in_kappa_sng_a_iff) (AndR th_up_x_set th_up_eq)
    val th_ctx_up_to_sng = def_to_intro (Weak c_in_up th_x_in_sng_a_iff_kappa) up_s3
    val th_up_sub_sng =
      def_to_intro
        (inst (lo_class e_sng_a) (inst (lo_class e_upair_aa) (Thm.SubDef lvX lvY lvx)))
        (close_forall vx th_ctx_up_to_sng)

    val sng_s1 = def_to_elim (Weak c_in_sng th_x_in_sng_a_iff_kappa) (Ident Fau fm_x_in_sng_a)
    val sng_s2 = def_to_elim (Weak c_in_sng th_x_in_kappa_sng_a_iff) sng_s1
    val th_sng_x_set = and_elim1_I sng_s2
    val th_sng_eq = and_elim2_I sng_s2
    val th_sng_or = Or1R (Fm_EQuote fm_x_eq_a) th_sng_eq
    val sng_s3 = def_to_intro (Weak c_in_sng th_x_in_kappa_upair_aa_iff) (AndR th_sng_x_set th_sng_or)
    val th_ctx_sng_to_up = def_to_intro (Weak c_in_sng th_x_in_upair_aa_iff_kappa) sng_s3
    val th_sng_sub_up =
      def_to_intro
        (inst (lo_class e_upair_aa) (inst (lo_class e_sng_a) (Thm.SubDef lvX lvY lvx)))
        (close_forall vx th_ctx_sng_to_up)

    val th_upair_aa_eq_sng_a =
      def_to_intro
        (inst (lo_class e_sng_a) (inst (lo_class e_upair_aa) (Thm.EqDef lvA lvB)))
        (AndR th_up_sub_sng th_sng_sub_up)
    val th_fa_upair_diag_eq_sng = close_forall_direct va th_upair_aa_eq_sng_a

    (* Step 1b pairing closure: ((U Pairful) /\ (a in U)) -> (({a} in U) /\ ({a, {a}} in U)) *)
    val fm_U_pf = EInject (HPPairful ctU)
    val fm_a_in_U = In cta ctU
    val fm_pf_and_a = And fm_U_pf fm_a_in_U
    val c_pf_a = ctx1 fm_pf_and_a
    val th_pfa_id = Ident Fau fm_pf_and_a
    val th_pfa_pf = and_elim1_I th_pfa_id
    val th_pfa_a_in_U = and_elim2_I th_pfa_id
    val th_pfa_pf_unf =
      def_to_elim (Weak c_pf_a (inst (lo_class ctU) (Thm.PairfulDef lvU lvA lvB))) th_pfa_pf
    val th_pfa_aa_in_U =
      MP (AndR th_pfa_a_in_U th_pfa_a_in_U)
         (inst (lo_class cta) (inst (lo_class cta) th_pfa_pf_unf))
    val th_ris_up_sng =
      inst (lo_class e_sng_a)
        (inst (lo_class e_upair_aa) (RightInSoundAx lvX lvY lvW))
    val th_pfa_forall_W =
      MP (Weak c_pf_a th_upair_aa_eq_sng_a) (Weak c_pf_a th_ris_up_sng)
    val th_pfa_sng_in_U =
      def_to_elim (inst (lo_class ctU) th_pfa_forall_W) th_pfa_aa_in_U
    val th_pfa_step_pair_in_U =
      MP (AndR th_pfa_a_in_U th_pfa_sng_in_U)
         (inst (lo_class e_sng_a) (inst (lo_class cta) th_pfa_pf_unf))
    val th_step1b_pairs =
      close_forall_direct vU (close_forall va (AndR th_pfa_sng_in_U th_pfa_step_pair_in_U))

    (* Ordinal successor is an ordinal: forall (B:Class), ((B ordinal) -> ((B u {B}) ordinal)) *)
    val e_sng_B = EInject (CHSingleton ctB)
    val e_succ_B = EInject (CHBinUnion (ctB, e_sng_B))
    val fm_x_in_sng_B = In ctx e_sng_B
    val fm_x_in_B_or_sng = Or fm_x_in_B fm_x_in_sng_B
    val b_bunion_B = (ClassBound vx fm_x_in_B_or_sng)
    val kappa_bunion_B = CKappa (b_bunion_B)
    val th_bunion_B_def =
      inst (lo_class e_sng_B) (inst (lo_class ctB) (Thm.BinUnionDef lvX lvY lvx))
    val th_lis_bunion_B =
      inst (lo_class kappa_bunion_B)
        (inst (lo_class e_succ_B) (LeftInSoundAx lvX lvY lvz))
    val th_x_in_succ_B_iff_kappa =
      inst (lo_class ctx) (MP th_bunion_B_def th_lis_bunion_B)
    val th_x_in_kappa_bunion_B_iff = ComprAx b_bunion_B

    val fm_x_in_succ_B = In ctx e_succ_B
    val c_x_in_succ_B = ctx1 fm_x_in_succ_B
    val su_s1 = def_to_elim (Weak c_x_in_succ_B th_x_in_succ_B_iff_kappa) (Ident Fau fm_x_in_succ_B)
    val su_s2 = def_to_elim (Weak c_x_in_succ_B th_x_in_kappa_bunion_B_iff) su_s1
    val th_ctx_in_succ_to_or = and_elim2_I su_s2
    val th_fa_in_succ_to_or = close_forall vx th_ctx_in_succ_to_or

    (* Also B c= (B u {B}) *)
    val c_x_in_B = ctx1 fm_x_in_B
    val th_x_in_B_set = in_to_set ctx ctB (Ident Fau fm_x_in_B)
    val th_x_in_B_or = Or1R (Fm_EQuote fm_x_in_sng_B) (Ident Fau fm_x_in_B)
    val su_s3 =
      def_to_intro (Weak c_x_in_B th_x_in_kappa_bunion_B_iff) (AndR th_x_in_B_set th_x_in_B_or)
    val th_ctx_in_B_to_in_succ =
      def_to_intro (Weak c_x_in_B th_x_in_succ_B_iff_kappa) su_s3
    val th_fa_in_B_to_in_succ = close_forall vx th_ctx_in_B_to_in_succ
    val th_B_sub_succ_B =
      def_to_intro
        (inst (lo_class e_succ_B) (inst (lo_class ctB) (Thm.SubDef lvX lvY lvx)))
        th_fa_in_B_to_in_succ

    (* Also x in {B} -> x = B *)
    val b_sng_B = (ClassBound vx (Eq ctx ctB))
    val kappa_sng_B = CKappa (b_sng_B)
    val th_sng_B_def = inst (lo_class ctB) (Thm.SingletonSetDef lva lvx)
    val th_lis_sng_B =
      inst (lo_class kappa_sng_B)
        (inst (lo_class e_sng_B) (LeftInSoundAx lvX lvY lvz))
    val th_x_in_sng_B_iff_kappa =
      inst (lo_class ctx) (MP th_sng_B_def th_lis_sng_B)
    val th_x_in_kappa_sng_B_iff = ComprAx b_sng_B
    val c_x_in_sng_B = ctx1 fm_x_in_sng_B
    val sb_s1 = def_to_elim (Weak c_x_in_sng_B th_x_in_sng_B_iff_kappa) (Ident Fau fm_x_in_sng_B)
    val sb_s2 = def_to_elim (Weak c_x_in_sng_B th_x_in_kappa_sng_B_iff) sb_s1
    val th_ctx_in_sng_B_to_eq = and_elim2_I sb_s2
    val th_fa_in_sng_B_to_eq = close_forall vx th_ctx_in_sng_B_to_eq

    (* Transitivity of Sub: [X c= Y, Y c= Z] |- X c= Z *)
    val fm_X_sub_Y = Sub ctX ctY
    val fm_Y_sub_Z = Sub ctY ctZ
    val fm_sub_trans_hyp = And fm_X_sub_Y fm_Y_sub_Z
    val fm_a_in_X = In cta ctX
    val c_st = Ctx_EQuote (XCtx_of_formulas [fm_a_in_X, fm_sub_trans_hyp])
    val th_st_a_in_X = InCtx (ctx1 fm_sub_trans_hyp) (Ident Fau fm_a_in_X)
    val th_st_hyp = Weak (ctx1 fm_a_in_X) (Ident Fau fm_sub_trans_hyp)
    val th_st_XY_unf =
      def_to_elim
        (Weak c_st (inst (lo_class ctY) (inst (lo_class ctX) (Thm.SubDef lvA lvB lva))))
        (and_elim1_I th_st_hyp)
    val th_st_YZ_unf =
      def_to_elim
        (Weak c_st (inst (lo_class ctZ) (inst (lo_class ctY) (Thm.SubDef lvA lvB lva))))
        (and_elim2_I th_st_hyp)
    val th_st_a_in_Y = MP th_st_a_in_X (inst (lo_class cta) th_st_XY_unf)
    val th_st_a_in_Z = MP th_st_a_in_Y (inst (lo_class cta) th_st_YZ_unf)
    val th_st_fa_a = close_forall va th_st_a_in_Z
    val th_st_XZ =
      def_to_intro
        (Weak (ctx1 fm_sub_trans_hyp) (inst (lo_class ctZ) (inst (lo_class ctX) (Thm.SubDef lvA lvB lva))))
        th_st_fa_a
    val th_fa_sub_trans =
      close_forall_direct vX (close_forall_direct vY (close_forall vZ th_st_XZ))

    (* Equality implies Sub: [X = Y] |- X c= Y *)
    val fm_x_eq_B = Eq ctx ctB
    val c_x_eq_B = ctx1 fm_x_eq_B
    val th_x_eq_B_unf =
      def_to_elim
        (Weak c_x_eq_B (inst (lo_class ctB) (inst (lo_class ctx) (Thm.EqDef lvA lvB))))
        (Ident Fau fm_x_eq_B)
    val th_ctx_x_eq_B_to_sub = and_elim1_I th_x_eq_B_unf

    (* Branch 1 of (B u {B}) transitive: [x in B, B ordinal] |- x c= (B u {B}) *)
    val c_xB_Bord = Ctx_EQuote (XCtx_of_formulas [fm_x_in_B, fm_B_ord])
    val th_b1_x_in_B = InCtx (ctx1 fm_B_ord) (Ident Fau fm_x_in_B)
    val th_b1_B_ord = Weak (ctx1 fm_x_in_B) (Ident Fau fm_B_ord)
    val th_b1_B_tr =
      and_elim1_I
        (def_to_elim (Weak c_xB_Bord (inst (lo_class ctB) (Thm.OrdDef lvA lvX))) th_b1_B_ord)
    val th_b1_B_tr_unf =
      def_to_elim (Weak c_xB_Bord (inst (lo_class ctB) (Thm.TransDef lvA lvX))) th_b1_B_tr
    val th_b1_x_sub_B = MP th_b1_x_in_B (inst (lo_class ctx) th_b1_B_tr_unf)
    val th_b1_x_sub_succ =
      MP (AndR th_b1_x_sub_B (Weak c_xB_Bord th_B_sub_succ_B))
         (Weak c_xB_Bord (inst (lo_class e_succ_B) (inst (lo_class ctB) (inst (lo_class ctx) th_fa_sub_trans))))

    (* Branch 2 of (B u {B}) transitive: [x in {B}, B ordinal] |- x c= (B u {B}) *)
    val c_xsB_Bord = Ctx_EQuote (XCtx_of_formulas [fm_x_in_sng_B, fm_B_ord])
    val th_b2_x_in_sng = InCtx (ctx1 fm_B_ord) (Ident Fau fm_x_in_sng_B)
    val th_b2_x_eq_B =
      MP th_b2_x_in_sng (Weak c_xsB_Bord (inst (lo_class ctx) th_fa_in_sng_B_to_eq))
    val th_b2_x_sub_B =
      MP th_b2_x_eq_B (Weak c_xsB_Bord (ImplR th_ctx_x_eq_B_to_sub))
    val th_b2_x_sub_succ =
      MP (AndR th_b2_x_sub_B (Weak c_xsB_Bord th_B_sub_succ_B))
         (Weak c_xsB_Bord (inst (lo_class e_succ_B) (inst (lo_class ctB) (inst (lo_class ctx) th_fa_sub_trans))))

    val th_or_x_sub_succ = OrL th_b1_x_sub_succ th_b2_x_sub_succ
    val c_xsucc_Bord = Ctx_EQuote (XCtx_of_formulas [fm_x_in_succ_B, fm_B_ord])
    val th_xs_in_succ = InCtx (ctx1 fm_B_ord) (Ident Fau fm_x_in_succ_B)
    val th_xs_or =
      MP th_xs_in_succ (Weak c_xsucc_Bord (inst (lo_class ctx) th_fa_in_succ_to_or))
    val th_xs_sub_succ =
      MP th_xs_or (Weak (ctx1 fm_x_in_succ_B) (ImplR th_or_x_sub_succ))
    val th_Bord_fa_x_sub = close_forall vx th_xs_sub_succ
    val th_Bord_succ_tr =
      def_to_intro
        (Weak (ctx1 fm_B_ord) (inst (lo_class e_succ_B) (Thm.TransDef lvA lvx)))
        th_Bord_fa_x_sub

    (* Branch 1 of element transitivity: [x in B, B ordinal] |- x transitive *)
    val th_b1_B_el_tr =
      and_elim2_I
        (def_to_elim (Weak c_xB_Bord (inst (lo_class ctB) (Thm.OrdDef lvA lvX))) th_b1_B_ord)
    val th_b1_x_tr = MP th_b1_x_in_B (inst (lo_class ctx) th_b1_B_el_tr)

    (* Branch 2 of element transitivity: [x in {B}, B ordinal] |- x transitive *)
    (* Transport B transitive along x = B: if z in x then z in B, so z c= B, and since B c= x, z c= x *)
    val th_x_eq_B_sub_rev = and_elim2_I th_x_eq_B_unf (* [x = B] |- B c= x *)
    val th_b2_B_sub_x =
      MP th_b2_x_eq_B (Weak c_xsB_Bord (ImplR th_x_eq_B_sub_rev))
    val th_b2_B_ord = Weak (ctx1 fm_x_in_sng_B) (Ident Fau fm_B_ord)
    val th_b2_B_tr =
      and_elim1_I
        (def_to_elim (Weak c_xsB_Bord (inst (lo_class ctB) (Thm.OrdDef lvA lvX))) th_b2_B_ord)
    val th_b2_B_tr_unf =
      def_to_elim (Weak c_xsB_Bord (inst (lo_class ctB) (Thm.TransDef lvA lvX))) th_b2_B_tr
    val fm_z_in_x = In ctz ctx
    val c_z_xsB = Ctx_EQuote (XCtx_of_formulas [fm_z_in_x, fm_x_in_sng_B, fm_B_ord])
    val th_zx_z_in_x = InCtx c_xsB_Bord (Ident Fau fm_z_in_x)
    val th_zx_x_sub_B_unf =
      def_to_elim
        (Weak c_z_xsB (inst (lo_class ctB) (inst (lo_class ctx) (Thm.SubDef lvX lvY lvz))))
        (Weak (ctx1 fm_z_in_x) th_b2_x_sub_B)
    val th_zx_z_in_B = MP th_zx_z_in_x (inst (lo_class ctz) th_zx_x_sub_B_unf)
    val th_zx_z_sub_B =
      MP th_zx_z_in_B (Weak (ctx1 fm_z_in_x) (inst (lo_class ctz) th_b2_B_tr_unf))
    val th_zx_z_sub_x =
      MP (AndR th_zx_z_sub_B (Weak (ctx1 fm_z_in_x) th_b2_B_sub_x))
         (Weak c_z_xsB (inst (lo_class ctx) (inst (lo_class ctB) (inst (lo_class ctz) th_fa_sub_trans))))
    val th_b2_fa_z = close_forall vz th_zx_z_sub_x
    val th_b2_x_tr =
      def_to_intro
        (Weak c_xsB_Bord (inst (lo_class ctx) (Thm.TransDef lvA lvz)))
        th_b2_fa_z

    val th_or_x_tr = OrL th_b1_x_tr th_b2_x_tr
    val th_xs_x_tr =
      MP th_xs_or (Weak (ctx1 fm_x_in_succ_B) (ImplR th_or_x_tr))
    val th_Bord_fa_x_tr = close_forall vx th_xs_x_tr
    val th_Bord_succ_ord =
      def_to_intro
        (Weak (ctx1 fm_B_ord) (inst (lo_class e_succ_B) (Thm.OrdDef lvA lvx)))
        (AndR th_Bord_succ_tr th_Bord_fa_x_tr)
    val th_fa_ord_succ_is_ord = close_forall vB th_Bord_succ_ord

    (* Step 1b union identity: forall (a:Class), ((a set) -> ((a u {a}) = U({a, {a}}))) *)
    val e_succ_a = EInject (CHBinUnion (cta, e_sng_a))
    val e_pair_a_sng = EInject (CHUPair (cta, e_sng_a))
    val e_union_pair = EInject (CHUnion e_pair_a_sng)
    val fm_a_set = Set cta
    val c_a_set = ctx1 fm_a_set

    (* From (a set), derive ({a} set) via PairSetAx and {a, a} = {a} *)
    val th_pair_set_aa =
      MP (AndR (Ident Fau fm_a_set) (Ident Fau fm_a_set))
         (Weak c_a_set (inst (lo_class cta) (inst (lo_class cta) (PairSetAx lvA lvB))))
    val th_upair_aa_set_unf =
      def_to_elim (Weak c_a_set (inst (lo_class e_upair_aa) (Thm.SetDef lvX lvY))) th_pair_set_aa
    val c_Y_aset = Ctx_EQuote (XCtx_of_formulas [In e_upair_aa ctY, fm_a_set])
    val th_Y_up_in_Y = InCtx c_a_set (Ident Fau (In e_upair_aa ctY))
    val th_Y_forall_W =
      MP (Weak (ctx1 (In e_upair_aa ctY)) (Weak c_a_set th_upair_aa_eq_sng_a))
         (Weak c_Y_aset th_ris_up_sng)
    val th_Y_sng_in_Y = def_to_elim (inst (lo_class ctY) th_Y_forall_W) th_Y_up_in_Y
    val th_Y_ex_sng = ExisR (Fm_EQuote (In e_sng_a ctY)) (lo_class ctY) vY th_Y_sng_in_Y
    val th_exL_sng = ExisL (Fm_EQuote (In e_upair_aa ctY)) vY vY TClass th_Y_ex_sng
    val th_aset_ex_sng = MP th_upair_aa_set_unf (ImplR th_exL_sng)
    val th_aset_sng_set =
      def_to_intro (Weak c_a_set (inst (lo_class e_sng_a) (Thm.SetDef lvX lvY))) th_aset_ex_sng

    (* Characterize y in {a, {a}}: y in {a, {a}} <-> (y set /\ (y = a \/ y = {a})) *)
    val fm_y_eq_a = Eq cty cta
    val fm_y_eq_sng = Eq cty e_sng_a
    val fm_y_or = Or fm_y_eq_a fm_y_eq_sng
    val b_pair_as = (ClassBound vy fm_y_or)
    val kappa_pair_as = CKappa (b_pair_as)
    val th_pair_as_def =
      inst (lo_class e_sng_a) (inst (lo_class cta) (Thm.UPairDef lva lvb lvy))
    val th_lis_pair_as =
      inst (lo_class kappa_pair_as)
        (inst (lo_class e_pair_a_sng) (LeftInSoundAx lvX lvY lvz))
    val th_y_in_pair_as_iff_kappa =
      inst (lo_class cty) (MP th_pair_as_def th_lis_pair_as)
    val th_y_in_kappa_pair_as_iff = ComprAx b_pair_as

    (* Reflexivity of class equality: forall (X:Class), (X = X) *)
    val th_id_x_in_X = Ident Fau (In ctx ctX)
    val th_X_sub_X =
      def_to_intro
        (inst (lo_class ctX) (inst (lo_class ctX) (Thm.SubDef lvA lvB lvx)))
        (close_forall vx th_id_x_in_X)
    val th_X_eq_X =
      def_to_intro
        (inst (lo_class ctX) (inst (lo_class ctX) (Thm.EqDef lvA lvB)))
        (AndR th_X_sub_X th_X_sub_X)
    val th_fa_eq_refl = close_forall_direct vX th_X_eq_X

    (* Eliminate kappa_pair_as while y is free, then quantify over y:
       forall (y:Class), (((y set) /\ ((y = a) \/ (y = {a}))) -> (y in {a, {a}})) *)
    val fm_y_set_and_or = And (Set cty) fm_y_or
    val c_y_set_and_or = ctx1 fm_y_set_and_or
    val th_y_to_k_pair =
      def_to_intro (Weak c_y_set_and_or th_y_in_kappa_pair_as_iff) (Ident Fau fm_y_set_and_or)
    val th_y_to_in_pair =
      def_to_intro (Weak c_y_set_and_or th_y_in_pair_as_iff_kappa) th_y_to_k_pair
    val th_fa_y_intro_pair = close_forall vy th_y_to_in_pair

    (* In context [a set]: a in {a, {a}} and {a} in {a, {a}} *)
    val th_a_eq_a = Weak c_a_set (inst (lo_class cta) th_fa_eq_refl)
    val th_a_or_in_pair = Or1R (Fm_EQuote (Eq cta e_sng_a)) th_a_eq_a
    val th_aset_a_in_pair =
      MP (AndR (Ident Fau fm_a_set) th_a_or_in_pair)
         (Weak c_a_set (inst (lo_class cta) th_fa_y_intro_pair))

    val th_sng_eq_sng = Weak c_a_set (inst (lo_class e_sng_a) th_fa_eq_refl)
    val th_sng_or_in_pair = Or2R (Fm_EQuote (Eq e_sng_a cta)) th_sng_eq_sng
    val th_aset_sng_in_pair =
      MP (AndR th_aset_sng_set th_sng_or_in_pair)
         (Weak c_a_set (inst (lo_class e_sng_a) th_fa_y_intro_pair))

    (* Characterize x in U({a, {a}}): x in U(K) <-> (x set /\ exists y, (y in K /\ x in y)) *)
    val fm_y_in_pair = In cty e_pair_a_sng
    val fm_x_in_y = In ctx cty
    val fm_ex_y_pair = Exis (TyVariable_id (vy, TClass)) (And fm_y_in_pair fm_x_in_y)
    val b_uunion = (ClassBound vx fm_ex_y_pair)
    val kappa_uunion = CKappa (b_uunion)
    val th_uunion_def =
      inst (lo_class e_pair_a_sng) (Thm.UnaryUnionDef lvK lvx lvy)
    val th_lis_uunion =
      inst (lo_class kappa_uunion)
        (inst (lo_class e_union_pair) (LeftInSoundAx lvX lvY lvz))
    val th_x_in_uunion_iff_kappa =
      inst (lo_class ctx) (MP th_uunion_def th_lis_uunion)
    val th_x_in_kappa_uunion_iff = ComprAx b_uunion

    (* Inclusion 1: [a set] |- (a u {a}) c= U({a, {a}}) *)
    val fm_x_in_a = In ctx cta
    val fm_x_in_succ_a = In ctx e_succ_a
    val c_xa_aset = Ctx_EQuote (XCtx_of_formulas [fm_x_in_a, fm_a_set])
    val th_xa_in_a = InCtx c_a_set (Ident Fau fm_x_in_a)
    val th_xa_x_set = in_to_set ctx cta th_xa_in_a
    val th_xa_a_in_pair = Weak (ctx1 fm_x_in_a) th_aset_a_in_pair
    val th_xa_ex_y =
      ExisR (Fm_EQuote (And fm_y_in_pair fm_x_in_y)) (lo_class cta) vy
        (AndR th_xa_a_in_pair th_xa_in_a)
    val th_xa_in_uunion =
      def_to_intro
        (Weak c_xa_aset th_x_in_uunion_iff_kappa)
        (def_to_intro (Weak c_xa_aset th_x_in_kappa_uunion_iff) (AndR th_xa_x_set th_xa_ex_y))

    val c_xsng_aset = Ctx_EQuote (XCtx_of_formulas [fm_x_in_sng_a, fm_a_set])
    val th_xsng_in_sng = InCtx c_a_set (Ident Fau fm_x_in_sng_a)
    val th_xsng_x_set = in_to_set ctx e_sng_a th_xsng_in_sng
    val th_xsng_sng_in_pair = Weak (ctx1 fm_x_in_sng_a) th_aset_sng_in_pair
    val th_xsng_ex_y =
      ExisR (Fm_EQuote (And fm_y_in_pair fm_x_in_y)) (lo_class e_sng_a) vy
        (AndR th_xsng_sng_in_pair th_xsng_in_sng)
    val th_xsng_in_uunion =
      def_to_intro
        (Weak c_xsng_aset th_x_in_uunion_iff_kappa)
        (def_to_intro (Weak c_xsng_aset th_x_in_kappa_uunion_iff) (AndR th_xsng_x_set th_xsng_ex_y))

    val th_or_in_uunion = OrL th_xa_in_uunion th_xsng_in_uunion
    val c_xsucc_aset = Ctx_EQuote (XCtx_of_formulas [fm_x_in_succ_a, fm_a_set])
    val th_xsa_in_succ = InCtx c_a_set (Ident Fau fm_x_in_succ_a)
    val th_xsa_or =
      MP th_xsa_in_succ
         (Weak c_xsucc_aset
           (inst (lo_class ctx)
             (inst (lo_class cta) (close_forall_direct vB th_fa_in_succ_to_or))))
    val th_xsa_in_uunion =
      MP th_xsa_or (Weak (ctx1 fm_x_in_succ_a) (ImplR th_or_in_uunion))
    val th_aset_succ_sub_uunion =
      def_to_intro
        (Weak c_a_set (inst (lo_class e_union_pair) (inst (lo_class e_succ_a) (Thm.SubDef lvX lvY lvx))))
        (close_forall vx th_xsa_in_uunion)

    (* Inclusion 2: [a set] |- U({a, {a}}) c= (a u {a}) *)
    val fm_x_in_uunion = In ctx e_union_pair
    val fm_x_in_a_or_sng = Or fm_x_in_a fm_x_in_sng_a
    val b_bunion_a = (ClassBound vx fm_x_in_a_or_sng)
    val kappa_bunion_a = CKappa (b_bunion_a)
    val th_bunion_a_def =
      inst (lo_class e_sng_a) (inst (lo_class cta) (Thm.BinUnionDef lvA lvB lvx))
    val th_lis_bunion_a =
      inst (lo_class kappa_bunion_a)
        (inst (lo_class e_succ_a) (LeftInSoundAx lvX lvY lvz))
    val th_x_in_succ_a_iff_kappa =
      inst (lo_class ctx) (MP th_bunion_a_def th_lis_bunion_a)
    val th_x_in_kappa_bunion_a_iff = ComprAx b_bunion_a

    (* From [y = a, x in y] |- x in (a u {a}) *)
    val c_yeqa_xy = Ctx_EQuote (XCtx_of_formulas [fm_y_eq_a, fm_x_in_y])
    val th_ya_eq = InCtx (ctx1 fm_x_in_y) (Ident Fau fm_y_eq_a)
    val th_ya_x_in_y = Weak (ctx1 fm_y_eq_a) (Ident Fau fm_x_in_y)
    val th_ya_x_set = in_to_set ctx cty th_ya_x_in_y
    val th_lis_y_a =
      inst (lo_class cta) (inst (lo_class cty) (LeftInSoundAx lvX lvY lvz))
    val th_ya_forall_z = MP th_ya_eq (Weak c_yeqa_xy th_lis_y_a)
    val th_ya_x_in_a = def_to_elim (inst (lo_class ctx) th_ya_forall_z) th_ya_x_in_y
    val th_ya_or = Or1R (Fm_EQuote fm_x_in_sng_a) th_ya_x_in_a
    val th_ya_in_succ =
      def_to_intro
        (Weak c_yeqa_xy th_x_in_succ_a_iff_kappa)
        (def_to_intro (Weak c_yeqa_xy th_x_in_kappa_bunion_a_iff) (AndR th_ya_x_set th_ya_or))

    (* From [y = {a}, x in y] |- x in (a u {a}) *)
    val c_yeqsng_xy = Ctx_EQuote (XCtx_of_formulas [fm_y_eq_sng, fm_x_in_y])
    val th_ys_eq = InCtx (ctx1 fm_x_in_y) (Ident Fau fm_y_eq_sng)
    val th_ys_x_in_y = Weak (ctx1 fm_y_eq_sng) (Ident Fau fm_x_in_y)
    val th_ys_x_set = in_to_set ctx cty th_ys_x_in_y
    val th_lis_y_sng =
      inst (lo_class e_sng_a) (inst (lo_class cty) (LeftInSoundAx lvX lvY lvz))
    val th_ys_forall_z = MP th_ys_eq (Weak c_yeqsng_xy th_lis_y_sng)
    val th_ys_x_in_sng = def_to_elim (inst (lo_class ctx) th_ys_forall_z) th_ys_x_in_y
    val th_ys_or = Or2R (Fm_EQuote fm_x_in_a) th_ys_x_in_sng
    val th_ys_in_succ =
      def_to_intro
        (Weak c_yeqsng_xy th_x_in_succ_a_iff_kappa)
        (def_to_intro (Weak c_yeqsng_xy th_x_in_kappa_bunion_a_iff) (AndR th_ys_x_set th_ys_or))

    val th_yor_xy_to_succ = OrL th_ya_in_succ th_ys_in_succ
    val fm_ypair_and_xy = And fm_y_in_pair fm_x_in_y
    val c_ypair_xy = ctx1 fm_ypair_and_xy
    val th_ypx_id = Ident Fau fm_ypair_and_xy
    val th_ypx_in_pair = and_elim1_I th_ypx_id
    val th_ypx_x_in_y = and_elim2_I th_ypx_id
    val th_ypx_or =
      and_elim2_I
        (def_to_elim
          (Weak c_ypair_xy th_y_in_kappa_pair_as_iff)
          (def_to_elim (Weak c_ypair_xy th_y_in_pair_as_iff_kappa) th_ypx_in_pair))
    val th_ypx_to_succ =
      MP th_ypx_or
         (MP th_ypx_x_in_y (Weak c_ypair_xy (ImplR (ImplR th_yor_xy_to_succ))))
    val th_ex_y_to_succ =
      ImplR (ExisL (Fm_EQuote fm_ypair_and_xy) vy vy TClass th_ypx_to_succ)

    val c_xuunion = ctx1 fm_x_in_uunion
    val th_xu_id = Ident Fau fm_x_in_uunion
    val th_xu_ex =
      and_elim2_I
        (def_to_elim
          (Weak c_xuunion th_x_in_kappa_uunion_iff)
          (def_to_elim (Weak c_xuunion th_x_in_uunion_iff_kappa) th_xu_id))
    val th_xu_in_succ = MP th_xu_ex (Weak c_xuunion th_ex_y_to_succ)
    val th_uunion_sub_succ =
      def_to_intro
        (inst (lo_class e_succ_a) (inst (lo_class e_union_pair) (Thm.SubDef lvX lvY lvx)))
        (close_forall vx th_xu_in_succ)

    val th_aset_succ_eq_uunion =
      def_to_intro
        (Weak c_a_set (inst (lo_class e_union_pair) (inst (lo_class e_succ_a) (Thm.EqDef lvA lvB))))
        (AndR th_aset_succ_sub_uunion (Weak c_a_set th_uunion_sub_succ))
    val th_fa_succ_eq_union_pair = close_forall va th_aset_succ_eq_uunion

    (* Step 1b: (((U Pairful) /\ forall x, (x in U -> U(x) in U)) /\ (a in U)) -> ((a u {a}) in U) *)
    val fm_u_union_closed =
      Fora (TyVariable_id (vx, TClass))
        (Impl (In ctx ctU) (In (EInject (CHUnion ctx)) ctU))
    val fm_pf_uc_a = And (And fm_U_pf fm_u_union_closed) fm_a_in_U
    val c_pf_uc_a = ctx1 fm_pf_uc_a
    val th_puca_id = Ident Fau fm_pf_uc_a
    val th_puca_pf_uc = and_elim1_I th_puca_id
    val th_puca_pf = and_elim1_I th_puca_pf_uc
    val th_puca_uc = and_elim2_I th_puca_pf_uc
    val th_puca_a_in_U = and_elim2_I th_puca_id
    val th_puca_pair_in_U =
      and_elim2_I
        (MP (AndR th_puca_pf th_puca_a_in_U)
            (Weak c_pf_uc_a (inst (lo_class cta) (inst (lo_class ctU) th_step1b_pairs))))
    val th_puca_uunion_in_U =
      MP th_puca_pair_in_U (inst (lo_class e_pair_a_sng) th_puca_uc)
    val th_puca_a_set = in_to_set cta ctU th_puca_a_in_U
    val th_puca_succ_eq =
      MP th_puca_a_set (Weak c_pf_uc_a (inst (lo_class cta) th_fa_succ_eq_union_pair))
    val th_ris_succ_uunion =
      inst (lo_class e_union_pair)
        (inst (lo_class e_succ_a) (RightInSoundAx lvX lvY lvW))
    val th_puca_forall_W = MP th_puca_succ_eq (Weak c_pf_uc_a th_ris_succ_uunion)
    val th_puca_succ_in_U =
      def_to_intro (inst (lo_class ctU) th_puca_forall_W) th_puca_uunion_in_U
    val th_step1b_succ_in_u =
      close_forall_direct vU (close_forall va th_puca_succ_in_U)

    (* ---------------------------------------------------------------------- *)
    (* The ordinal trace contains zero and is closed under ordinal successor. *)
    val c_uuc = ctx1 fm_U_univ
    val th_uuc_univ = Ident Fau fm_U_univ
    val th_uuc_kappa_ord = MP th_uuc_univ (Weak c_uuc (inst (lo_class ctU) th_step0_univ_inter_on_ord))
    val th_uuc_emp_all = MP th_uuc_univ (Weak c_uuc (inst (lo_class ctU) th_step0_univ_emp))
    val th_uuc_kappa_neq_emp = and_elim2_I (and_elim2_I th_uuc_emp_all)

    val c_Bk_uuc = Ctx_EQuote (XCtx_of_formulas [fm_B_in_kappa, fm_U_univ])
    val th_Bku_in_kappa = InCtx c_uuc (Ident Fau fm_B_in_kappa)
    val th_Bku_in_U_and_On =
      def_to_elim (Weak c_Bk_uuc (bininter_iff_at ctU eOn ctB)) th_Bku_in_kappa
    val th_Bku_in_U = and_elim1_I th_Bku_in_U_and_On
    val th_Bku_in_On = and_elim2_I th_Bku_in_U_and_On
    val th_Bku_ord =
      MP th_Bku_in_On (Weak c_Bk_uuc (inst (lo_class ctB) th_fa_in_on_to_ord))
    val th_Bku_succ_ord =
      MP th_Bku_ord (Weak c_Bk_uuc (inst (lo_class ctB) th_fa_ord_succ_is_ord))
    val th_Bku_succ_in_U = let
      open SeqKitBase
      val universe = lift [fm_B_in_kappa, fm_U_univ] th_uuc_univ
      val powIn = use (allE (universe_elim_powerful_unfolded ctU universe) [ctB]) th_Bku_in_U
      val trans = andE1 (fwd (unf def_ordinal_class_cert [ctB]) th_Bku_ord)
      val bound = use (allE (EqSubst.freshen thm_transitive_successor_sub_power) [ctB]) trans
      val hereditary = universe_elim_hereditary_unfolded ctU universe
      val down = use (allE hereditary [EInject (CHPower ctB)]) powIn
    in use (allE down [e_succ_B]) bound end
    val th_Bku_succ_set = in_to_set e_succ_B ctU th_Bku_succ_in_U
    val th_Bku_succ_in_On =
      MP (AndR th_Bku_succ_set th_Bku_succ_ord)
         (Weak c_Bk_uuc (inst (lo_class e_succ_B) th_fa_set_ord_to_in_on))
    val th_Bku_succ_in_kappa =
      def_to_intro
        (Weak c_Bk_uuc (bininter_iff_at ctU eOn e_succ_B))
        (AndR th_Bku_succ_in_U th_Bku_succ_in_On)
    val th_uuc_fa_B_succ = close_forall vB th_Bku_succ_in_kappa

    val th_lim_def_kappa =
      inst (lo_class eKappa) (Thm.KernelDef def_nonempty_limit_ord_cert [lvA])
    val th_uuc_limit_kappa =
      def_to_intro
        (Weak c_uuc th_lim_def_kappa)
        (AndR (def_to_intro
          (Weak c_uuc (inst (lo_class eKappa) (EqSubst.expanded_cached def_limit_ord_cert [lvA,lvB])))
          (AndR th_uuc_kappa_ord th_uuc_fa_B_succ)) th_uuc_kappa_neq_emp)
    val th_step1c_kappa_limit = close_forall vU th_uuc_limit_kappa
  in
    (th_fa_not_in_emp,
     th_fa_emp_sub_X,
     th_fa_sub_emp_to_eq,
     th_emp_ord,
     th_fa_in_imp_set,
     th_fa_in_on_iff,
     th_fa_in_on_to_set,
     th_fa_in_on_to_ord,
     th_fa_set_ord_to_in_on,
     th_fa_elem_of_ord_is_ord,
     th_on_trans,
     th_on_ord,
     th_fa_in_bininter_iff,
     th_fa_bininter_transitive,
     th_step0_tr_inter_on_ord,
     th_step0_univ_inter_on_ord,
     th_step0_foundation,
     th_step0_univ_emp,
     th_fa_upair_diag_eq_sng,
     th_step1b_pairs,
     th_fa_ord_succ_is_ord,
     th_fa_succ_eq_union_pair,
     th_step1b_succ_in_u,
     th_step1c_kappa_limit)
  end;
val thm_emptyset_subclass_all = Thm.name_theorem "thm_empty_set_is_subclass" thm_emptyset_subclass_all;  (* #8220: cited by name *)
val thm_on_is_ordinal = Thm.name_theorem "thm_ordinals_is_ordinal" thm_on_is_ordinal;  (* #8220: cited by name *)
val thm_step1c_kappa_is_limit_ord = Thm.name_theorem "thm_universe_inter_on_is_limit_ordinal" thm_step1c_kappa_is_limit_ord;  (* #8220: cited by name *)
val thm_step0_universe_inter_on_is_ordinal = Thm.name_theorem "thm_universe_inter_on_is_ordinal" thm_step0_universe_inter_on_is_ordinal;  (* #8220: cited by name *)

(* -------------------------------------------------------------------------- *)
(* 7. Conservative KernelDefinitions for IndexedUnionClosed,                  *)
(*    VStageLaws, VStageGraph, SetRankLaws, and SetRankGraph, followed by     *)
(*    Step 1a, Step 0 (trivial case), Step 2, Step 3, and Conclusion of       *)
(*    U = V_{U n On}                                                          *)
(* -------------------------------------------------------------------------- *)

val def_indexed_union_closed_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
    open ThmWithPrf
  in
    KernelDefinitions.new_pred_definition {
      name = "def_indexed_union_closed",
      params = [LVariable_id vU],
      extra_bound = [LVariable_id vD, LVariable_id vF],
      lhs = fn [U] =>
              EInject (HP (TpSymbol ("IndexedUnionClosed", false, [EInject (HLO (VClass U))])))
             | _ => raise (excErr "def_indexed_union_closed: arity mismatch"),
      rhs = fn [U] => (fn [LVariable_id I_var, LVariable_id f_var] =>
        let
          val eI = EVar I_var
          val ef = EVar f_var
          val eDomf = EInject (CHDom ef)
          val eImg = EInject (CHImage (ef, eI))
          val fm_hyp =
            And (In eI U)
                (And (EInject (HPClassFunc ef))
                     (And (Sub eI eDomf)
                          (Sub eImg U)))
        in
          Fora (TyVariable_id (I_var, TClass))
            (Fora (TyVariable_id (f_var, TClass))
              (Impl fm_hyp (In (EInject (CHUnion eImg)) U)))
        end
       | _ => raise (excErr "def_indexed_union_closed: extra_bound mismatch"))
       | _ => raise (excErr "def_indexed_union_closed: params mismatch")
    }
  end;

(* [WHY] Operator 2026-12-10: "F maps A into U", forall x. x in A -> F(x) in U, was written out
   in the theorems on universes and von Neumann stages (thm_von_neumann_stage_sub_universe,
   thm_universe_sub_von_neumann_stage, thm_universe_eq_von_neumann_stage_inter_on), with the
   bound variable B or x. It is defined once here; the statements are restated below. *)
fun fmMapsInto (F_t: Class.Expression, A_t: Class.Expression, U_t: Class.Expression) : Truth.Expression =
  EInject (HP (TpSymbol (
    "MapsInto",
    false,
    [EInject (HLO (VClass F_t)), EInject (HLO (VClass A_t)), EInject (HLO (VClass U_t))]
  )));

val def_maps_into_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_pred_definition {
      name = "def_maps_into",
      params = [LVariable_id vF, LVariable_id vA, LVariable_id vU],
      extra_bound = [LVariable_id vx],
      lhs = fn [F, A, U] => fmMapsInto (F, A, U)
             | _ => raise (excErr "def_maps_into: arity mismatch"),
      rhs = fn [F, A, U] => (fn [LVariable_id x] =>
          Fora (TyVariable_id (x, TClass))
            (Impl (In (EVar x) A) (In (EInject (CHValOf (F, EVar x))) U))
       | _ => raise (excErr "def_maps_into: extra_bound mismatch"))
       | _ => raise (excErr "def_maps_into: params mismatch")
    }
  end;

fun maps_into_def_entry_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_maps_into_cert;

(* forall v. v in A -> F(v) in U   ~>   MapsInto(F, A, U)   (v not in F, A, U) *)
fun fold_maps_into (fm: Truth.Expression) : Truth.Expression option =
  case fm of
      EInject (HP (TpFora (Fm_TyBound_id (TyBound_id (TyVariable_id (v, ty), body))))) =>
        (case body of
             EInject (HP (TpImpl (EInject (HP (TpIn (EVar v1, A))),
                                  EInject (HP (TpIn (EInject (HC (CpSymbol ("ValOf", _, [EInject (HLO (VClass F)), EInject (HLO (VClass (EVar v2)))]))), U)))))) =>
               let
                 val bad = ref false
                 fun look w = (if w = v then bad := true else (); w)
                 val _ = List.app (fn t => ignore (EqSubst.map_classes_class
                           (fn EVar w => (ignore (look w); NONE) | _ => NONE) t)) [F, A, U]
               in
                 if ty = TClass andalso v1 = v andalso v2 = v andalso not (!bad)
                 then SOME (fmMapsInto (F, A, U)) else NONE
               end
           | _ => NONE)
    | _ => NONE;

(* [WHY] Operator 2026-12-10: one law, V(A) = U {P(V(B)) | B in A} for every ordinal A, instead
   of three recursion equations plus the zero/successor/limit split of ordinals. The three
   equations are theorems below (thm_von_neumann_stage_zero, _successor, _limit). *)
fun v_stage_family (V_op: Class.Expression) (A: Variable) (B: Variable) (Y: Variable) : Class.Expression =
  EInject (HC (CpKappa (ClassBound Y (Exis (TyVariable_id (B, TClass))
    (And (In (EVar B) (EVar A)) (Eq (EVar Y) (EInject (CHPower (EInject (CHValOf (V_op, EVar B)))))))))));

val def_v_stage_laws_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
    open ThmWithPrf
  in
    KernelDefinitions.new_pred_definition {
      name = "def_von_neumann_stage_laws",
      params = [LVariable_id vV],
      extra_bound = [LVariable_id vA, LVariable_id vb, LVariable_id vy],
      lhs = fn [V_op] =>
              EInject (HP (TpSymbol ("VStageLaws", false, [EInject (HLO (VClass V_op))])))
             | _ => raise (excErr "def_von_neumann_stage_laws: arity mismatch"),
      rhs = fn [V_op] => (fn [LVariable_id A, LVariable_id B, LVariable_id Y] =>
          Fora (TyVariable_id (A, TClass))
            (Impl (EInject (HPOrd (EVar A)))
              (Eq (EInject (CHValOf (V_op, EVar A))) (EInject (CHUnion (v_stage_family V_op A B Y)))))
       | _ => raise (excErr "def_von_neumann_stage_laws: extra_bound mismatch"))
       | _ => raise (excErr "def_von_neumann_stage_laws: params mismatch")
    }
  end;

(* The recursion equations of the hierarchy follow from the single law without induction:
   for ordinals B c= C, V(B) c= V(C), because every P(V(D)) with D in B also occurs for C.
   A class comprehension collects only sets, so the successor and limit equations assume the
   values they collect are sets (Tarski's axiom gives P(x) set for a set x). *)
local
  open GlobVar ThmWithPrf SeqKitBase
  val V = EVar vV
  val laws = EInject (HP (TpSymbol ("VStageLaws", false, [lo V])))
  fun app t = EInject (CHValOf (V, t))
  fun pow t = EInject (CHPower t)
  fun sng t = EInject (CHSingleton t)
  fun succ t = EInject (CHBinUnion (t, sng t))
  val emp = eEmptySet
  fun iffRight th = case concl th of EInject (HP (TpIff (_, q))) => q | _ => err "stage: iff"
  fun conj fm = case fm of EInject (HP (TpAnd pair)) => pair | _ => err "stage: conjunction"
  fun choose th k = let val i = DefGen.fresh_var ()
    in exE_as i th (fn h => k (EVar i) (hyp (h :: gl_of th) h)) end
  fun freshUse lemma args th = use (allE (lift (gl_of th) (EqSubst.freshen lemma)) args) th
  fun inSet th = let val (t, c) = dest_in (concl th) in freshUse thm_in_imp_set [t, c] th end
  fun eqSym th = let val (x, y) = dest_eq (concl th) in freshUse thm_eq_sym [x, y] th end
  fun eqRefl g t = lift g (allE (EqSubst.freshen thm_eq_refl) [t])
  fun rw thEq q th = fwd (EqSubst.eq_subst_fm [thEq] (concl th) q) th
  fun kappaIff K t = case K of
      EInject (HC (CpKappa (b as Fm_TyBound_id (TyBound_id (TyVariable_id (w, _), _))))) =>
        allE (allI w (ComprAx b)) [t]
    | _ => err "stage: kappa"
  (* gl |- VStageLaws(V), gl |- a ordinal  ==>  gl |- V(a) = U K_a *)
  fun lawAt thLaws ordA =
    let val a = case concl ordA of EInject h => valOf (destHPOrd h) | _ => err "stage: ordinal"
    in use (allE (fwd (unf def_v_stage_laws_cert [V]) thLaws) [a]) ordA end
  fun family law = case #2 (dest_eq (concl law)) of
      EInject h => (case destCHUnion h of SOME k => k | NONE => err "stage: union")
    | _ => err "stage: union"
  (* gl |- x in V(a) ==> k b (b in a) (x in P(V(b))) (P(V(b)) set) *)
  fun stageElim law xIn k =
    let
      val (x, _) = dest_in (concl xIn)
      val K = family law
      val xU = rw law (In x (EInject (CHUnion K))) xIn
      val parts = fwd (elem def_unary_union_cert [K] x) xU
    in choose (andE2 parts) (fn y => fn info =>
         let val yParts = fwd (kappaIff K y) (andE1 info)
         in choose (andE2 yParts) (fn b => fn bInfo =>
              let val toPow = andE2 bInfo
                  val inner = gl_of bInfo
              in k b (andE1 bInfo) (rw toPow (In x (pow (app b))) (lift inner (andE2 info)))
                   (rw toPow (EInject (HPSet (pow (app b)))) (lift inner (andE1 yParts))) end) end) end
  (* gl |- b in a, gl |- x in P(V(b)), gl |- P(V(b)) set  ==>  gl |- x in V(a) *)
  fun stageIntro law bIn xIn pSet =
    let
      val (x, _) = dest_in (concl xIn)
      val (b, _) = dest_in (concl bIn)
      val P = pow (app b)
      val K = family law
      val memberRule = kappaIff K P
      val (_, ex) = conj (iffRight memberRule)
      val pK = bwd memberRule (andI pSet (exI ex b (andI bIn (eqRefl (gl_of bIn) P))))
      val unionRule = elem def_unary_union_cert [K] x
      val (_, exU) = conj (iffRight unionRule)
      val xU = bwd unionRule (andI (inSet xIn) (exI exU P (andI pK xIn)))
    in rw (eqSym law) (In x (#1 (dest_eq (concl law)))) xU end
  (* V(b) c= V(c) for ordinals b c= c *)
  fun mono thLaws ordB ordC sub =
    let
      val lawB = lawAt thLaws ordB and lawC = lawAt thLaws ordC
      val b = #1 (dest_eq (concl lawB)) and c = #1 (dest_eq (concl lawC))
      val xv = DefGen.fresh_var ()
      val h = In (EVar xv) b
      val xIn = hyp (h :: gl_of sub) h
    in subI b c xv (stageElim (lift (gl_of xIn) lawB) xIn (fn _ => fn dIn => fn xP => fn pSet =>
         stageIntro (lift (gl_of dIn) lawC) (subE (lift (gl_of dIn) sub) dIn) xP pSet)) end
  (* gl |- x in P(a)  ==>  gl |- x c= a *)
  fun powerSub thIn =
    let val (x, p) = dest_in (concl thIn)
        val a = case p of EInject h => valOf (destCHPower h) | _ => err "stage: power"
    in andE2 (fwd (elem def_power_class_cert [a] x) thIn) end

  val zero =
    let
      val g = [laws]
      val law = lawAt (hyp g laws) (lift g (EqSubst.freshen thm_emptyset_is_ordinal))
      val xv = DefGen.fresh_var ()
      val h = In (EVar xv) (app emp)
      val gx = h :: g
      val empty = stageElim (lift gx law) (hyp gx h) (fn _ => fn bIn => fn _ => fn _ =>
        let val (b, _) = dest_in (concl bIn)
        in botE (negE (lift (gl_of bIn) (allE (EqSubst.freshen thm_not_in_emptyset) [b])) bIn)
                (In (EVar xv) emp) end)
      val down = subI (app emp) emp xv empty
      val up = lift g (allE (EqSubst.freshen thm_emptyset_subclass_all) [app emp])
    in allI vV (impI (eqI down up)) end

  val successor =
    let
      val A = EVar vA
      val hA = And (In A (EInject CHOn)) (EInject (HPSet (app A)))
      val g = [hA, laws]
      val args = hyp g hA
      val aOn = andE1 args
      val ordA = freshUse thm_in_on_to_ordinal [A] aOn
      val aSet = freshUse thm_in_on_to_set [A] aOn
      val ordS = freshUse thm_ord_succ_is_ordinal [A] ordA
      val thLaws = hyp g laws
      val lawS = lawAt thLaws ordS
      val S = succ A
      val trans = andE1 (fwd (unf def_ordinal_class_cert [A]) ordA)
      val sSubPow = freshUse thm_transitive_successor_sub_power [A] trans
      val xv = DefGen.fresh_var ()
      val x = EVar xv
      val h1 = In x (app S)
      val g1 = h1 :: g
      val forward = stageElim (lift g1 lawS) (hyp g1 h1) (fn b => fn bIn => fn xP => fn _ =>
        let
          val gb = gl_of bIn
          val ordB = use (allE (lift gb (EqSubst.freshen thm_elem_of_ordinal_is_ordinal)) [S, b])
                         (andI (lift gb ordS) bIn)
          val bSubA = powerSub (subE (lift gb sSubPow) bIn)
          val vb = mono (lift gb thLaws) ordB (lift gb ordA) bSubA
          val xSub = powerSub xP
          val zv = DefGen.fresh_var ()
          val hz = In (EVar zv) x
          val gz = hz :: gl_of xP
          val zIn = subE (lift gz vb) (subE (lift gz xSub) (hyp gz hz))
        in bwd (elem def_power_class_cert [app A] x) (andI (inSet xP) (subI x (app A) zv zIn)) end)
      val h2 = In x (pow (app A))
      val g2 = h2 :: g
      val aInSng = bwd (elem def_singleton_cert [A] A) (andI (lift g2 aSet) (eqRefl g2 A))
      val aInS = bwd (elem def_binunion_cert [A, sng A] A) (andI (lift g2 aSet) (orI2 (In A A) aInSng))
      val pSet = freshUse lem_power_set_from_tarski [app A] (lift g2 (andE2 args))
      val backward = stageIntro (lift g2 lawS) aInS (hyp g2 h2) pSet
    in allI vV (impI (allI vA (impI (eqI (subI (app S) (pow (app A)) xv forward)
                                        (subI (pow (app A)) (app S) xv backward))))) end

  val limit =
    let
      val A = EVar vA and B = EVar vB and Y = EVar vY
      val lim = EInject (HP (TpSymbol ("NonemptyLimitOrd", false, [lo A])))
      val sets = Fora (TyVariable_id (vB, TClass)) (Impl (In B A) (EInject (HPSet (app B))))
      val hA = And lim sets
      val g = [hA, laws]
      val args = hyp g hA
      val limitParts = fwd (unf def_nonempty_limit_ord_cert [A]) (andE1 args)
      val limUnf = fwd (unf def_limit_ord_cert [A]) (andE1 limitParts)
      val ordA = andE1 limUnf
      val succClosed = andE2 limUnf
      val thLaws = hyp g laws
      val lawA = lawAt thLaws ordA
      val fam = EInject (HC (CpKappa (ClassBound vY (Exis (TyVariable_id (vB, TClass))
                  (And (In B A) (Eq Y (app B)))))))
      val target = EInject (CHUnion fam)
      val xv = DefGen.fresh_var ()
      val x = EVar xv
      fun ordOf gb cIn = let val (c, _) = dest_in (concl cIn)
        in use (allE (lift gb (EqSubst.freshen thm_elem_of_ordinal_is_ordinal)) [A, c]) (andI (lift gb ordA) cIn) end
      (* x in V(c) with c in A  ==>  x in U fam *)
      fun intoFamily cIn xIn =
        let
          val gb = gl_of xIn
          val (c, _) = dest_in (concl cIn)
          val memberRule = kappaIff fam (app c)
          val (_, ex) = conj (iffRight memberRule)
          val vcSet = use (allE (lift gb (andE2 args)) [c]) cIn
          val inFam = bwd memberRule (andI vcSet (exI ex c (andI cIn (eqRefl gb (app c)))))
          val unionRule = elem def_unary_union_cert [fam] x
          val (_, exU) = conj (iffRight unionRule)
        in bwd unionRule (andI (inSet xIn) (exI exU (app c) (andI inFam xIn))) end
      val h1 = In x (app A)
      val g1 = h1 :: g
      val forward = stageElim (lift g1 lawA) (hyp g1 h1) (fn b => fn bIn => fn xP => fn pSet =>
        let
          val gb = gl_of bIn
          val sIn = use (allE (lift gb succClosed) [b]) bIn
          val lawS = lawAt (lift gb thLaws) (ordOf gb sIn)
          val bInS = bwd (elem def_binunion_cert [b, sng b] b)
                       (andI (inSet bIn) (orI2 (In b b) (bwd (elem def_singleton_cert [b] b)
                                                    (andI (inSet bIn) (eqRefl gb b)))))
        in intoFamily sIn (stageIntro lawS bInS xP pSet) end)
      val h2 = In x target
      val g2 = h2 :: g
      val parts = fwd (elem def_unary_union_cert [fam] x) (hyp g2 h2)
      val backward = choose (andE2 parts) (fn y => fn info =>
        let val yParts = fwd (kappaIff fam y) (andE1 info)
        in choose (andE2 yParts) (fn c => fn cInfo =>
             let
               val gc = gl_of cInfo
               val cIn = andE1 cInfo
               val xVc = rw (andE2 cInfo) (In x (app c)) (lift gc (andE2 info))
               val sub = andE1 (fwd (unf def_ordinal_class_cert [A]) (lift gc ordA))
               val cSubA = use (allE (fwd (unf def_transitive_class_cert [A]) sub) [c]) cIn
             in subE (mono (lift gc thLaws) (ordOf gc cIn) (lift gc ordA) cSubA) xVc end) end)
    in allI vV (impI (allI vA (impI (eqI (subI (app A) target xv forward)
                                        (subI target (app A) xv backward))))) end
in
  val thm_von_neumann_stage_zero = DefGen.verify "thm_von_neumann_stage_zero" zero
  val thm_von_neumann_stage_successor = DefGen.verify "thm_von_neumann_stage_successor" successor
  val thm_von_neumann_stage_limit = DefGen.verify "thm_von_neumann_stage_limit" limit
end;

val eVStageGraph : Class.Expression =
  EInject (HC (CpSymbol ("VStageGraph", false, [])));

(* [WHY] An intersection of a class of graphs quantifies only over set graphs.
   No set graph realizes all ordinal stages.  Quantify over class functions
   inside the membership predicate instead (MK impredicative comprehension).
   This defines the common graph without trying to collect proper classes. *)
val def_v_stage_graph_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
    open ThmWithPrf
  in
    KernelDefinitions.new_class_definition {
      name = "def_von_neumann_stage_graph",
      params = [],
      extra_bound = [LVariable_id vV, LVariable_id vz],
      lhs = fn [] => eVStageGraph
             | _ => raise (excErr "def_von_neumann_stage_graph: arity mismatch"),
      rhs = fn [] => (fn [LVariable_id V_var, LVariable_id z_var] =>
        EInject (HC (CpKappa (ClassBound z_var
          (Fora (TyVariable_id (V_var, TClass))
            (Impl
              (And (EInject (HPClassFunc (EVar V_var)))
                (EInject (HP (TpSymbol ("VStageLaws", false,
                  [EInject (HLO (VClass (EVar V_var)))])))))
              (In (EVar z_var) (EVar V_var)))))))
       | _ => raise (excErr "def_von_neumann_stage_graph: extra_bound mismatch"))
       | _ => raise (excErr "def_von_neumann_stage_graph: params mismatch")
    }
  end;

val def_rank_laws_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
    open ThmWithPrf
  in
    KernelDefinitions.new_pred_definition {
      name = "def_set_rank_laws",
      params = [LVariable_id vR, LVariable_id vV],
      extra_bound = [LVariable_id vx, LVariable_id vy, LVariable_id vz],
      lhs = fn [R_op, V_op] =>
              EInject (HP (TpSymbol (
                "SetRankLaws",
                false,
                [EInject (HLO (VClass R_op)), EInject (HLO (VClass V_op))]
              )))
             | _ => raise (excErr "def_set_rank_laws: arity mismatch"),
      rhs = fn [R_op, V_op] => (fn [LVariable_id x, LVariable_id y, LVariable_id z] =>
        let
          fun r_of t = EInject (CHValOf (R_op, t))
          fun v_of t = EInject (CHValOf (V_op, t))
          fun succ_term t = ord_succ_of t
          val ex = EVar x
          val ey = EVar y
          val ez = EVar z
          val fm_x_set = Set ex
          val fam_succ_r_x =
            EInject (HC (CpKappa (ClassBound z (Exis (TyVariable_id (y, TClass))
                (And (In ey ex) (Eq ez (succ_term (r_of ey))))))))
          val law1_ord =
            Fora (TyVariable_id (x, TClass))
              (Impl fm_x_set (EInject (HPOrd (r_of ex))))
          val law2_sup =
            Fora (TyVariable_id (x, TClass))
              (Impl fm_x_set (Eq (r_of ex) (EInject (CHUnion fam_succ_r_x))))
          val law3_stage =
            Fora (TyVariable_id (x, TClass))
              (Impl fm_x_set (In ex (v_of (succ_term (r_of ex)))))
        in
          And law1_ord (And law2_sup law3_stage)
        end
       | _ => raise (excErr "def_set_rank_laws: extra_bound mismatch"))
       | _ => raise (excErr "def_set_rank_laws: params mismatch")
    }
  end;
val _ = EqSubst.expand_on_unfold def_rank_laws_cert;

val eSetRankGraph : Class.Expression =
  EInject (HC (CpSymbol ("SetRankGraph", false, [])));

(* [WHY] As for VStageGraph, class quantification must occur inside the
   comprehension.  The family of all global rank graphs is not a class of
   sets.  The definition still requires existence/uniqueness proofs before
   its SetRankLaws may be used without a hypothesis. *)
val def_rank_graph_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
    open ThmWithPrf
  in
    KernelDefinitions.new_class_definition {
      name = "def_set_rank_graph",
      params = [],
      extra_bound = [LVariable_id vR, LVariable_id vz],
      lhs = fn [] => eSetRankGraph
             | _ => raise (excErr "def_set_rank_graph: arity mismatch"),
      rhs = fn [] => (fn [LVariable_id R_var, LVariable_id z_var] =>
        EInject (HC (CpKappa (ClassBound z_var
          (Fora (TyVariable_id (R_var, TClass))
            (Impl
              (And (EInject (HPClassFunc (EVar R_var)))
                (EInject (HP (TpSymbol ("SetRankLaws", false,
                  [EInject (HLO (VClass (EVar R_var))),
                   EInject (HLO (VClass eVStageGraph))])))))
              (In (EVar z_var) (EVar R_var)))))))
       | _ => raise (excErr "def_set_rank_graph: extra_bound mismatch"))
       | _ => raise (excErr "def_set_rank_graph: params mismatch")
    }
  end;

val (
  def_indexed_union_closed_instance,
  def_v_stage_laws_instance,
  def_v_stage_graph_instance,
  def_set_rank_laws_instance,
  def_set_rank_graph_instance,
  thm_v_stage_graph_sub_witness,
  thm_set_rank_graph_sub_witness,
  thm_eq_refl,
  thm_eq_sym,
  thm_eq_trans,
  thm_in_power_iff,
  thm_in_unary_union_iff,
  thm_step1a_id_image_eq,
  thm_step1a_union_closed_from_indexed_union,
  thm_step0_trivial_empty_u,
  thm_step2_v_0_in_u,
  thm_step2_v_limit_fam_sub_u,
  thm_step2_v_kappa_sub_u,
  thm_step3_rank_succ_in_u,
  thm_step3_u_sub_v_kappa,
  thm_universe_eq_v_inter_on,
  thm_universe_eq_canonical_v_inter_on
) =
  let
    open GlobVar
    open ThmWithPrf
    val lvx = LVariable_id vx
    val lvy = LVariable_id vy
    val lvz = LVariable_id vz
    val lvw = LVariable_id vw
    val lva = LVariable_id va
    val lvb = LVariable_id vb
    val lvf = LVariable_id vf
    val lvA = LVariable_id vA
    val lvB = LVariable_id vB
    val lvD = LVariable_id vD
    val lvK = LVariable_id vK
    val lvR = LVariable_id vR
    val lvU = LVariable_id vU
    val lvV = LVariable_id vV
    val lvW = LVariable_id vW
    val lvX = LVariable_id vX
    val lvY = LVariable_id vY
    val lvZ = LVariable_id vZ

    fun lo_class c = EInject (HLO (VClass c))
    fun ctx1 f = Ctx_EQuote (XCtx_of_formulas [f])
    fun def_to_elim (th_iff: Thm) : Thm -> Thm =
      impl_to_infer (iff_elim_right_I th_iff)
    fun iff_intro_ctx (c: Ctx.Expression) (A: Truth.Expression) (B: Truth.Expression) (th_ab: Thm) (th_ba: Thm) : Thm =
      impl_to_infer (Weak c (iff_elim1 A B)) (AndR th_ab th_ba)
    fun close_forall (v: Variable) (th_in_ctx: Thm) : Thm =
      let
        val th_impl = ImplR th_in_ctx
        val fm_impl =
          case Thm.Stmt_Expression th_impl of
            EInject (HA (ApStmt (_, _, f))) => Fm_Unquote f
          | _ => raise Fail "close_forall: unexpected statement shape"
      in
        ForaR (Fm_EQuote fm_impl) v v TClass th_impl
      end
    fun close_forall_direct (v: Variable) (th_body: Thm) : Thm =
      let
        val fm_body =
          case Thm.Stmt_Expression th_body of
            EInject (HA (ApStmt (_, _, f))) => Fm_Unquote f
          | _ => raise Fail "close_forall_direct: unexpected statement shape"
      in
        ForaR (Fm_EQuote fm_body) v v TClass th_body
      end
    fun in_to_set (t: Class.Expression) (w: Class.Expression) (th_t_in_w: Thm) : Thm =
      let
        val c = ctx_of th_t_in_w
        val th_imp = Weak c (inst (lo_class w) (inst (lo_class t) thm_in_imp_set))
      in
        MP th_t_in_w th_imp
      end

    (* 0. Definition theorems *)
    val th_def_iuc = Thm.KernelDef def_indexed_union_closed_cert [lvU, lvD, lvf]
    val th_def_v_laws = EqSubst.expanded_cached def_v_stage_laws_cert [lvV, lvA, lvB, lvY]
    val th_def_v_graph = Thm.KernelDef def_v_stage_graph_cert [lvV, lvz]
    val th_def_r_laws = EqSubst.expanded_cached def_rank_laws_cert [lvR, lvV, lvx, lvy, lvz]
    val th_def_r_graph = Thm.KernelDef def_rank_graph_cert [lvR, lvz]

    (* [WHY] A witness may be a proper class.  These derived rules establish
       the useful direction of the corrected comprehension without assuming
       Set(F), without an existence axiom, and without claiming its laws. *)
    fun common_graph_sub_witness graph th_definition graph_var witness_laws =
      let
        fun qualifies t = And (EInject (HPClassFunc t)) (witness_laws t)
        val fm_body = Fora (TyVariable_id (graph_var, TClass))
          (Impl (qualifies (EVar graph_var)) (In ctz (EVar graph_var)))
        val bound = ClassBound vz fm_body
        val common = CKappa bound
        val th_transport = inst (lo_class ctz)
          (MP th_definition
            (inst (lo_class common)
              (inst (lo_class graph) (LeftInSoundAx lvX lvY lva))))
        val fm_qualified = qualifies ctF
        val fm_member = In ctz graph
        val context = Ctx_EQuote (XCtx_of_formulas [fm_member, fm_qualified])
        val th_member = InCtx (ctx1 fm_qualified) (Ident Fau fm_member)
        val th_qualified = Weak (ctx1 fm_member) (Ident Fau fm_qualified)
        val th_in_comprehension =
          def_to_elim (Weak context th_transport) th_member
        val th_all_witnesses = and_elim2_I
          (def_to_elim (Weak context (ComprAx bound)) th_in_comprehension)
        val th_in_witness = MP th_qualified (inst (lo_class ctF) th_all_witnesses)
        val th_pointwise = close_forall vz th_in_witness
        val th_sub = def_to_intro
          (Weak (ctx1 fm_qualified)
            (inst (lo_class ctF) (inst (lo_class graph) (Thm.SubDef lvX lvY lvz))))
          th_pointwise
      in
        close_forall vF th_sub
      end
    val th_v_graph_sub_witness =
      common_graph_sub_witness eVStageGraph th_def_v_graph vV
        (fn f => EInject (HP (TpSymbol ("VStageLaws", false,
          [EInject (HLO (VClass f))]))))
    val th_r_graph_sub_witness =
      common_graph_sub_witness eSetRankGraph th_def_r_graph vR
        (fn f => EInject (HP (TpSymbol ("SetRankLaws", false,
          [EInject (HLO (VClass f)), EInject (HLO (VClass eVStageGraph))]))))

    (* 1.-2. Symmetry and transitivity of equality: types/class_equality.ML *)
    val th_eq_sym = thm_eq_sym

    val th_eq_trans = thm_eq_trans

    (* 3. Power class membership iff:
          forall K x, (x in Pow(K)) <-> ((x set) /\ (x c= K)) *)
    val ePowK = EInject (CHPower ctK)
    val fm_x_sub_K = Sub ctx ctK
    val b_pow = (ClassBound vx fm_x_sub_K)
    val kappa_pow = CKappa (b_pow)
    val th_pow_def = inst (lo_class ctK) (Thm.PowClassDef lvK lvx)
    val th_lis_pow =
      inst (lo_class kappa_pow)
        (inst (lo_class ePowK) (LeftInSoundAx lvX lvY lvz))
    val th_x_in_pow_iff_kappa = inst (lo_class ctx) (MP th_pow_def th_lis_pow)
    val th_x_in_kappa_pow_iff = ComprAx b_pow

    val fm_x_in_pow = In ctx ePowK
    val fm_x_set_and_sub_K = And (Set ctx) fm_x_sub_K
    val c_in_pow = ctx1 fm_x_in_pow
    val c_set_sub_K = ctx1 fm_x_set_and_sub_K

    val pw_s1 = def_to_elim (Weak c_in_pow th_x_in_pow_iff_kappa) (Ident Fau fm_x_in_pow)
    val th_ctx_pow_to_set_sub = def_to_elim (Weak c_in_pow th_x_in_kappa_pow_iff) pw_s1

    val pw_s2 = def_to_intro (Weak c_set_sub_K th_x_in_kappa_pow_iff) (Ident Fau fm_x_set_and_sub_K)
    val th_ctx_set_sub_to_pow = def_to_intro (Weak c_set_sub_K th_x_in_pow_iff_kappa) pw_s2

    val th_x_in_pow_iff =
      iff_intro_ctx ectx fm_x_in_pow fm_x_set_and_sub_K
        (ImplR th_ctx_pow_to_set_sub)
        (ImplR th_ctx_set_sub_to_pow)
    val th_pow_iff =
      close_forall_direct vK (close_forall_direct vx th_x_in_pow_iff)

    (* 4. General UnaryUnion membership iff:
          forall K w, (w in U(K)) <-> ((w set) /\ exists y, ((y in K) /\ (w in y))) *)
    val eUnionK = EInject (CHUnion ctK)
    val fm_y_in_K = In cty ctK
    val fm_w_in_y = In ctw cty
    val fm_ex_y_K = Exis (TyVariable_id (vy, TClass)) (And fm_y_in_K fm_w_in_y)
    val b_uuk = (ClassBound vw fm_ex_y_K)
    val kappa_uuk = CKappa (b_uuk)
    val th_uuk_def = inst (lo_class ctK) (Thm.UnaryUnionDef lvK lvw lvy)
    val th_lis_uuk =
      inst (lo_class kappa_uuk)
        (inst (lo_class eUnionK) (LeftInSoundAx lvX lvY lvz))
    val th_w_in_uuk_iff_kappa = inst (lo_class ctw) (MP th_uuk_def th_lis_uuk)
    val th_w_in_kappa_uuk_iff = ComprAx b_uuk

    val fm_w_in_uuk = In ctw eUnionK
    val fm_w_set_and_ex_y = And (Set ctw) fm_ex_y_K
    val c_in_uuk = ctx1 fm_w_in_uuk
    val c_set_ex_y = ctx1 fm_w_set_and_ex_y

    val uu_s1 = def_to_elim (Weak c_in_uuk th_w_in_uuk_iff_kappa) (Ident Fau fm_w_in_uuk)
    val th_ctx_uuk_to_set_ex = def_to_elim (Weak c_in_uuk th_w_in_kappa_uuk_iff) uu_s1

    val uu_s2 = def_to_intro (Weak c_set_ex_y th_w_in_kappa_uuk_iff) (Ident Fau fm_w_set_and_ex_y)
    val th_ctx_set_ex_to_uuk = def_to_intro (Weak c_set_ex_y th_w_in_uuk_iff_kappa) uu_s2

    val th_w_in_uuk_iff =
      iff_intro_ctx ectx fm_w_in_uuk fm_w_set_and_ex_y
        (ImplR th_ctx_uuk_to_set_ex)
        (ImplR th_ctx_set_ex_to_uuk)
    val th_in_uunion_iff =
      close_forall_direct vK (close_forall_direct vw th_w_in_uuk_iff)

    (* 5. Step 1a Part 1: Identity function image equals index set I:
          forall f I, (forall a, ((a in I) -> (f(a) = a))) -> (f[I] = I) *)
    val eImg_fI = EInject (CHImage (ctf, ctD))
    val fm_a_in_I = In cta ctD
    val fm_fa_eq_a = Eq (EInject (CHValOf (ctf, cta))) cta
    val fm_id_on_I = Fora (TyVariable_id (va, TClass)) (Impl fm_a_in_I fm_fa_eq_a)
    val c_id_on_I = ctx1 fm_id_on_I

    val fm_fa_eq_b = Eq (EInject (CHValOf (ctf, cta))) ctb
    val fm_ex_a_img = Exis (TyVariable_id (va, TClass)) (And fm_a_in_I fm_fa_eq_b)
    val b_img = (ClassBound vb fm_ex_a_img)
    val kappa_img = CKappa (b_img)
    val th_img_def =
      inst (lo_class ctD)
        (inst (lo_class ctf) (Thm.KernelDef def_relational_image_cert [lvf, lvA, lvb, lva]))
    val th_lis_img =
      inst (lo_class kappa_img)
        (inst (lo_class eImg_fI) (LeftInSoundAx lvX lvY lvz))
    val th_b_in_img_iff_kappa = inst (lo_class ctb) (MP th_img_def th_lis_img)
    val th_b_in_kappa_img_iff = ComprAx b_img

    (* Direction 1: [b in f[I], fm_id_on_I] |- b in I *)
    val fm_aI_and_fab = And fm_a_in_I fm_fa_eq_b
    val c_af_id = Ctx_EQuote (XCtx_of_formulas [fm_aI_and_fab, fm_id_on_I])
    val th_af_id_hyp = InCtx c_id_on_I (Ident Fau fm_aI_and_fab)
    val th_af_a_in_I = and_elim1_I th_af_id_hyp
    val th_af_fa_eq_b = and_elim2_I th_af_id_hyp
    val th_af_id_law = Weak (ctx1 fm_aI_and_fab) (Ident Fau fm_id_on_I)
    val th_af_fa_eq_a = MP th_af_a_in_I (inst (lo_class cta) th_af_id_law)
    val th_af_a_eq_fa =
      MP th_af_fa_eq_a
         (Weak c_af_id
           (inst (lo_class cta)
             (inst (lo_class (EInject (CHValOf (ctf, cta)))) th_eq_sym)))
    val th_af_a_eq_b =
      MP (AndR th_af_a_eq_fa th_af_fa_eq_b)
         (Weak c_af_id
           (inst (lo_class ctb)
             (inst (lo_class (EInject (CHValOf (ctf, cta))))
               (inst (lo_class cta) th_eq_trans))))
    val th_ris_ab =
      inst (lo_class ctb) (inst (lo_class cta) (RightInSoundAx lvX lvY lvW))
    val th_af_forall_W = MP th_af_a_eq_b (Weak c_af_id th_ris_ab)
    val th_af_b_in_I = def_to_elim (inst (lo_class ctD) th_af_forall_W) th_af_a_in_I
    val th_ex_a_to_b_in_I =
      ImplR (ExisL (Fm_EQuote fm_aI_and_fab) va va TClass th_af_b_in_I)

    val fm_b_in_img = In ctb eImg_fI
    val c_bimg_id = Ctx_EQuote (XCtx_of_formulas [fm_b_in_img, fm_id_on_I])
    val th_bi_in_img = InCtx c_id_on_I (Ident Fau fm_b_in_img)
    val th_bi_ex_a =
      and_elim2_I
        (def_to_elim
          (Weak c_bimg_id th_b_in_kappa_img_iff)
          (def_to_elim (Weak c_bimg_id th_b_in_img_iff_kappa) th_bi_in_img))
    val th_bi_in_I =
      MP th_bi_ex_a (Weak (ctx1 fm_b_in_img) th_ex_a_to_b_in_I)
    val th_id_img_sub_I =
      def_to_intro
        (Weak c_id_on_I (inst (lo_class ctD) (inst (lo_class eImg_fI) (Thm.SubDef lvX lvY lvb))))
        (close_forall vb th_bi_in_I)

    (* Direction 2: [b in I, fm_id_on_I] |- b in f[I] *)
    val fm_b_in_I = In ctb ctD
    val c_bI_id = Ctx_EQuote (XCtx_of_formulas [fm_b_in_I, fm_id_on_I])
    val th_bI_in_I = InCtx c_id_on_I (Ident Fau fm_b_in_I)
    val th_bI_b_set = in_to_set ctb ctD th_bI_in_I
    val th_bI_id_law = Weak (ctx1 fm_b_in_I) (Ident Fau fm_id_on_I)
    val th_bI_fb_eq_b = MP th_bI_in_I (inst (lo_class ctb) th_bI_id_law)
    val th_bI_ex_a =
      ExisR (Fm_EQuote fm_aI_and_fab) (lo_class ctb) va (AndR th_bI_in_I th_bI_fb_eq_b)
    val th_bI_in_img =
      def_to_intro
        (Weak c_bI_id th_b_in_img_iff_kappa)
        (def_to_intro (Weak c_bI_id th_b_in_kappa_img_iff) (AndR th_bI_b_set th_bI_ex_a))
    val th_id_I_sub_img =
      def_to_intro
        (Weak c_id_on_I (inst (lo_class eImg_fI) (inst (lo_class ctD) (Thm.SubDef lvX lvY lvb))))
        (close_forall vb th_bI_in_img)

    val th_id_img_eq_I =
      def_to_intro
        (Weak c_id_on_I (inst (lo_class ctD) (inst (lo_class eImg_fI) (Thm.EqDef lvA lvB))))
        (AndR th_id_img_sub_I th_id_I_sub_img)
    val th_step1a_id_fn =
      close_forall_direct vf (close_forall vD th_id_img_eq_I)

    (* 6. Step 1a Part 2: From IndexedUnionClosed(U), U transitive, and identity witness f,
          derive unary union closure: forall x, (x in U -> U(x) in U) *)
    val fm_U_tr = EInject (HPTrans ctU)
    val fm_iuc_U = EInject (HP (TpSymbol ("IndexedUnionClosed", false, [lo_class ctU])))
    val fm_f_cf = EInject (HPClassFunc ctf)
    val fm_V_sub_Domf = Sub (EInject (CHSets)) (EInject (CHDom ctf))
    val fm_f_id_all = Fora (TyVariable_id (va, TClass)) (Impl (In cta eSets) fm_fa_eq_a)
    val fm_id_witness = And fm_f_cf (And fm_V_sub_Domf fm_f_id_all)
    val fm_step1a_hyp = And (And fm_U_tr fm_iuc_U) fm_id_witness
    val fm_x_in_U = In ctx ctU
    val c_x_s1a = Ctx_EQuote (XCtx_of_formulas [fm_x_in_U, fm_step1a_hyp])
    val th_s1a_x_in_U = InCtx (ctx1 fm_step1a_hyp) (Ident Fau fm_x_in_U)
    val th_s1a_hyp = Weak (ctx1 fm_x_in_U) (Ident Fau fm_step1a_hyp)
    val th_s1a_tr_iuc = and_elim1_I th_s1a_hyp
    val th_s1a_U_tr = and_elim1_I th_s1a_tr_iuc
    val th_s1a_iuc = and_elim2_I th_s1a_tr_iuc
    val th_s1a_idw = and_elim2_I th_s1a_hyp
    val th_s1a_f_cf = and_elim1_I th_s1a_idw
    val th_s1a_dom_and_id = and_elim2_I th_s1a_idw
    val th_s1a_V_sub_Domf = and_elim1_I th_s1a_dom_and_id
    val th_s1a_f_id_all = and_elim2_I th_s1a_dom_and_id

    (* Show x c= V: for any a in x, a set, hence a in V *)
    val b_top = (ClassBound va Top)
    val kappa_top = CKappa (b_top)
    val th_univ_def = Thm.UnivClassDef lva
    val th_lis_univ =
      inst (lo_class kappa_top)
        (inst (lo_class (EInject (CHSets))) (LeftInSoundAx lvX lvY lvz))
    val th_a_in_V_iff_kappa = inst (lo_class cta) (MP th_univ_def th_lis_univ)
    val th_a_in_kappa_top_iff = ComprAx b_top

    val fm_a_in_x = In cta ctx
    val c_ax = ctx1 fm_a_in_x
    val th_ax_set = in_to_set cta ctx (Ident Fau fm_a_in_x)
    val th_ax_in_V =
      def_to_intro
        (Weak c_ax th_a_in_V_iff_kappa)
        (def_to_intro (Weak c_ax th_a_in_kappa_top_iff) (AndR th_ax_set (A13 c_ax)))

    (* By transitivity of Sub (x c= V and V c= Dom(f)), get x c= Dom(f) *)
    val eDomf = EInject (CHDom ctf)
    val c_ax_s1a = Ctx_EQuote (XCtx_of_formulas [fm_a_in_x, fm_x_in_U, fm_step1a_hyp])
    val th_axs_in_V = InCtx c_x_s1a th_ax_in_V
    val th_axs_V_sub_Domf_unf =
      def_to_elim
        (Weak c_ax_s1a (inst (lo_class eDomf) (inst (lo_class (EInject (CHSets))) (Thm.SubDef lvX lvY lva))))
        (Weak (ctx1 fm_a_in_x) th_s1a_V_sub_Domf)
    val th_axs_in_Domf = MP th_axs_in_V (inst (lo_class cta) th_axs_V_sub_Domf_unf)
    val th_s1a_x_sub_Domf =
      def_to_intro
        (Weak c_x_s1a (inst (lo_class eDomf) (inst (lo_class ctx) (Thm.SubDef lvX lvY lva))))
        (close_forall va th_axs_in_Domf)

    (* Show forall a, (a in x -> f(a) = a), hence f[x] = x *)
    val th_axs_fa_eq_a =
      MP th_axs_in_V (Weak (ctx1 fm_a_in_x) (inst (lo_class cta) th_s1a_f_id_all))
    val th_s1a_id_on_x = close_forall va th_axs_fa_eq_a
    val th_s1a_fx_eq_x =
      MP th_s1a_id_on_x
         (Weak c_x_s1a (inst (lo_class ctx) (inst (lo_class ctf) th_step1a_id_fn)))

    (* Since U is transitive and x in U, x c= U; since f[x] = x, f[x] c= U *)
    val eImg_fx = EInject (CHImage (ctf, ctx))
    val th_s1a_U_tr_unf =
      def_to_elim (Weak c_x_s1a (inst (lo_class ctU) (Thm.TransDef lvA lvB))) th_s1a_U_tr
    val th_s1a_x_sub_U = MP th_s1a_x_in_U (inst (lo_class ctx) th_s1a_U_tr_unf)
    val th_s1a_fx_sub_x =
      and_elim1_I
        (def_to_elim
          (Weak c_x_s1a (inst (lo_class ctx) (inst (lo_class eImg_fx) (Thm.EqDef lvA lvB))))
          th_s1a_fx_eq_x)
    val fm_a_in_fx = In cta eImg_fx
    val c_afx_s1a = Ctx_EQuote (XCtx_of_formulas [fm_a_in_fx, fm_x_in_U, fm_step1a_hyp])
    val th_afx_in_fx = InCtx c_x_s1a (Ident Fau fm_a_in_fx)
    val th_afx_fx_sub_x_unf =
      def_to_elim
        (Weak c_afx_s1a (inst (lo_class ctx) (inst (lo_class eImg_fx) (Thm.SubDef lvX lvY lva))))
        (Weak (ctx1 fm_a_in_fx) th_s1a_fx_sub_x)
    val th_afx_in_x = MP th_afx_in_fx (inst (lo_class cta) th_afx_fx_sub_x_unf)
    val th_afx_x_sub_U_unf =
      def_to_elim
        (Weak c_afx_s1a (inst (lo_class ctU) (inst (lo_class ctx) (Thm.SubDef lvX lvY lva))))
        (Weak (ctx1 fm_a_in_fx) th_s1a_x_sub_U)
    val th_afx_in_U = MP th_afx_in_x (inst (lo_class cta) th_afx_x_sub_U_unf)
    val th_s1a_fx_sub_U =
      def_to_intro
        (Weak c_x_s1a (inst (lo_class ctU) (inst (lo_class eImg_fx) (Thm.SubDef lvX lvY lva))))
        (close_forall va th_afx_in_U)

    (* Apply IndexedUnionClosed(U) at I := x, f := f to get U(f[x]) in U *)
    val th_s1a_iuc_unf =
      def_to_elim
        (Weak c_x_s1a (inst (lo_class ctU) th_def_iuc))
        th_s1a_iuc
    val th_s1a_iuc_at_xf =
      inst (lo_class ctf) (inst (lo_class ctx) th_s1a_iuc_unf)
    val th_s1a_iuc_conj =
      AndR th_s1a_x_in_U
           (AndR th_s1a_f_cf
                 (AndR th_s1a_x_sub_Domf th_s1a_fx_sub_U))
    val th_s1a_ufx_in_U = MP th_s1a_iuc_conj th_s1a_iuc_at_xf

    (* Show U(f[x]) = U(x) and transport U(f[x]) in U to U(x) in U *)
    val eUnion_fx = EInject (CHUnion eImg_fx)
    val eUnion_x = EInject (CHUnion ctx)
    val th_lis_fx_x =
      inst (lo_class ctx) (inst (lo_class eImg_fx) (LeftInSoundAx lvX lvY lvz))
    val th_s1a_fa_z_fx_x = MP th_s1a_fx_eq_x (Weak c_x_s1a th_lis_fx_x)

    (* U(f[x]) c= U(x) *)
    val fm_w_in_ufx = In ctw eUnion_fx
    val c_wufx = Ctx_EQuote (XCtx_of_formulas [fm_w_in_ufx, fm_x_in_U, fm_step1a_hyp])
    val th_wu1_in = InCtx c_x_s1a (Ident Fau fm_w_in_ufx)
    val th_wu1_set_ex =
      def_to_elim
        (Weak c_wufx (inst (lo_class ctw) (inst (lo_class eImg_fx) th_in_uunion_iff)))
        th_wu1_in
    val th_wu1_w_set = and_elim1_I th_wu1_set_ex
    val th_wu1_ex_y = and_elim2_I th_wu1_set_ex

    val th_s1a_y_in_fx_iff_x = inst (lo_class cty) th_s1a_fa_z_fx_x
    val fm_y_in_fx_and_wy = And (In cty eImg_fx) (In ctw cty)
    val th_yfx_id = InCtx c_wufx (Ident Fau fm_y_in_fx_and_wy)
    val th_yfx_in_fx = and_elim1_I th_yfx_id
    val th_yfx_w_in_y = and_elim2_I th_yfx_id
    val th_yfx_in_x =
      def_to_elim
        (Weak (Ctx_EQuote (XCtx_of_formulas [fm_y_in_fx_and_wy, fm_w_in_ufx])) th_s1a_y_in_fx_iff_x)
        th_yfx_in_fx
    val th_yfx_ex_y_x =
      ExisR (Fm_EQuote (And (In cty ctx) (In ctw cty))) (lo_class cty) vy
        (AndR th_yfx_in_x th_yfx_w_in_y)
    val th_wu1_ex_y_x =
      MP th_wu1_ex_y
         (ImplR (ExisL (Fm_EQuote fm_y_in_fx_and_wy) vy vy TClass th_yfx_ex_y_x))
    val th_wu1_in_ux =
      def_to_intro
        (Weak c_wufx (inst (lo_class ctw) (inst (lo_class ctx) th_in_uunion_iff)))
        (AndR th_wu1_w_set th_wu1_ex_y_x)
    val th_s1a_ufx_sub_ux =
      def_to_intro
        (Weak c_x_s1a (inst (lo_class eUnion_x) (inst (lo_class eUnion_fx) (Thm.SubDef lvX lvY lvw))))
        (close_forall vw th_wu1_in_ux)

    (* U(x) c= U(f[x]) *)
    val fm_w_in_ux = In ctw eUnion_x
    val c_wux = Ctx_EQuote (XCtx_of_formulas [fm_w_in_ux, fm_x_in_U, fm_step1a_hyp])
    val th_wu2_in = InCtx c_x_s1a (Ident Fau fm_w_in_ux)
    val th_wu2_set_ex =
      def_to_elim
        (Weak c_wux (inst (lo_class ctw) (inst (lo_class ctx) th_in_uunion_iff)))
        th_wu2_in
    val th_wu2_w_set = and_elim1_I th_wu2_set_ex
    val th_wu2_ex_y = and_elim2_I th_wu2_set_ex

    val fm_y_in_x_and_wy = And (In cty ctx) (In ctw cty)
    val th_yx_id = InCtx c_wux (Ident Fau fm_y_in_x_and_wy)
    val th_yx_in_x = and_elim1_I th_yx_id
    val th_yx_w_in_y = and_elim2_I th_yx_id
    val th_yx_in_fx =
      def_to_intro
        (Weak (Ctx_EQuote (XCtx_of_formulas [fm_y_in_x_and_wy, fm_w_in_ux])) th_s1a_y_in_fx_iff_x)
        th_yx_in_x
    val th_yx_ex_y_fx =
      ExisR (Fm_EQuote fm_y_in_fx_and_wy) (lo_class cty) vy
        (AndR th_yx_in_fx th_yx_w_in_y)
    val th_wu2_ex_y_fx =
      MP th_wu2_ex_y
         (ImplR (ExisL (Fm_EQuote fm_y_in_x_and_wy) vy vy TClass th_yx_ex_y_fx))
    val th_wu2_in_ufx =
      def_to_intro
        (Weak c_wux (inst (lo_class ctw) (inst (lo_class eImg_fx) th_in_uunion_iff)))
        (AndR th_wu2_w_set th_wu2_ex_y_fx)
    val th_s1a_ux_sub_ufx =
      def_to_intro
        (Weak c_x_s1a (inst (lo_class eUnion_fx) (inst (lo_class eUnion_x) (Thm.SubDef lvX lvY lvw))))
        (close_forall vw th_wu2_in_ufx)

    val th_s1a_ufx_eq_ux_fixed =
      def_to_intro
        (Weak c_x_s1a (inst (lo_class eUnion_x) (inst (lo_class eUnion_fx) (Thm.EqDef lvA lvB))))
        (AndR th_s1a_ufx_sub_ux th_s1a_ux_sub_ufx)
    val th_ris_ufx_ux =
      inst (lo_class eUnion_x) (inst (lo_class eUnion_fx) (RightInSoundAx lvX lvY lvW))
    val th_s1a_forall_W = MP th_s1a_ufx_eq_ux_fixed (Weak c_x_s1a th_ris_ufx_ux)
    val th_s1a_ux_in_U =
      def_to_elim (inst (lo_class ctU) th_s1a_forall_W) th_s1a_ufx_in_U
    val th_s1a_fa_x = close_forall vx th_s1a_ux_in_U
    val th_step1a_uc_from_iuc =
      close_forall_direct vU (close_forall vf th_s1a_fa_x)

    (* 7. Reflexivity of equality: types/class_equality.ML *)
    val th_eq_refl = thm_eq_refl

    (* 8. Step 0 Trivial Case (U = emptyset):
          forall V U, (VStageLaws(V) /\ (U = emptyset)) ->
            (((U n On) = emptyset) /\ (U = V(emptyset))) *)
    val eKappa = EInject (CHBinInter (ctU, eOn))
    val eV0 = EInject (CHValOf (ctV, eEmptySet))
    val fm_v_laws_V = EInject (HP (TpSymbol ("VStageLaws", false, [lo_class ctV])))
    val fm_U_eq_emp = Eq ctU eEmptySet
    val fm_triv_hyp = And fm_v_laws_V fm_U_eq_emp
    val c_triv = ctx1 fm_triv_hyp
    val th_triv_id = Ident Fau fm_triv_hyp
    val th_triv_vlaws = and_elim1_I th_triv_id
    val th_triv_U_emp = and_elim2_I th_triv_id

    (* (U n On) c= emptyset *)
    val fm_x_in_kap = In ctx eKappa
    val c_xkap_triv = Ctx_EQuote (XCtx_of_formulas [fm_x_in_kap, fm_triv_hyp])
    val th_xkt_in_kap = InCtx c_triv (Ident Fau fm_x_in_kap)
    val th_xkt_in_U =
      and_elim1_I
        (def_to_elim
          (Weak c_xkap_triv
            (inst (lo_class ctx)
              (inst (lo_class eOn) (inst (lo_class ctU) thm_in_bininter_iff))))
          th_xkt_in_kap)
    val th_lis_U_emp =
      inst (lo_class eEmptySet) (inst (lo_class ctU) (LeftInSoundAx lvX lvY lvz))
    val th_xkt_fa_z =
      MP (Weak (ctx1 fm_x_in_kap) th_triv_U_emp) (Weak c_xkap_triv th_lis_U_emp)
    val th_xkt_in_emp = def_to_elim (inst (lo_class ctx) th_xkt_fa_z) th_xkt_in_U
    val th_triv_kap_sub_emp =
      def_to_intro
        (Weak c_triv (inst (lo_class eEmptySet) (inst (lo_class eKappa) (Thm.SubDef lvX lvY lvx))))
        (close_forall vx th_xkt_in_emp)

    val th_triv_kap_eq_emp =
      MP th_triv_kap_sub_emp
         (Weak c_triv (inst (lo_class eKappa) thm_subclass_emptyset_to_eq_emptyset))

    (* thm_von_neumann_stage_zero: V(emptyset) = emptyset, hence emptyset = V(emptyset), hence U = V(emptyset) *)
    val th_triv_v0_eq_emp =
      MP th_triv_vlaws (Weak c_triv (inst (lo_class ctV) thm_von_neumann_stage_zero))
    val th_triv_emp_eq_v0 =
      MP th_triv_v0_eq_emp
         (Weak c_triv (inst (lo_class eEmptySet) (inst (lo_class eV0) th_eq_sym)))
    val th_triv_U_eq_v0 =
      MP (AndR th_triv_U_emp th_triv_emp_eq_v0)
         (Weak c_triv
           (inst (lo_class eV0) (inst (lo_class eEmptySet) (inst (lo_class ctU) th_eq_trans))))
    val th_step0_trivial_empty =
      close_forall_direct vV (close_forall vU (AndR th_triv_kap_eq_emp th_triv_U_eq_v0))

    (* 9. Step 2 Base Case:
          forall V U, (VStageLaws(V) /\ (U class-universe)) -> (V(emptyset) in U) *)
    val fm_U_univ = EInject (HPClassUniverse ctU)
    val fm_s2_base_hyp = And fm_v_laws_V fm_U_univ
    val c_s2_base = ctx1 fm_s2_base_hyp
    val th_s2b_id = Ident Fau fm_s2_base_hyp
    val th_s2b_vlaws = and_elim1_I th_s2b_id
    val th_s2b_univ = and_elim2_I th_s2b_id
    val th_s2b_v0_eq_emp =
      MP th_s2b_vlaws (Weak c_s2_base (inst (lo_class ctV) thm_von_neumann_stage_zero))
    val th_s2b_emp_eq_v0 =
      MP th_s2b_v0_eq_emp
         (Weak c_s2_base (inst (lo_class eEmptySet) (inst (lo_class eV0) th_eq_sym)))
    val th_s2b_emp_in_U =
      and_elim1_I
        (MP th_s2b_univ
            (Weak c_s2_base (inst (lo_class ctU) thm_step0_universe_emptyset_in_u)))
    val th_ris_emp_v0 =
      inst (lo_class eV0) (inst (lo_class eEmptySet) (RightInSoundAx lvX lvY lvW))
    val th_s2b_forall_W = MP th_s2b_emp_eq_v0 (Weak c_s2_base th_ris_emp_v0)
    val th_s2b_v0_in_U =
      def_to_elim (inst (lo_class ctU) th_s2b_forall_W) th_s2b_emp_in_U
    val th_step2_v_0_in_u =
      close_forall_direct vV (close_forall vU th_s2b_v0_in_U)

    (* 11. Step 2 Family Inclusion Lemma:
           forall V U A,
             (forall B, ((B in A) -> (V(B) in U))) ->
             ({Y | exists B, ((B in A) /\ (Y = V(B)))} c= U) *)
    val eVB = EInject (CHValOf (ctV, ctB))
    val fm_B_in_A_and_Y_eq_VB = And (In ctB ctA) (Eq ctY eVB)
    val fm_ex_B_A = Exis (TyVariable_id (vB, TClass)) fm_B_in_A_and_Y_eq_VB
    val b_fam_A = (ClassBound vY fm_ex_B_A)
    val eFamA = CKappa (b_fam_A)
    val fm_ih_A = Fora (TyVariable_id (vB, TClass)) (Impl (In ctB ctA) (In eVB ctU))
    val c_ih_A = ctx1 fm_ih_A
    val fm_Y_in_famA = In ctY eFamA
    val c_Yfam_ih = Ctx_EQuote (XCtx_of_formulas [fm_Y_in_famA, fm_ih_A])
    val th_Yfi_in_fam = InCtx c_ih_A (Ident Fau fm_Y_in_famA)
    val th_Yfi_ex_B =
      and_elim2_I
        (def_to_elim (Weak c_Yfam_ih (ComprAx b_fam_A)) th_Yfi_in_fam)

    val c_BY_ih = Ctx_EQuote (XCtx_of_formulas [fm_B_in_A_and_Y_eq_VB, fm_Y_in_famA, fm_ih_A])
    val th_BY_id = InCtx c_Yfam_ih (Ident Fau fm_B_in_A_and_Y_eq_VB)
    val th_BY_B_in_A = and_elim1_I th_BY_id
    val th_BY_Y_eq_VB = and_elim2_I th_BY_id
    val th_BY_ih =
      Weak (Ctx_EQuote (XCtx_of_formulas [fm_B_in_A_and_Y_eq_VB, fm_Y_in_famA])) (Ident Fau fm_ih_A)
    val th_BY_VB_in_U = MP th_BY_B_in_A (inst (lo_class ctB) th_BY_ih)
    val th_BY_VB_eq_Y =
      MP th_BY_Y_eq_VB
         (Weak c_BY_ih (inst (lo_class eVB) (inst (lo_class ctY) th_eq_sym)))
    val th_ris_VB_Y =
      inst (lo_class ctY) (inst (lo_class eVB) (RightInSoundAx lvX lvZ lvW))
    val th_BY_forall_W = MP th_BY_VB_eq_Y (Weak c_BY_ih th_ris_VB_Y)
    val th_BY_Y_in_U =
      def_to_elim (inst (lo_class ctU) th_BY_forall_W) th_BY_VB_in_U
    val th_Yfi_Y_in_U =
      MP th_Yfi_ex_B
         (ImplR (ExisL (Fm_EQuote fm_B_in_A_and_Y_eq_VB) vB vB TClass th_BY_Y_in_U))
    val th_famA_sub_U =
      def_to_intro
        (Weak c_ih_A (inst (lo_class ctU) (inst (lo_class eFamA) (Thm.SubDef lvX lvZ lvY))))
        (close_forall vY th_Yfi_Y_in_U)
    val th_step2_v_limit_fam_sub_u =
      close_forall_direct vV (close_forall_direct vU (close_forall vA th_famA_sub_U))

    (* thm_von_neumann_stage_limit at U n On, whose stages lie in U and so are sets:
       gl |- VStageLaws(V), gl |- NonemptyLimitOrd(U n On), gl |- forall B. B in (U n On) -> V(B) in U
       ==>  gl |- V(U n On) = U {Y | exists B. B in (U n On) /\ Y = V(B)} *)
    fun v_limit_stage thLaws thLim thAllB =
      let
        open SeqKitBase
        val (bv, body) = dest_fora (concl thAllB)
        val (hb, _) = dest_impl body
        val g = hb :: gl_of thAllB
        val vbU = use (allE (lift g thAllB) [EVar bv]) (hyp g hb)
        val (vb, u) = dest_in (concl vbU)
        val sets = allI bv (impI (use (allE (lift g (EqSubst.freshen thm_in_imp_set)) [vb, u]) vbU))
        val atV = use (allE (EqSubst.freshen thm_von_neumann_stage_limit) [ctV]) thLaws
        val (_, kappa) = dest_in hb
      in use (allE atV [kappa]) (andI thLim sets) end

    (* 12. Step 2 Main Inclusion (V_{U n On} c= U):
           forall V U,
             (VStageLaws(V) /\
              ((U transitive) /\
               (LimitOrd(U n On) /\
                forall B, ((B in (U n On)) -> (V(B) in U))))) ->
             (V(U n On) c= U) *)
    val eVKappa = EInject (CHValOf (ctV, eKappa))
    val fm_lim_kappa =
      EInject (HP (TpSymbol ("NonemptyLimitOrd", false, [lo_class eKappa])))
    val fm_all_B_kap_in_U =
      Fora (TyVariable_id (vB, TClass)) (Impl (In ctB eKappa) (In eVB ctU))
    val fm_B_in_kap_and_Y_eq_VB = And (In ctB eKappa) (Eq ctY eVB)
    val fm_ex_B_kap = Exis (TyVariable_id (vB, TClass)) fm_B_in_kap_and_Y_eq_VB
    val b_fam_kap = (ClassBound vY fm_ex_B_kap)
    val eFamKap = CKappa (b_fam_kap)
    val eUnionFamKap = EInject (CHUnion eFamKap)

    val fm_s2_main_hyp =
      And fm_v_laws_V (And fm_U_tr (And fm_lim_kappa fm_all_B_kap_in_U))
    val c_s2_main = ctx1 fm_s2_main_hyp
    val th_s2m_id = Ident Fau fm_s2_main_hyp
    val th_s2m_vlaws = and_elim1_I th_s2m_id
    val th_s2m_rest1 = and_elim2_I th_s2m_id
    val th_s2m_U_tr = and_elim1_I th_s2m_rest1
    val th_s2m_rest2 = and_elim2_I th_s2m_rest1
    val th_s2m_lim_kap = and_elim1_I th_s2m_rest2
    val th_s2m_all_B = and_elim2_I th_s2m_rest2

    val th_s2m_fam_sub_U =
      MP th_s2m_all_B
         (Weak c_s2_main
           (inst (lo_class eKappa)
             (inst (lo_class ctU) (inst (lo_class ctV) th_step2_v_limit_fam_sub_u))))
    val th_s2m_vkap_eq_ufam = v_limit_stage th_s2m_vlaws th_s2m_lim_kap th_s2m_all_B
    val th_lis_vkap_ufam =
      inst (lo_class eUnionFamKap) (inst (lo_class eVKappa) (LeftInSoundAx lvX lvY lvz))
    val th_s2m_fa_z_vkap_ufam =
      MP th_s2m_vkap_eq_ufam (Weak c_s2_main th_lis_vkap_ufam)

    val fm_w_in_vkap = In ctw eVKappa
    val c_wvkap = Ctx_EQuote (XCtx_of_formulas [fm_w_in_vkap, fm_s2_main_hyp])
    val th_wvk_in = InCtx c_s2_main (Ident Fau fm_w_in_vkap)
    val th_wvk_in_ufam =
      def_to_elim
        (inst (lo_class ctw) (Weak (ctx1 fm_w_in_vkap) th_s2m_fa_z_vkap_ufam))
        th_wvk_in
    val th_wvk_ex_y =
      and_elim2_I
        (def_to_elim
          (Weak c_wvkap (inst (lo_class ctw) (inst (lo_class eFamKap) th_in_uunion_iff)))
          th_wvk_in_ufam)

    val fm_y_in_fam_and_wy = And (In cty eFamKap) (In ctw cty)
    val c_yf_wvk = Ctx_EQuote (XCtx_of_formulas [fm_y_in_fam_and_wy, fm_w_in_vkap, fm_s2_main_hyp])
    val th_yf_id = InCtx c_wvkap (Ident Fau fm_y_in_fam_and_wy)
    val th_yf_in_fam = and_elim1_I th_yf_id
    val th_yf_w_in_y = and_elim2_I th_yf_id
    val th_yf_fam_sub_U_unf =
      def_to_elim
        (Weak c_yf_wvk (inst (lo_class ctU) (inst (lo_class eFamKap) (Thm.SubDef lvX lvY lva))))
        (Weak (Ctx_EQuote (XCtx_of_formulas [fm_y_in_fam_and_wy, fm_w_in_vkap])) th_s2m_fam_sub_U)
    val th_yf_y_in_U = MP th_yf_in_fam (inst (lo_class cty) th_yf_fam_sub_U_unf)
    val th_yf_U_tr_unf =
      def_to_elim
        (Weak c_yf_wvk (inst (lo_class ctU) (Thm.TransDef lvA lvB)))
        (Weak (Ctx_EQuote (XCtx_of_formulas [fm_y_in_fam_and_wy, fm_w_in_vkap])) th_s2m_U_tr)
    val th_yf_y_sub_U = MP th_yf_y_in_U (inst (lo_class cty) th_yf_U_tr_unf)
    val th_yf_y_sub_U_unf =
      def_to_elim
        (Weak c_yf_wvk (inst (lo_class ctU) (inst (lo_class cty) (Thm.SubDef lvX lvY lva))))
        th_yf_y_sub_U
    val th_yf_w_in_U = MP th_yf_w_in_y (inst (lo_class ctw) th_yf_y_sub_U_unf)
    val th_wvk_w_in_U =
      MP th_wvk_ex_y
         (ImplR (ExisL (Fm_EQuote fm_y_in_fam_and_wy) vy vy TClass th_yf_w_in_U))
    val th_s2m_vkap_sub_U =
      def_to_intro
        (Weak c_s2_main (inst (lo_class ctU) (inst (lo_class eVKappa) (Thm.SubDef lvX lvY lvw))))
        (close_forall vw th_wvk_w_in_U)
    val th_step2_v_kappa_sub_u =
      close_forall_direct vV (close_forall vU th_s2m_vkap_sub_U)

    val eRy = EInject (CHValOf (ctR, cty))
    val fm_U_pf = EInject (HPPairful ctU)
    val fm_u_union_closed =
      Fora (TyVariable_id (vx, TClass))
        (Impl (In ctx ctU) (In (EInject (CHUnion ctx)) ctU))
    val fm_ih_rank_x =
      Fora (TyVariable_id (vy, TClass))
        (Impl (In cty ctx) (Impl (In cty ctU) (In eRy ctU)))
    val fm_s3_ind_hyp =
      And (And fm_U_tr (And fm_U_pf fm_u_union_closed))
          (And fm_x_in_U fm_ih_rank_x)
    val c_s3_ind = ctx1 fm_s3_ind_hyp
    val fm_y_in_x = In cty ctx
    val c_yx_s3 = Ctx_EQuote (XCtx_of_formulas [fm_y_in_x, fm_s3_ind_hyp])
    val th_s3i_y_in_x = InCtx c_s3_ind (Ident Fau fm_y_in_x)
    val th_s3i_hyp = Weak (ctx1 fm_y_in_x) (Ident Fau fm_s3_ind_hyp)
    val th_s3i_u_props = and_elim1_I th_s3i_hyp
    val th_s3i_U_tr = and_elim1_I th_s3i_u_props
    val th_s3i_pf_uc = and_elim2_I th_s3i_u_props
    val th_s3i_x_props = and_elim2_I th_s3i_hyp
    val th_s3i_x_in_U = and_elim1_I th_s3i_x_props
    val th_s3i_ih = and_elim2_I th_s3i_x_props

    val th_s3i_U_tr_unf =
      def_to_elim (Weak c_yx_s3 (inst (lo_class ctU) (Thm.TransDef lvA lvB))) th_s3i_U_tr
    val th_s3i_x_sub_U = MP th_s3i_x_in_U (inst (lo_class ctx) th_s3i_U_tr_unf)
    val th_s3i_x_sub_U_unf =
      def_to_elim
        (Weak c_yx_s3 (inst (lo_class ctU) (inst (lo_class ctx) (Thm.SubDef lvX lvY lva))))
        th_s3i_x_sub_U
    val th_s3i_y_in_U = MP th_s3i_y_in_x (inst (lo_class cty) th_s3i_x_sub_U_unf)
    val th_s3i_Ry_in_U =
      MP th_s3i_y_in_U (MP th_s3i_y_in_x (inst (lo_class cty) th_s3i_ih))
    val th_s3i_succ_Ry_in_U =
      MP (AndR th_s3i_pf_uc th_s3i_Ry_in_U)
         (Weak c_yx_s3
           (inst (lo_class eRy) (inst (lo_class ctU) thm_step1b_succ_in_u)))
    val th_s3i_fa_y = close_forall vy th_s3i_succ_Ry_in_U
    val th_step3_rank_succ_in_u =
      close_forall_direct vR (close_forall_direct vU (close_forall vx th_s3i_fa_y))

    val fm_r_laws_RV =
      EInject (HP (TpSymbol ("SetRankLaws", false, [lo_class ctR, lo_class ctV])))
    val eRx = EInject (CHValOf (ctR, ctx))
    val fm_all_x_rank_in_U =
      Fora (TyVariable_id (vx, TClass)) (Impl (In ctx ctU) (In eRx ctU))
    val fm_s3_main_hyp =
      And fm_v_laws_V
          (And fm_r_laws_RV
               (And fm_lim_kappa
                    (And fm_all_B_kap_in_U fm_all_x_rank_in_U)))
    val c_s3_main = ctx1 fm_s3_main_hyp
    val th_s3m_id = Ident Fau fm_s3_main_hyp
    val th_s3m_vlaws = and_elim1_I th_s3m_id
    val th_s3m_rest1 = and_elim2_I th_s3m_id
    val th_s3m_rlaws = and_elim1_I th_s3m_rest1
    val th_s3m_rest2 = and_elim2_I th_s3m_rest1
    val th_s3m_lim_kap = and_elim1_I th_s3m_rest2
    val th_s3m_rest3 = and_elim2_I th_s3m_rest2
    val th_s3m_all_B = and_elim1_I th_s3m_rest3
    val th_s3m_all_x = and_elim2_I th_s3m_rest3

    val th_s3m_vkap_eq_ufam = v_limit_stage th_s3m_vlaws th_s3m_lim_kap th_s3m_all_B
    val th_s3m_fa_z_vkap_ufam =
      MP th_s3m_vkap_eq_ufam (Weak c_s3_main th_lis_vkap_ufam)

    val th_s3m_rlaws_unf =
      def_to_elim
        (Weak c_s3_main (inst (lo_class ctV) (inst (lo_class ctR) th_def_r_laws)))
        th_s3m_rlaws
    val th_s3m_rlaw1 = and_elim1_I th_s3m_rlaws_unf
    val th_s3m_rlaw3 = and_elim2_I (and_elim2_I th_s3m_rlaws_unf)

    val th_s3m_lim_unf =
      def_to_elim
        (Weak c_s3_main
          (inst (lo_class eKappa) (Thm.KernelDef def_nonempty_limit_ord_cert [lvA])))
        th_s3m_lim_kap
    val th_s3m_lim_succ_closed = and_elim2_I (def_to_elim
      (Weak c_s3_main (inst (lo_class eKappa) (EqSubst.expanded_cached def_limit_ord_cert [lvA,lvB])))
      (and_elim1_I th_s3m_lim_unf))

    (* Work with element a in U *)
    val eRa = EInject (CHValOf (ctR, cta))
    val eSuccRa = EInject (CHBinUnion (eRa, EInject (CHSingleton eRa)))
    val eVSuccRa = EInject (CHValOf (ctV, eSuccRa))
    val fm_a_in_U = In cta ctU
    val c_aU_s3 = Ctx_EQuote (XCtx_of_formulas [fm_a_in_U, fm_s3_main_hyp])
    val th_aU_in_U = InCtx c_s3_main (Ident Fau fm_a_in_U)
    val th_aU_a_set = in_to_set cta ctU th_aU_in_U

    val th_aU_Ra_ord =
      MP th_aU_a_set
         (inst (lo_class cta) (Weak (ctx1 fm_a_in_U) th_s3m_rlaw1))
    val th_aU_a_in_VSuccRa =
      MP th_aU_a_set
         (inst (lo_class cta) (Weak (ctx1 fm_a_in_U) th_s3m_rlaw3))
    val th_aU_Ra_in_U =
      MP th_aU_in_U
         (inst (lo_class cta) (Weak (ctx1 fm_a_in_U) th_s3m_all_x))
    val th_aU_Ra_set = in_to_set eRa ctU th_aU_Ra_in_U
    val th_aU_Ra_in_On =
      MP (AndR th_aU_Ra_set th_aU_Ra_ord)
         (Weak c_aU_s3 (inst (lo_class eRa) thm_set_ord_to_in_on))
    val th_aU_Ra_in_kap =
      def_to_intro
        (Weak c_aU_s3
          (inst (lo_class eRa)
            (inst (lo_class eOn) (inst (lo_class ctU) thm_in_bininter_iff))))
        (AndR th_aU_Ra_in_U th_aU_Ra_in_On)
    val th_aU_SuccRa_in_kap =
      MP th_aU_Ra_in_kap
         (inst (lo_class eRa) (Weak (ctx1 fm_a_in_U) th_s3m_lim_succ_closed))
    val th_aU_VSuccRa_in_U =
      MP th_aU_SuccRa_in_kap
         (inst (lo_class eSuccRa) (Weak (ctx1 fm_a_in_U) th_s3m_all_B))
    val th_aU_VSuccRa_set = in_to_set eVSuccRa ctU th_aU_VSuccRa_in_U
    val th_aU_VSuccRa_eq_self =
      Weak c_aU_s3 (inst (lo_class eVSuccRa) th_eq_refl)
    val th_aU_ex_B_kap =
      ExisR
        (Fm_EQuote (And (In ctB eKappa) (Eq eVSuccRa eVB)))
        (lo_class eSuccRa)
        vB
        (AndR th_aU_SuccRa_in_kap th_aU_VSuccRa_eq_self)
    val th_fa_Y_compr_kap = close_forall_direct vY (ComprAx b_fam_kap)
    val th_aU_VSuccRa_in_fam =
      def_to_intro
        (Weak c_aU_s3 (inst (lo_class eVSuccRa) th_fa_Y_compr_kap))
        (AndR th_aU_VSuccRa_set th_aU_ex_B_kap)
    val th_aU_ex_y_fam =
      ExisR
        (Fm_EQuote (And (In cty eFamKap) (In cta cty)))
        (lo_class eVSuccRa)
        vy
        (AndR th_aU_VSuccRa_in_fam th_aU_a_in_VSuccRa)
    val th_aU_a_in_ufam =
      def_to_intro
        (Weak c_aU_s3 (inst (lo_class cta) (inst (lo_class eFamKap) th_in_uunion_iff)))
        (AndR th_aU_a_set th_aU_ex_y_fam)
    val th_aU_a_in_vkap =
      def_to_intro
        (inst (lo_class cta) (Weak (ctx1 fm_a_in_U) th_s3m_fa_z_vkap_ufam))
        th_aU_a_in_ufam
    val th_s3m_U_sub_vkap =
      def_to_intro
        (Weak c_s3_main (inst (lo_class eVKappa) (inst (lo_class ctU) (Thm.SubDef lvX lvY lva))))
        (close_forall va th_aU_a_in_vkap)
    val th_step3_u_sub_v_kappa =
      close_forall_direct vV (close_forall_direct vR (close_forall vU th_s3m_U_sub_vkap))

    val fm_concl_hyp =
      And fm_v_laws_V
          (And fm_r_laws_RV
               (And fm_U_univ
                    (And fm_all_B_kap_in_U fm_all_x_rank_in_U)))
    val c_concl = ctx1 fm_concl_hyp
    val th_cn_id = Ident Fau fm_concl_hyp
    val th_cn_vlaws = and_elim1_I th_cn_id
    val th_cn_rest1 = and_elim2_I th_cn_id
    val th_cn_rlaws = and_elim1_I th_cn_rest1
    val th_cn_rest2 = and_elim2_I th_cn_rest1
    val th_cn_univ = and_elim1_I th_cn_rest2
    val th_cn_rest3 = and_elim2_I th_cn_rest2
    val th_cn_all_B = and_elim1_I th_cn_rest3
    val th_cn_all_x = and_elim2_I th_cn_rest3

    val th_cn_U_tr =
      MP th_cn_univ
         (Weak c_concl (inst (lo_class ctU) (forall_u_universe_transitive_thm ())))
    val th_cn_lim_kap =
      MP th_cn_univ
         (Weak c_concl (inst (lo_class ctU) thm_step1c_kappa_is_limit_ord))

    val th_cn_s2_hyp =
      AndR th_cn_vlaws (AndR th_cn_U_tr (AndR th_cn_lim_kap th_cn_all_B))
    val th_cn_vkap_sub_U =
      MP th_cn_s2_hyp
         (Weak c_concl (inst (lo_class ctU) (inst (lo_class ctV) th_step2_v_kappa_sub_u)))

    val th_cn_s3_hyp =
      AndR th_cn_vlaws
           (AndR th_cn_rlaws
                 (AndR th_cn_lim_kap (AndR th_cn_all_B th_cn_all_x)))
    val th_cn_U_sub_vkap =
      MP th_cn_s3_hyp
         (Weak c_concl
           (inst (lo_class ctU)
             (inst (lo_class ctR) (inst (lo_class ctV) th_step3_u_sub_v_kappa))))

    val th_cn_U_eq_vkap =
      def_to_intro
        (Weak c_concl (inst (lo_class eVKappa) (inst (lo_class ctU) (Thm.EqDef lvA lvB))))
        (AndR th_cn_U_sub_vkap th_cn_vkap_sub_U)
    val th_cn_both = AndR th_cn_lim_kap th_cn_U_eq_vkap
    val th_universe_eq_v_inter_on =
      close_forall_direct vV (close_forall_direct vR (close_forall vU th_cn_both))

    (* 16. Specialization to the canonical operators VStageGraph and SetRankGraph *)
    val th_universe_eq_canonical_v_inter_on =
      inst (lo_class eSetRankGraph)
        (inst (lo_class eVStageGraph) th_universe_eq_v_inter_on)
  in
    (th_def_iuc,
     th_def_v_laws,
     th_def_v_graph,
     th_def_r_laws,
     th_def_r_graph,
     th_v_graph_sub_witness,
     th_r_graph_sub_witness,
     th_eq_refl,
     th_eq_sym,
     th_eq_trans,
     th_pow_iff,
     th_in_uunion_iff,
     th_step1a_id_fn,
     th_step1a_uc_from_iuc,
     th_step0_trivial_empty,
     th_step2_v_0_in_u,
     th_step2_v_limit_fam_sub_u,
     th_step2_v_kappa_sub_u,
     th_step3_rank_succ_in_u,
     th_step3_u_sub_v_kappa,
     th_universe_eq_v_inter_on,
     th_universe_eq_canonical_v_inter_on)
  end;
(* [WHY] Operator 2026-12-10: stated with MapsInto (def_maps_into) *)
val thm_universe_eq_canonical_v_inter_on = EqSubst.fold_with fold_maps_into thm_universe_eq_canonical_v_inter_on;
val thm_step3_u_sub_v_kappa = EqSubst.fold_with fold_maps_into thm_step3_u_sub_v_kappa;
val thm_step2_v_kappa_sub_u = EqSubst.fold_with fold_maps_into thm_step2_v_kappa_sub_u;
val thm_universe_eq_canonical_v_inter_on = Thm.name_theorem "thm_universe_eq_von_neumann_stage_inter_on" thm_universe_eq_canonical_v_inter_on;  (* #8220: cited by name *)
val thm_step3_u_sub_v_kappa = Thm.name_theorem "thm_universe_sub_von_neumann_stage" thm_step3_u_sub_v_kappa;  (* #8220: cited by name *)
val thm_step1a_union_closed_from_indexed_union = DefGen.verify "lem_union_closed_from_identity_witness" thm_step1a_union_closed_from_indexed_union;  (* #8220: cited by name *)
val thm_step2_v_kappa_sub_u = Thm.name_theorem "thm_von_neumann_stage_sub_universe" thm_step2_v_kappa_sub_u;  (* #8220: cited by name *)

val all_universe_v_kappa_theorems : (string * Thm) list = [
  ("thm_not_in_emptyset", thm_not_in_emptyset),
  ("thm_emptyset_subclass_all", thm_emptyset_subclass_all),
  ("thm_subclass_emptyset_to_eq_emptyset", thm_subclass_emptyset_to_eq_emptyset),
  ("thm_emptyset_is_ordinal", thm_emptyset_is_ordinal),
  ("thm_in_imp_set", thm_in_imp_set),
  ("thm_in_on_iff", thm_in_on_iff),
  ("thm_in_on_to_set", thm_in_on_to_set),
  ("thm_in_on_to_ordinal", thm_in_on_to_ordinal),
  ("thm_set_ord_to_in_on", thm_set_ord_to_in_on),
  ("thm_elem_of_ordinal_is_ordinal", thm_elem_of_ordinal_is_ordinal),
  ("thm_on_is_transitive", thm_on_is_transitive),
  ("thm_on_is_ordinal", thm_on_is_ordinal),
  ("thm_in_bininter_iff", thm_in_bininter_iff),
  ("thm_bininter_transitive", thm_bininter_transitive),
  ("thm_step0_transitive_inter_on_is_ordinal", thm_step0_transitive_inter_on_is_ordinal),
  ("thm_step0_universe_inter_on_is_ordinal", thm_step0_universe_inter_on_is_ordinal),
  ("thm_step0_foundation_emptyset_in_u", thm_step0_foundation_emptyset_in_u),
  ("thm_step0_universe_emptyset_in_u", thm_step0_universe_emptyset_in_u),
  ("thm_upair_diag_eq_singleton", thm_upair_diag_eq_singleton),
  ("thm_step1b_singleton_and_step_pair_in_u", thm_step1b_singleton_and_step_pair_in_u),
  ("thm_ord_succ_is_ordinal", thm_ord_succ_is_ordinal),
  ("thm_step1b_succ_eq_union_pair", thm_step1b_succ_eq_union_pair),
  ("thm_step1b_succ_in_u", thm_step1b_succ_in_u),
  ("thm_step1c_kappa_is_limit_ord", thm_step1c_kappa_is_limit_ord),
  ("def_indexed_union_closed_instance", def_indexed_union_closed_instance),
  ("def_v_stage_laws_instance", def_v_stage_laws_instance),
  ("def_v_stage_graph_instance", def_v_stage_graph_instance),
  ("def_set_rank_laws_instance", def_set_rank_laws_instance),
  ("def_set_rank_graph_instance", def_set_rank_graph_instance),
  ("thm_v_stage_graph_sub_witness", thm_v_stage_graph_sub_witness),
  ("thm_set_rank_graph_sub_witness", thm_set_rank_graph_sub_witness),
  ("thm_eq_refl", thm_eq_refl),
  ("thm_eq_sym", thm_eq_sym),
  ("thm_eq_trans", thm_eq_trans),
  ("thm_in_power_iff", thm_in_power_iff),
  ("thm_in_unary_union_iff", thm_in_unary_union_iff),
  ("thm_step1a_id_image_eq", thm_step1a_id_image_eq),
  ("lem_union_closed_from_identity_witness", thm_step1a_union_closed_from_indexed_union),
  ("thm_step0_trivial_empty_u", thm_step0_trivial_empty_u),
  ("thm_step2_v_0_in_u", thm_step2_v_0_in_u),
  ("thm_step2_v_limit_fam_sub_u", thm_step2_v_limit_fam_sub_u),
  ("thm_step2_v_kappa_sub_u", thm_step2_v_kappa_sub_u),
  ("thm_step3_rank_succ_in_u", thm_step3_rank_succ_in_u),
  ("thm_step3_u_sub_v_kappa", thm_step3_u_sub_v_kappa),
  ("thm_universe_eq_v_inter_on", thm_universe_eq_v_inter_on),
  ("thm_universe_eq_canonical_v_inter_on", thm_universe_eq_canonical_v_inter_on)
];

val all_universe_v_kappa_step0_step1_theorems : (string * Thm) list =
  all_universe_v_kappa_theorems;

fun verify_universe_v_kappa_theorems () : unit =
  List.app
    (fn (_, th) => verify_meta_or_incompleteness_opt_prf (SOME th))
    all_universe_v_kappa_theorems;

fun verify_universe_v_kappa_step0_step1_theorems () : unit =
  verify_universe_v_kappa_theorems ();

fun thm_to_entry_fm (th: Thm) () : Truth.Expression =
  case Thm.Stmt_Expression th of
    EInject (HA (ApStmt (_, _, f))) => Fm_Unquote f
  | _ => raise (excErr "thm_to_entry_fm: unexpected statement shape");

fun limit_ord_def_entry_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_limit_ord_cert;

fun indexed_union_closed_def_entry_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_indexed_union_closed_cert;

fun v_stage_laws_def_entry_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_v_stage_laws_cert;

fun v_stage_graph_def_entry_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_v_stage_graph_cert;

fun set_rank_laws_def_entry_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_rank_laws_cert;

fun set_rank_graph_def_entry_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_rank_graph_cert;

val step0_universe_inter_on_ord_thm_entry_fm : unit -> Truth.Expression =
  thm_to_entry_fm thm_step0_universe_inter_on_is_ordinal;

val step1a_union_closed_from_indexed_union_thm_entry_fm : unit -> Truth.Expression =
  thm_to_entry_fm thm_step1a_union_closed_from_indexed_union;

val step1c_kappa_is_limit_ord_thm_entry_fm : unit -> Truth.Expression =
  thm_to_entry_fm thm_step1c_kappa_is_limit_ord;

val step2_v_kappa_sub_u_thm_entry_fm : unit -> Truth.Expression =
  thm_to_entry_fm thm_step2_v_kappa_sub_u;

val step3_u_sub_v_kappa_thm_entry_fm : unit -> Truth.Expression =
  thm_to_entry_fm thm_step3_u_sub_v_kappa;

val universe_eq_canonical_v_inter_on_thm_entry_fm : unit -> Truth.Expression =
  thm_to_entry_fm thm_universe_eq_canonical_v_inter_on;

(* ========================================================================== *)
(* SECTION 12: NBG / MKTD1 TRANSFINITE RECURSION ON On AND APPLICATION TO      *)
(*             THE VON NEUMANN CUMULATIVE HIERARCHY V_alpha                   *)
(*                                                                            *)
(* Formalizes the 4-step proof of the NBG Transfinite Recursion Theorem on    *)
(* On and its specialization to the von Neumann cumulative hierarchy V_alpha: *)
(*   - def_domain_restriction:                                                  *)
(*       Restrict(F, A) = { z : Class | (z in F) /\ (pr1(z) in A) }           *)
(*   - def_transfinite_approximation:                                           *)
(*       TransfiniteApprox(G, g) <->                                          *)
(*         (g function) /\ (Dom(g) in On) /\                                  *)
(*         forall B X, ((B in Dom(g)) /\ (X = Restrict(g, B))) ->             *)
(*                     (valOf(g, B) = valOf(G, X))                            *)
(*   - def_transfinite_recursion_graph:                                          *)
(*       TransfiniteRec(G) = U { g : Class | TransfiniteApprox(G, g) }        *)
(*   - def_von_neumann_step_generator:                                            *)
(*       VonNeumannStepG(f) =                                                 *)
(*         U { Y : Class | exists B, (B in Dom(f)) /\ (Y = Pow(valOf(f, B))) }*)
(*   - thm_transfinite_approx_coherence (Step 1):                                *)
(*       Genuine EpsIndAx transfinite epsilon-induction proof that any two    *)
(*       G-approximations g, h agree on all A in Dom(g) n Dom(h)              *)
(*   - thm_transfinite_recursion_equation (Steps 2 & 3):                         *)
(*       Approximation sethood, union inclusion, and global recursion         *)
(*       equation F(A) = G(Restrict(F, A)) for A in On                        *)
(*   - thm_transfinite_recursion_uniqueness (Step 4):                            *)
(*       Genuine EpsIndAx transfinite epsilon-induction proof of uniqueness   *)
(*       on On from extensional restriction coherence                         *)
(*   - thm_von_neumann_hierarchy_by_transfinite_recursion:                          *)
(*       Base stage G_V(f) = 0 when Dom(f) = 0 and genuine unfolding of       *)
(*       VonNeumannStepG(f) = U_{B in A} Pow(V_B) via powerclass congruence   *)
(* ========================================================================== *)

(* Selecting all payloads marked with s works for any input class L. *)
local
  open GlobVar
  fun tagged_projection (s, l) = EInject (CHSymClass "pr" [s, l])

  fun coordinate name head tag =
    KernelDefinitions.new_class_definition {
      name = name, params = [LVariable_id vL], extra_bound = [],
      lhs = fn [l] => head l | _ => raise (excErr (name ^ ": params")),
      rhs = fn [l] => (fn [] => tagged_projection (tag, l)
                         | _ => raise (excErr (name ^ ": bound")))
             | _ => raise (excErr (name ^ ": params"))
    }
in
  val def_tagged_projection_cert =
    KernelDefinitions.new_class_definition {
      name = "def_tagged_projection",
      params = [LVariable_id vs, LVariable_id vL], extra_bound = [LVariable_id vx],
      lhs = fn [s, l] => tagged_projection (s, l)
             | _ => raise (excErr "def_tagged_projection: params"),
      rhs = fn [s, l] => (fn [LVariable_id x] =>
               EInject (HC (CpKappa (ClassBound x (In (tagged_element (EVar x, s)) l))))
               | _ => raise (excErr "def_tagged_projection: bound"))
             | _ => raise (excErr "def_tagged_projection: params")
    };
  val def_pr1_cert = coordinate "def_first_projection" CPr1 (set_numeral 1);
  val def_pr2_cert = coordinate "def_second_projection" CPr2 (set_numeral 2);
end;

fun tagged_projection_def_entry_fm () = KernelDefinitions.def_formula def_tagged_projection_cert;
fun first_projection_def_entry_fm () = KernelDefinitions.def_formula def_pr1_cert;
fun second_projection_def_entry_fm () = KernelDefinitions.def_formula def_pr2_cert;

fun eRestrict (F_t: Class.Expression, A_t: Class.Expression) : Class.Expression =
  EInject (HC (CpSymbol (
    "Restrict",
    false,
    [EInject (HLO (VClass F_t)), EInject (HLO (VClass A_t))]
  )));

fun ePr1 (z_t: Class.Expression) : Class.Expression =
  EInject (HC (CpSymbol ("pr1", false, [EInject (HLO (VClass z_t))])));

val def_domain_restriction_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
    open ThmWithPrf
  in
    KernelDefinitions.new_class_definition {
      name = "def_domain_restriction",
      params = [LVariable_id vF, LVariable_id vA],
      extra_bound = [LVariable_id vz],
      lhs = fn [F_op, A_dom] => eRestrict (F_op, A_dom)
             | _ => raise (excErr "def_domain_restriction: arity mismatch"),
      rhs = fn [F_op, A_dom] => (fn [LVariable_id z] =>
        let
          val ez = EVar z
        in
          EInject (HC (CpKappa (ClassBound z (And (In ez F_op) (In (ePr1 ez) A_dom)))))
        end
       | _ => raise (excErr "def_domain_restriction: extra_bound mismatch"))
       | _ => raise (excErr "def_domain_restriction: params mismatch")
    }
  end;

(* [WHY] Operator 2026-12-10: the recursion law "F(B) = G(Restrict(F, B)) for every B in A"
   is defined once here before def_transfinite_approximation so TransfiniteApprox(G, g),
   RecSolution(G, F), thm_transfinite_recursion_uniqueness and lem_recursion_values_unique
   all share it (one change in one place, AGENTS.md principle 7). *)
fun fmRecursionLaw (F_t: Class.Expression, G_t: Class.Expression, A_t: Class.Expression) : Truth.Expression =
  EInject (HP (TpSymbol (
    "RecursionLaw",
    false,
    [EInject (HLO (VClass F_t)), EInject (HLO (VClass G_t)), EInject (HLO (VClass A_t))]
  )));

val def_recursion_law_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
    open ThmWithPrf
  in
    KernelDefinitions.new_pred_definition {
      name = "def_recursion_law",
      params = [LVariable_id vF, LVariable_id vG, LVariable_id vA],
      extra_bound = [LVariable_id vB, LVariable_id vX],
      lhs = fn [F_fn, G_op, A_dom] => fmRecursionLaw (F_fn, G_op, A_dom)
             | _ => raise (excErr "def_recursion_law: arity mismatch"),
      rhs = fn [F_fn, G_op, A_dom] => (fn [LVariable_id B, LVariable_id X] =>
        let
          val eB = EVar B
          val eX = EVar X
        in
          Fora (TyVariable_id (B, TClass))
            (Fora (TyVariable_id (X, TClass))
              (Impl
                (And (In eB A_dom) (Eq eX (eRestrict (F_fn, eB))))
                (Eq (EInject (CHValOf (F_fn, eB)))
                    (EInject (CHValOf (G_op, eX))))))
        end
       | _ => raise (excErr "def_recursion_law: extra_bound mismatch"))
       | _ => raise (excErr "def_recursion_law: params mismatch")
    }
  end;

val _ = EqSubst.register_abbreviation def_recursion_law_cert;

fun fmTransfiniteApprox (G_t: Class.Expression, g_t: Class.Expression) : Truth.Expression =
  EInject (HP (TpSymbol (
    "TransfiniteApprox",
    false,
    [EInject (HLO (VClass G_t)), EInject (HLO (VClass g_t))]
  )));

val def_transfinite_approx_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
    open ThmWithPrf
  in
    KernelDefinitions.new_pred_definition {
      name = "def_transfinite_approximation",
      params = [LVariable_id vG, LVariable_id vg],
      extra_bound = [],
      lhs = fn [G_op, g_fn] => fmTransfiniteApprox (G_op, g_fn)
             | _ => raise (excErr "def_transfinite_approximation: arity mismatch"),
      rhs = fn [G_op, g_fn] => (fn [] =>
        let
          val eDomg = EInject (CHDom g_fn)
        in
          And (EInject (HPFunc g_fn))
              (And (In eDomg (EInject CHOn)) (fmRecursionLaw (g_fn, G_op, eDomg)))
        end
       | _ => raise (excErr "def_transfinite_approximation: extra_bound mismatch"))
       | _ => raise (excErr "def_transfinite_approximation: params mismatch")
    }
  end;

val _ = EqSubst.expand_on_unfold def_transfinite_approx_cert;

(* [WHY] Operator 2026-12-10: "f and g agree on A", forall x. x in A -> f(x) = g(x), and
   "f is fibrewise in B on A", forall x. x in A -> f(x) in B(x), are defined once here. *)
fun fmFamEqOver (f_t: Class.Expression, g_t: Class.Expression, A_t: Class.Expression) : Truth.Expression =
  EInject (HP (TpSymbol (
    "FamEqOver",
    false,
    [EInject (HLO (VClass f_t)), EInject (HLO (VClass g_t)), EInject (HLO (VClass A_t))]
  )));

val def_family_equality_over_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_pred_definition {
      name = "def_family_equality_over",
      params = [LVariable_id vF, LVariable_id vG, LVariable_id vA],
      extra_bound = [LVariable_id vx],
      lhs = fn [f, g, A] => fmFamEqOver (f, g, A)
             | _ => raise (excErr "def_family_equality_over: arity mismatch"),
      rhs = fn [f, g, A] => (fn [LVariable_id x] =>
          Fora (TyVariable_id (x, TClass))
            (Impl (In (EVar x) A)
                  (Eq (EInject (CHValOf (f, EVar x))) (EInject (CHValOf (g, EVar x)))))
       | _ => raise (excErr "def_family_equality_over: extra_bound mismatch"))
       | _ => raise (excErr "def_family_equality_over: params mismatch")
    }
  end;

fun family_equality_over_def_entry_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_family_equality_over_cert;

fun fold_fam_eq_over (fm: Truth.Expression) : Truth.Expression option =
  case fm of
      EInject (HP (TpFora (Fm_TyBound_id (TyBound_id (TyVariable_id (v, ty), body))))) =>
        (case body of
             EInject (HP (TpImpl (EInject (HP (TpIn (EVar v1, A))), eq_fm))) =>
               (case eqParts eq_fm of
                    SOME (EInject (HC (CpSymbol ("ValOf", _, [EInject (HLO (VClass f)), EInject (HLO (VClass (EVar v2)))]))),
                          EInject (HC (CpSymbol ("ValOf", _, [EInject (HLO (VClass g)), EInject (HLO (VClass (EVar v3)))])))) =>
                      let
                        val bad = ref false
                        fun look w = (if w = v then bad := true else (); w)
                        val _ = List.app (fn t => ignore (EqSubst.map_classes_class
                                  (fn EVar w => (ignore (look w); NONE) | _ => NONE) t)) [f, g, A]
                      in
                        if ty = TClass andalso v1 = v andalso v2 = v andalso v3 = v andalso not (!bad)
                        then SOME (fmFamEqOver (f, g, A)) else NONE
                      end
                  | _ => NONE)
           | _ => NONE)
    | _ => NONE;

fun fmFamInOver (f_t: Class.Expression, B_t: Class.Expression, A_t: Class.Expression) : Truth.Expression =
  EInject (HP (TpSymbol (
    "FamInOver",
    false,
    [EInject (HLO (VClass f_t)), EInject (HLO (VClass B_t)), EInject (HLO (VClass A_t))]
  )));

val def_family_membership_over_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_pred_definition {
      name = "def_family_membership_over",
      params = [LVariable_id vF, LVariable_id vG, LVariable_id vA],
      extra_bound = [LVariable_id vx],
      lhs = fn [f, B, A] => fmFamInOver (f, B, A)
             | _ => raise (excErr "def_family_membership_over: arity mismatch"),
      rhs = fn [f, B, A] => (fn [LVariable_id x] =>
          Fora (TyVariable_id (x, TClass))
            (Impl (In (EVar x) A)
                  (In (EInject (CHValOf (f, EVar x))) (EInject (CHValOf (B, EVar x)))))
       | _ => raise (excErr "def_family_membership_over: extra_bound mismatch"))
       | _ => raise (excErr "def_family_membership_over: params mismatch")
    }
  end;

fun family_membership_over_def_entry_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_family_membership_over_cert;

(* The unqualified predicates use the domain of the second family. *)
fun fmFamEq (f, g) =
  EInject (HP (TpSymbol ("FamEq", false, [EInject (HLO (VClass f)), EInject (HLO (VClass g))])));

fun fmFamIn (f, g) =
  EInject (HP (TpSymbol ("FamIn", false, [EInject (HLO (VClass f)), EInject (HLO (VClass g))])));

local
  fun on_second_domain name head over =
    KernelDefinitions.new_pred_definition {
      name = name, params = [LVariable_id GlobVar.vF, LVariable_id GlobVar.vG], extra_bound = [],
      lhs = fn [f,g] => head (f,g) | _ => raise (excErr (name ^ ": params")),
      rhs = fn [f,g] => (fn [] => over (f,g,CDom g) | _ => raise (excErr (name ^ ": bound")))
             | _ => raise (excErr (name ^ ": params"))
    }
in
  val def_family_equality_cert = on_second_domain "def_family_equality" fmFamEq fmFamEqOver;
  val def_family_membership_cert = on_second_domain "def_family_membership" fmFamIn fmFamInOver;
end;

fun family_equality_def_entry_fm () = KernelDefinitions.def_formula def_family_equality_cert;
fun family_membership_def_entry_fm () = KernelDefinitions.def_formula def_family_membership_cert;

(* [WHY] Operator 2026-12-10: GraphAgree(g, h) <-> forall z. g(pr1(z)) = h(pr1(z)) -> (z in g <-> z in h),
   repeated in thm_transfinite_approx_coherence, thm_transfinite_recursion_uniqueness and
   thm_class_function_agreement. *)
fun fmGraphAgree (g_t: Class.Expression, h_t: Class.Expression) : Truth.Expression =
  EInject (HP (TpSymbol (
    "GraphAgree",
    false,
    [EInject (HLO (VClass g_t)), EInject (HLO (VClass h_t))]
  )));

val def_graph_agreement_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_pred_definition {
      name = "def_graph_agreement",
      params = [LVariable_id vG, LVariable_id vH],
      extra_bound = [LVariable_id vz],
      lhs = fn [g, h] => fmGraphAgree (g, h)
             | _ => raise (excErr "def_graph_agreement: arity mismatch"),
      rhs = fn [g, h] => (fn [LVariable_id z] =>
          Fora (TyVariable_id (z, TClass))
            (Impl (Eq (EInject (CHValOf (g, ePr1 (EVar z))))
                      (EInject (CHValOf (h, ePr1 (EVar z)))))
                  (EInject (HP (TpIff (In (EVar z) g, In (EVar z) h)))))
       | _ => raise (excErr "def_graph_agreement: extra_bound mismatch"))
       | _ => raise (excErr "def_graph_agreement: params mismatch")
    }
  end;

fun graph_agreement_def_entry_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_graph_agreement_cert;

fun fold_graph_agree (fm: Truth.Expression) : Truth.Expression option =
  case fm of
      EInject (HP (TpFora (Fm_TyBound_id (TyBound_id (TyVariable_id (v, ty),
        EInject (HP (TpImpl (eq_fm,
          EInject (HP (TpIff (EInject (HP (TpIn (EVar v1, g))),
                              EInject (HP (TpIn (EVar v2, h)))))))))))))) =>
        (case eqParts eq_fm of
             SOME (EInject (HC (CpSymbol ("ValOf", _, [EInject (HLO (VClass g')),
                     EInject (HLO (VClass (EInject (HC (CpSymbol ("pr1", _, [EInject (HLO (VClass (EVar v3)))]))))))]))),
                   EInject (HC (CpSymbol ("ValOf", _, [EInject (HLO (VClass h')),
                     EInject (HLO (VClass (EInject (HC (CpSymbol ("pr1", _, [EInject (HLO (VClass (EVar v4)))]))))))])))) =>
               let
                 val bad = ref false
                 fun look w = (if w = v then bad := true else (); w)
                 val _ = List.app (fn t => ignore (EqSubst.map_classes_class
                           (fn EVar w => (ignore (look w); NONE) | _ => NONE) t)) [g, h]
               in
                 if ty = TClass andalso g = g' andalso h = h'
                    andalso v1 = v andalso v2 = v andalso v3 = v andalso v4 = v andalso not (!bad)
                 then SOME (fmGraphAgree (g, h)) else NONE
               end
           | _ => NONE)
    | _ => NONE;

(* [WHY] Operator 2026-12-10: RecSolution(G, F) <-> ((F class-function /\ Dom(F) = On) /\ RecursionLaw(F, G, On)),
   the class-level global solution predicate on On paired with ApproxOn(G, f, A) on set ordinals. *)
fun fmRecSolution (G_t: Class.Expression, F_t: Class.Expression) : Truth.Expression =
  EInject (HP (TpSymbol (
    "RecSolution",
    false,
    [EInject (HLO (VClass G_t)), EInject (HLO (VClass F_t))]
  )));

val def_recursion_solution_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_pred_definition {
      name = "def_recursion_solution",
      params = [LVariable_id vG, LVariable_id vF],
      extra_bound = [],
      lhs = fn [G, F] => fmRecSolution (G, F)
             | _ => raise (excErr "def_recursion_solution: arity mismatch"),
      rhs = fn [G, F] => (fn [] =>
          And (And (EInject (HPClassFunc F)) (Eq (EInject (CHDom F)) (EInject CHOn)))
              (fmRecursionLaw (F, G, EInject CHOn))
       | _ => raise (excErr "def_recursion_solution: extra_bound mismatch"))
       | _ => raise (excErr "def_recursion_solution: params mismatch")
    }
  end;

fun recursion_solution_def_entry_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_recursion_solution_cert;

(* [WHY] Operator 2026-12-10: "TransfiniteApprox(G, f) /\ Dom(f) = A" was written out three times
   in thm_limit_recursion_approximation and twice in lem_recursion_approximation_glue (and once in thm_ordinal_recursion_approximation). ApproxOn(G, f, A)
   reads "f is a G-approximation with domain A"; types/limit_recursion_approximation.ML builds
   its stages with it. *)
fun fmApproxOn (G_t: Class.Expression, f_t: Class.Expression, A_t: Class.Expression) : Truth.Expression =
  EInject (HP (TpSymbol (
    "ApproxOn",
    false,
    [EInject (HLO (VClass G_t)), EInject (HLO (VClass f_t)), EInject (HLO (VClass A_t))]
  )));

val def_approximation_on_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
    open ThmWithPrf
  in
    KernelDefinitions.new_pred_definition {
      name = "def_approximation_on",
      params = [LVariable_id vG, LVariable_id vf, LVariable_id vA],
      extra_bound = [],
      lhs = fn [G_op, f_fn, A_dom] => fmApproxOn (G_op, f_fn, A_dom)
             | _ => raise (excErr "def_approximation_on: arity mismatch"),
      rhs = fn [G_op, f_fn, A_dom] => (fn [] =>
          And (fmTransfiniteApprox (G_op, f_fn)) (Eq (EInject (CHDom f_fn)) A_dom)
       | _ => raise (excErr "def_approximation_on: extra_bound mismatch"))
       | _ => raise (excErr "def_approximation_on: params mismatch")
    }
  end;

fun eTransfiniteRec (G_t: Class.Expression) : Class.Expression =
  EInject (HC (CpSymbol (
    "TransfiniteRec",
    false,
    [EInject (HLO (VClass G_t))]
  )));

val def_transfinite_rec_graph_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
    open ThmWithPrf
  in
    KernelDefinitions.new_class_definition {
      name = "def_transfinite_recursion_graph",
      params = [LVariable_id vG],
      extra_bound = [LVariable_id vg],
      lhs = fn [G_op] => eTransfiniteRec G_op
             | _ => raise (excErr "def_transfinite_recursion_graph: arity mismatch"),
      rhs = fn [G_op] => (fn [LVariable_id g] =>
        EInject (CHUnion (
          EInject (HC (CpKappa (ClassBound g (fmTransfiniteApprox (G_op, EVar g)))))
        ))
       | _ => raise (excErr "def_transfinite_recursion_graph: extra_bound mismatch"))
       | _ => raise (excErr "def_transfinite_recursion_graph: params mismatch")
    }
  end;

fun eVonNeumannStepG (f_t: Class.Expression) : Class.Expression =
  EInject (HC (CpSymbol (
    "VonNeumannStepG",
    false,
    [EInject (HLO (VClass f_t))]
  )));

val def_von_neumann_step_g_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
    open ThmWithPrf
  in
    KernelDefinitions.new_class_definition {
      name = "def_von_neumann_step_generator",
      params = [LVariable_id vF],
      extra_bound = [LVariable_id vy, LVariable_id vb],
      lhs = fn [f_fn] => eVonNeumannStepG f_fn
             | _ => raise (excErr "def_von_neumann_step_generator: arity mismatch"),
      rhs = fn [f_fn] => (fn [LVariable_id Y, LVariable_id B] =>
        let
          val eY = EVar Y
          val eB = EVar B
          val eDomf = EInject (CHDom f_fn)
          val ePowVal = EInject (CHPower (EInject (CHValOf (f_fn, eB))))
        in
          EInject (CHUnion (
            EInject (HC (CpKappa (ClassBound Y (Exis (TyVariable_id (B, TClass))
                (And (In eB eDomf) (Eq eY ePowVal))))))
          ))
        end
       | _ => raise (excErr "def_von_neumann_step_generator: extra_bound mismatch"))
       | _ => raise (excErr "def_von_neumann_step_generator: params mismatch")
    }
  end;

val (
  def_domain_restriction_instance,
  def_transfinite_approx_instance,
  def_transfinite_rec_graph_instance,
  def_von_neumann_step_g_instance,
  thm_in_restrict_iff,
  thm_restrict_subclass,
  thm_restrict_mono,
  thm_restrict_inter_eq,
  thm_approx_is_set,
  thm_in_approx_class_iff,
  thm_approx_sub_transfinite_rec,
  thm_restrict_agree_from_sub,
  thm_power_cong,
  thm_restrict_eq_from_below,
  thm_von_neumann_step_g_on_stage,
  thm_transfinite_approx_coherence_step,
  thm_transfinite_approx_coherence,
  thm_transfinite_recursion_equation,
  thm_transfinite_recursion_uniqueness_step,
  thm_transfinite_recursion_uniqueness,
  thm_von_neumann_step_g_empty,
  thm_von_neumann_hierarchy_by_recursion
) =
  let
    open GlobVar
    open ThmWithPrf
    val lvx = LVariable_id vx
    val lvy = LVariable_id vy
    val lvz = LVariable_id vz
    val lvw = LVariable_id vw
    val lva = LVariable_id va
    val lvc = LVariable_id vc
    val lvf = LVariable_id vf
    val lvg = LVariable_id vg
    val lvA = LVariable_id vA
    val lvB = LVariable_id vB
    val lvC = LVariable_id vC
    val lvF = LVariable_id vF
    val lvG = LVariable_id vG
    val lvP = LVariable_id vP
    val lvQ = LVariable_id vQ
    val lvU = LVariable_id vU
    val lvV = LVariable_id vV
    val lvX = LVariable_id vX
    val lvY = LVariable_id vY
    val lvZ = LVariable_id vZ

    fun lo_class c = EInject (HLO (VClass c))
    fun ctx1 f = Ctx_EQuote (XCtx_of_formulas [f])
    fun def_to_elim (th_iff: Thm) : Thm -> Thm =
      impl_to_infer (iff_elim_right_I th_iff)
    fun iff_intro_ctx (c: Ctx.Expression) (A: Truth.Expression) (B: Truth.Expression) (th_ab: Thm) (th_ba: Thm) : Thm =
      impl_to_infer (Weak c (iff_elim1 A B)) (AndR th_ab th_ba)
    fun close_forall (v: Variable) (th_in_ctx: Thm) : Thm =
      let
        val th_impl = ImplR th_in_ctx
        val fm_impl =
          case Thm.Stmt_Expression th_impl of
            EInject (HA (ApStmt (_, _, f))) => Fm_Unquote f
          | _ => raise Fail "close_forall: unexpected statement shape"
      in
        ForaR (Fm_EQuote fm_impl) v v TClass th_impl
      end
    fun close_forall_direct (v: Variable) (th_body: Thm) : Thm =
      let
        val fm_body =
          case Thm.Stmt_Expression th_body of
            EInject (HA (ApStmt (_, _, f))) => Fm_Unquote f
          | _ => raise Fail "close_forall_direct: unexpected statement shape"
      in
        ForaR (Fm_EQuote fm_body) v v TClass th_body
      end
    fun in_to_set (t: Class.Expression) (w: Class.Expression) (th_t_in_w: Thm) : Thm =
      let
        val c = ctx_of th_t_in_w
        val th_imp = Weak c (inst (lo_class w) (inst (lo_class t) thm_in_imp_set))
      in
        MP th_t_in_w th_imp
      end
    val eSets = EInject (CHSets)
    val eOn = EInject (CHOn)
    val b_top_v = (ClassBound va Top)
    val kappa_top_v = CKappa (b_top_v)
    val th_univ_def_v = Thm.UnivClassDef lva
    val th_lis_univ_v =
      inst (lo_class kappa_top_v)
        (inst (lo_class eSets) (LeftInSoundAx lvX lvY lvz))
    val th_fa_z_in_V_iff_k = MP th_univ_def_v th_lis_univ_v
    val th_a_in_V_iff_k = inst (lo_class cta) th_fa_z_in_V_iff_k
    val th_a_in_k_top_iff = ComprAx b_top_v
    val fm_a_set_v = Set cta
    val c_a_set_v = ctx1 fm_a_set_v
    val th_a_set_to_in_V =
      def_to_intro
        (Weak c_a_set_v th_a_in_V_iff_k)
        (def_to_intro
          (Weak c_a_set_v th_a_in_k_top_iff)
          (AndR (Ident Fau fm_a_set_v) (A13 c_a_set_v)))
    val th_fa_set_to_in_V = close_forall va th_a_set_to_in_V
    fun set_to_in_V (t: Class.Expression) (th_t_set: Thm) : Thm =
      MP th_t_set (Weak (ctx_of th_t_set) (inst (lo_class t) th_fa_set_to_in_V))

    (* 0. Definition theorems *)
    val th_def_restr = Thm.KernelDef def_domain_restriction_cert [lvF, lvA, lvz]
    val th_def_restr_XY = Thm.KernelDef def_domain_restriction_cert [lvX, lvY, lvz]
    val th_def_approx = EqSubst.expanded_cached def_transfinite_approx_cert [lvG, lvg]
    val th_def_trec = Thm.KernelDef def_transfinite_rec_graph_cert [lvG, lvg]
    val th_def_vn_g = Thm.KernelDef def_von_neumann_step_g_cert [lvf, lvy, lvb]

    (* 1. Restriction membership characterization:
          forall X Y z, (z in Restrict(X, Y)) <-> ((z in X) /\ (pr1(z) in Y)) *)
    fun restrict_iff_for (F_t: Class.Expression) (A_t: Class.Expression) : Thm =
      let
        val eR = eRestrict (F_t, A_t)
        val fm_body = And (In ctz F_t) (In (ePr1 ctz) A_t)
        val b_r = (ClassBound vz fm_body)
        val kappa_r = CKappa (b_r)
        val th_r_def = inst (lo_class A_t) (inst (lo_class F_t) th_def_restr_XY)
        val th_lis =
          inst (lo_class kappa_r) (inst (lo_class eR) (LeftInSoundAx lvU lvV lvx))
        val th_z_in_r_iff_k = inst (lo_class ctz) (MP th_r_def th_lis)
        val th_z_in_k_iff = ComprAx b_r

        val fm_lhs = In ctz eR
        val c_lhs = ctx1 fm_lhs
        val c_rhs = ctx1 fm_body

        val s1 = def_to_elim (Weak c_lhs th_z_in_r_iff_k) (Ident Fau fm_lhs)
        val s2 = def_to_elim (Weak c_lhs th_z_in_k_iff) s1
        val th_lhs_to_rhs = and_elim2_I s2

        val th_rhs_id = Ident Fau fm_body
        val th_z_in_F = and_elim1_I th_rhs_id
        val th_z_set = in_to_set ctz F_t th_z_in_F
        val r1 = def_to_intro (Weak c_rhs th_z_in_k_iff) (AndR th_z_set th_rhs_id)
        val th_rhs_to_lhs = def_to_intro (Weak c_rhs th_z_in_r_iff_k) r1
      in
        iff_intro_ctx ectx fm_lhs fm_body (ImplR th_lhs_to_rhs) (ImplR th_rhs_to_lhs)
      end

    val th_in_restrict_iff =
      close_forall_direct vP
        (close_forall_direct vQ
          (close_forall_direct vz (restrict_iff_for ctP ctQ)))

    (* 2. Restriction is a subclass:
          forall F A, Restrict(F, A) c= F *)
    val eR_FA = eRestrict (ctF, ctA)
    val fm_z_in_RFA = In ctz eR_FA
    val c_z_RFA = ctx1 fm_z_in_RFA
    val th_z_RFA_unf =
      def_to_elim
        (Weak c_z_RFA
          (inst (lo_class ctz) (inst (lo_class ctA) (inst (lo_class ctF) th_in_restrict_iff))))
        (Ident Fau fm_z_in_RFA)
    val th_z_in_F_from_RFA = and_elim1_I th_z_RFA_unf
    val th_restr_sub_F =
      def_to_intro
        (inst (lo_class ctF) (inst (lo_class eR_FA) (Thm.SubDef lvX lvY lvz)))
        (close_forall vz th_z_in_F_from_RFA)
    val th_restrict_subclass =
      close_forall_direct vF (close_forall_direct vA th_restr_sub_F)

    (* 3. Restriction monotonicity in the domain:
          forall F A B, (A c= B) -> (Restrict(F, A) c= Restrict(F, B)) *)
    val eR_FB = eRestrict (ctF, ctB)
    val fm_A_sub_B = Sub ctA ctB
    val c_AsubB = ctx1 fm_A_sub_B
    val c_zRFA_AsubB = Ctx_EQuote (XCtx_of_formulas [fm_z_in_RFA, fm_A_sub_B])
    val th_zm_in_RFA = InCtx c_AsubB (Ident Fau fm_z_in_RFA)
    val th_zm_AsubB = Weak (ctx1 fm_z_in_RFA) (Ident Fau fm_A_sub_B)
    val th_zm_unf =
      def_to_elim
        (Weak c_zRFA_AsubB
          (inst (lo_class ctz) (inst (lo_class ctA) (inst (lo_class ctF) th_in_restrict_iff))))
        th_zm_in_RFA
    val th_zm_z_in_F = and_elim1_I th_zm_unf
    val th_zm_pr1_in_A = and_elim2_I th_zm_unf
    val th_zm_AsubB_unf =
      def_to_elim
        (Weak c_zRFA_AsubB (inst (lo_class ctB) (inst (lo_class ctA) (Thm.SubDef lvX lvY lva))))
        th_zm_AsubB
    val th_zm_pr1_in_B = MP th_zm_pr1_in_A (inst (lo_class (ePr1 ctz)) th_zm_AsubB_unf)
    val th_zm_in_RFB =
      def_to_intro
        (Weak c_zRFA_AsubB
          (inst (lo_class ctz) (inst (lo_class ctB) (inst (lo_class ctF) th_in_restrict_iff))))
        (AndR th_zm_z_in_F th_zm_pr1_in_B)
    val th_AsubB_RFA_sub_RFB =
      def_to_intro
        (Weak c_AsubB (inst (lo_class eR_FB) (inst (lo_class eR_FA) (Thm.SubDef lvX lvY lvz))))
        (close_forall vz th_zm_in_RFB)
    val th_restrict_mono =
      close_forall_direct vF
        (close_forall_direct vA (close_forall vB th_AsubB_RFA_sub_RFB))

    (* 4. Iterated restriction law:
          forall F A B, Restrict(Restrict(F, A), B) = Restrict(F, A n B) *)
    val eR_RFA_B = eRestrict (eR_FA, ctB)
    val eAnB = EInject (CHBinInter (ctA, ctB))
    val eR_F_AnB = eRestrict (ctF, eAnB)

    (* Direction 1: z in Restrict(Restrict(F, A), B) -> z in Restrict(F, A n B) *)
    val fm_z_in_RR = In ctz eR_RFA_B
    val c_zRR = ctx1 fm_z_in_RR
    val th_zrr_unf1 =
      def_to_elim
        (Weak c_zRR
          (inst (lo_class ctz) (inst (lo_class ctB) (inst (lo_class eR_FA) th_in_restrict_iff))))
        (Ident Fau fm_z_in_RR)
    val th_zrr_in_RFA = and_elim1_I th_zrr_unf1
    val th_zrr_pr1_in_B = and_elim2_I th_zrr_unf1
    val th_zrr_unf2 =
      def_to_elim
        (Weak c_zRR
          (inst (lo_class ctz) (inst (lo_class ctA) (inst (lo_class ctF) th_in_restrict_iff))))
        th_zrr_in_RFA
    val th_zrr_in_F = and_elim1_I th_zrr_unf2
    val th_zrr_pr1_in_A = and_elim2_I th_zrr_unf2
    val th_zrr_pr1_in_AnB =
      def_to_intro
        (Weak c_zRR
          (inst (lo_class (ePr1 ctz)) (inst (lo_class ctB) (inst (lo_class ctA) thm_in_bininter_iff))))
        (AndR th_zrr_pr1_in_A th_zrr_pr1_in_B)
    val th_zrr_in_RFAnB =
      def_to_intro
        (Weak c_zRR
          (inst (lo_class ctz) (inst (lo_class eAnB) (inst (lo_class ctF) th_in_restrict_iff))))
        (AndR th_zrr_in_F th_zrr_pr1_in_AnB)
    val th_RR_sub_RFAnB =
      def_to_intro
        (inst (lo_class eR_F_AnB) (inst (lo_class eR_RFA_B) (Thm.SubDef lvX lvY lvz)))
        (close_forall vz th_zrr_in_RFAnB)

    (* Direction 2: z in Restrict(F, A n B) -> z in Restrict(Restrict(F, A), B) *)
    val fm_z_in_RFAnB = In ctz eR_F_AnB
    val c_zRFAnB = ctx1 fm_z_in_RFAnB
    val th_zra_unf1 =
      def_to_elim
        (Weak c_zRFAnB
          (inst (lo_class ctz) (inst (lo_class eAnB) (inst (lo_class ctF) th_in_restrict_iff))))
        (Ident Fau fm_z_in_RFAnB)
    val th_zra_in_F = and_elim1_I th_zra_unf1
    val th_zra_pr1_in_AnB = and_elim2_I th_zra_unf1
    val th_zra_pr1_AB =
      def_to_elim
        (Weak c_zRFAnB
          (inst (lo_class (ePr1 ctz)) (inst (lo_class ctB) (inst (lo_class ctA) thm_in_bininter_iff))))
        th_zra_pr1_in_AnB
    val th_zra_pr1_in_A = and_elim1_I th_zra_pr1_AB
    val th_zra_pr1_in_B = and_elim2_I th_zra_pr1_AB
    val th_zra_in_RFA =
      def_to_intro
        (Weak c_zRFAnB
          (inst (lo_class ctz) (inst (lo_class ctA) (inst (lo_class ctF) th_in_restrict_iff))))
        (AndR th_zra_in_F th_zra_pr1_in_A)
    val th_zra_in_RR =
      def_to_intro
        (Weak c_zRFAnB
          (inst (lo_class ctz) (inst (lo_class ctB) (inst (lo_class eR_FA) th_in_restrict_iff))))
        (AndR th_zra_in_RFA th_zra_pr1_in_B)
    val th_RFAnB_sub_RR =
      def_to_intro
        (inst (lo_class eR_RFA_B) (inst (lo_class eR_F_AnB) (Thm.SubDef lvX lvY lvz)))
        (close_forall vz th_zra_in_RR)

    val th_RR_eq_RFAnB =
      def_to_intro
        (inst (lo_class eR_F_AnB) (inst (lo_class eR_RFA_B) (Thm.EqDef lvX lvY)))
        (AndR th_RR_sub_RFAnB th_RFAnB_sub_RR)
    val th_restrict_inter_eq =
      close_forall_direct vF
        (close_forall_direct vA (close_forall_direct vB th_RR_eq_RFAnB))

    (* 4b. Step 2 / Step 3 Concrete Approximation Class & Union Inclusion Lemmas:
           - thm_approx_is_set:
               forall G g, TransfiniteApprox(G, g) -> (g set)
           - thm_in_approx_class_iff:
               forall G g, (g in { h : Class | TransfiniteApprox(G, h) }) <-> TransfiniteApprox(G, g)
           - thm_approx_sub_transfinite_rec:
               forall G g, TransfiniteApprox(G, g) -> (g c= TransfiniteRec(G))
           - thm_restrict_agree_from_sub:
               forall F g B,
                 ((g c= F) /\ (forall z, (((z in F) /\ (pr1(z) in B)) -> (z in g)))) ->
                 (Restrict(F, B) = Restrict(g, B)) *)
    val th_def_func = Thm.KernelDef def_function_cert [lvf]
    val fm_ap_Gg = fmTransfiniteApprox (ctG, ctg)
    val c_ap_Gg = ctx1 fm_ap_Gg
    val th_ap_Gg_id = Ident Fau fm_ap_Gg
    val th_ap_Gg_unf =
      def_to_elim
        (Weak c_ap_Gg (inst (lo_class ctg) (inst (lo_class ctG) th_def_approx)))
        th_ap_Gg_id
    val th_g_is_func = and_elim1_I th_ap_Gg_unf
    val th_g_func_unf =
      def_to_elim
        (Weak c_ap_Gg (inst (lo_class ctg) th_def_func))
        th_g_is_func
    val th_g_is_set_from_ap = and_elim2_I th_g_func_unf
    val th_approx_is_set =
      close_forall_direct vG (close_forall vg th_g_is_set_from_ap)

    val b_approx_cls = (ClassBound vg (fmTransfiniteApprox (ctG, ctg)))
    val eApproxCls = CKappa (b_approx_cls)
    val fm_g_in_ApproxCls = In ctg eApproxCls
    val c_g_in_AC = ctx1 fm_g_in_ApproxCls
    val th_g_in_AC_iff = ComprAx b_approx_cls
    val th_g_in_AC_to_ap =
      and_elim2_I
        (def_to_elim (Weak c_g_in_AC th_g_in_AC_iff) (Ident Fau fm_g_in_ApproxCls))
    val th_ap_to_g_in_AC =
      def_to_intro
        (Weak c_ap_Gg th_g_in_AC_iff)
        (AndR th_g_is_set_from_ap th_ap_Gg_id)
    val th_in_approx_class_iff =
      close_forall_direct vG
        (close_forall_direct vg
          (iff_intro_ctx ectx fm_g_in_ApproxCls fm_ap_Gg
            (ImplR th_g_in_AC_to_ap) (ImplR th_ap_to_g_in_AC)))

    val eTRecG = eTransfiniteRec ctG
    val eUnionApproxCls = EInject (CHUnion eApproxCls)
    val th_trec_G = inst (lo_class ctG) th_def_trec
    val th_lis_trec =
      inst (lo_class eUnionApproxCls) (inst (lo_class eTRecG) (LeftInSoundAx lvX lvY lvz))
    val th_z_in_trec_iff_u =
      inst (lo_class ctz) (MP th_trec_G th_lis_trec)

    val fm_z_in_g = In ctz ctg
    val c_zg_ap = Ctx_EQuote (XCtx_of_formulas [fm_z_in_g, fm_ap_Gg])
    val th_zga_in_g = InCtx c_ap_Gg (Ident Fau fm_z_in_g)
    val th_zga_in_AC = Weak (ctx1 fm_z_in_g) th_ap_to_g_in_AC
    val fm_y_in_AC_and_zy = And (In cty eApproxCls) (In ctz cty)
    val th_zga_ex_y =
      ExisR (Fm_EQuote fm_y_in_AC_and_zy) (lo_class ctg) vy (AndR th_zga_in_AC th_zga_in_g)
    val th_zga_z_set = in_to_set ctz ctg th_zga_in_g
    val th_zga_in_u =
      def_to_intro
        (Weak c_zg_ap
          (inst (lo_class ctz) (inst (lo_class eApproxCls) thm_in_unary_union_iff)))
        (AndR th_zga_z_set th_zga_ex_y)
    val th_zga_in_trec =
      def_to_intro (Weak c_zg_ap th_z_in_trec_iff_u) th_zga_in_u
    val th_g_sub_trec_in_ctx =
      def_to_intro
        (Weak c_ap_Gg (inst (lo_class eTRecG) (inst (lo_class ctg) (Thm.SubDef lvX lvY lvz))))
        (close_forall vz th_zga_in_trec)
    val th_approx_sub_transfinite_rec =
      close_forall_direct vG (close_forall vg th_g_sub_trec_in_ctx)

    (* Concrete Step 3 Restriction Agreement from Subclass & Domain Coverage:
         forall F g B,
           ((g c= F) /\ (forall z, (((z in F) /\ (pr1(z) in B)) -> (z in g)))) ->
           (Restrict(F, B) = Restrict(g, B)) *)
    val eRFB_s3 = eRestrict (ctF, ctB)
    val eRgB_s3 = eRestrict (ctg, ctB)
    val fm_g_sub_F = Sub ctg ctF
    val fm_cov_B =
      Fora (TyVariable_id (vz, TClass))
        (Impl (And (In ctz ctF) (In (ePr1 ctz) ctB)) (In ctz ctg))
    val fm_s3_hyp = And fm_g_sub_F fm_cov_B
    val c_s3 = ctx1 fm_s3_hyp
    val th_s3_id = Ident Fau fm_s3_hyp
    val th_s3_g_sub_F = and_elim1_I th_s3_id
    val th_s3_cov = and_elim2_I th_s3_id

    (* RFB c= RgB *)
    val fm_z_in_RFB = In ctz eRFB_s3
    val c_zRFB_s3 = Ctx_EQuote (XCtx_of_formulas [fm_z_in_RFB, fm_s3_hyp])
    val th_zrf_in = InCtx c_s3 (Ident Fau fm_z_in_RFB)
    val th_zrf_unf =
      def_to_elim
        (Weak c_zRFB_s3
          (inst (lo_class ctz) (inst (lo_class ctB) (inst (lo_class ctF) th_in_restrict_iff))))
        th_zrf_in
    val th_zrf_pr1 = and_elim2_I th_zrf_unf
    val th_zrf_cov = Weak (ctx1 fm_z_in_RFB) th_s3_cov
    val th_zrf_in_g = MP th_zrf_unf (inst (lo_class ctz) th_zrf_cov)
    val th_zrf_in_RgB =
      def_to_intro
        (Weak c_zRFB_s3
          (inst (lo_class ctz) (inst (lo_class ctB) (inst (lo_class ctg) th_in_restrict_iff))))
        (AndR th_zrf_in_g th_zrf_pr1)
    val th_s3_RFB_sub_RgB =
      def_to_intro
        (Weak c_s3 (inst (lo_class eRgB_s3) (inst (lo_class eRFB_s3) (Thm.SubDef lvX lvY lvz))))
        (close_forall vz th_zrf_in_RgB)

    (* RgB c= RFB *)
    val fm_z_in_RgB = In ctz eRgB_s3
    val c_zRgB_s3 = Ctx_EQuote (XCtx_of_formulas [fm_z_in_RgB, fm_s3_hyp])
    val th_zrg_in = InCtx c_s3 (Ident Fau fm_z_in_RgB)
    val th_zrg_unf =
      def_to_elim
        (Weak c_zRgB_s3
          (inst (lo_class ctz) (inst (lo_class ctB) (inst (lo_class ctg) th_in_restrict_iff))))
        th_zrg_in
    val th_zrg_in_g = and_elim1_I th_zrg_unf
    val th_zrg_pr1 = and_elim2_I th_zrg_unf
    val th_zrg_gsubF_unf =
      def_to_elim
        (Weak c_zRgB_s3 (inst (lo_class ctF) (inst (lo_class ctg) (Thm.SubDef lvX lvY lva))))
        (Weak (ctx1 fm_z_in_RgB) th_s3_g_sub_F)
    val th_zrg_in_F = MP th_zrg_in_g (inst (lo_class ctz) th_zrg_gsubF_unf)
    val th_zrg_in_RFB =
      def_to_intro
        (Weak c_zRgB_s3
          (inst (lo_class ctz) (inst (lo_class ctB) (inst (lo_class ctF) th_in_restrict_iff))))
        (AndR th_zrg_in_F th_zrg_pr1)
    val th_s3_RgB_sub_RFB =
      def_to_intro
        (Weak c_s3 (inst (lo_class eRFB_s3) (inst (lo_class eRgB_s3) (Thm.SubDef lvX lvY lvz))))
        (close_forall vz th_zrg_in_RFB)

    val th_s3_RFB_eq_RgB =
      def_to_intro
        (Weak c_s3 (inst (lo_class eRgB_s3) (inst (lo_class eRFB_s3) (Thm.EqDef lvX lvY))))
        (AndR th_s3_RFB_sub_RgB th_s3_RgB_sub_RFB)
    val th_restrict_agree_from_sub =
      close_forall_direct vF
        (close_forall_direct vg (close_forall vB th_s3_RFB_eq_RgB))

    (* 4c. Powerclass Congruence:
           forall P Q, (P = Q) -> (Pow(P) = Pow(Q)) *)
    val ePowP = EInject (CHPower ctP)
    val ePowQ = EInject (CHPower ctQ)
    val fm_P_eq_Q = Eq ctP ctQ
    val c_PeqQ = ctx1 fm_P_eq_Q
    val th_PeqQ_id = Ident Fau fm_P_eq_Q
    val th_PeqQ_unf =
      def_to_elim
        (Weak c_PeqQ (inst (lo_class ctQ) (inst (lo_class ctP) (Thm.EqDef lvA lvB))))
        th_PeqQ_id
    val th_P_sub_Q = and_elim1_I th_PeqQ_unf
    val th_Q_sub_P = and_elim2_I th_PeqQ_unf

    (* Subclass transitivity helper: [a c= b, b c= c] |- a c= c *)
    fun sub_trans_in_ctx (fs_cur: Truth.Expression list)
                         (t1: Class.Expression)
                         (t2: Class.Expression)
                         (t3: Class.Expression)
                         (th_12: Thm)
                         (th_23: Thm) : Thm =
      let
        val c_cur = Ctx_EQuote (XCtx_of_formulas fs_cur)
        val fm_a_in_t1 = In cta t1
        val c_a = Ctx_EQuote (XCtx_of_formulas (fm_a_in_t1 :: fs_cur))
        val th_a_t1 = InCtx c_cur (Ident Fau fm_a_in_t1)
        val th_12_unf =
          def_to_elim
            (Weak c_a (inst (lo_class t2) (inst (lo_class t1) (Thm.SubDef lvX lvY lva))))
            (Weak (ctx1 fm_a_in_t1) th_12)
        val th_23_unf =
          def_to_elim
            (Weak c_a (inst (lo_class t3) (inst (lo_class t2) (Thm.SubDef lvX lvY lva))))
            (Weak (ctx1 fm_a_in_t1) th_23)
        val th_a_t2 = MP th_a_t1 (inst (lo_class cta) th_12_unf)
        val th_a_t3 = MP th_a_t2 (inst (lo_class cta) th_23_unf)
      in
        def_to_intro
          (Weak c_cur (inst (lo_class t3) (inst (lo_class t1) (Thm.SubDef lvX lvY lva))))
          (close_forall va th_a_t3)
      end

    (* Pow(P) c= Pow(Q) *)
    val fm_x_in_PowP = In ctx ePowP
    val c_xPowP = Ctx_EQuote (XCtx_of_formulas [fm_x_in_PowP, fm_P_eq_Q])
    val th_xpu_in = InCtx c_PeqQ (Ident Fau fm_x_in_PowP)
    val th_xpu_unf =
      def_to_elim
        (Weak c_xPowP (inst (lo_class ctx) (inst (lo_class ctP) thm_in_power_iff)))
        th_xpu_in
    val th_xpu_set = and_elim1_I th_xpu_unf
    val th_xpu_sub_P = and_elim2_I th_xpu_unf
    val th_xpu_sub_Q =
      sub_trans_in_ctx [fm_x_in_PowP, fm_P_eq_Q] ctx ctP ctQ
        th_xpu_sub_P (Weak (ctx1 fm_x_in_PowP) th_P_sub_Q)
    val th_xpu_in_PowQ =
      def_to_intro
        (Weak c_xPowP (inst (lo_class ctx) (inst (lo_class ctQ) thm_in_power_iff)))
        (AndR th_xpu_set th_xpu_sub_Q)
    val th_PowP_sub_PowQ =
      def_to_intro
        (Weak c_PeqQ (inst (lo_class ePowQ) (inst (lo_class ePowP) (Thm.SubDef lvX lvY lvx))))
        (close_forall vx th_xpu_in_PowQ)

    (* Pow(Q) c= Pow(P) *)
    val fm_x_in_PowQ = In ctx ePowQ
    val c_xPowQ = Ctx_EQuote (XCtx_of_formulas [fm_x_in_PowQ, fm_P_eq_Q])
    val th_xpv_in = InCtx c_PeqQ (Ident Fau fm_x_in_PowQ)
    val th_xpv_unf =
      def_to_elim
        (Weak c_xPowQ (inst (lo_class ctx) (inst (lo_class ctQ) thm_in_power_iff)))
        th_xpv_in
    val th_xpv_set = and_elim1_I th_xpv_unf
    val th_xpv_sub_Q = and_elim2_I th_xpv_unf
    val th_xpv_sub_P =
      sub_trans_in_ctx [fm_x_in_PowQ, fm_P_eq_Q] ctx ctQ ctP
        th_xpv_sub_Q (Weak (ctx1 fm_x_in_PowQ) th_Q_sub_P)
    val th_xpv_in_PowP =
      def_to_intro
        (Weak c_xPowQ (inst (lo_class ctx) (inst (lo_class ctP) thm_in_power_iff)))
        (AndR th_xpv_set th_xpv_sub_P)
    val th_PowQ_sub_PowP =
      def_to_intro
        (Weak c_PeqQ (inst (lo_class ePowP) (inst (lo_class ePowQ) (Thm.SubDef lvX lvY lvx))))
        (close_forall vx th_xpv_in_PowP)

    val th_PowP_eq_PowQ =
      def_to_intro
        (Weak c_PeqQ (inst (lo_class ePowQ) (inst (lo_class ePowP) (Thm.EqDef lvA lvB))))
        (AndR th_PowP_sub_PowQ th_PowQ_sub_PowP)
    val th_power_cong =
      close_forall_direct vP (close_forall vQ th_PowP_eq_PowQ)

    val eRXB = eRestrict (ctX, ctB)
    val eRYB = eRestrict (ctY, ctB)
    val ePr1z = ePr1 ctz
    val eValX_pr1 = EInject (CHValOf (ctX, ePr1z))
    val eValY_pr1 = EInject (CHValOf (ctY, ePr1z))
    val eValX_C = EInject (CHValOf (ctX, ctC))
    val eValY_C = EInject (CHValOf (ctY, ctC))
    val fm_rel_coh_XYB =
      Fora (TyVariable_id (vz, TClass))
        (Impl
          (Eq eValX_pr1 eValY_pr1)
          (Iff (In ctz ctX) (In ctz ctY)))
    val fm_all_C_in_B_eq =
      Fora (TyVariable_id (vC, TClass))
        (Impl (In ctC ctB) (Eq eValX_C eValY_C))
    val fm_req_hyp = And fm_rel_coh_XYB fm_all_C_in_B_eq
    val c_req = ctx1 fm_req_hyp
    val th_req_id = Ident Fau fm_req_hyp
    val th_req_coh = and_elim1_I th_req_id
    val th_req_all_C = and_elim2_I th_req_id

    (* Restrict(X, B) c= Restrict(Y, B) *)
    val fm_z_in_RXB = In ctz eRXB
    val c_zRXB = Ctx_EQuote (XCtx_of_formulas [fm_z_in_RXB, fm_req_hyp])
    val th_zrx_in = InCtx c_req (Ident Fau fm_z_in_RXB)
    val th_zrx_unf =
      def_to_elim
        (Weak c_zRXB
          (inst (lo_class ctz) (inst (lo_class ctB) (inst (lo_class ctX) th_in_restrict_iff))))
        th_zrx_in
    val th_zrx_in_X = and_elim1_I th_zrx_unf
    val th_zrx_pr1_B = and_elim2_I th_zrx_unf
    val th_zrx_val_eq =
      MP th_zrx_pr1_B
         (inst (lo_class ePr1z) (Weak (ctx1 fm_z_in_RXB) th_req_all_C))
    val th_zrx_iff_XY =
      MP th_zrx_val_eq
         (inst (lo_class ctz) (Weak (ctx1 fm_z_in_RXB) th_req_coh))
    val th_zrx_in_Y = def_to_elim th_zrx_iff_XY th_zrx_in_X
    val th_zrx_in_RYB =
      def_to_intro
        (Weak c_zRXB
          (inst (lo_class ctz) (inst (lo_class ctB) (inst (lo_class ctY) th_in_restrict_iff))))
        (AndR th_zrx_in_Y th_zrx_pr1_B)
    val th_req_RXB_sub_RYB =
      def_to_intro
        (Weak c_req (inst (lo_class eRYB) (inst (lo_class eRXB) (Thm.SubDef lvU lvV lvz))))
        (close_forall vz th_zrx_in_RYB)

    (* Restrict(Y, B) c= Restrict(X, B) *)
    val fm_z_in_RYB = In ctz eRYB
    val c_zRYB = Ctx_EQuote (XCtx_of_formulas [fm_z_in_RYB, fm_req_hyp])
    val th_zry_in = InCtx c_req (Ident Fau fm_z_in_RYB)
    val th_zry_unf =
      def_to_elim
        (Weak c_zRYB
          (inst (lo_class ctz) (inst (lo_class ctB) (inst (lo_class ctY) th_in_restrict_iff))))
        th_zry_in
    val th_zry_in_Y = and_elim1_I th_zry_unf
    val th_zry_pr1_B = and_elim2_I th_zry_unf
    val th_zry_val_eq =
      MP th_zry_pr1_B
         (inst (lo_class ePr1z) (Weak (ctx1 fm_z_in_RYB) th_req_all_C))
    val th_zry_iff_XY =
      MP th_zry_val_eq
         (inst (lo_class ctz) (Weak (ctx1 fm_z_in_RYB) th_req_coh))
    val th_zry_in_X = def_to_intro th_zry_iff_XY th_zry_in_Y
    val th_zry_in_RXB =
      def_to_intro
        (Weak c_zRYB
          (inst (lo_class ctz) (inst (lo_class ctB) (inst (lo_class ctX) th_in_restrict_iff))))
        (AndR th_zry_in_X th_zry_pr1_B)
    val th_req_RYB_sub_RXB =
      def_to_intro
        (Weak c_req (inst (lo_class eRXB) (inst (lo_class eRYB) (Thm.SubDef lvU lvV lvz))))
        (close_forall vz th_zry_in_RXB)

    val th_req_RXB_eq_RYB =
      def_to_intro
        (Weak c_req (inst (lo_class eRYB) (inst (lo_class eRXB) (Thm.EqDef lvU lvV))))
        (AndR th_req_RXB_sub_RYB th_req_RYB_sub_RXB)
    val th_restrict_eq_from_below =
      close_forall_direct vX
        (close_forall_direct vY (close_forall vB th_req_RXB_eq_RYB))

    (* 5. Entry thm_transfinite_approx_coherence (Step 1 â Coherence of Approximations):
          First prove the single-step lemma `thm_transfinite_approx_coherence_step`,
          and then discharge `Restrict(g, B) = Restrict(h, B)` by genuine transfinite
          epsilon-induction (`EpsIndAx`) on `Dom(g) n Dom(h)`! *)
    val eDomg = EInject (CHDom ctg)
    val eDomh = EInject (CHDom cth)
    val eDomInter = EInject (CHBinInter (eDomg, eDomh))
    val eRgB = eRestrict (ctg, ctB)
    val eRhB = eRestrict (cth, ctB)
    val egB = EInject (CHValOf (ctg, ctB))
    val ehB = EInject (CHValOf (cth, ctB))
    val eG_RgB = EInject (CHValOf (ctG, eRgB))

    val fm_ap_g = fmTransfiniteApprox (ctG, ctg)
    val fm_ap_h = fmTransfiniteApprox (ctG, cth)
    val fm_B_in_inter = In ctB eDomInter
    val fm_Rg_eq_Rh = Eq eRgB eRhB
    val fm_coh_hyp =
      And fm_ap_g (And fm_ap_h (And fm_B_in_inter fm_Rg_eq_Rh))
    val c_coh = ctx1 fm_coh_hyp
    val th_coh_id = Ident Fau fm_coh_hyp
    val th_coh_ap_g = and_elim1_I th_coh_id
    val th_coh_rest1 = and_elim2_I th_coh_id
    val th_coh_ap_h = and_elim1_I th_coh_rest1
    val th_coh_rest2 = and_elim2_I th_coh_rest1
    val th_coh_B_inter = and_elim1_I th_coh_rest2
    val th_coh_Rg_eq_Rh = and_elim2_I th_coh_rest2

    val th_coh_B_both =
      def_to_elim
        (Weak c_coh
          (inst (lo_class ctB) (inst (lo_class eDomh) (inst (lo_class eDomg) thm_in_bininter_iff))))
        th_coh_B_inter
    val th_coh_B_in_Domg = and_elim1_I th_coh_B_both
    val th_coh_B_in_Domh = and_elim2_I th_coh_B_both

    val th_coh_ap_g_unf =
      def_to_elim
        (Weak c_coh (inst (lo_class ctg) (inst (lo_class ctG) th_def_approx)))
        th_coh_ap_g
    val th_coh_g_law = and_elim2_I (and_elim2_I th_coh_ap_g_unf)

    val th_coh_ap_h_unf =
      def_to_elim
        (Weak c_coh (inst (lo_class cth) (inst (lo_class ctG) th_def_approx)))
        th_coh_ap_h
    val th_coh_h_law = and_elim2_I (and_elim2_I th_coh_ap_h_unf)

    val th_RgB_eq_self = Weak c_coh (inst (lo_class eRgB) thm_eq_refl)
    val th_coh_gB_eq_GRgB =
      MP (AndR th_coh_B_in_Domg th_RgB_eq_self)
         (inst (lo_class eRgB) (inst (lo_class ctB) th_coh_g_law))

    val th_coh_hB_eq_GRgB =
      MP (AndR th_coh_B_in_Domh th_coh_Rg_eq_Rh)
         (inst (lo_class eRgB) (inst (lo_class ctB) th_coh_h_law))
    val th_coh_GRgB_eq_hB =
      MP th_coh_hB_eq_GRgB
         (Weak c_coh (inst (lo_class eG_RgB) (inst (lo_class ehB) thm_eq_sym)))
    val th_coh_gB_eq_hB =
      MP (AndR th_coh_gB_eq_GRgB th_coh_GRgB_eq_hB)
         (Weak c_coh
           (inst (lo_class ehB) (inst (lo_class eG_RgB) (inst (lo_class egB) thm_eq_trans))))
    val th_coh_concl = AndR th_coh_gB_eq_GRgB th_coh_gB_eq_hB
    val th_transfinite_approx_coherence_step =
      close_forall_direct vG
        (close_forall_direct vg
          (close_forall_direct vh (close_forall vB th_coh_concl)))

    (* Full EpsIndAx proof of Step 1 (`thm_transfinite_approx_coherence`):
       Define K1 = { B : Class | (B in (Dom(g) n Dom(h))) -> (valOf(g, B) = valOf(h, B)) }.
       Using transitivity of Dom(g) n Dom(h) (since Dom(g), Dom(h) in On are ordinals),
       prove Pow(K1) c= K1, apply EpsIndAx K1 to get V c= K1, and conclude for any
       A in Dom(g) n Dom(h) that Restrict(g, A) = Restrict(h, A),
       valOf(g, A) = valOf(G, Restrict(g, A)), and valOf(g, A) = valOf(h, A)
       WITHOUT assuming Restrict(g, A) = Restrict(h, A) in the hypothesis! *)
    val fm_rel_coh_gh_allB =
      Fora (TyVariable_id (vz, TClass))
        (Impl
          (Eq (EInject (CHValOf (ctg, ePr1z)))
              (EInject (CHValOf (cth, ePr1z))))
          (Iff (In ctz ctg) (In ctz cth)))
    val fm_A_in_inter = In ctA eDomInter
    val fm_full_coh_hyp =
      And fm_ap_g (And fm_ap_h (And fm_rel_coh_gh_allB fm_A_in_inter))
    val c_fcoh = ctx1 fm_full_coh_hyp
    val th_fc_id = Ident Fau fm_full_coh_hyp
    val th_fc_ap_g = and_elim1_I th_fc_id
    val th_fc_rest1 = and_elim2_I th_fc_id
    val th_fc_ap_h = and_elim1_I th_fc_rest1
    val th_fc_rest2 = and_elim2_I th_fc_rest1
    val th_fc_rel_coh = and_elim1_I th_fc_rest2
    val th_fc_A_inter = and_elim2_I th_fc_rest2

    (* Prove Dom(g) n Dom(h) is transitive *)
    val th_fc_ap_g_unf =
      def_to_elim (Weak c_fcoh (inst (lo_class ctg) (inst (lo_class ctG) th_def_approx))) th_fc_ap_g
    val th_fc_Domg_in_On = and_elim1_I (and_elim2_I th_fc_ap_g_unf)
    val th_fc_Domg_ord =
      MP th_fc_Domg_in_On (Weak c_fcoh (inst (lo_class eDomg) thm_in_on_to_ordinal))
    val th_fc_Domg_tr =
      and_elim1_I
        (def_to_elim (Weak c_fcoh (inst (lo_class eDomg) (Thm.OrdDef lvA lvX))) th_fc_Domg_ord)

    val th_fc_ap_h_unf =
      def_to_elim (Weak c_fcoh (inst (lo_class cth) (inst (lo_class ctG) th_def_approx))) th_fc_ap_h
    val th_fc_Domh_in_On = and_elim1_I (and_elim2_I th_fc_ap_h_unf)
    val th_fc_Domh_ord =
      MP th_fc_Domh_in_On (Weak c_fcoh (inst (lo_class eDomh) thm_in_on_to_ordinal))
    val th_fc_Domh_tr =
      and_elim1_I
        (def_to_elim (Weak c_fcoh (inst (lo_class eDomh) (Thm.OrdDef lvA lvX))) th_fc_Domh_ord)

    val th_fc_DomInter_tr =
      MP (AndR th_fc_Domg_tr th_fc_Domh_tr)
         (Weak c_fcoh (inst (lo_class eDomh) (inst (lo_class eDomg) thm_bininter_transitive)))

    (* Define K1 = { B : Class | (B in (Dom(g) n Dom(h))) -> (valOf(g, B) = valOf(h, B)) } *)
    val fm_K1_body = Impl fm_B_in_inter (Eq egB ehB)
    val b_K1 = (ClassBound vB fm_K1_body)
    val eK1 = CKappa (b_K1)
    val ePowK1 = EInject (CHPower eK1)
    val th_fa_B_K1_iff = close_forall_direct vB (ComprAx b_K1)
    val th_C_in_K1_iff = inst (lo_class ctC) th_fa_B_K1_iff

    (* Show [B in Pow(K1), fm_full_coh_hyp] |- B in K1 *)
    val fm_B_in_PowK1 = In ctB ePowK1
    val c_BPowK1 = Ctx_EQuote (XCtx_of_formulas [fm_B_in_PowK1, fm_full_coh_hyp])
    val th_bpk1_in = InCtx c_fcoh (Ident Fau fm_B_in_PowK1)
    val th_bpk1_unf =
      def_to_elim
        (Weak c_BPowK1 (inst (lo_class ctB) (inst (lo_class eK1) thm_in_power_iff)))
        th_bpk1_in
    val th_bpk1_B_set = and_elim1_I th_bpk1_unf
    val th_bpk1_B_sub_K1 = and_elim2_I th_bpk1_unf

    (* Assume B in Dom(g) n Dom(h); show for all C in B, valOf(g, C) = valOf(h, C) *)
    val c_Bint_BPowK1 = Ctx_EQuote (XCtx_of_formulas [fm_B_in_inter, fm_B_in_PowK1, fm_full_coh_hyp])
    val th_bb1_B_inter = InCtx c_BPowK1 (Ident Fau fm_B_in_inter)
    val th_bb1_Inter_tr_unf =
      def_to_elim
        (Weak c_Bint_BPowK1 (inst (lo_class eDomInter) (Thm.TransDef lvA lvX)))
        (Weak (Ctx_EQuote (XCtx_of_formulas [fm_B_in_inter, fm_B_in_PowK1])) th_fc_DomInter_tr)
    val th_bb1_B_sub_Inter = MP th_bb1_B_inter (inst (lo_class ctB) th_bb1_Inter_tr_unf)

    val fm_C_in_B = In ctC ctB
    val c_CB_Bint = Ctx_EQuote (XCtx_of_formulas [fm_C_in_B, fm_B_in_inter, fm_B_in_PowK1, fm_full_coh_hyp])
    val th_cb1_C_in_B = InCtx c_Bint_BPowK1 (Ident Fau fm_C_in_B)
    val th_cb1_B_sub_Inter_unf =
      def_to_elim
        (Weak c_CB_Bint (inst (lo_class eDomInter) (inst (lo_class ctB) (Thm.SubDef lvX lvY lva))))
        (Weak (ctx1 fm_C_in_B) th_bb1_B_sub_Inter)
    val th_cb1_C_in_Inter = MP th_cb1_C_in_B (inst (lo_class ctC) th_cb1_B_sub_Inter_unf)
    val th_cb1_B_sub_K1_unf =
      def_to_elim
        (Weak c_CB_Bint (inst (lo_class eK1) (inst (lo_class ctB) (Thm.SubDef lvX lvY lva))))
        (Weak (Ctx_EQuote (XCtx_of_formulas [fm_C_in_B, fm_B_in_inter])) th_bpk1_B_sub_K1)
    val th_cb1_C_in_K1 = MP th_cb1_C_in_B (inst (lo_class ctC) th_cb1_B_sub_K1_unf)
    val th_cb1_K1_imp =
      and_elim2_I (def_to_elim (Weak c_CB_Bint th_C_in_K1_iff) th_cb1_C_in_K1)
    val th_cb1_gC_eq_hC = MP th_cb1_C_in_Inter th_cb1_K1_imp
    val th_bb1_all_C_eq = close_forall vC th_cb1_gC_eq_hC

    (* Deduce Restrict(g, B) = Restrict(h, B) from th_restrict_eq_from_below *)
    val th_bb1_rel_coh_B =
      Weak (Ctx_EQuote (XCtx_of_formulas [fm_B_in_inter, fm_B_in_PowK1])) th_fc_rel_coh
    val th_bb1_RgB_eq_RhB =
      MP (AndR th_bb1_rel_coh_B th_bb1_all_C_eq)
         (Weak c_Bint_BPowK1
           (inst (lo_class ctB) (inst (lo_class cth) (inst (lo_class ctg) th_restrict_eq_from_below))))

    (* Apply th_transfinite_approx_coherence_step to get valOf(g, B) = valOf(h, B) *)
    val th_bb1_step_hyp =
      AndR (Weak (Ctx_EQuote (XCtx_of_formulas [fm_B_in_inter, fm_B_in_PowK1])) th_fc_ap_g)
           (AndR (Weak (Ctx_EQuote (XCtx_of_formulas [fm_B_in_inter, fm_B_in_PowK1])) th_fc_ap_h)
                 (AndR th_bb1_B_inter th_bb1_RgB_eq_RhB))
    val th_bb1_gB_eq_hB =
      and_elim2_I
        (MP th_bb1_step_hyp
            (Weak c_Bint_BPowK1
              (inst (lo_class ctB)
                (inst (lo_class cth)
                  (inst (lo_class ctg)
                    (inst (lo_class ctG) th_transfinite_approx_coherence_step))))))
    val th_bpk1_K1_body = ImplR th_bb1_gB_eq_hB
    val th_bpk1_B_in_K1 =
      def_to_intro
        (Weak c_BPowK1 (ComprAx b_K1))
        (AndR th_bpk1_B_set th_bpk1_K1_body)
    val th_fc_PowK1_sub_K1 =
      def_to_intro
        (Weak c_fcoh (inst (lo_class eK1) (inst (lo_class ePowK1) (Thm.SubDef lvX lvY lvB))))
        (close_forall vB th_bpk1_B_in_K1)

    (* Apply EpsIndAx eK1: (Pow(K1) c= K1) -> (V c= K1) *)
    val th_fc_V_sub_K1 =
      MP th_fc_PowK1_sub_K1 (Weak c_fcoh (EpsIndAx eK1))
    val th_fc_V_sub_K1_unf =
      def_to_elim
        (Weak c_fcoh (inst (lo_class eK1) (inst (lo_class eSets) (Thm.SubDef lvX lvY lva))))
        th_fc_V_sub_K1

    (* Use V c= K1 to show for all C in A, valOf(g, C) = valOf(h, C) *)
    val th_fc_A_sub_Inter =
      MP th_fc_A_inter
         (inst (lo_class ctA)
           (def_to_elim (Weak c_fcoh (inst (lo_class eDomInter) (Thm.TransDef lvA lvX))) th_fc_DomInter_tr))
    val fm_C_in_A = In ctC ctA
    val c_CA_fcoh = Ctx_EQuote (XCtx_of_formulas [fm_C_in_A, fm_full_coh_hyp])
    val th_ca1_C_in_A = InCtx c_fcoh (Ident Fau fm_C_in_A)
    val th_ca1_A_sub_Inter_unf =
      def_to_elim
        (Weak c_CA_fcoh (inst (lo_class eDomInter) (inst (lo_class ctA) (Thm.SubDef lvX lvY lva))))
        (Weak (ctx1 fm_C_in_A) th_fc_A_sub_Inter)
    val th_ca1_C_in_Inter = MP th_ca1_C_in_A (inst (lo_class ctC) th_ca1_A_sub_Inter_unf)
    val th_ca1_C_set = in_to_set ctC ctA th_ca1_C_in_A
    val th_ca1_C_in_V = set_to_in_V ctC th_ca1_C_set
    val th_ca1_C_in_K1 =
      MP th_ca1_C_in_V (inst (lo_class ctC) (Weak (ctx1 fm_C_in_A) th_fc_V_sub_K1_unf))
    val th_ca1_K1_imp =
      and_elim2_I (def_to_elim (Weak c_CA_fcoh th_C_in_K1_iff) th_ca1_C_in_K1)
    val th_ca1_gC_eq_hC = MP th_ca1_C_in_Inter th_ca1_K1_imp
    val th_fc_all_C_in_A_eq = close_forall vC th_ca1_gC_eq_hC

    val th_fc_rel_coh_A = th_fc_rel_coh
    val th_fc_RgA_eq_RhA =
      MP (AndR th_fc_rel_coh_A th_fc_all_C_in_A_eq)
         (Weak c_fcoh
           (inst (lo_class ctA) (inst (lo_class cth) (inst (lo_class ctg) th_restrict_eq_from_below))))
    val th_fc_step_at_A =
      MP (AndR th_fc_ap_g (AndR th_fc_ap_h (AndR th_fc_A_inter th_fc_RgA_eq_RhA)))
         (Weak c_fcoh
           (inst (lo_class ctA)
             (inst (lo_class cth)
               (inst (lo_class ctg)
                 (inst (lo_class ctG) th_transfinite_approx_coherence_step)))))
    val th_fc_full_concl = AndR th_fc_RgA_eq_RhA th_fc_step_at_A
    val th_transfinite_approx_coherence =
      close_forall_direct vG
        (close_forall_direct vg
          (close_forall_direct vh (close_forall vA th_fc_full_concl)))

    val eFA = EInject (CHValOf (ctF, ctA))
    val ehA = EInject (CHValOf (cth, ctA))
    val eRFA = eRestrict (ctF, ctA)
    val eRhA = eRestrict (cth, ctA)
    val eG_RFA = EInject (CHValOf (ctG, eRFA))

    val eFB = EInject (CHValOf (ctF, ctB))
    val ehB_var = EInject (CHValOf (cth, ctB))
    val eRFB = eRestrict (ctF, ctB)
    val fm_ex_h_body_B =
      And fm_ap_h
          (And (In ctB eDomh)
               (And (Eq eFB ehB_var) (Eq eRFB eRhB)))
    val fm_ex_h_B = Exis (TyVariable_id (vh, TClass)) fm_ex_h_body_B
    val fm_all_B_approx =
      Fora (TyVariable_id (vB, TClass)) (Impl (In ctB eOn) fm_ex_h_B)
    val fm_A_in_On = In ctA eOn
    val fm_trec_hyp = And fm_all_B_approx fm_A_in_On
    val c_trec = ctx1 fm_trec_hyp
    val th_tr_id = Ident Fau fm_trec_hyp
    val th_tr_all_B = and_elim1_I th_tr_id
    val th_tr_A_in_On = and_elim2_I th_tr_id

    val th_tr_ex_h_A =
      MP th_tr_A_in_On (inst (lo_class ctA) th_tr_all_B)

    val fm_ex_h_body_A =
      And fm_ap_h
          (And (In ctA eDomh)
               (And (Eq eFA ehA) (Eq eRFA eRhA)))
    val c_hA_trec = Ctx_EQuote (XCtx_of_formulas [fm_ex_h_body_A, fm_trec_hyp])
    val th_hA_id = InCtx c_trec (Ident Fau fm_ex_h_body_A)
    val th_hA_ap = and_elim1_I th_hA_id
    val th_hA_rest1 = and_elim2_I th_hA_id
    val th_hA_A_in_Domh = and_elim1_I th_hA_rest1
    val th_hA_rest2 = and_elim2_I th_hA_rest1
    val th_hA_FA_eq_hA = and_elim1_I th_hA_rest2
    val th_hA_RFA_eq_RhA = and_elim2_I th_hA_rest2

    val th_hA_ap_unf =
      def_to_elim
        (Weak c_hA_trec (inst (lo_class cth) (inst (lo_class ctG) th_def_approx)))
        th_hA_ap
    val th_hA_law = and_elim2_I (and_elim2_I th_hA_ap_unf)
    val th_hA_hA_eq_GRFA =
      MP (AndR th_hA_A_in_Domh th_hA_RFA_eq_RhA)
         (inst (lo_class eRFA) (inst (lo_class ctA) th_hA_law))
    val th_hA_FA_eq_GRFA =
      MP (AndR th_hA_FA_eq_hA th_hA_hA_eq_GRFA)
         (Weak c_hA_trec
           (inst (lo_class eG_RFA) (inst (lo_class ehA) (inst (lo_class eFA) thm_eq_trans))))
    val th_tr_FA_eq_GRFA =
      MP th_tr_ex_h_A
         (ImplR (ExisL (Fm_EQuote fm_ex_h_body_A) vh vh TClass th_hA_FA_eq_GRFA))
    val th_ap_set_and_sub_impl =
      ImplR (AndR th_g_is_set_from_ap th_g_sub_trec_in_ctx)
    val th_tr_eq_impl = ImplR th_tr_FA_eq_GRFA
    val th_transfinite_recursion_equation =
      close_forall_direct vG
        (close_forall_direct vg
          (close_forall_direct vF
            (close_forall_direct vA (AndR th_ap_set_and_sub_impl th_tr_eq_impl))))

    (* 7. Entry thm_transfinite_recursion_uniqueness (Step 4 â Uniqueness of Transfinite Recursion on On):
          First prove the single-step lemma `thm_transfinite_recursion_uniqueness_step`,
          and then discharge `Restrict(F, B) = Restrict(H, B)` by genuine transfinite
          epsilon-induction (`EpsIndAx`) on `On`! *)
    val eHB = EInject (CHValOf (ctH, ctB))
    val eHA = EInject (CHValOf (ctH, ctA))
    val eRHB = eRestrict (ctH, ctB)
    val eRHA = eRestrict (ctH, ctA)
    val eGX = EInject (CHValOf (ctG, ctX))

    val fm_F_rec_law =
      Fora (TyVariable_id (vB, TClass))
        (Fora (TyVariable_id (vX, TClass))
          (Impl (And (In ctB eOn) (Eq ctX eRFB)) (Eq eFB eGX)))
    val fm_H_rec_law =
      Fora (TyVariable_id (vB, TClass))
        (Fora (TyVariable_id (vX, TClass))
          (Impl (And (In ctB eOn) (Eq ctX eRHB)) (Eq eHB eGX)))
    val fm_RFA_eq_RHA = Eq eRFA eRHA
    val fm_uniq_hyp =
      And (And fm_F_rec_law fm_H_rec_law)
          (And fm_A_in_On fm_RFA_eq_RHA)
    val c_uniq = ctx1 fm_uniq_hyp
    val th_uq_id = Ident Fau fm_uniq_hyp
    val th_uq_laws = and_elim1_I th_uq_id
    val th_uq_F_law = and_elim1_I th_uq_laws
    val th_uq_H_law = and_elim2_I th_uq_laws
    val th_uq_A_props = and_elim2_I th_uq_id
    val th_uq_A_in_On = and_elim1_I th_uq_A_props
    val th_uq_RFA_eq_RHA = and_elim2_I th_uq_A_props

    val th_RFA_eq_self = Weak c_uniq (inst (lo_class eRFA) thm_eq_refl)
    val th_uq_FA_eq_GRFA =
      MP (AndR th_uq_A_in_On th_RFA_eq_self)
         (inst (lo_class eRFA) (inst (lo_class ctA) th_uq_F_law))
    val th_uq_HA_eq_GRFA =
      MP (AndR th_uq_A_in_On th_uq_RFA_eq_RHA)
         (inst (lo_class eRFA) (inst (lo_class ctA) th_uq_H_law))
    val th_uq_GRFA_eq_HA =
      MP th_uq_HA_eq_GRFA
         (Weak c_uniq (inst (lo_class eG_RFA) (inst (lo_class eHA) thm_eq_sym)))
    val th_uq_FA_eq_HA =
      MP (AndR th_uq_FA_eq_GRFA th_uq_GRFA_eq_HA)
         (Weak c_uniq
           (inst (lo_class eHA) (inst (lo_class eG_RFA) (inst (lo_class eFA) thm_eq_trans))))
    val th_transfinite_recursion_uniqueness_step =
      close_forall_direct vG
        (close_forall_direct vF
          (close_forall_direct vH (close_forall vA th_uq_FA_eq_HA)))

    (* Full EpsIndAx proof of Step 4 (`thm_transfinite_recursion_uniqueness`):
       Define K4 = { B : Class | (B in On) -> (valOf(F, B) = valOf(H, B)) }.
       Using transitivity of On (`thm_on_is_transitive`), prove Pow(K4) c= K4,
       apply EpsIndAx K4 to get V c= K4, and conclude for any A in On that
       Restrict(F, A) = Restrict(H, A) and valOf(F, A) = valOf(H, A)
       WITHOUT assuming Restrict(F, A) = Restrict(H, A) in the hypothesis! *)
    val fm_rel_coh_FH_allB =
      Fora (TyVariable_id (vz, TClass))
        (Impl
          (Eq (EInject (CHValOf (ctF, ePr1z)))
              (EInject (CHValOf (ctH, ePr1z))))
          (Iff (In ctz ctF) (In ctz ctH)))
    val fm_full_uniq_hyp =
      And (And fm_F_rec_law fm_H_rec_law)
          (And fm_rel_coh_FH_allB fm_A_in_On)
    val c_funiq = ctx1 fm_full_uniq_hyp
    val th_fu_id = Ident Fau fm_full_uniq_hyp
    val th_fu_laws = and_elim1_I th_fu_id
    val th_fu_rest = and_elim2_I th_fu_id
    val th_fu_rel_coh = and_elim1_I th_fu_rest
    val th_fu_A_in_On = and_elim2_I th_fu_rest

    val fm_B_in_On = In ctB eOn
    val fm_K4_body = Impl fm_B_in_On (Eq eFB eHB)
    val b_K4 = (ClassBound vB fm_K4_body)
    val eK4 = CKappa (b_K4)
    val ePowK4 = EInject (CHPower eK4)
    val th_fa_B_K4_iff = close_forall_direct vB (ComprAx b_K4)
    val th_C_in_K4_iff = inst (lo_class ctC) th_fa_B_K4_iff

    (* Show [B in Pow(K4), fm_full_uniq_hyp] |- B in K4 *)
    val fm_B_in_PowK4 = In ctB ePowK4
    val c_BPowK4 = Ctx_EQuote (XCtx_of_formulas [fm_B_in_PowK4, fm_full_uniq_hyp])
    val th_bpk4_in = InCtx c_funiq (Ident Fau fm_B_in_PowK4)
    val th_bpk4_unf =
      def_to_elim
        (Weak c_BPowK4 (inst (lo_class ctB) (inst (lo_class eK4) thm_in_power_iff)))
        th_bpk4_in
    val th_bpk4_B_set = and_elim1_I th_bpk4_unf
    val th_bpk4_B_sub_K4 = and_elim2_I th_bpk4_unf

    val c_BOn_BPowK4 = Ctx_EQuote (XCtx_of_formulas [fm_B_in_On, fm_B_in_PowK4, fm_full_uniq_hyp])
    val th_bb4_B_in_On = InCtx c_BPowK4 (Ident Fau fm_B_in_On)
    val th_bb4_On_tr_unf =
      def_to_elim
        (Weak c_BOn_BPowK4 (inst (lo_class eOn) (Thm.TransDef lvA lvX)))
        (Weak c_BOn_BPowK4 thm_on_is_transitive)
    val th_bb4_B_sub_On = MP th_bb4_B_in_On (inst (lo_class ctB) th_bb4_On_tr_unf)

    val c_CB_BOn = Ctx_EQuote (XCtx_of_formulas [fm_C_in_B, fm_B_in_On, fm_B_in_PowK4, fm_full_uniq_hyp])
    val th_cb4_C_in_B = InCtx c_BOn_BPowK4 (Ident Fau fm_C_in_B)
    val th_cb4_B_sub_On_unf =
      def_to_elim
        (Weak c_CB_BOn (inst (lo_class eOn) (inst (lo_class ctB) (Thm.SubDef lvX lvY lva))))
        (Weak (ctx1 fm_C_in_B) th_bb4_B_sub_On)
    val th_cb4_C_in_On = MP th_cb4_C_in_B (inst (lo_class ctC) th_cb4_B_sub_On_unf)
    val th_cb4_B_sub_K4_unf =
      def_to_elim
        (Weak c_CB_BOn (inst (lo_class eK4) (inst (lo_class ctB) (Thm.SubDef lvX lvY lva))))
        (Weak (Ctx_EQuote (XCtx_of_formulas [fm_C_in_B, fm_B_in_On])) th_bpk4_B_sub_K4)
    val th_cb4_C_in_K4 = MP th_cb4_C_in_B (inst (lo_class ctC) th_cb4_B_sub_K4_unf)
    val th_cb4_K4_imp =
      and_elim2_I (def_to_elim (Weak c_CB_BOn th_C_in_K4_iff) th_cb4_C_in_K4)
    val th_cb4_FC_eq_HC = MP th_cb4_C_in_On th_cb4_K4_imp
    val th_bb4_all_C_eq = close_forall vC th_cb4_FC_eq_HC

    val th_bb4_rel_coh_B =
      Weak (Ctx_EQuote (XCtx_of_formulas [fm_B_in_On, fm_B_in_PowK4])) th_fu_rel_coh
    val th_bb4_RFB_eq_RHB =
      MP (AndR th_bb4_rel_coh_B th_bb4_all_C_eq)
         (Weak c_BOn_BPowK4
           (inst (lo_class ctB) (inst (lo_class ctH) (inst (lo_class ctF) th_restrict_eq_from_below))))

    val th_bb4_step_hyp =
      AndR (Weak (Ctx_EQuote (XCtx_of_formulas [fm_B_in_On, fm_B_in_PowK4])) th_fu_laws)
           (AndR th_bb4_B_in_On th_bb4_RFB_eq_RHB)
    val th_bb4_FB_eq_HB =
      MP th_bb4_step_hyp
         (Weak c_BOn_BPowK4
           (inst (lo_class ctB)
             (inst (lo_class ctH)
               (inst (lo_class ctF)
                 (inst (lo_class ctG) th_transfinite_recursion_uniqueness_step)))))
    val th_bpk4_K4_body = ImplR th_bb4_FB_eq_HB
    val th_bpk4_B_in_K4 =
      def_to_intro
        (Weak c_BPowK4 (ComprAx b_K4))
        (AndR th_bpk4_B_set th_bpk4_K4_body)
    val th_fu_PowK4_sub_K4 =
      def_to_intro
        (Weak c_funiq (inst (lo_class eK4) (inst (lo_class ePowK4) (Thm.SubDef lvX lvY lvB))))
        (close_forall vB th_bpk4_B_in_K4)

    val th_fu_V_sub_K4 =
      MP th_fu_PowK4_sub_K4 (Weak c_funiq (EpsIndAx eK4))
    val th_fu_V_sub_K4_unf =
      def_to_elim
        (Weak c_funiq (inst (lo_class eK4) (inst (lo_class eSets) (Thm.SubDef lvX lvY lva))))
        th_fu_V_sub_K4

    val th_fu_A_sub_On =
      MP th_fu_A_in_On
         (inst (lo_class ctA)
           (def_to_elim (Weak c_funiq (inst (lo_class eOn) (Thm.TransDef lvA lvX)))
             (Weak c_funiq thm_on_is_transitive)))
    val c_CA_funiq = Ctx_EQuote (XCtx_of_formulas [fm_C_in_A, fm_full_uniq_hyp])
    val th_ca4_C_in_A = InCtx c_funiq (Ident Fau fm_C_in_A)
    val th_ca4_A_sub_On_unf =
      def_to_elim
        (Weak c_CA_funiq (inst (lo_class eOn) (inst (lo_class ctA) (Thm.SubDef lvX lvY lva))))
        (Weak (ctx1 fm_C_in_A) th_fu_A_sub_On)
    val th_ca4_C_in_On = MP th_ca4_C_in_A (inst (lo_class ctC) th_ca4_A_sub_On_unf)
    val th_ca4_C_set = in_to_set ctC ctA th_ca4_C_in_A
    val th_ca4_C_in_V = set_to_in_V ctC th_ca4_C_set
    val th_ca4_C_in_K4 =
      MP th_ca4_C_in_V (inst (lo_class ctC) (Weak (ctx1 fm_C_in_A) th_fu_V_sub_K4_unf))
    val th_ca4_K4_imp =
      and_elim2_I (def_to_elim (Weak c_CA_funiq th_C_in_K4_iff) th_ca4_C_in_K4)
    val th_ca4_FC_eq_HC = MP th_ca4_C_in_On th_ca4_K4_imp
    val th_fu_all_C_in_A_eq = close_forall vC th_ca4_FC_eq_HC

    val th_fu_rel_coh_A = th_fu_rel_coh
    val th_fu_RFA_eq_RHA =
      MP (AndR th_fu_rel_coh_A th_fu_all_C_in_A_eq)
         (Weak c_funiq
           (inst (lo_class ctA) (inst (lo_class ctH) (inst (lo_class ctF) th_restrict_eq_from_below))))
    val th_fu_FA_eq_HA =
      MP (AndR th_fu_laws (AndR th_fu_A_in_On th_fu_RFA_eq_RHA))
         (Weak c_funiq
           (inst (lo_class ctA)
             (inst (lo_class ctH)
               (inst (lo_class ctF)
                 (inst (lo_class ctG) th_transfinite_recursion_uniqueness_step)))))
    val th_fu_full_concl = AndR th_fu_RFA_eq_RHA th_fu_FA_eq_HA
    val th_transfinite_recursion_uniqueness =
      close_forall_direct vG
        (close_forall_direct vF
          (close_forall_direct vH (close_forall vA th_fu_full_concl)))

    (* 8. Base Case of VonNeumannStepG:
          forall f, (forall b, ~(b in Dom(f))) -> (VonNeumannStepG(f) = emptyset) *)
    val eDomf = EInject (CHDom ctf)
    val eStepGf = eVonNeumannStepG ctf
    val efB = EInject (CHValOf (ctf, ctb))
    val ePow_fB = EInject (CHPower efB)
    val fm_B_in_Domf_and_Y = And (In ctb eDomf) (Eq cty ePow_fB)
    val fm_ex_B_step = Exis (TyVariable_id (vb, TClass)) fm_B_in_Domf_and_Y
    val b_step_fam = (ClassBound vy fm_ex_B_step)
    val eStepFam = CKappa (b_step_fam)
    val eUnionStepFam = EInject (CHUnion eStepFam)

    val fm_dom_empty = Fora (TyVariable_id (vb, TClass)) (Neg (In ctb eDomf))
    val c_dom_emp = ctx1 fm_dom_empty

    val th_vn_g_f = inst (lo_class ctf) th_def_vn_g
    val th_lis_vng =
      inst (lo_class eUnionStepFam) (inst (lo_class eStepGf) (LeftInSoundAx lvX lvY lvz))
    val th_w_in_vng_iff_u =
      inst (lo_class ctw) (MP th_vn_g_f th_lis_vng)

    val fm_w_in_vng = In ctw eStepGf
    val c_wvng_emp = Ctx_EQuote (XCtx_of_formulas [fm_w_in_vng, fm_dom_empty])
    val th_wve_in_vng = InCtx c_dom_emp (Ident Fau fm_w_in_vng)
    val th_wve_in_u =
      def_to_elim (Weak c_wvng_emp th_w_in_vng_iff_u) th_wve_in_vng
    val th_wve_ex_y =
      and_elim2_I
        (def_to_elim
          (Weak c_wvng_emp (inst (lo_class ctw) (inst (lo_class eStepFam) thm_in_unary_union_iff)))
          th_wve_in_u)

    (* First show eStepFam c= emptyset under fm_dom_empty using ComprAx b_step_fam on y *)
    val fm_Y_in_sfam = In cty eStepFam
    val c_Ysf_emp = Ctx_EQuote (XCtx_of_formulas [fm_Y_in_sfam, fm_dom_empty])
    val th_Ysf_in = InCtx c_dom_emp (Ident Fau fm_Y_in_sfam)
    val th_Ysf_ex_B =
      and_elim2_I (def_to_elim (Weak c_Ysf_emp (ComprAx b_step_fam)) th_Ysf_in)

    val c_Bdom_Y_emp = Ctx_EQuote (XCtx_of_formulas [fm_B_in_Domf_and_Y, fm_Y_in_sfam, fm_dom_empty])
    val th_Bdom_Y_id = InCtx c_Ysf_emp (Ident Fau fm_B_in_Domf_and_Y)
    val th_Bdom_Y_in = and_elim1_I th_Bdom_Y_id
    val th_Bdom_Y_all_neg =
      Weak (Ctx_EQuote (XCtx_of_formulas [fm_B_in_Domf_and_Y, fm_Y_in_sfam]))
           (Ident Fau fm_dom_empty)
    val th_Bdom_Y_neg = inst (lo_class ctb) th_Bdom_Y_all_neg
    val th_Bdom_Y_bot =
      MP th_Bdom_Y_in (MP th_Bdom_Y_neg (A9 c_Bdom_Y_emp (In ctb eDomf)))
    val th_Bdom_Y_in_emp =
      MP th_Bdom_Y_bot (A11 c_Bdom_Y_emp (In cty eEmptySet))
    val th_Ysf_in_emp =
      MP th_Ysf_ex_B
         (ImplR (ExisL (Fm_EQuote fm_B_in_Domf_and_Y) vb vb TClass th_Bdom_Y_in_emp))
    val th_sfam_sub_emp =
      def_to_intro
        (Weak c_dom_emp (inst (lo_class eEmptySet) (inst (lo_class eStepFam) (Thm.SubDef lvX lvZ lvy))))
        (close_forall vy th_Ysf_in_emp)

    (* Inside exists y: [y in eStepFam /\ w in y, fm_w_in_vng, fm_dom_empty] |- w in emptyset *)
    val fm_y_in_sfam_and_wy = And (In cty eStepFam) (In ctw cty)
    val c_ysf_emp = Ctx_EQuote (XCtx_of_formulas [fm_y_in_sfam_and_wy, fm_w_in_vng, fm_dom_empty])
    val th_ysf_id = InCtx c_wvng_emp (Ident Fau fm_y_in_sfam_and_wy)
    val th_ysf_in_sfam = and_elim1_I th_ysf_id
    val th_ysf_sfam_sub_emp_unf =
      def_to_elim
        (Weak c_ysf_emp (inst (lo_class eEmptySet) (inst (lo_class eStepFam) (Thm.SubDef lvX lvZ lva))))
        (Weak (Ctx_EQuote (XCtx_of_formulas [fm_y_in_sfam_and_wy, fm_w_in_vng])) th_sfam_sub_emp)
    val th_ysf_y_in_emp = MP th_ysf_in_sfam (inst (lo_class cty) th_ysf_sfam_sub_emp_unf)
    val th_ysf_not_y_emp =
      Weak c_ysf_emp (inst (lo_class cty) thm_not_in_emptyset)
    val th_ysf_bot =
      MP th_ysf_y_in_emp (MP th_ysf_not_y_emp (A9 c_ysf_emp (In cty eEmptySet)))
    val th_ysf_w_in_emp =
      MP th_ysf_bot (A11 c_ysf_emp (In ctw eEmptySet))
    val th_wve_w_in_emp =
      MP th_wve_ex_y
         (ImplR (ExisL (Fm_EQuote fm_y_in_sfam_and_wy) vy vy TClass th_ysf_w_in_emp))
    val th_vng_sub_emp =
      def_to_intro
        (Weak c_dom_emp (inst (lo_class eEmptySet) (inst (lo_class eStepGf) (Thm.SubDef lvX lvY lvw))))
        (close_forall vw th_wve_w_in_emp)
    val th_vng_eq_emp =
      MP th_vng_sub_emp
         (Weak c_dom_emp (inst (lo_class eStepGf) thm_subclass_emptyset_to_eq_emptyset))
    val th_von_neumann_step_g_empty = close_forall vf th_vng_eq_emp

    (* 9. Entry thm_von_neumann_hierarchy_by_transfinite_recursion:
          First prove `thm_von_neumann_step_g_on_stage`:
            forall f V A,
              ((Dom(f) = A) /\
               (forall b, ((b in A) -> (valOf(f, b) = valOf(V, b))))) ->
              (VonNeumannStepG(f) =
               U { y : Class | exists b, ((b in A) /\ (y = Pow(valOf(V, b)))) })
          by unfolding def_von_neumann_step_generator and applying `thm_power_cong`
          (Pow(valOf(f, b)) = Pow(valOf(V, b))), and then combine with
          valOf(V, A) = VonNeumannStepG(f) without assuming the unfolded equality! *)
    val eVA = EInject (CHValOf (ctV, ctA))
    val eVB = EInject (CHValOf (ctV, ctb))
    val ePow_VB = EInject (CHPower eVB)
    val fm_B_in_A_and_Y = And (In ctb ctA) (Eq cty ePow_VB)
    val fm_ex_B_stage = Exis (TyVariable_id (vb, TClass)) fm_B_in_A_and_Y
    val b_vn_stage_A = (ClassBound vy fm_ex_B_stage)
    val eStageFam = CKappa (b_vn_stage_A)
    val eUnionPowVB = EInject (CHUnion eStageFam)

    val fm_Domf_eq_A = Eq eDomf ctA
    val fm_f_agrees_V =
      Fora (TyVariable_id (vb, TClass))
        (Impl (In ctb ctA) (Eq efB eVB))
    val fm_vng_stage_hyp = And fm_Domf_eq_A fm_f_agrees_V
    val c_vngs = ctx1 fm_vng_stage_hyp
    val th_vngs_id = Ident Fau fm_vng_stage_hyp
    val th_vngs_dom_eq = and_elim1_I th_vngs_id
    val th_vngs_agree = and_elim2_I th_vngs_id

    val th_lis_dom_A =
      inst (lo_class ctA) (inst (lo_class eDomf) (LeftInSoundAx lvX lvY lvz))
    val th_vngs_fa_z_dom = MP th_vngs_dom_eq (Weak c_vngs th_lis_dom_A)

    (* Show eStepFam c= eStageFam under fm_vng_stage_hyp *)
    val c_Ysf_vngs = Ctx_EQuote (XCtx_of_formulas [fm_Y_in_sfam, fm_vng_stage_hyp])
    val th_Ysv1_in = InCtx c_vngs (Ident Fau fm_Y_in_sfam)
    val th_Ysv1_unf = def_to_elim (Weak c_Ysf_vngs (ComprAx b_step_fam)) th_Ysv1_in
    val th_Ysv1_set = and_elim1_I th_Ysv1_unf
    val th_Ysv1_ex_B = and_elim2_I th_Ysv1_unf

    val th_eq_trans_PQR =
      close_forall_direct vP
        (close_forall_direct vQ
          (close_forall_direct vR
            (inst (lo_class ctR) (inst (lo_class ctQ) (inst (lo_class ctP) thm_eq_trans)))))

    val c_Bdom_vngs = Ctx_EQuote (XCtx_of_formulas [fm_B_in_Domf_and_Y, fm_Y_in_sfam, fm_vng_stage_hyp])
    val th_bdv1_id = InCtx c_Ysf_vngs (Ident Fau fm_B_in_Domf_and_Y)
    val th_bdv1_B_dom = and_elim1_I th_bdv1_id
    val th_bdv1_Y_eq_pfB = and_elim2_I th_bdv1_id
    val th_bdv1_B_in_A =
      def_to_elim
        (inst (lo_class ctb)
          (Weak (Ctx_EQuote (XCtx_of_formulas [fm_B_in_Domf_and_Y, fm_Y_in_sfam])) th_vngs_fa_z_dom))
        th_bdv1_B_dom
    val th_bdv1_fB_eq_VB =
      MP th_bdv1_B_in_A
         (inst (lo_class ctb)
           (Weak (Ctx_EQuote (XCtx_of_formulas [fm_B_in_Domf_and_Y, fm_Y_in_sfam])) th_vngs_agree))
    val th_bdv1_pfB_eq_pVB =
      MP th_bdv1_fB_eq_VB
         (Weak c_Bdom_vngs (inst (lo_class eVB) (inst (lo_class efB) th_power_cong)))
    val th_bdv1_Y_eq_pVB =
      MP (AndR th_bdv1_Y_eq_pfB th_bdv1_pfB_eq_pVB)
         (Weak c_Bdom_vngs
           (inst (lo_class ePow_VB) (inst (lo_class ePow_fB) (inst (lo_class cty) th_eq_trans_PQR))))
    val th_bdv1_ex_B_stage =
      ExisR (Fm_EQuote fm_B_in_A_and_Y) (lo_class ctb) vb
        (AndR th_bdv1_B_in_A th_bdv1_Y_eq_pVB)
    val th_Ysv1_ex_B_stage =
      MP th_Ysv1_ex_B
         (ImplR (ExisL (Fm_EQuote fm_B_in_Domf_and_Y) vb vb TClass th_bdv1_ex_B_stage))
    val th_Ysv1_in_stage =
      def_to_intro
        (Weak c_Ysf_vngs (ComprAx b_vn_stage_A))
        (AndR th_Ysv1_set th_Ysv1_ex_B_stage)
    val th_vngs_sfam_sub_stfam =
      def_to_intro
        (Weak c_vngs (inst (lo_class eStageFam) (inst (lo_class eStepFam) (Thm.SubDef lvX lvZ lvy))))
        (close_forall vy th_Ysv1_in_stage)

    (* Show eStageFam c= eStepFam under fm_vng_stage_hyp *)
    val fm_Y_in_stfam = In cty eStageFam
    val c_Yst_vngs = Ctx_EQuote (XCtx_of_formulas [fm_Y_in_stfam, fm_vng_stage_hyp])
    val th_Ysv2_in = InCtx c_vngs (Ident Fau fm_Y_in_stfam)
    val th_Ysv2_unf = def_to_elim (Weak c_Yst_vngs (ComprAx b_vn_stage_A)) th_Ysv2_in
    val th_Ysv2_set = and_elim1_I th_Ysv2_unf
    val th_Ysv2_ex_B = and_elim2_I th_Ysv2_unf

    val c_BA_vngs = Ctx_EQuote (XCtx_of_formulas [fm_B_in_A_and_Y, fm_Y_in_stfam, fm_vng_stage_hyp])
    val th_bdv2_id = InCtx c_Yst_vngs (Ident Fau fm_B_in_A_and_Y)
    val th_bdv2_B_in_A = and_elim1_I th_bdv2_id
    val th_bdv2_Y_eq_pVB = and_elim2_I th_bdv2_id
    val th_bdv2_B_dom =
      def_to_intro
        (inst (lo_class ctb)
          (Weak (Ctx_EQuote (XCtx_of_formulas [fm_B_in_A_and_Y, fm_Y_in_stfam])) th_vngs_fa_z_dom))
        th_bdv2_B_in_A
    val th_bdv2_fB_eq_VB =
      MP th_bdv2_B_in_A
         (inst (lo_class ctb)
           (Weak (Ctx_EQuote (XCtx_of_formulas [fm_B_in_A_and_Y, fm_Y_in_stfam])) th_vngs_agree))
    val th_bdv2_VB_eq_fB =
      MP th_bdv2_fB_eq_VB
         (Weak c_BA_vngs (inst (lo_class eVB) (inst (lo_class efB) thm_eq_sym)))
    val th_bdv2_pVB_eq_pfB =
      MP th_bdv2_VB_eq_fB
         (Weak c_BA_vngs (inst (lo_class efB) (inst (lo_class eVB) th_power_cong)))
    val th_bdv2_Y_eq_pfB =
      MP (AndR th_bdv2_Y_eq_pVB th_bdv2_pVB_eq_pfB)
         (Weak c_BA_vngs
           (inst (lo_class ePow_fB) (inst (lo_class ePow_VB) (inst (lo_class cty) th_eq_trans_PQR))))
    val th_bdv2_ex_B_step =
      ExisR (Fm_EQuote fm_B_in_Domf_and_Y) (lo_class ctb) vb
        (AndR th_bdv2_B_dom th_bdv2_Y_eq_pfB)
    val th_Ysv2_ex_B_step =
      MP th_Ysv2_ex_B
         (ImplR (ExisL (Fm_EQuote fm_B_in_A_and_Y) vb vb TClass th_bdv2_ex_B_step))
    val th_Ysv2_in_step =
      def_to_intro
        (Weak c_Yst_vngs (ComprAx b_step_fam))
        (AndR th_Ysv2_set th_Ysv2_ex_B_step)
    val th_vngs_stfam_sub_sfam =
      def_to_intro
        (Weak c_vngs (inst (lo_class eStepFam) (inst (lo_class eStageFam) (Thm.SubDef lvX lvZ lvy))))
        (close_forall vy th_Ysv2_in_step)

    (* Show VonNeumannStepG(f) = eUnionPowVB from eStepFam c= eStageFam and eStageFam c= eStepFam *)
    val c_wvng_s = Ctx_EQuote (XCtx_of_formulas [fm_w_in_vng, fm_vng_stage_hyp])
    val th_wvs1_in_vng = InCtx c_vngs (Ident Fau fm_w_in_vng)
    val th_wvs1_in_u = def_to_elim (Weak c_wvng_s th_w_in_vng_iff_u) th_wvs1_in_vng
    val th_wvs1_set_ex =
      def_to_elim
        (Weak c_wvng_s (inst (lo_class ctw) (inst (lo_class eStepFam) thm_in_unary_union_iff)))
        th_wvs1_in_u
    val th_wvs1_set = and_elim1_I th_wvs1_set_ex
    val th_wvs1_ex_y = and_elim2_I th_wvs1_set_ex

    val fm_y_in_stfam_and_wy = And (In cty eStageFam) (In ctw cty)
    val c_ysf_s1 = Ctx_EQuote (XCtx_of_formulas [fm_y_in_sfam_and_wy, fm_w_in_vng, fm_vng_stage_hyp])
    val th_ys1_id = InCtx c_wvng_s (Ident Fau fm_y_in_sfam_and_wy)
    val th_ys1_in_sfam = and_elim1_I th_ys1_id
    val th_ys1_wy = and_elim2_I th_ys1_id
    val th_ys1_sub_unf =
      def_to_elim
        (Weak c_ysf_s1 (inst (lo_class eStageFam) (inst (lo_class eStepFam) (Thm.SubDef lvX lvZ lva))))
        (Weak (Ctx_EQuote (XCtx_of_formulas [fm_y_in_sfam_and_wy, fm_w_in_vng])) th_vngs_sfam_sub_stfam)
    val th_ys1_in_stfam = MP th_ys1_in_sfam (inst (lo_class cty) th_ys1_sub_unf)
    val th_ys1_ex_st =
      ExisR (Fm_EQuote fm_y_in_stfam_and_wy) (lo_class cty) vy
        (AndR th_ys1_in_stfam th_ys1_wy)
    val th_wvs1_ex_st =
      MP th_wvs1_ex_y
         (ImplR (ExisL (Fm_EQuote fm_y_in_sfam_and_wy) vy vy TClass th_ys1_ex_st))
    val th_wvs1_in_ust =
      def_to_intro
        (Weak c_wvng_s (inst (lo_class ctw) (inst (lo_class eStageFam) thm_in_unary_union_iff)))
        (AndR th_wvs1_set th_wvs1_ex_st)
    val th_vngs_vng_sub_ust =
      def_to_intro
        (Weak c_vngs (inst (lo_class eUnionPowVB) (inst (lo_class eStepGf) (Thm.SubDef lvX lvY lvw))))
        (close_forall vw th_wvs1_in_ust)

    val fm_w_in_ust = In ctw eUnionPowVB
    val c_wust_s = Ctx_EQuote (XCtx_of_formulas [fm_w_in_ust, fm_vng_stage_hyp])
    val th_wvs2_in_ust = InCtx c_vngs (Ident Fau fm_w_in_ust)
    val th_wvs2_set_ex =
      def_to_elim
        (Weak c_wust_s (inst (lo_class ctw) (inst (lo_class eStageFam) thm_in_unary_union_iff)))
        th_wvs2_in_ust
    val th_wvs2_set = and_elim1_I th_wvs2_set_ex
    val th_wvs2_ex_y = and_elim2_I th_wvs2_set_ex

    val c_yst_s2 = Ctx_EQuote (XCtx_of_formulas [fm_y_in_stfam_and_wy, fm_w_in_ust, fm_vng_stage_hyp])
    val th_ys2_id = InCtx c_wust_s (Ident Fau fm_y_in_stfam_and_wy)
    val th_ys2_in_stfam = and_elim1_I th_ys2_id
    val th_ys2_wy = and_elim2_I th_ys2_id
    val th_ys2_sub_unf =
      def_to_elim
        (Weak c_yst_s2 (inst (lo_class eStepFam) (inst (lo_class eStageFam) (Thm.SubDef lvX lvZ lva))))
        (Weak (Ctx_EQuote (XCtx_of_formulas [fm_y_in_stfam_and_wy, fm_w_in_ust])) th_vngs_stfam_sub_sfam)
    val th_ys2_in_sfam = MP th_ys2_in_stfam (inst (lo_class cty) th_ys2_sub_unf)
    val th_ys2_ex_sf =
      ExisR (Fm_EQuote fm_y_in_sfam_and_wy) (lo_class cty) vy
        (AndR th_ys2_in_sfam th_ys2_wy)
    val th_wvs2_ex_sf =
      MP th_wvs2_ex_y
         (ImplR (ExisL (Fm_EQuote fm_y_in_stfam_and_wy) vy vy TClass th_ys2_ex_sf))
    val th_wvs2_in_u =
      def_to_intro
        (Weak c_wust_s (inst (lo_class ctw) (inst (lo_class eStepFam) thm_in_unary_union_iff)))
        (AndR th_wvs2_set th_wvs2_ex_sf)
    val th_wvs2_in_vng =
      def_to_intro (Weak c_wust_s th_w_in_vng_iff_u) th_wvs2_in_u
    val th_vngs_ust_sub_vng =
      def_to_intro
        (Weak c_vngs (inst (lo_class eStepGf) (inst (lo_class eUnionPowVB) (Thm.SubDef lvX lvY lvw))))
        (close_forall vw th_wvs2_in_vng)

    val th_vngs_eq_ust =
      def_to_intro
        (Weak c_vngs (inst (lo_class eUnionPowVB) (inst (lo_class eStepGf) (Thm.EqDef lvX lvY))))
        (AndR th_vngs_vng_sub_ust th_vngs_ust_sub_vng)
    val th_von_neumann_step_g_on_stage =
      close_forall_direct vf
        (close_forall_direct vV (close_forall vA th_vngs_eq_ust))

    val fm_vn_full_hyp =
      And (Eq eVA eStepGf) fm_vng_stage_hyp
    val c_vn_full = ctx1 fm_vn_full_hyp
    val th_vnf_id = Ident Fau fm_vn_full_hyp
    val th_vnf_VA_eq_step = and_elim1_I th_vnf_id
    val th_vnf_stage_hyp = and_elim2_I th_vnf_id
    val th_vnf_step_eq_ust =
      MP th_vnf_stage_hyp
         (Weak c_vn_full
           (inst (lo_class ctA)
             (inst (lo_class ctV)
               (inst (lo_class ctf) th_von_neumann_step_g_on_stage))))
    val th_vnf_VA_eq_ust =
      MP (AndR th_vnf_VA_eq_step th_vnf_step_eq_ust)
         (Weak c_vn_full
           (inst (lo_class eUnionPowVB) (inst (lo_class eStepGf) (inst (lo_class eVA) thm_eq_trans))))
    val th_vnf_impl = ImplR (AndR th_vnf_step_eq_ust th_vnf_VA_eq_ust)
    val th_f_base_inst = inst (lo_class ctf) th_von_neumann_step_g_empty
    val th_vn_hierarchy_combined =
      close_forall_direct vf
        (close_forall_direct vV
          (close_forall_direct vA (AndR th_f_base_inst th_vnf_impl)))
  in
    (th_def_restr,
     th_def_approx,
     th_def_trec,
     th_def_vn_g,
     th_in_restrict_iff,
     th_restrict_subclass,
     th_restrict_mono,
     th_restrict_inter_eq,
     th_approx_is_set,
     th_in_approx_class_iff,
     th_approx_sub_transfinite_rec,
     th_restrict_agree_from_sub,
     th_power_cong,
     th_restrict_eq_from_below,
     th_von_neumann_step_g_on_stage,
     th_transfinite_approx_coherence_step,
     th_transfinite_approx_coherence,
     th_transfinite_recursion_equation,
     th_transfinite_recursion_uniqueness_step,
     th_transfinite_recursion_uniqueness,
     th_von_neumann_step_g_empty,
     th_vn_hierarchy_combined)
  end;
val thm_transfinite_approx_coherence =
  Thm.name_theorem "thm_transfinite_approx_coherence"
    (EqSubst.fold_with fold_graph_agree thm_transfinite_approx_coherence);  (* #8220: cited by name *)
val thm_transfinite_recursion_equation = Thm.name_theorem "thm_transfinite_recursion_equation" thm_transfinite_recursion_equation;  (* #8220: cited by name *)
(* [WHY] Operator 2026-12-10: stated with RecursionLaw (def_recursion_law) and GraphAgree (def_graph_agreement). *)
val thm_transfinite_recursion_uniqueness =
  let
    open GlobVar
    open ThmWithPrf
    open SeqKitBase
    fun dest_and f = case f of EInject (HP (TpAnd (a, b))) => (a, b) | _ => err "dest_and"
    val G = EVar vG and F = EVar vF and H = EVar vH and A = EVar vA
    val on = EInject CHOn
    val old = allE thm_transfinite_recursion_uniqueness [G, F, H, A]
    val (_, rest) = dest_and (#1 (dest_impl (concl old)))
    val hypNew = And (And (fmRecursionLaw (F, G, on)) (fmRecursionLaw (H, G, on))) rest
    val gl = [hypNew]
    val laws = and_elim1_I (hyp gl hypNew)
    val lawF = fwd (unf def_recursion_law_cert [F, G, on]) (and_elim1_I laws)
    val lawH = fwd (unf def_recursion_law_cert [H, G, on]) (and_elim2_I laws)
    val result = use old (andI (andI lawF lawH) (and_elim2_I (hyp gl hypNew)))
  in
    EqSubst.fold_with fold_graph_agree
      (allI vG (allI vF (allI vH (allI vA (impI result)))))
  end;
val thm_transfinite_recursion_uniqueness = Thm.name_theorem "thm_transfinite_recursion_uniqueness" thm_transfinite_recursion_uniqueness;  (* #8220: cited by name *)
(* [WHY] Operator 2026-12-10: forall B in A. f(B) = V(B) stated with FamEqOver(f, V, A) *)
val thm_von_neumann_hierarchy_by_recursion =
  Thm.name_theorem "thm_von_neumann_hierarchy_by_transfinite_recursion"
    (let open GlobVar SeqKitBase
         val stage = allE (EqSubst.freshen thm_von_neumann_hierarchy_by_recursion)
                          [EVar vF, EVar vV, EVar vA]
     in EqSubst.fold_with fold_fam_eq_over (allI vF (allI vV (allI vA stage))) end);  (* #8220: cited by name *)

val all_transfinite_recursion_theorems : (string * Thm) list = [
  ("def_domain_restriction_instance", def_domain_restriction_instance),
  ("def_transfinite_approx_instance", def_transfinite_approx_instance),
  ("def_transfinite_rec_graph_instance", def_transfinite_rec_graph_instance),
  ("def_von_neumann_step_g_instance", def_von_neumann_step_g_instance),
  ("thm_in_restrict_iff", thm_in_restrict_iff),
  ("thm_restrict_subclass", thm_restrict_subclass),
  ("thm_restrict_mono", thm_restrict_mono),
  ("thm_restrict_inter_eq", thm_restrict_inter_eq),
  ("thm_approx_is_set", thm_approx_is_set),
  ("thm_in_approx_class_iff", thm_in_approx_class_iff),
  ("thm_approx_sub_transfinite_rec", thm_approx_sub_transfinite_rec),
  ("thm_restrict_agree_from_sub", thm_restrict_agree_from_sub),
  ("thm_power_cong", thm_power_cong),
  ("thm_restrict_eq_from_below", thm_restrict_eq_from_below),
  ("thm_von_neumann_step_g_on_stage", thm_von_neumann_step_g_on_stage),
  ("thm_transfinite_approx_coherence_step", thm_transfinite_approx_coherence_step),
  ("thm_transfinite_approx_coherence", thm_transfinite_approx_coherence),
  ("thm_transfinite_recursion_equation", thm_transfinite_recursion_equation),
  ("thm_transfinite_recursion_uniqueness_step", thm_transfinite_recursion_uniqueness_step),
  ("thm_transfinite_recursion_uniqueness", thm_transfinite_recursion_uniqueness),
  ("thm_von_neumann_step_g_empty", thm_von_neumann_step_g_empty),
  ("thm_von_neumann_hierarchy_by_recursion", thm_von_neumann_hierarchy_by_recursion)
];

val _ =
  List.app
    (fn (_, th) => verify_meta_or_incompleteness_opt_prf (SOME th))
    all_transfinite_recursion_theorems;

fun domain_restriction_def_entry_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_domain_restriction_cert;

fun transfinite_approx_def_entry_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_transfinite_approx_cert;

fun recursion_law_def_entry_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_recursion_law_cert;

fun approximation_on_def_entry_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_approximation_on_cert;

fun transfinite_rec_graph_def_entry_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_transfinite_rec_graph_cert;

fun von_neumann_step_g_def_entry_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_von_neumann_step_g_cert;

val transfinite_approx_coherence_thm_entry_fm : unit -> Truth.Expression =
  thm_to_entry_fm thm_transfinite_approx_coherence;

val transfinite_recursion_equation_thm_entry_fm : unit -> Truth.Expression =
  thm_to_entry_fm thm_transfinite_recursion_equation;

val transfinite_recursion_uniqueness_thm_entry_fm : unit -> Truth.Expression =
  thm_to_entry_fm thm_transfinite_recursion_uniqueness;

val von_neumann_hierarchy_by_recursion_thm_entry_fm : unit -> Truth.Expression =
  thm_to_entry_fm thm_von_neumann_hierarchy_by_recursion;

(* -------------------------------------------------------------------------- *)
(* 13. Reduced Object-Level Variable Substitution Inside MKTD1-theory         *)
(*     Explicit 3-argument operator SubstVar(t, x, v):                        *)
(*       1) t : Class (what is being substituted â replacement object)        *)
(*       2) x : Class (instead of what â target variable/code)                *)
(*       3) v : Class (where â subject variable/code)                         *)
(*     Defined conservatively via class comprehension:                        *)
(*       SubstVar(t, x, v) = { u | ((v = x /\ u in t) \/ (~(v = x) /\ u in v)) } *)
(*     with machine-checked hit and miss laws (`thm_reduced_var_subst_laws`): *)
(*       forall t x v,                                                        *)
(*         (((v = x) -> (SubstVar(t, x, v) = t)) /\                           *)
(*          ((~(v = x)) -> (SubstVar(t, x, v) = v)))                          *)
(* -------------------------------------------------------------------------- *)

fun eSubstVar (t: Class.Expression, x: Class.Expression, v: Class.Expression) : Class.Expression =
  EInject (HC (CpSymbol ("SubstVar", false, [
    EInject (HLO (VClass t)),
    EInject (HLO (VClass x)),
    EInject (HLO (VClass v))
  ])));

val def_reduced_var_subst_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_class_definition {
      name = "def_reduced_var_subst",
      params = [LVariable_id vt, LVariable_id vx, LVariable_id vv],
      extra_bound = [LVariable_id vu],
      lhs = fn [t, x, v] => eSubstVar (t, x, v)
             | _ => raise (excErr "def_reduced_var_subst: arity mismatch"),
      rhs = fn [t, x, v] => (fn [LVariable_id u] =>
        CKappa (ClassBound u (Or (And (Eq v x) (In (EVar u) t))
             (And (Neg (Eq v x)) (In (EVar u) v))))
       | _ => raise (excErr "def_reduced_var_subst: extra_bound mismatch"))
       | _ => raise (excErr "def_reduced_var_subst: params mismatch")
    }
  end;

val (
  thm_def_reduced_var_subst,
  thm_reduced_var_subst_hit,
  thm_reduced_var_subst_miss,
  thm_reduced_var_subst_laws,
  thm_reduced_var_subst_idempotent_self,
  thm_reduced_var_subst_chain_same_var,
  thm_unary_inter_subclass_bininter
) =
  let
    open GlobVar
    open ThmWithPrf
    val lvt = LVariable_id vt
    val lvx = LVariable_id vx
    val lvy = LVariable_id vy
    val lvv = LVariable_id vv
    val lvu = LVariable_id vu
    val lvz = LVariable_id vz
    val lvF = LVariable_id vF
    val lvK = LVariable_id vK
    val lvP = LVariable_id vP
    val lvQ = LVariable_id vQ

    fun lo_class c = EInject (HLO (VClass c))
    fun ctx1 f = Ctx_EQuote (XCtx_of_formulas [f])
    fun def_to_elim (th_iff: Thm) : Thm -> Thm =
      impl_to_infer (iff_elim_right_I th_iff)
    fun close_forall (v: Variable) (th_in_ctx: Thm) : Thm =
      let
        val th_impl = ImplR th_in_ctx
        val fm_impl =
          case Thm.Stmt_Expression th_impl of
            EInject (HA (ApStmt (_, _, f))) => Fm_Unquote f
          | _ => raise Fail "close_forall: unexpected statement shape"
      in
        ForaR (Fm_EQuote fm_impl) v v TClass th_impl
      end
    fun close_forall_direct (v: Variable) (th_body: Thm) : Thm =
      let
        val fm_body =
          case Thm.Stmt_Expression th_body of
            EInject (HA (ApStmt (_, _, f))) => Fm_Unquote f
          | _ => raise Fail "close_forall_direct: unexpected statement shape"
      in
        ForaR (Fm_EQuote fm_body) v v TClass th_body
      end
    fun in_to_set (t: Class.Expression) (w: Class.Expression) (th_t_in_w: Thm) : Thm =
      let
        val c = ctx_of th_t_in_w
        val th_imp = Weak c (inst (lo_class w) (inst (lo_class t) thm_in_imp_set))
      in
        MP th_t_in_w th_imp
      end

    val th_def_sv = Thm.KernelDef def_reduced_var_subst_cert [lvt, lvx, lvv, lvu]
    val eSV = eSubstVar (ctt, ctx, ctv)
    val fm_v_eq_x = Eq ctv ctx
    val fm_v_neq_x = Neg fm_v_eq_x
    val fm_u_in_t = In ctu ctt
    val fm_u_in_v = In ctu ctv
    val fm_sv_br1 = And fm_v_eq_x fm_u_in_t
    val fm_sv_br2 = And fm_v_neq_x fm_u_in_v
    val fm_sv_body = Or fm_sv_br1 fm_sv_br2
    val b_sv = (ClassBound vu fm_sv_body)
    val eKappaSV = CKappa (b_sv)

    val th_sv_inst =
      inst (lo_class ctv) (inst (lo_class ctx) (inst (lo_class ctt) th_def_sv))
    val th_lis_sv =
      inst (lo_class eKappaSV) (inst (lo_class eSV) (LeftInSoundAx lvP lvQ lvz))
    val th_u_in_sv_iff_k = inst (lo_class ctu) (MP th_sv_inst th_lis_sv)
    val th_u_in_k_iff = ComprAx b_sv
    val fm_u_in_sv = In ctu eSV

    (* Hit law: [v = x] |- SubstVar(t, x, v) = t *)
    val c_hit = ctx1 fm_v_eq_x
    val c_u_sv_hit = Ctx_EQuote (XCtx_of_formulas [fm_u_in_sv, fm_v_eq_x])
    val th_uh1_in_sv = InCtx c_hit (Ident Fau fm_u_in_sv)
    val th_uh1_in_k = def_to_elim (Weak c_u_sv_hit th_u_in_sv_iff_k) th_uh1_in_sv
    val th_uh1_or =
      and_elim2_I (def_to_elim (Weak c_u_sv_hit th_u_in_k_iff) th_uh1_in_k)

    val th_br1_hit_u_t = and_elim2_I (InCtx c_u_sv_hit (Ident Fau fm_sv_br1))

    val c_br2_hit = Ctx_EQuote (XCtx_of_formulas [fm_sv_br2, fm_u_in_sv, fm_v_eq_x])
    val th_br2_hit_neq = and_elim1_I (InCtx c_u_sv_hit (Ident Fau fm_sv_br2))
    val th_br2_hit_eq =
      Weak (Ctx_EQuote (XCtx_of_formulas [fm_sv_br2, fm_u_in_sv])) (Ident Fau fm_v_eq_x)
    val th_br2_hit_bot =
      MP th_br2_hit_eq (MP th_br2_hit_neq (A9 c_br2_hit fm_v_eq_x))
    val th_br2_hit_u_t = MP th_br2_hit_bot (A11 c_br2_hit fm_u_in_t)

    val th_uh1_u_in_t =
      MP th_uh1_or (ImplR (OrL th_br1_hit_u_t th_br2_hit_u_t))
    val th_hit_sv_sub_t =
      def_to_intro
        (Weak c_hit (inst (lo_class ctt) (inst (lo_class eSV) (Thm.SubDef lvP lvQ lvu))))
        (close_forall vu th_uh1_u_in_t)

    val c_u_t_hit = Ctx_EQuote (XCtx_of_formulas [fm_u_in_t, fm_v_eq_x])
    val th_uh2_in_t = InCtx c_hit (Ident Fau fm_u_in_t)
    val th_uh2_u_set = in_to_set ctu ctt th_uh2_in_t
    val th_uh2_eq = Weak (ctx1 fm_u_in_t) (Ident Fau fm_v_eq_x)
    val th_uh2_or =
      Or1R (Fm_EQuote fm_sv_br2) (AndR th_uh2_eq th_uh2_in_t)
    val th_uh2_in_k =
      def_to_intro (Weak c_u_t_hit th_u_in_k_iff) (AndR th_uh2_u_set th_uh2_or)
    val th_uh2_in_sv =
      def_to_intro (Weak c_u_t_hit th_u_in_sv_iff_k) th_uh2_in_k
    val th_hit_t_sub_sv =
      def_to_intro
        (Weak c_hit (inst (lo_class eSV) (inst (lo_class ctt) (Thm.SubDef lvP lvQ lvu))))
        (close_forall vu th_uh2_in_sv)

    val th_hit_sv_eq_t =
      def_to_intro
        (Weak c_hit (inst (lo_class ctt) (inst (lo_class eSV) (Thm.EqDef lvP lvQ))))
        (AndR th_hit_sv_sub_t th_hit_t_sub_sv)
    val th_hit_impl = ImplR th_hit_sv_eq_t
    val th_sv_hit =
      close_forall_direct vt (close_forall_direct vx (close_forall_direct vv th_hit_impl))

    (* Miss law: [~(v = x)] |- SubstVar(t, x, v) = v *)
    val c_miss = ctx1 fm_v_neq_x
    val c_u_sv_miss = Ctx_EQuote (XCtx_of_formulas [fm_u_in_sv, fm_v_neq_x])
    val th_um1_in_sv = InCtx c_miss (Ident Fau fm_u_in_sv)
    val th_um1_in_k = def_to_elim (Weak c_u_sv_miss th_u_in_sv_iff_k) th_um1_in_sv
    val th_um1_or =
      and_elim2_I (def_to_elim (Weak c_u_sv_miss th_u_in_k_iff) th_um1_in_k)

    val c_br1_miss = Ctx_EQuote (XCtx_of_formulas [fm_sv_br1, fm_u_in_sv, fm_v_neq_x])
    val th_br1_miss_eq = and_elim1_I (InCtx c_u_sv_miss (Ident Fau fm_sv_br1))
    val th_br1_miss_neq =
      Weak (Ctx_EQuote (XCtx_of_formulas [fm_sv_br1, fm_u_in_sv])) (Ident Fau fm_v_neq_x)
    val th_br1_miss_bot =
      MP th_br1_miss_eq (MP th_br1_miss_neq (A9 c_br1_miss fm_v_eq_x))
    val th_br1_miss_u_v = MP th_br1_miss_bot (A11 c_br1_miss fm_u_in_v)

    val th_br2_miss_u_v = and_elim2_I (InCtx c_u_sv_miss (Ident Fau fm_sv_br2))

    val th_um1_u_in_v =
      MP th_um1_or (ImplR (OrL th_br1_miss_u_v th_br2_miss_u_v))
    val th_miss_sv_sub_v =
      def_to_intro
        (Weak c_miss (inst (lo_class ctv) (inst (lo_class eSV) (Thm.SubDef lvP lvQ lvu))))
        (close_forall vu th_um1_u_in_v)

    val c_u_v_miss = Ctx_EQuote (XCtx_of_formulas [fm_u_in_v, fm_v_neq_x])
    val th_um2_in_v = InCtx c_miss (Ident Fau fm_u_in_v)
    val th_um2_u_set = in_to_set ctu ctv th_um2_in_v
    val th_um2_neq = Weak (ctx1 fm_u_in_v) (Ident Fau fm_v_neq_x)
    val th_um2_or =
      Or2R (Fm_EQuote fm_sv_br1) (AndR th_um2_neq th_um2_in_v)
    val th_um2_in_k =
      def_to_intro (Weak c_u_v_miss th_u_in_k_iff) (AndR th_um2_u_set th_um2_or)
    val th_um2_in_sv =
      def_to_intro (Weak c_u_v_miss th_u_in_sv_iff_k) th_um2_in_k
    val th_miss_v_sub_sv =
      def_to_intro
        (Weak c_miss (inst (lo_class eSV) (inst (lo_class ctv) (Thm.SubDef lvP lvQ lvu))))
        (close_forall vu th_um2_in_sv)

    val th_miss_sv_eq_v =
      def_to_intro
        (Weak c_miss (inst (lo_class ctv) (inst (lo_class eSV) (Thm.EqDef lvP lvQ))))
        (AndR th_miss_sv_sub_v th_miss_v_sub_sv)
    val th_miss_impl = ImplR th_miss_sv_eq_v
    val th_sv_miss =
      close_forall_direct vt (close_forall_direct vx (close_forall_direct vv th_miss_impl))

    val th_sv_laws =
      close_forall_direct vt
        (close_forall_direct vx
          (close_forall_direct vv (AndR th_hit_impl th_miss_impl)))

    (* Idempotent self-substitution law:
       forall x v, SubstVar(x, x, v) = v
       Proved constructively from A12 (excluded middle on v = x \/ ~(v = x))
       combining th_sv_hit (instantiated over fresh P, Q, R) with EqDef symmetry
       and th_sv_miss (instantiated over fresh P, Q, R). *)
    val eSV_xx = eSubstVar (ctx, ctx, ctv)
    val th_sv_hit_PQR =
      close_forall_direct vP
        (close_forall_direct vQ
          (close_forall_direct vR
            (inst (lo_class ctR) (inst (lo_class ctQ) (inst (lo_class ctP) th_sv_hit)))))
    val th_sv_miss_PQR =
      close_forall_direct vP
        (close_forall_direct vQ
          (close_forall_direct vR
            (inst (lo_class ctR) (inst (lo_class ctQ) (inst (lo_class ctP) th_sv_miss)))))
    val th_hit_xx =
      MP (Ident Fau fm_v_eq_x)
         (Weak c_hit (inst (lo_class ctv) (inst (lo_class ctx) (inst (lo_class ctx) th_sv_hit_PQR))))
    (* [v = x] |- SubstVar(x, x, v) = x; since v = x, x = v, hence SubstVar(x, x, v) = v *)
    val th_eq_sym_PQ =
      close_forall_direct vP
        (close_forall_direct vQ
          (inst (lo_class ctQ) (inst (lo_class ctP) thm_eq_sym)))
    val th_v_eq_x_sym =
      MP (Ident Fau fm_v_eq_x)
         (Weak c_hit (inst (lo_class ctx) (inst (lo_class ctv) th_eq_sym_PQ)))
    val th_eq_trans_PQR =
      close_forall_direct vP
        (close_forall_direct vQ
          (close_forall_direct vR
            (inst (lo_class ctR) (inst (lo_class ctQ) (inst (lo_class ctP) thm_eq_trans)))))
    val th_hit_xx_eq_v =
      MP (AndR th_hit_xx th_v_eq_x_sym)
         (Weak c_hit
           (inst (lo_class ctv)
             (inst (lo_class ctx)
               (inst (lo_class eSV_xx) th_eq_trans_PQR))))
    val th_miss_xx_eq_v =
      MP (Ident Fau fm_v_neq_x)
         (Weak c_miss (inst (lo_class ctv) (inst (lo_class ctx) (inst (lo_class ctx) th_sv_miss_PQR))))
    val th_or_xx_eq_v = OrL th_hit_xx_eq_v th_miss_xx_eq_v
    val th_sv_xx_eq_v =
      MP (A12 ectx fm_v_eq_x) (ImplR th_or_xx_eq_v)
    val th_sv_idemp_self =
      close_forall_direct vx (close_forall_direct vv th_sv_xx_eq_v)

    (* Diagonal substitution law:
       forall a x, SubstVar(a, x, x) = a *)
    val th_x_eq_x = inst (lo_class ctx) thm_eq_refl
    val th_sv_axx_eq_a =
      MP th_x_eq_x
         (inst (lo_class ctx) (inst (lo_class ctx) (inst (lo_class cta) th_sv_hit_PQR)))
    val th_sv_chain_same =
      close_forall_direct va (close_forall_direct vx th_sv_axx_eq_a)
    val th_sv_laws_full =
      AndR th_sv_laws (AndR th_sv_idemp_self th_sv_chain_same)

    (* Unary vs. Binary Intersection Inclusion Lemma:
       forall K A B, ((A in K) /\ (B in K)) -> (Inter(K) c= (A n B))
       Proves in MKTD1-system that the unary intersection Inter(K) of a class K
       containing A and B is a subclass of the binary intersection (A n B). *)
    val eInterK = EInject (CHInter ctK)
    val eAnB = EInject (CHBinInter (ctA, ctB))
    val fm_AB_in_K = And (In ctA ctK) (In ctB ctK)
    val c_AB_in_K = ctx1 fm_AB_in_K
    val th_AB_id = Ident Fau fm_AB_in_K
    val th_A_in_K = and_elim1_I th_AB_id
    val th_B_in_K = and_elim2_I th_AB_id

    val fm_y_in_K_imp_u = Impl (In cty ctK) (In ctu cty)
    val fm_all_y_in_K = Fora (TyVariable_id (vy, TClass)) fm_y_in_K_imp_u
    val b_inter_K = (ClassBound vu fm_all_y_in_K)
    val eKappaInterK = CKappa (b_inter_K)
    val th_uinter_def = inst (lo_class ctK) (Thm.UnaryInterDef lvK lvu lvy)
    val th_lis_uinter =
      inst (lo_class eKappaInterK) (inst (lo_class eInterK) (LeftInSoundAx lvP lvQ lvz))
    val th_u_in_inter_iff_k = inst (lo_class ctu) (MP th_uinter_def th_lis_uinter)
    val th_u_in_k_inter_iff = ComprAx b_inter_K

    val fm_u_in_InterK = In ctu eInterK
    val c_u_InterK = Ctx_EQuote (XCtx_of_formulas [fm_u_in_InterK, fm_AB_in_K])
    val th_ui_in = InCtx c_AB_in_K (Ident Fau fm_u_in_InterK)
    val th_ui_in_k = def_to_elim (Weak c_u_InterK th_u_in_inter_iff_k) th_ui_in
    val th_ui_all_y =
      and_elim2_I (def_to_elim (Weak c_u_InterK th_u_in_k_inter_iff) th_ui_in_k)
    val th_ui_u_in_A =
      MP (Weak (ctx1 fm_u_in_InterK) th_A_in_K)
         (inst (lo_class ctA) th_ui_all_y)
    val th_ui_u_in_B =
      MP (Weak (ctx1 fm_u_in_InterK) th_B_in_K)
         (inst (lo_class ctB) th_ui_all_y)
    val th_ui_u_in_AnB =
      def_to_intro
        (Weak c_u_InterK
          (inst (lo_class ctu) (inst (lo_class ctB) (inst (lo_class ctA) thm_in_bininter_iff))))
        (AndR th_ui_u_in_A th_ui_u_in_B)
    val th_InterK_sub_AnB =
      def_to_intro
        (Weak c_AB_in_K (inst (lo_class eAnB) (inst (lo_class eInterK) (Thm.SubDef lvP lvQ lvu))))
        (close_forall vu th_ui_u_in_AnB)
    val th_uinter_sub_bininter =
      close_forall_direct vK
        (close_forall_direct vA (close_forall vB th_InterK_sub_AnB))
  in
    (th_def_sv,
     th_sv_hit,
     th_sv_miss,
     th_sv_laws_full,
     th_sv_idemp_self,
     th_sv_chain_same,
     th_uinter_sub_bininter)
  end;
val thm_reduced_var_subst_laws = Thm.name_theorem "thm_reduced_var_subst_laws" thm_reduced_var_subst_laws;  (* #8220: cited by name *)

val _ =
  List.app
    (fn th => verify_meta_or_incompleteness_opt_prf (SOME th))
    [thm_def_reduced_var_subst,
     thm_reduced_var_subst_hit,
     thm_reduced_var_subst_miss,
     thm_reduced_var_subst_laws,
     thm_reduced_var_subst_idempotent_self,
     thm_reduced_var_subst_chain_same_var,
     thm_unary_inter_subclass_bininter];

fun reduced_var_subst_def_entry_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_reduced_var_subst_cert;

val reduced_var_subst_laws_thm_entry_fm : unit -> Truth.Expression =
  thm_to_entry_fm thm_reduced_var_subst_laws;

(* ========================================================================== *)
(* SECTION 14: GENUINE KERNEL PROOFS FOR SECTION 3 ORDINAL, INDUCTION,        *)
(*             TRANSITIVE CLASS INDUCTION, AND PI-MODEL THEOREMS              *)
(*                                                                            *)
(* Eliminates placeholder AST annotations in the manual by deriving genuine   *)
(* machine-checked Thm witnesses in MKTD1-system for:                         *)
(*   - thm_universal_class_inductive (thm_3_58_v_inductive : Ind(V))        *)
(*   - thm_omega_inductive (thm_3_59_omega_inductive : Ind(omega))         *)
(*   - thm_ordinals_inductive (thm_3_60_on_inductive : Ind(On))            *)
(*   - thm_omega_transitive (thm_3_61_omega_transitive : Tr(omega))        *)
(*   - thm_omega_ordinal (thm_3_62_omega_ordinal : Ord(omega))             *)
(*   - thm_omega_in_ordinals (thm_3_63_omega_in_on : omega in On)           *)
(*   - thm_transitive_class_induction (thm_3_71_transitive_class_induction) *)
(* ========================================================================== *)

val (
  thm_3_11_intensionality,
  thm_3_37_family_eval_when_defined,
  thm_3_58_v_inductive,
  thm_3_59_omega_inductive,
  thm_3_60_on_inductive,
  thm_3_61_omega_transitive,
  thm_3_62_omega_ordinal,
  thm_3_63_omega_in_on,
  thm_3_64_is_cardinal_def,
  thm_cardinality_of_universal_class,
  thm_3_66_on_card_sub_on,
  thm_3_67_v_not_cardinal,
  thm_3_71_transitive_class_induction,
  thm_3_77_dunaev_pr1_sub,
  thm_3_78_dunaev_pr2_sub,
  thm_dunaev_opair_injective,
  thm_numeral_tags_distinct,
  thm_not_in_self,
  thm_burali_forti_on_proper,
  thm_v_is_proper_class
) =
  let
    open GlobVar
    open ThmWithPrf
    val lva = LVariable_id va
    val lvb = LVariable_id vb
    val lvs = LVariable_id vs
    val lvu = LVariable_id vu
    val lvx = LVariable_id vx
    val lvy = LVariable_id vy
    val lvz = LVariable_id vz
    val lvA = LVariable_id vA
    val lvB = LVariable_id vB
    val lvC = LVariable_id vC
    val lvF = LVariable_id vF
    val lvK = LVariable_id vK
    val lvP = LVariable_id vP
    val lvQ = LVariable_id vQ
    val lvW = LVariable_id vW
    val lvX = LVariable_id vX
    val lvY = LVariable_id vY

    fun lo_class c = EInject (HLO (VClass c))
    fun ctx1 f = Ctx_EQuote (XCtx_of_formulas [f])
    fun def_to_elim (th_iff: Thm) : Thm -> Thm =
      impl_to_infer (iff_elim_right_I th_iff)
    fun close_forall (v: Variable) (th_in_ctx: Thm) : Thm =
      let
        val th_impl = ImplR th_in_ctx
        val fm_impl =
          case Thm.Stmt_Expression th_impl of
            EInject (HA (ApStmt (_, _, f))) => Fm_Unquote f
          | _ => raise Fail "close_forall: unexpected statement shape"
      in
        ForaR (Fm_EQuote fm_impl) v v TClass th_impl
      end
    fun close_forall_direct (v: Variable) (th_body: Thm) : Thm =
      let
        val fm_body =
          case Thm.Stmt_Expression th_body of
            EInject (HA (ApStmt (_, _, f))) => Fm_Unquote f
          | _ => raise Fail "close_forall_direct: unexpected statement shape"
      in
        ForaR (Fm_EQuote fm_body) v v TClass th_body
      end
    fun in_to_set (t: Class.Expression) (w: Class.Expression) (th_t_in_w: Thm) : Thm =
      let
        val c = ctx_of th_t_in_w
        val th_imp = Weak c (inst (lo_class w) (inst (lo_class t) thm_in_imp_set))
      in
        MP th_t_in_w th_imp
      end
    val th_bininter_iff_PQ =
      let
        val th1 = inst (lo_class ctP) thm_in_bininter_iff
        val th2 = inst (lo_class ctQ) th1
        val th3 = inst (lo_class ctz) th2
      in
        close_forall_direct vP (close_forall_direct vQ (close_forall_direct vz th3))
      end
    fun bininter_iff_at (t1: Class.Expression) (t2: Class.Expression) (tx: Class.Expression) : Thm =
      inst (lo_class tx) (inst (lo_class t2) (inst (lo_class t1) th_bininter_iff_PQ))
    val th_in_power_iff_PX =
      close_forall_direct vP
        (close_forall_direct vx
          (inst (lo_class ctx) (inst (lo_class ctP) thm_in_power_iff)))

    (* ---------------------------------------------------------------------- *)
    (* 0. thm_intensionality (classified as Theorem: admissible):         *)
    (*    forall X Y, ((X set) /\ (Y set)) ->                                 *)
    (*      ((forall W, ((X in W) <-> (Y in W))) -> (X = Y))                  *)
    (* ---------------------------------------------------------------------- *)
    val fm_XY_set = And (Set ctX) (Set ctY)
    val fm_all_W_iff =
      Fora (TyVariable_id (vW, TClass)) (Iff (In ctX ctW) (In ctY ctW))
    val c_int = Ctx_EQuote (XCtx_of_formulas [fm_all_W_iff, fm_XY_set])
    val th_int_all_W = InCtx (ctx1 fm_XY_set) (Ident Fau fm_all_W_iff)
    val th_int_XY_set = Weak (ctx1 fm_all_W_iff) (Ident Fau fm_XY_set)
    val th_int_X_set = and_elim1_I th_int_XY_set
    val b_SX = (ClassBound vu (Eq ctu ctX))
    val eSX = CKappa (b_SX)
    val th_u_in_SX_iff = close_forall_direct vu (ComprAx b_SX)
    val th_int_X_eq_X = Weak c_int (inst (lo_class ctX) thm_eq_refl)
    val th_int_X_in_SX =
      def_to_intro
        (Weak c_int (inst (lo_class ctX) th_u_in_SX_iff))
        (AndR th_int_X_set th_int_X_eq_X)
    val th_int_SX_iff = inst (lo_class eSX) th_int_all_W
    val th_int_Y_in_SX = def_to_elim th_int_SX_iff th_int_X_in_SX
    val th_int_Y_eq_X =
      and_elim2_I
        (def_to_elim (Weak c_int (inst (lo_class ctY) th_u_in_SX_iff)) th_int_Y_in_SX)
    val th_int_X_eq_Y =
      MP th_int_Y_eq_X
         (Weak c_int (inst (lo_class ctX) (inst (lo_class ctY) thm_eq_sym)))
    val th_3_11_intensionality =
      close_forall_direct vX
        (close_forall_direct vY (ImplR (ImplR th_int_X_eq_Y)))

    (* ---------------------------------------------------------------------- *)
    (* 2. thm_omega_inductive: Ind(omega)                                  *)
    (*    and leastness lemma: forall Q, Ind(Q) -> (omega c= Q)               *)
    (* ---------------------------------------------------------------------- *)
    val th_ind_def = EqSubst.expanded_cached def_inductive_class_cert [lvX, lva]
    val th_omega_def = Thm.KernelDef def_omega_cert [lvx, lvQ]
    val fm_Q_ind = EInject (HPInd ctQ)
    val c_Q_ind = ctx1 fm_Q_ind
    val th_Q_ind_unf =
      def_to_elim (Weak c_Q_ind (inst (lo_class ctQ) th_ind_def)) (Ident Fau fm_Q_ind)
    val th_Q_emp = and_elim1_I th_Q_ind_unf
    val th_fa_Q_emp = close_forall vQ th_Q_emp
    val th_emp_in_omega =
      def_to_intro (inst (lo_class eEmptySet) th_omega_def) th_fa_Q_emp

    val e_sng_a = EInject (CHSingleton cta)
    val e_succ_a = EInject (CHBinUnion (cta, e_sng_a))
    val fm_a_in_omega = In cta eOmega
    val c_a_omega = ctx1 fm_a_in_omega
    val c_Q_a_omega = Ctx_EQuote (XCtx_of_formulas [fm_Q_ind, fm_a_in_omega])
    val th_Qa_Q_ind = InCtx c_a_omega (Ident Fau fm_Q_ind)
    val th_Qa_a_omega = Weak c_Q_ind (Ident Fau fm_a_in_omega)
    val th_Qa_a_omega_unf =
      def_to_elim (Weak c_Q_a_omega (inst (lo_class cta) th_omega_def)) th_Qa_a_omega
    val th_Qa_a_in_Q = MP th_Qa_Q_ind (inst (lo_class ctQ) th_Qa_a_omega_unf)
    val th_Qa_Q_ind_unf =
      def_to_elim (Weak c_Q_a_omega (inst (lo_class ctQ) th_ind_def)) th_Qa_Q_ind
    val th_Qa_succ_in_Q =
      MP th_Qa_a_in_Q (inst (lo_class cta) (and_elim2_I th_Qa_Q_ind_unf))
    val th_a_omega_fa_Q = close_forall vQ th_Qa_succ_in_Q
    val th_a_omega_succ_in_omega =
      def_to_intro (Weak c_a_omega (inst (lo_class e_succ_a) th_omega_def)) th_a_omega_fa_Q
    val th_fa_a_omega_succ = close_forall va th_a_omega_succ_in_omega
    val th_3_59_omega_ind =
      def_to_intro
        (inst (lo_class eOmega) th_ind_def)
        (AndR th_emp_in_omega th_fa_a_omega_succ)

    (* Helper: [Ind(Q)] |- omega c= Q *)
    val fm_x_in_omega = In ctx eOmega
    val c_x_omega_Q = Ctx_EQuote (XCtx_of_formulas [fm_x_in_omega, fm_Q_ind])
    val th_xoQ_x_omega = InCtx c_Q_ind (Ident Fau fm_x_in_omega)
    val th_xoQ_Q_ind = Weak (ctx1 fm_x_in_omega) (Ident Fau fm_Q_ind)
    val th_xoQ_x_unf =
      def_to_elim (Weak c_x_omega_Q (inst (lo_class ctx) th_omega_def)) th_xoQ_x_omega
    val th_xoQ_x_in_Q = MP th_xoQ_Q_ind (inst (lo_class ctQ) th_xoQ_x_unf)
    val th_Q_ind_omega_sub_Q =
      def_to_intro
        (Weak c_Q_ind (inst (lo_class ctQ) (inst (lo_class eOmega) (Thm.SubDef lvP lvX lvx))))
        (close_forall vx th_xoQ_x_in_Q)

    (* ---------------------------------------------------------------------- *)
    (* 3. thm_omega_transitive (Tr(omega)),                                *)
    (*    thm_omega_ordinal (Ord(omega)), and                              *)
    (*    thm_omega_in_ordinals (omega in On)                               *)
    (*    Proved by Peano induction on                                        *)
    (*      T3 = { u : Class | (u in omega) /\ ((u c= omega) /\ Ord(u)) }     *)
    (*    which simultaneously establishes a c= omega and Ord(a) for all      *)
    (*    a in omega without needing any union-set axiom!                     *)
    (* ---------------------------------------------------------------------- *)
    val th_emp_sub_omega = inst (lo_class eOmega) thm_emptyset_subclass_all
    val th_emp_set =
      MP (AndR th_emp_sub_omega (OmegaSetAx ()))
         (inst (lo_class eOmega) (inst (lo_class eEmptySet) (HeredityAx lvA lvB)))
    val fm_u_T3_body =
      And (In ctu eOmega) (And (Sub ctu eOmega) (EInject (HPOrd ctu)))
    val b_T3 = (ClassBound vu fm_u_T3_body)
    val eT3 = CKappa (b_T3)
    val th_u_in_T3_iff = close_forall_direct vu (ComprAx b_T3)

    val th_emp_in_T3 =
      def_to_intro
        (inst (lo_class eEmptySet) th_u_in_T3_iff)
        (AndR th_emp_set (AndR th_emp_in_omega (AndR th_emp_sub_omega thm_emptyset_is_ordinal)))

    val fm_a_in_T3 = In cta eT3
    val c_a_T3 = ctx1 fm_a_in_T3
    val th_aT3_unf =
      and_elim2_I
        (def_to_elim (Weak c_a_T3 (inst (lo_class cta) th_u_in_T3_iff)) (Ident Fau fm_a_in_T3))
    val th_aT3_in_omega = and_elim1_I th_aT3_unf
    val th_aT3_rest = and_elim2_I th_aT3_unf
    val th_aT3_sub_omega = and_elim1_I th_aT3_rest
    val th_aT3_ord = and_elim2_I th_aT3_rest
    val th_aT3_succ_in_omega =
      MP th_aT3_in_omega (Weak c_a_T3 (inst (lo_class cta) th_fa_a_omega_succ))
    val th_aT3_succ_set = in_to_set e_succ_a eOmega th_aT3_succ_in_omega
    val th_aT3_succ_ord =
      MP th_aT3_ord (Weak c_a_T3 (inst (lo_class cta) thm_ord_succ_is_ordinal))

    (* Show (a u {a}) c= omega in c_a_T3:
       for any x in (a u {a}), either x in a (hence x in omega by a c= omega)
       or x in {a} (hence x = a, so x in omega by LeftInSoundAx and a in omega). *)
    val fm_x_in_a = In ctx cta
    val fm_x_in_sng_a = In ctx e_sng_a
    val fm_x_in_succ_a = In ctx e_succ_a
    val b_bu_a = (ClassBound vx (Or fm_x_in_a fm_x_in_sng_a))
    val eK_bu_a = CKappa (b_bu_a)
    val th_bu_a_def =
      inst (lo_class e_sng_a) (inst (lo_class cta) (Thm.BinUnionDef lvA lvB lvx))
    val th_lis_bu_a =
      inst (lo_class eK_bu_a) (inst (lo_class e_succ_a) (LeftInSoundAx lvX lvY lvz))
    val th_x_in_succ_a_iff_k = inst (lo_class ctx) (MP th_bu_a_def th_lis_bu_a)
    val th_x_in_k_bu_a_iff = ComprAx b_bu_a

    val b_sng_a = (ClassBound vx (Eq ctx cta))
    val eK_sng_a = CKappa (b_sng_a)
    val th_sng_a_def = inst (lo_class cta) (Thm.SingletonSetDef lva lvx)
    val th_lis_sng_a =
      inst (lo_class eK_sng_a) (inst (lo_class e_sng_a) (LeftInSoundAx lvX lvY lvz))
    val th_x_in_sng_a_iff_k = inst (lo_class ctx) (MP th_sng_a_def th_lis_sng_a)
    val th_x_in_k_sng_a_iff = ComprAx b_sng_a

    val c_xsucc_T3 = Ctx_EQuote (XCtx_of_formulas [fm_x_in_succ_a, fm_a_in_T3])
    val th_xsT3_in_succ = InCtx c_a_T3 (Ident Fau fm_x_in_succ_a)
    val th_xsT3_in_k =
      def_to_elim (Weak c_xsucc_T3 th_x_in_succ_a_iff_k) th_xsT3_in_succ
    val th_xsT3_or =
      and_elim2_I (def_to_elim (Weak c_xsucc_T3 th_x_in_k_bu_a_iff) th_xsT3_in_k)

    (* Branch 1: [x in a, x in (a u {a}), a in T3] |- x in omega *)
    val c_b1_T3 = Ctx_EQuote (XCtx_of_formulas [fm_x_in_a, fm_x_in_succ_a, fm_a_in_T3])
    val th_b1_x_in_a = InCtx c_xsucc_T3 (Ident Fau fm_x_in_a)
    val th_b1_a_sub_unf =
      def_to_elim
        (Weak c_b1_T3 (inst (lo_class eOmega) (inst (lo_class cta) (Thm.SubDef lvP lvQ lvx))))
        (Weak (Ctx_EQuote (XCtx_of_formulas [fm_x_in_a, fm_x_in_succ_a])) th_aT3_sub_omega)
    val th_b1_x_in_omega = MP th_b1_x_in_a (inst (lo_class ctx) th_b1_a_sub_unf)

    (* Branch 2: [x in {a}, x in (a u {a}), a in T3] |- x in omega *)
    val c_b2_T3 = Ctx_EQuote (XCtx_of_formulas [fm_x_in_sng_a, fm_x_in_succ_a, fm_a_in_T3])
    val th_b2_x_in_sng = InCtx c_xsucc_T3 (Ident Fau fm_x_in_sng_a)
    val th_b2_in_k =
      def_to_elim (Weak c_b2_T3 th_x_in_sng_a_iff_k) th_b2_x_in_sng
    val th_b2_x_eq_a =
      and_elim2_I (def_to_elim (Weak c_b2_T3 th_x_in_k_sng_a_iff) th_b2_in_k)
    val th_ris_x_a =
      inst (lo_class cta) (inst (lo_class ctx) (RightInSoundAx lvP lvQ lvX))
    val th_b2_fa_X = MP th_b2_x_eq_a (Weak c_b2_T3 th_ris_x_a)
    val th_b2_a_in_omega =
      Weak (Ctx_EQuote (XCtx_of_formulas [fm_x_in_sng_a, fm_x_in_succ_a])) th_aT3_in_omega
    val th_b2_x_in_omega =
      def_to_intro (inst (lo_class eOmega) th_b2_fa_X) th_b2_a_in_omega

    val th_xsT3_x_in_omega =
      MP th_xsT3_or (ImplR (OrL th_b1_x_in_omega th_b2_x_in_omega))
    val th_aT3_succ_sub_omega =
      def_to_intro
        (Weak c_a_T3 (inst (lo_class eOmega) (inst (lo_class e_succ_a) (Thm.SubDef lvP lvQ lvx))))
        (close_forall vx th_xsT3_x_in_omega)
    val th_aT3_succ_in_T3 =
      def_to_intro
        (Weak c_a_T3 (inst (lo_class e_succ_a) th_u_in_T3_iff))
        (AndR th_aT3_succ_set
          (AndR th_aT3_succ_in_omega (AndR th_aT3_succ_sub_omega th_aT3_succ_ord)))
    val th_T3_ind =
      def_to_intro
        (inst (lo_class eT3) th_ind_def)
        (AndR th_emp_in_T3 (close_forall va th_aT3_succ_in_T3))
    val th_omega_sub_T3 =
      MP th_T3_ind (inst (lo_class eT3) (close_forall vQ th_Q_ind_omega_sub_Q))
    val th_omega_sub_T3_unf =
      def_to_elim
        (inst (lo_class eT3) (inst (lo_class eOmega) (Thm.SubDef lvP lvQ lva)))
        th_omega_sub_T3

    (* Conclude Tr(omega): for all a in omega, a in T3, hence a c= omega *)
    val th_a_omega_in_T3 =
      MP (Ident Fau fm_a_in_omega)
         (Weak c_a_omega (inst (lo_class cta) th_omega_sub_T3_unf))
    val th_a_omega_T3_unf =
      and_elim2_I
        (and_elim2_I
          (def_to_elim (Weak c_a_omega (inst (lo_class cta) th_u_in_T3_iff)) th_a_omega_in_T3))
    val th_a_omega_sub_omega = and_elim1_I th_a_omega_T3_unf
    val th_a_omega_ord = and_elim2_I th_a_omega_T3_unf
    val th_3_61_omega_tr =
      def_to_intro
        (inst (lo_class eOmega) (Thm.TransDef lvA lva))
        (close_forall va th_a_omega_sub_omega)

    (* thm_omega_ordinal: Ord(omega)
       Every a in omega is in T3, hence Ord(a), hence Tr(a)! *)
    val th_a_omega_tr =
      and_elim1_I
        (def_to_elim (Weak c_a_omega (inst (lo_class cta) (Thm.OrdDef lvA lvb))) th_a_omega_ord)
    val th_3_62_omega_ord =
      def_to_intro
        (inst (lo_class eOmega) (Thm.OrdDef lvA lva))
        (AndR th_3_61_omega_tr (close_forall va th_a_omega_tr))

    (* thm_omega_in_ordinals: omega in On *)
    val th_3_63_omega_in_on =
      MP (AndR (OmegaSetAx ()) th_3_62_omega_ord)
         (inst (lo_class eOmega) thm_set_ord_to_in_on)

    (* ---------------------------------------------------------------------- *)
    (* 4. thm_ordinals_inductive: Ind(On)                                  *)
    (*    Proved without Union-Set Axiom via a u {a} c= Pow(a) for Tr(a),     *)
    (*    PowSetAx(a), and HeredityAx!                                        *)
    (* ---------------------------------------------------------------------- *)
    val th_emp_in_On =
      MP (AndR th_emp_set thm_emptyset_is_ordinal)
         (inst (lo_class eEmptySet) thm_set_ord_to_in_on)
    val fm_a_in_On = In cta eOn
    val c_a_On = ctx1 fm_a_in_On
    val th_aOn_id = Ident Fau fm_a_in_On
    val th_aOn_set =
      MP th_aOn_id (Weak c_a_On (inst (lo_class cta) thm_in_on_to_set))
    val th_aOn_ord =
      MP th_aOn_id (Weak c_a_On (inst (lo_class cta) thm_in_on_to_ordinal))
    val th_aOn_succ_ord =
      MP th_aOn_ord (Weak c_a_On (inst (lo_class cta) thm_ord_succ_is_ordinal))
    val th_aOn_tr =
      and_elim1_I
        (def_to_elim (Weak c_a_On (inst (lo_class cta) (Thm.OrdDef lvA lvb))) th_aOn_ord)
    val e_pow_a = EInject (CHPower cta)
    val th_aOn_succ_sub_pow =
      MP th_aOn_tr (Weak c_a_On (inst (lo_class cta) thm_transitive_successor_sub_power))
    val th_aOn_pow_set = MP th_aOn_set (Weak c_a_On (PowSetAx cta))
    val th_aOn_succ_set =
      MP (AndR th_aOn_succ_sub_pow th_aOn_pow_set)
         (Weak c_a_On (inst (lo_class e_pow_a) (inst (lo_class e_succ_a) (HeredityAx lvP lvQ))))
    val th_aOn_succ_in_On =
      MP (AndR th_aOn_succ_set th_aOn_succ_ord)
         (Weak c_a_On (inst (lo_class e_succ_a) thm_set_ord_to_in_on))
    val th_3_60_on_ind =
      def_to_intro
        (inst (lo_class eOn) th_ind_def)
        (AndR th_emp_in_On (close_forall va th_aOn_succ_in_On))

    (* ---------------------------------------------------------------------- *)
    (* 5. thm_universal_class_not_cardinal: ~(V cardinal)                    *)
    (*    Proved from first principles via c1 = {0}, c2 = {{0}}:              *)
    (*    c2 in V, ~Tr(c2), hence ~(c2 in On), whereas |K| c= On for all K.   *)
    (* ---------------------------------------------------------------------- *)
    val th_sng_intro_ax =
      let
        val fm_set_and_eq = And (Set ctx) (Eq ctx cta)
        val c_se = ctx1 fm_set_and_eq
        val th_in_k = def_to_intro (Weak c_se th_x_in_k_sng_a_iff) (Ident Fau fm_set_and_eq)
        val th_in_sng = def_to_intro (Weak c_se th_x_in_sng_a_iff_k) th_in_k
      in
        close_forall_direct va (close_forall vx th_in_sng)
      end
    val th_sng_elim_ax =
      let
        val c_in = ctx1 fm_x_in_sng_a
        val th_in_k = def_to_elim (Weak c_in th_x_in_sng_a_iff_k) (Ident Fau fm_x_in_sng_a)
        val th_eq = and_elim2_I (def_to_elim (Weak c_in th_x_in_k_sng_a_iff) th_in_k)
      in
        close_forall_direct va (close_forall vx th_eq)
      end

    val e_c1 = EInject (CHSingleton eEmptySet)
    val e_c2 = EInject (CHSingleton e_c1)
    val th_emp_in_V =
      MP th_emp_set (inst (lo_class eEmptySet) (v_universe_lemma_set_to_in_v ()))
    val th_c1_in_V =
      and_elim1_I
        (MP (AndR (v_universe_lemma_6_pairful ()) th_emp_in_V)
            (inst (lo_class eEmptySet) (inst (lo_class eSets) thm_step1b_singleton_and_step_pair_in_u)))
    val th_c1_set = in_to_set e_c1 eSets th_c1_in_V
    val th_c2_in_V =
      and_elim1_I
        (MP (AndR (v_universe_lemma_6_pairful ()) th_c1_in_V)
            (inst (lo_class e_c1) (inst (lo_class eSets) thm_step1b_singleton_and_step_pair_in_u)))
    val th_emp_in_c1 =
      MP (AndR th_emp_set (inst (lo_class eEmptySet) thm_eq_refl))
         (inst (lo_class eEmptySet) (inst (lo_class eEmptySet) th_sng_intro_ax))
    val th_c1_in_c2 =
      MP (AndR th_c1_set (inst (lo_class e_c1) thm_eq_refl))
         (inst (lo_class e_c1) (inst (lo_class e_c1) th_sng_intro_ax))

    (* Show [c2 in On] |- Bot *)
    val fm_c2_in_On = In e_c2 eOn
    val c_c2_On = ctx1 fm_c2_in_On
    val th_c2On_ord =
      MP (Ident Fau fm_c2_in_On)
         (Weak c_c2_On (inst (lo_class e_c2) thm_in_on_to_ordinal))
    val th_c2On_tr =
      and_elim1_I
        (def_to_elim (Weak c_c2_On (inst (lo_class e_c2) (Thm.OrdDef lvA lvb))) th_c2On_ord)
    val th_c2On_tr_unf =
      def_to_elim (Weak c_c2_On (inst (lo_class e_c2) (Thm.TransDef lvA lvb))) th_c2On_tr
    val th_c2On_c1_sub_c2 =
      MP (Weak c_c2_On th_c1_in_c2) (inst (lo_class e_c1) th_c2On_tr_unf)
    val th_c2On_c1_sub_c2_unf =
      def_to_elim
        (Weak c_c2_On (inst (lo_class e_c2) (inst (lo_class e_c1) (Thm.SubDef lvP lvQ lvx))))
        th_c2On_c1_sub_c2
    val th_c2On_emp_in_c2 =
      MP (Weak c_c2_On th_emp_in_c1) (inst (lo_class eEmptySet) th_c2On_c1_sub_c2_unf)
    val th_c2On_emp_eq_c1 =
      MP th_c2On_emp_in_c2
         (Weak c_c2_On (inst (lo_class eEmptySet) (inst (lo_class e_c1) th_sng_elim_ax)))
    val th_c2On_c1_eq_emp =
      MP th_c2On_emp_eq_c1
         (Weak c_c2_On (inst (lo_class e_c1) (inst (lo_class eEmptySet) thm_eq_sym)))
    val th_c2On_lis =
      MP th_c2On_c1_eq_emp
         (Weak c_c2_On (inst (lo_class eEmptySet) (inst (lo_class e_c1) (LeftInSoundAx lvP lvQ lvz))))
    val th_c2On_emp_in_emp =
      def_to_elim (inst (lo_class eEmptySet) th_c2On_lis) (Weak c_c2_On th_emp_in_c1)
    val th_c2On_not_emp =
      Weak c_c2_On (inst (lo_class eEmptySet) thm_not_in_emptyset)
    val th_c2On_bot =
      MP th_c2On_emp_in_emp (MP th_c2On_not_emp (A9 c_c2_On (In eEmptySet eEmptySet)))
    val th_c2_in_On_to_bot = ImplR th_c2On_bot

    (* Show [|K| = V] |- Bot *)
    val eCardK = EInject (CHCard ctK)
    val fm_cardK_eq_V = Eq eCardK eSets
    val c_cardK_V = ctx1 fm_cardK_eq_V
    val th_cKV_V_eq_cardK =
      MP (Ident Fau fm_cardK_eq_V)
         (Weak c_cardK_V (inst (lo_class eSets) (inst (lo_class eCardK) thm_eq_sym)))
    val th_cKV_lis_V =
      MP th_cKV_V_eq_cardK
         (Weak c_cardK_V (inst (lo_class eCardK) (inst (lo_class eSets) (LeftInSoundAx lvP lvQ lvz))))
    val th_cKV_c2_in_cardK =
      def_to_elim (inst (lo_class e_c2) th_cKV_lis_V) (Weak c_cardK_V th_c2_in_V)
    val th_card_def_K = inst (lo_class ctK) (Thm.CardinalityDef lvK lva)
    val eCardRhsK =
      case Thm.Stmt_Expression th_card_def_K of
        EInject (HA (ApStmt (_, _, f))) =>
          (case eqParts (Fm_Unquote f) of
               SOME (_, rhs) => rhs
             | NONE => raise Fail "thm_3_67_v_not_cardinal: unexpected CardinalityDef shape")
      | _ => raise Fail "thm_3_67_v_not_cardinal: unexpected CardinalityDef shape"
    val eCardInterPart =
      case eCardRhsK of
        EInject h => (case destCHBinInter h of
                          SOME (_, r) => r
                        | NONE => raise Fail "thm_3_67_v_not_cardinal: unexpected BinInter shape")
      | _ => raise Fail "thm_3_67_v_not_cardinal: unexpected BinInter shape"
    val th_cKV_lis_rhs =
      MP (Weak c_cardK_V th_card_def_K)
         (Weak c_cardK_V (inst (lo_class eCardRhsK) (inst (lo_class eCardK) (LeftInSoundAx lvP lvQ lvz))))
    val th_cKV_c2_in_rhs =
      def_to_elim (inst (lo_class e_c2) th_cKV_lis_rhs) th_cKV_c2_in_cardK
    val th_cKV_c2_in_On =
      and_elim1_I
        (def_to_elim
          (Weak c_cardK_V (bininter_iff_at eOn eCardInterPart e_c2))
          th_cKV_c2_in_rhs)
    val th_cKV_bot = MP th_cKV_c2_in_On (Weak c_cardK_V th_c2_in_On_to_bot)
    val th_ex_cardK_V_to_bot =
      ImplR (ExisL (Fm_EQuote fm_cardK_eq_V) vK vK TClass th_cKV_bot)

    val fm_V_card = EInject (HPCard eSets)
    val c_V_card = ctx1 fm_V_card
    val th_Vc_ex =
      def_to_elim
        (Weak c_V_card (inst (lo_class eSets) (Thm.IsCardinalDef lvC lvK)))
        (Ident Fau fm_V_card)
    val th_Vc_bot = MP th_Vc_ex (Weak c_V_card th_ex_cardK_V_to_bot)
    val th_3_67_v_not_card = NegR th_Vc_bot

    (* ---------------------------------------------------------------------- *)
    (* 6. thm_transitive_class_induction:                                   *)
    (*    forall K A, ((Tr(K) /\ ((K n Pow(A)) c= A)) -> (K c= A))            *)
    (*    Proved via EpsIndAx on W = { x : Class | (x in K) -> (x in A) }!    *)
    (* ---------------------------------------------------------------------- *)
    val ePowA = EInject (CHPower ctA)
    val eKnPowA = EInject (CHBinInter (ctK, ePowA))
    val fm_K_tr = EInject (HPTrans ctK)
    val fm_ind_step = Sub eKnPowA ctA
    val fm_tci_hyp = And fm_K_tr fm_ind_step
    val c_tci = ctx1 fm_tci_hyp
    val th_tci_id = Ident Fau fm_tci_hyp
    val th_tci_K_tr = and_elim1_I th_tci_id
    val th_tci_step = and_elim2_I th_tci_id

    val fm_x_in_K = In ctx ctK
    val fm_u_K_imp_A = Impl (In ctu ctK) (In ctu ctA)
    val b_W = (ClassBound vu fm_u_K_imp_A)
    val eW = CKappa (b_W)
    val ePowW = EInject (CHPower eW)
    val th_u_in_W_iff = close_forall_direct vu (ComprAx b_W)

    (* Show Pow(W) c= W in context c_tci *)
    val fm_x_in_PowW = In ctx ePowW
    val c_xK_PowW_tci = Ctx_EQuote (XCtx_of_formulas [fm_x_in_K, fm_x_in_PowW, fm_tci_hyp])
    val th_tci1_x_in_K =
      InCtx (Ctx_EQuote (XCtx_of_formulas [fm_x_in_PowW, fm_tci_hyp])) (Ident Fau fm_x_in_K)
    val th_tci1_x_in_PowW =
      Weak (ctx1 fm_x_in_K) (InCtx c_tci (Ident Fau fm_x_in_PowW))
    val th_tci1_x_set_sub_W =
      def_to_elim
        (Weak c_xK_PowW_tci (inst (lo_class ctx) (inst (lo_class eW) th_in_power_iff_PX)))
        th_tci1_x_in_PowW
    val th_tci1_x_set = and_elim1_I th_tci1_x_set_sub_W
    val th_tci1_x_sub_W = and_elim2_I th_tci1_x_set_sub_W
    val th_tci1_x_sub_W_unf =
      def_to_elim
        (Weak c_xK_PowW_tci (inst (lo_class eW) (inst (lo_class ctx) (Thm.SubDef lvP lvQ lvy))))
        th_tci1_x_sub_W

    val th_tci1_K_tr_unf =
      def_to_elim
        (Weak c_xK_PowW_tci (inst (lo_class ctK) (Thm.TransDef lvP lvQ)))
        (Weak (Ctx_EQuote (XCtx_of_formulas [fm_x_in_K, fm_x_in_PowW])) th_tci_K_tr)
    val th_tci1_x_sub_K = MP th_tci1_x_in_K (inst (lo_class ctx) th_tci1_K_tr_unf)
    val th_tci1_x_sub_K_unf =
      def_to_elim
        (Weak c_xK_PowW_tci (inst (lo_class ctK) (inst (lo_class ctx) (Thm.SubDef lvP lvQ lvy))))
        th_tci1_x_sub_K

    (* Show x c= A: for any y in x, y in K and y in W, so y in A *)
    val fm_y_in_x = In cty ctx
    val c_y_xK_PowW_tci = Ctx_EQuote (XCtx_of_formulas [fm_y_in_x, fm_x_in_K, fm_x_in_PowW, fm_tci_hyp])
    val th_tciy_in_x = InCtx c_xK_PowW_tci (Ident Fau fm_y_in_x)
    val th_tciy_in_K =
      MP th_tciy_in_x (Weak (ctx1 fm_y_in_x) (inst (lo_class cty) th_tci1_x_sub_K_unf))
    val th_tciy_in_W =
      MP th_tciy_in_x (Weak (ctx1 fm_y_in_x) (inst (lo_class cty) th_tci1_x_sub_W_unf))
    val th_tciy_K_imp_A =
      and_elim2_I
        (def_to_elim (Weak c_y_xK_PowW_tci (inst (lo_class cty) th_u_in_W_iff)) th_tciy_in_W)
    val th_tciy_in_A = MP th_tciy_in_K th_tciy_K_imp_A
    val th_tci1_x_sub_A =
      def_to_intro
        (Weak c_xK_PowW_tci (inst (lo_class ctA) (inst (lo_class ctx) (Thm.SubDef lvP lvQ lvy))))
        (close_forall vy th_tciy_in_A)
    val th_tci1_x_in_PowA =
      def_to_intro
        (Weak c_xK_PowW_tci (inst (lo_class ctx) (inst (lo_class ctA) th_in_power_iff_PX)))
        (AndR th_tci1_x_set th_tci1_x_sub_A)
    val th_tci1_x_in_KnPowA =
      def_to_intro
        (Weak c_xK_PowW_tci (bininter_iff_at ctK ePowA ctx))
        (AndR th_tci1_x_in_K th_tci1_x_in_PowA)
    val th_tci1_step_unf =
      def_to_elim
        (Weak c_xK_PowW_tci (inst (lo_class ctA) (inst (lo_class eKnPowA) (Thm.SubDef lvP lvQ lvx))))
        (Weak (Ctx_EQuote (XCtx_of_formulas [fm_x_in_K, fm_x_in_PowW])) th_tci_step)
    val th_tci1_x_in_A =
      MP th_tci1_x_in_KnPowA (inst (lo_class ctx) th_tci1_step_unf)
    val th_tci_PowW_imp_K_imp_A = ImplR th_tci1_x_in_A

    val c_PowW_tci = Ctx_EQuote (XCtx_of_formulas [fm_x_in_PowW, fm_tci_hyp])
    val th_tci_PowW_x_set =
      in_to_set ctx ePowW (InCtx c_tci (Ident Fau fm_x_in_PowW))
    val th_tci_PowW_x_in_W =
      def_to_intro
        (Weak c_PowW_tci (inst (lo_class ctx) th_u_in_W_iff))
        (AndR th_tci_PowW_x_set th_tci_PowW_imp_K_imp_A)
    val th_tci_PowW_sub_W =
      def_to_intro
        (Weak c_tci (inst (lo_class eW) (inst (lo_class ePowW) (Thm.SubDef lvP lvQ lvx))))
        (close_forall vx th_tci_PowW_x_in_W)

    (* Apply EpsIndAx(W): (Pow(W) c= W) -> (V c= W) *)
    val th_tci_V_sub_W =
      MP th_tci_PowW_sub_W (Weak c_tci (EpsIndAx eW))
    val th_tci_V_sub_W_unf =
      def_to_elim
        (Weak c_tci (inst (lo_class eW) (inst (lo_class eSets) (Thm.SubDef lvP lvQ lvx))))
        th_tci_V_sub_W

    (* Conclude K c= A: for any x in K, x is a set, so x in V, hence x in W, hence x in A *)
    val c_xK_tci = Ctx_EQuote (XCtx_of_formulas [fm_x_in_K, fm_tci_hyp])
    val th_tcik_in_K = InCtx c_tci (Ident Fau fm_x_in_K)
    val th_tcik_x_set = in_to_set ctx ctK th_tcik_in_K
    val th_tcik_x_in_V =
      MP th_tcik_x_set
         (Weak c_xK_tci (inst (lo_class ctx) (v_universe_lemma_set_to_in_v ())))
    val th_tcik_x_in_W =
      MP th_tcik_x_in_V (Weak (ctx1 fm_x_in_K) (inst (lo_class ctx) th_tci_V_sub_W_unf))
    val th_tcik_K_imp_A =
      and_elim2_I
        (def_to_elim (Weak c_xK_tci (inst (lo_class ctx) th_u_in_W_iff)) th_tcik_x_in_W)
    val th_tcik_x_in_A = MP th_tcik_in_K th_tcik_K_imp_A
    val th_tci_K_sub_A =
      def_to_intro
        (Weak c_tci (inst (lo_class ctA) (inst (lo_class ctK) (Thm.SubDef lvP lvQ lvx))))
        (close_forall vx th_tcik_x_in_A)
    val th_3_71_tci =
      close_forall_direct vK (close_forall vA th_tci_K_sub_A)

    (* ---------------------------------------------------------------------- *)
    (* 7. Universal Membership Irreflexivity (forall x, ~(x in x)),           *)
    (*    Burali-Forti Properness of On (On proper), and                      *)
    (*    Cantor/Russell Properness of V (V proper)                           *)
    (* ---------------------------------------------------------------------- *)
    val b_Wirr = (ClassBound vu (Neg (In ctu ctu)))
    val eWirr = CKappa (b_Wirr)
    val ePowWirr = EInject (CHPower eWirr)
    val th_u_in_Wirr_iff = close_forall_direct vu (ComprAx b_Wirr)
    val fm_x_in_PowWirr = In ctx ePowWirr
    val c_x_PowWirr = ctx1 fm_x_in_PowWirr
    val th_pw_unf =
      def_to_elim
        (Weak c_x_PowWirr (inst (lo_class ctx) (inst (lo_class eWirr) th_in_power_iff_PX)))
        (Ident Fau fm_x_in_PowWirr)
    val th_pw_x_set = and_elim1_I th_pw_unf
    val th_pw_x_sub =
      def_to_elim
        (Weak c_x_PowWirr (inst (lo_class eWirr) (inst (lo_class ctx) (Thm.SubDef lvP lvQ lvy))))
        (and_elim2_I th_pw_unf)
    val fm_x_in_x = In ctx ctx
    val c_xx_PowWirr = Ctx_EQuote (XCtx_of_formulas [fm_x_in_x, fm_x_in_PowWirr])
    val th_xx_in_x = InCtx c_x_PowWirr (Ident Fau fm_x_in_x)
    val th_xx_in_Wirr =
      MP th_xx_in_x (Weak (ctx1 fm_x_in_x) (inst (lo_class ctx) th_pw_x_sub))
    val th_xx_not_in_x =
      and_elim2_I
        (def_to_elim (Weak c_xx_PowWirr (inst (lo_class ctx) th_u_in_Wirr_iff)) th_xx_in_Wirr)
    val th_xx_bot = MP th_xx_in_x (MP th_xx_not_in_x (A9 c_xx_PowWirr fm_x_in_x))
    val th_pw_not_x_in_x = NegR th_xx_bot
    val th_pw_x_in_Wirr =
      def_to_intro
        (Weak c_x_PowWirr (inst (lo_class ctx) th_u_in_Wirr_iff))
        (AndR th_pw_x_set th_pw_not_x_in_x)
    val th_PowWirr_sub_Wirr =
      def_to_intro
        (inst (lo_class eWirr) (inst (lo_class ePowWirr) (Thm.SubDef lvP lvQ lvx)))
        (close_forall vx th_pw_x_in_Wirr)
    val th_V_sub_Wirr = MP th_PowWirr_sub_Wirr (EpsIndAx eWirr)
    val th_V_sub_Wirr_unf =
      def_to_elim
        (inst (lo_class eWirr) (inst (lo_class eSets) (Thm.SubDef lvP lvQ lvx)))
        th_V_sub_Wirr

    val c_xx = ctx1 fm_x_in_x
    val th_xx_id = Ident Fau fm_x_in_x
    val th_xx_set = in_to_set ctx ctx th_xx_id
    val th_xx_in_V =
      MP th_xx_set (Weak c_xx (inst (lo_class ctx) (v_universe_lemma_set_to_in_v ())))
    val th_xx_in_W =
      MP th_xx_in_V (Weak c_xx (inst (lo_class ctx) th_V_sub_Wirr_unf))
    val th_xx_neg =
      and_elim2_I
        (def_to_elim (Weak c_xx (inst (lo_class ctx) th_u_in_Wirr_iff)) th_xx_in_W)
    val th_xx_absurd = MP th_xx_id (MP th_xx_neg (A9 c_xx fm_x_in_x))
    val th_not_in_self = close_forall_direct vx (NegR th_xx_absurd)

    val c_On_set = ctx1 (Set eOn)
    val th_On_in_On =
      MP (AndR (Ident Fau (Set eOn)) (Weak c_On_set thm_on_is_ordinal))
         (Weak c_On_set (inst (lo_class eOn) thm_set_ord_to_in_on))
    val th_not_On_in_On = Weak c_On_set (inst (lo_class eOn) th_not_in_self)
    val th_On_bot = MP th_On_in_On (MP th_not_On_in_On (A9 c_On_set (In eOn eOn)))
    val th_On_proper =
      def_to_intro (inst (lo_class eOn) (Thm.ProperClassDef lvK)) (NegR th_On_bot)

    val c_V_set = ctx1 (Set eSets)
    val th_V_in_V =
      MP (Ident Fau (Set eSets))
         (Weak c_V_set (inst (lo_class eSets) (v_universe_lemma_set_to_in_v ())))
    val th_not_V_in_V = Weak c_V_set (inst (lo_class eSets) th_not_in_self)
    val th_V_bot = MP th_V_in_V (MP th_not_V_in_V (A9 c_V_set (In eSets eSets)))
    val th_V_proper =
      def_to_intro (inst (lo_class eSets) (Thm.ProperClassDef lvK)) (NegR th_V_bot)

    (* ---------------------------------------------------------------------- *)
    (* 8. thm_universal_class_inductive: Ind(V)                             *)
    (*    0 in V; for a in V: V is pairful (v_universe_lemma_6_pairful) and   *)
    (*    closed under unions (thm_union, thm_union_set_from_tarski), so a u {a} in V *)
    (*    by thm_step1b_succ_in_u. Folded with def_inductive_class.             *)
    (* ---------------------------------------------------------------------- *)
    val th_3_58_v_ind =
      let
        (* forall x, (x in V) -> (U(x) in V) *)
        val e_union_x = EInject (CHUnion ctx)
        val fm_x_in_V = In ctx eSets
        val c_x_V = ctx1 fm_x_in_V
        val th_x_set =
          MP (Ident Fau fm_x_in_V)
             (Weak c_x_V (inst (lo_class ctx) (v_universe_lemma_in_v_to_set ())))
        val th_ux_set = MP th_x_set (Weak c_x_V (inst (lo_class ctx) thm_union_set_from_tarski))
        val th_ux_in_V =
          MP th_ux_set (Weak c_x_V (inst (lo_class e_union_x) (v_universe_lemma_set_to_in_v ())))
        val th_V_union_closed = close_forall vx th_ux_in_V
        (* forall a, (a in V) -> ((a u {a}) in V) *)
        val fm_a_in_V = In cta eSets
        val c_a_V = ctx1 fm_a_in_V
        val th_hyp =
          AndR (Weak c_a_V (AndR (v_universe_lemma_6_pairful ()) th_V_union_closed))
               (Ident Fau fm_a_in_V)
        val th_succ_in_V =
          MP th_hyp
             (Weak c_a_V (inst (lo_class cta) (inst (lo_class eSets) thm_step1b_succ_in_u)))
      in
        def_to_intro
          (inst (lo_class eSets) th_ind_def)
          (AndR th_emp_in_V (close_forall va th_succ_in_V))
      end

    (* 9. thm_family_evaluation:                                          *)
    (*    forall F x, (x in Dom(F)) -> (F(x) = U{s | (x, s) in F}) *)
    (*    x in Dom(F) gives exists s, (x, s) in F (def_big_domain); then the  *)
    (*    conditional in def_value_at_arg takes its THEN branch (derived law). *)
    val th_3_37_fam_eval =
      let
        fun eq_rhs (th: Thm) : Class.Expression =
          case eqParts (thm_to_entry_fm th ()) of
            SOME (_, r) => r
          | NONE => raise Fail "thm_family_evaluation: expected an equation"
        val eDomF = EInject (CHDom ctF)
        val fm_hyp = In ctx eDomF
        val c_h = ctx1 fm_hyp
        val th_x_dom = Ident Fau fm_hyp
        (* Dom(F) = {x | exists b, (x, b) in F} *)
        val th_dom = inst (lo_class ctF) (Thm.KernelDef def_big_domain_cert [lvF, lvx, lvb])
        val eDomK = eq_rhs th_dom
        val b_dom =
          case eDomK of
            EInject (HC (CpKappa fb)) => fb
          | _ => raise Fail "thm_family_evaluation: Dom(F) definiens is not a class term"
        val th_dom_iff =
          inst (lo_class ctx)
            (MP th_dom (inst (lo_class eDomK) (inst (lo_class eDomF) (LeftInSoundAx lvX lvY lvz))))
        val th_x_K = def_to_elim (Weak c_h th_dom_iff) th_x_dom
        val th_ex_b = and_elim2_I (def_to_elim (Weak c_h (ComprAx b_dom)) th_x_K)
        (* exists b, (x, b) in F  -->  exists s, (x, s) in F *)
        val fm_xb = In (EInject (CHOPair (ctx, ctb))) ctF
        val fm_xs = In (EInject (CHOPair (ctx, EVar vs))) ctF
        val th_b_to_s =
          ImplR (ExisL (Fm_EQuote fm_xb) vb vb TClass
                  (ExisR (Fm_EQuote fm_xs) (lo_class ctb) vs (Ident Fau fm_xb)))
        val th_ex_s = MP th_ex_b (Weak c_h th_b_to_s)
        (* F(x) = IF exists s ... THEN U{s | ...} ELSE V FI *)
        val th_val = inst (lo_class ctx) (inst (lo_class ctF)
                       (Thm.KernelDef def_value_at_arg_cert [lvF, lva, lvs]))
        val eValF = EInject (CHValOf (ctF, ctx))
        val (phi, eThen, eElse) =
          case eq_rhs th_val of
            EIf (p, a, b) => (p, a, b)
          | _ => raise Fail "thm_family_evaluation: F(x) definiens is not a conditional"
        val eIf = EIf (phi, eThen, eElse)
        val th_if_then = MP th_ex_s (Weak c_h (CondFromCompr.if_true phi eThen eElse))
        val th_eq =
          MP (AndR (Weak c_h th_val) th_if_then)
             (Weak c_h (inst (lo_class eThen) (inst (lo_class eIf) (inst (lo_class eValF) thm_eq_trans))))
      in
        close_forall_direct vF (close_forall vx th_eq)
      end

    (* 10. def_is_cardinal, thm_ordinals_cardinal (thm_omega_cardinal is proved in
           types/omega_cardinal.ML, loaded after this file) *)
    val th_3_64_iscard = is_cardinal_def_thm ()
    val (th_card_V,th_3_66_on_card) =
      let
        (* Prove |V| = On from def_cardinality, def_card_less,
           thm_set_less_than_universal_class and def_unary_intersection,
           then conclude (On cardinal) via ExisR (witness K := V) and def_is_cardinal! *)
        val eCardV = EInject (CHCard eSets)
        val th_card_def_V = inst (lo_class eSets) (Thm.CardinalityDef lvK lva)
        val fm_SV_body =
          And (In cta eOn) (EInject (HPLessEq (eSets, cta)))
        val b_SV = (ClassBound va fm_SV_body)
        val eSV = CKappa (b_SV)
        val eInterSV = EInject (CHInter eSV)
        val eCardRhsV = EInject (CHBinInter (eOn, eInterSV))

        (* Direction 1: (On n Inter(SV)) c= On *)
        val fm_x_in_rhsV = In ctx eCardRhsV
        val c_in_rhsV = ctx1 fm_x_in_rhsV
        val th_rhsV_in_On =
          and_elim1_I
            (def_to_elim
              (Weak c_in_rhsV (bininter_iff_at eOn eInterSV ctx))
              (Ident Fau fm_x_in_rhsV))
        val th_rhsV_sub_On =
          def_to_intro
            (inst (lo_class eOn) (inst (lo_class eCardRhsV) (Thm.SubDef lvP lvQ lvx)))
            (close_forall vx th_rhsV_in_On)

        (* Direction 2: On c= (On n Inter(SV))
           First show: for any y in SV, Bot (since y in On -> y set -> y in V -> y < V -> ~(V <= y),
           contradicting V <= y). *)
        val th_a_in_SV_iff = close_forall_direct va (ComprAx b_SV)
        val fm_y_in_SV = In cty eSV
        val c_ySV = ctx1 fm_y_in_SV
        val th_ySV_unf =
          def_to_elim (Weak c_ySV (inst (lo_class cty) th_a_in_SV_iff)) (Ident Fau fm_y_in_SV)
        val th_ySV_set = and_elim1_I th_ySV_unf
        val th_ySV_V_le_y = and_elim2_I (and_elim2_I th_ySV_unf)
        val th_ySV_in_V =
          MP th_ySV_set
             (Weak c_ySV (inst (lo_class cty) (v_universe_lemma_set_to_in_v ())))
        val th_cl_yV = inst (lo_class eSets) (inst (lo_class cty) (Thm.CardLessDef lvA lvB))
        val th_ySV_lt_V = MP th_ySV_in_V (Weak c_ySV (inst (lo_class cty) thm_set_less_than_universal_class))
        val th_ySV_not_V_le_y = def_to_elim (Weak c_ySV th_cl_yV) th_ySV_lt_V
        val th_ySV_bot =
          MP th_ySV_V_le_y
             (MP th_ySV_not_V_le_y (A9 c_ySV (EInject (HPLessEq (eSets, cty)))))
        val th_fa_y_not_SV = close_forall vy (MP th_ySV_bot (A11 c_ySV (In ctx cty)))

        (* Unfold Inter(SV) = { x | forall y, (y in SV) -> (x in y) } *)
        val fm_uinter_body =
          Fora (TyVariable_id (vy, TClass)) (Impl (In cty eSV) (In ctx cty))
        val b_uinter_SV = (ClassBound vx fm_uinter_body)
        val eK_uinter_SV = CKappa (b_uinter_SV)
        val th_uinter_SV_def = inst (lo_class eSV) (Thm.UnaryInterDef lvK lvx lvy)
        val th_lis_uinter_SV =
          inst (lo_class eK_uinter_SV) (inst (lo_class eInterSV) (LeftInSoundAx lvX lvY lvz))
        val th_x_in_interSV_iff_k =
          inst (lo_class ctx) (MP th_uinter_SV_def th_lis_uinter_SV)
        val th_x_in_k_uinter_iff = ComprAx b_uinter_SV

        val fm_x_in_On_c = In ctx eOn
        val c_xOn = ctx1 fm_x_in_On_c
        val th_xOn_id = Ident Fau fm_x_in_On_c
        val th_xOn_set = in_to_set ctx eOn th_xOn_id
        val th_xOn_in_k =
          def_to_intro
            (Weak c_xOn th_x_in_k_uinter_iff)
            (AndR th_xOn_set (Weak c_xOn th_fa_y_not_SV))
        val th_xOn_in_interSV =
          def_to_intro (Weak c_xOn th_x_in_interSV_iff_k) th_xOn_in_k
        val th_xOn_in_rhsV =
          def_to_intro
            (Weak c_xOn (bininter_iff_at eOn eInterSV ctx))
            (AndR th_xOn_id th_xOn_in_interSV)
        val th_On_sub_rhsV =
          def_to_intro
            (inst (lo_class eCardRhsV) (inst (lo_class eOn) (Thm.SubDef lvP lvQ lvx)))
            (close_forall vx th_xOn_in_rhsV)

        val th_rhsV_eq_On =
          def_to_intro
            (inst (lo_class eOn) (inst (lo_class eCardRhsV) (Thm.EqDef lvP lvQ)))
            (AndR th_rhsV_sub_On th_On_sub_rhsV)
        val th_cardV_eq_On =
          MP (AndR th_card_def_V th_rhsV_eq_On)
             (inst (lo_class eOn) (inst (lo_class eCardRhsV) (inst (lo_class eCardV) thm_eq_trans)))
        val universalCardinal = DefGen.verify "thm_cardinality_of_universal_class" th_cardV_eq_On
        val fm_cardK_eq_On = Eq (EInject (CHCard ctK)) eOn
        val th_ex_K_card_On =
          ExisR (Fm_EQuote fm_cardK_eq_On) (lo_class eSets) vK universalCardinal
        val th_on_card_exact =
          def_to_intro (inst (lo_class eOn) (Thm.IsCardinalDef lvC lvK)) th_ex_K_card_On
        val _ =
          if Thm.Stmt_Expression th_on_card_exact =
             EInject (HA (ApStmt (Fau, ectx, Fm_EQuote (on_card_thm_entry_fm ())))) then ()
          else raise Fail "Statement-exactness check failed for thm_ordinals_cardinal"
      in
        (universalCardinal,th_on_card_exact)
      end

    (* ---------------------------------------------------------------------- *)
    (* 11. thm_dunaev_first_projection, thm_dunaev_second_projection,     *)
    (*     Dunaev Ordered Pair Injectivity, and thm_sigma_model            *)
    (*     Proved from first principles via 3-fold singleton tag separation   *)
    (*     (0 != 1, 0 != 2, 1 != 2, {{{a}}} != 0, 1, 2, and singleton/pair    *)
    (*     injectivity, matching Theorem thm:dunaev_kleene_star_disjointness) *)
    (* ---------------------------------------------------------------------- *)
    val th_sng_elim_PQ =
      close_forall_direct vP
        (close_forall_direct vQ
          (inst (lo_class ctQ) (inst (lo_class ctP) th_sng_elim_ax)))

    val th_sng_self_P =
      let
        val c_P = ctx1 (Set ctP)
        val th_id = Ident Fau (Set ctP)
        val th_refl = Weak c_P (inst (lo_class ctP) thm_eq_refl)
        val th_in =
          MP (AndR th_id th_refl)
             (Weak c_P (inst (lo_class ctP) (inst (lo_class ctP) th_sng_intro_ax)))
      in
        close_forall vP th_in
      end

    val th_sng_set_P =
      let
        val c_P = ctx1 (Set ctP)
        val th_in_V =
          MP (Ident Fau (Set ctP))
             (Weak c_P (inst (lo_class ctP) (v_universe_lemma_set_to_in_v ())))
        val th_sng_in_V =
          and_elim1_I
            (MP (AndR (Weak c_P (v_universe_lemma_6_pairful ())) th_in_V)
                (Weak c_P (inst (lo_class ctP) (inst (lo_class eSets) thm_step1b_singleton_and_step_pair_in_u))))
      in
        close_forall vP (in_to_set (EInject (CHSingleton ctP)) eSets th_sng_in_V)
      end

    val th_sng_neq_emp_P =
      let
        val e_sng_P = EInject (CHSingleton ctP)
        val fm_eq0 = Eq e_sng_P eEmptySet
        val c_s0 = Ctx_EQuote (XCtx_of_formulas [fm_eq0, Set ctP])
        val th_P_in_sng =
          MP (Weak (ctx1 fm_eq0) (Ident Fau (Set ctP)))
             (Weak c_s0 (inst (lo_class ctP) th_sng_self_P))
        val th_lis =
          MP (InCtx (ctx1 (Set ctP)) (Ident Fau fm_eq0))
             (Weak c_s0 (inst (lo_class eEmptySet) (inst (lo_class e_sng_P) (LeftInSoundAx lvX lvY lvz))))
        val th_P_in_0 = def_to_elim (inst (lo_class ctP) th_lis) th_P_in_sng
        val th_not_in_0 = Weak c_s0 (inst (lo_class ctP) thm_not_in_emptyset)
        val th_bot = MP th_P_in_0 (MP th_not_in_0 (A9 c_s0 (In ctP eEmptySet)))
      in
        close_forall vP (ImplR th_bot)
      end

    val th_sng_inj_PQ =
      let
        val e_sng_P = EInject (CHSingleton ctP)
        val e_sng_Q = EInject (CHSingleton ctQ)
        val fm_eq = Eq e_sng_P e_sng_Q
        val c_sq = Ctx_EQuote (XCtx_of_formulas [fm_eq, Set ctP])
        val th_P_in_sngP =
          MP (Weak (ctx1 fm_eq) (Ident Fau (Set ctP)))
             (Weak c_sq (inst (lo_class ctP) th_sng_self_P))
        val th_lis =
          MP (InCtx (ctx1 (Set ctP)) (Ident Fau fm_eq))
             (Weak c_sq (inst (lo_class e_sng_Q) (inst (lo_class e_sng_P) (LeftInSoundAx lvX lvY lvz))))
        val th_P_in_sngQ = def_to_elim (inst (lo_class ctP) th_lis) th_P_in_sngP
        val th_P_eq_Q =
          MP th_P_in_sngQ
             (Weak c_sq (inst (lo_class ctP) (inst (lo_class ctQ) th_sng_elim_ax)))
      in
        close_forall_direct vP (close_forall_direct vQ (ImplR (ImplR th_P_eq_Q)))
      end

    val (th_upair_elim_PQz, th_upair_self_left_PQ, th_upair_self_right_PQ) =
      let
        val e_up_PQ = EInject (CHUPair (ctP, ctQ))
        val fm_z_or = Or (Eq ctz ctP) (Eq ctz ctQ)
        val b_up = (ClassBound vz fm_z_or)
        val eK_up = CKappa (b_up)
        val th_def = inst (lo_class ctQ) (inst (lo_class ctP) (Thm.UPairDef lva lvb lvz))
        val th_lis =
          inst (lo_class eK_up) (inst (lo_class e_up_PQ) (LeftInSoundAx lvX lvY lvu))
        val th_in_iff_k = inst (lo_class ctz) (MP th_def th_lis)
        val th_in_k_iff = ComprAx b_up

        val fm_z_in = In ctz e_up_PQ
        val c_zin = ctx1 fm_z_in
        val th_elim =
          and_elim2_I
            (def_to_elim (Weak c_zin th_in_k_iff)
              (def_to_elim (Weak c_zin th_in_iff_k) (Ident Fau fm_z_in)))
        val th_fa_elim =
          close_forall_direct vP (close_forall_direct vQ (close_forall vz th_elim))

        val fm_set_or = And (Set ctz) fm_z_or
        val c_so = ctx1 fm_set_or
        val th_intro =
          def_to_intro (Weak c_so th_in_iff_k)
            (def_to_intro (Weak c_so th_in_k_iff) (Ident Fau fm_set_or))
        val th_fa_intro = close_forall vz th_intro

        val c_P = ctx1 (Set ctP)
        val th_P_or = Or1R (Fm_EQuote (Eq ctP ctQ)) (Weak c_P (inst (lo_class ctP) thm_eq_refl))
        val th_P_in =
          MP (AndR (Ident Fau (Set ctP)) th_P_or)
             (Weak c_P (inst (lo_class ctP) th_fa_intro))
        val th_fa_left = close_forall_direct vP (close_forall_direct vQ (ImplR th_P_in))

        val c_Q = ctx1 (Set ctQ)
        val th_Q_or = Or2R (Fm_EQuote (Eq ctQ ctP)) (Weak c_Q (inst (lo_class ctQ) thm_eq_refl))
        val th_Q_in =
          MP (AndR (Ident Fau (Set ctQ)) th_Q_or)
             (Weak c_Q (inst (lo_class ctQ) th_fa_intro))
        val th_fa_right = close_forall_direct vP (close_forall_direct vQ (ImplR th_Q_in))
      in
        (th_fa_elim, th_fa_left, th_fa_right)
      end

    val (th_bunion_intro1_PQz, th_bunion_intro2_PQz, th_bunion_elim_PQz) =
      let
        val e_bu_PQ = EInject (CHBinUnion (ctP, ctQ))
        val fm_z_or = Or (In ctz ctP) (In ctz ctQ)
        val b_bu = (ClassBound vz fm_z_or)
        val eK_bu = CKappa (b_bu)
        val th_def = inst (lo_class ctQ) (inst (lo_class ctP) (Thm.BinUnionDef lvA lvB lvz))
        val th_lis =
          inst (lo_class eK_bu) (inst (lo_class e_bu_PQ) (LeftInSoundAx lvX lvY lvu))
        val th_in_iff_k = inst (lo_class ctz) (MP th_def th_lis)
        val th_in_k_iff = ComprAx b_bu

        val fm_z_in_bu = In ctz e_bu_PQ
        val c_zbu = ctx1 fm_z_in_bu
        val th_elim =
          and_elim2_I
            (def_to_elim (Weak c_zbu th_in_k_iff)
              (def_to_elim (Weak c_zbu th_in_iff_k) (Ident Fau fm_z_in_bu)))
        val th_fa_elim =
          close_forall_direct vP (close_forall_direct vQ (close_forall vz th_elim))

        val fm_set_or = And (Set ctz) fm_z_or
        val c_so = ctx1 fm_set_or
        val th_intro =
          def_to_intro (Weak c_so th_in_iff_k)
            (def_to_intro (Weak c_so th_in_k_iff) (Ident Fau fm_set_or))
        val th_fa_intro = close_forall vz th_intro

        val c_zP = ctx1 (In ctz ctP)
        val th_zP_set = in_to_set ctz ctP (Ident Fau (In ctz ctP))
        val th_zP_or = Or1R (Fm_EQuote (In ctz ctQ)) (Ident Fau (In ctz ctP))
        val th_zP_in =
          MP (AndR th_zP_set th_zP_or) (Weak c_zP (inst (lo_class ctz) th_fa_intro))
        val th_fa_i1 =
          close_forall_direct vP (close_forall_direct vQ (close_forall vz th_zP_in))

        val c_zQ = ctx1 (In ctz ctQ)
        val th_zQ_set = in_to_set ctz ctQ (Ident Fau (In ctz ctQ))
        val th_zQ_or = Or2R (Fm_EQuote (In ctz ctP)) (Ident Fau (In ctz ctQ))
        val th_zQ_in =
          MP (AndR th_zQ_set th_zQ_or) (Weak c_zQ (inst (lo_class ctz) th_fa_intro))
        val th_fa_i2 =
          close_forall_direct vP (close_forall_direct vQ (close_forall vz th_zQ_in))
      in
        (th_fa_i1, th_fa_i2, th_fa_elim)
      end

    val e_tag2 = EInject (CHUPair (eEmptySet, e_c1))
    fun sng_c t = EInject (CHSingleton t)
    fun up_c (t1, t2) = EInject (CHUPair (t1, t2))
    fun s3_c t = sng_c (sng_c (sng_c t))
    fun tag1_c t = up_c (s3_c t, e_c1)
    fun tag2_c t = up_c (s3_c t, e_tag2)

    val th_c0_in_tag2 =
      MP th_emp_set (inst (lo_class e_c1) (inst (lo_class eEmptySet) th_upair_self_left_PQ))
    val th_c1_in_tag2 =
      MP th_c1_set (inst (lo_class e_c1) (inst (lo_class eEmptySet) th_upair_self_right_PQ))
    val th_tag2_set =
      MP (AndR th_emp_set th_c1_set)
         (inst (lo_class e_c1) (inst (lo_class eEmptySet) (PairSetAx lvP lvQ)))

    val th_c1_neq_c0 = MP th_emp_set (inst (lo_class eEmptySet) th_sng_neq_emp_P)
    val th_c0_neq_c1 =
      let
        val fm_01 = Eq eEmptySet e_c1
        val c_01 = ctx1 fm_01
        val th_10 =
          MP (Ident Fau fm_01)
             (Weak c_01 (inst (lo_class e_c1) (inst (lo_class eEmptySet) thm_eq_sym)))
      in
        ImplR (MP th_10 (Weak c_01 th_c1_neq_c0))
      end

    val th_c0_neq_tag2 =
      let
        val fm_02 = Eq eEmptySet e_tag2
        val c_02 = ctx1 fm_02
        val th_20 =
          MP (Ident Fau fm_02)
             (Weak c_02 (inst (lo_class e_tag2) (inst (lo_class eEmptySet) thm_eq_sym)))
        val th_lis =
          MP th_20
             (Weak c_02 (inst (lo_class eEmptySet) (inst (lo_class e_tag2) (LeftInSoundAx lvX lvY lvz))))
        val th_0_in_0 = def_to_elim (inst (lo_class eEmptySet) th_lis) (Weak c_02 th_c0_in_tag2)
        val th_not = Weak c_02 (inst (lo_class eEmptySet) thm_not_in_emptyset)
      in
        ImplR (MP th_0_in_0 (MP th_not (A9 c_02 (In eEmptySet eEmptySet))))
      end

    val th_c1_neq_tag2 =
      let
        val fm_12 = Eq e_c1 e_tag2
        val c_12 = ctx1 fm_12
        val th_21 =
          MP (Ident Fau fm_12)
             (Weak c_12 (inst (lo_class e_tag2) (inst (lo_class e_c1) thm_eq_sym)))
        val th_lis =
          MP th_21
             (Weak c_12 (inst (lo_class e_c1) (inst (lo_class e_tag2) (LeftInSoundAx lvX lvY lvz))))
        val th_1_in_1 = def_to_elim (inst (lo_class e_c1) th_lis) (Weak c_12 th_c1_in_tag2)
        val th_not = Weak c_12 (inst (lo_class e_c1) th_not_in_self)
      in
        ImplR (MP th_1_in_1 (MP th_not (A9 c_12 (In e_c1 e_c1))))
      end

    val (th_s3_set_u, th_tag1_set_u, th_tag2_set_u,
         th_c0_neq_s3_u, th_s3_neq_c1_u, th_c1_neq_s3_u, th_s3_neq_tag2_u,
         th_s3_inj_uy) =
      let
        val c_u = ctx1 (Set ctu)
        val th_s1_set = MP (Ident Fau (Set ctu)) (Weak c_u (inst (lo_class ctu) th_sng_set_P))
        val th_s2_set = MP th_s1_set (Weak c_u (inst (lo_class (sng_c ctu)) th_sng_set_P))
        val th_s3_set = MP th_s2_set (Weak c_u (inst (lo_class (sng_c (sng_c ctu))) th_sng_set_P))
        val th_t1_set =
          MP (AndR th_s3_set (Weak c_u th_c1_set))
             (Weak c_u (inst (lo_class e_c1) (inst (lo_class (s3_c ctu)) (PairSetAx lvP lvQ))))
        val th_t2_set =
          MP (AndR th_s3_set (Weak c_u th_tag2_set))
             (Weak c_u (inst (lo_class e_tag2) (inst (lo_class (s3_c ctu)) (PairSetAx lvP lvQ))))

        val th_s2_neq_0 =
          MP th_s1_set (Weak c_u (inst (lo_class (sng_c ctu)) th_sng_neq_emp_P))
        val th_s3_neq_0 =
          MP th_s2_set (Weak c_u (inst (lo_class (sng_c (sng_c ctu))) th_sng_neq_emp_P))

        val fm_0_eq_s3 = Eq eEmptySet (s3_c ctu)
        val c_0s3 = Ctx_EQuote (XCtx_of_formulas [fm_0_eq_s3, Set ctu])
        val th_s3_eq_0 =
          MP (InCtx c_u (Ident Fau fm_0_eq_s3))
             (Weak c_0s3 (inst (lo_class (s3_c ctu)) (inst (lo_class eEmptySet) thm_eq_sym)))
        val th_0s3_bot = MP th_s3_eq_0 (Weak (ctx1 fm_0_eq_s3) th_s3_neq_0)

        val fm_s3_eq_c1 = Eq (s3_c ctu) e_c1
        val c_s3c1 = Ctx_EQuote (XCtx_of_formulas [fm_s3_eq_c1, Set ctu])
        val th_s2_eq_0 =
          MP (InCtx c_u (Ident Fau fm_s3_eq_c1))
             (MP (Weak (ctx1 fm_s3_eq_c1) th_s2_set)
                 (Weak c_s3c1 (inst (lo_class eEmptySet) (inst (lo_class (sng_c (sng_c ctu))) th_sng_inj_PQ))))
        val th_s3c1_bot = MP th_s2_eq_0 (Weak (ctx1 fm_s3_eq_c1) th_s2_neq_0)

        val fm_c1_eq_s3 = Eq e_c1 (s3_c ctu)
        val c_c1s3 = Ctx_EQuote (XCtx_of_formulas [fm_c1_eq_s3, Set ctu])
        val th_s3_eq_c1_from_sym =
          MP (InCtx c_u (Ident Fau fm_c1_eq_s3))
             (Weak c_c1s3 (inst (lo_class (s3_c ctu)) (inst (lo_class e_c1) thm_eq_sym)))
        val th_c1s3_bot = MP th_s3_eq_c1_from_sym (Weak (ctx1 fm_c1_eq_s3) (ImplR th_s3c1_bot))

        val fm_s3_eq_t2 = Eq (s3_c ctu) e_tag2
        val c_s3t2 = Ctx_EQuote (XCtx_of_formulas [fm_s3_eq_t2, Set ctu])
        val th_t2_eq_s3 =
          MP (InCtx c_u (Ident Fau fm_s3_eq_t2))
             (Weak c_s3t2 (inst (lo_class e_tag2) (inst (lo_class (s3_c ctu)) thm_eq_sym)))
        val th_lis_t2_s3 =
          MP th_t2_eq_s3
             (Weak c_s3t2 (inst (lo_class (s3_c ctu)) (inst (lo_class e_tag2) (LeftInSoundAx lvX lvY lvz))))
        val th_0_in_s3 =
          def_to_elim (inst (lo_class eEmptySet) th_lis_t2_s3) (Weak c_s3t2 th_c0_in_tag2)
        val th_0_eq_s2 =
          MP th_0_in_s3
             (Weak c_s3t2 (inst (lo_class eEmptySet) (inst (lo_class (sng_c (sng_c ctu))) th_sng_elim_PQ)))
        val th_s2_eq_0_from_t2 =
          MP th_0_eq_s2
             (Weak c_s3t2 (inst (lo_class (sng_c (sng_c ctu))) (inst (lo_class eEmptySet) thm_eq_sym)))
        val th_s3t2_bot = MP th_s2_eq_0_from_t2 (Weak (ctx1 fm_s3_eq_t2) th_s2_neq_0)

        val fm_s3_eq_s3 = Eq (s3_c ctu) (s3_c cty)
        val c_s3s3 = Ctx_EQuote (XCtx_of_formulas [fm_s3_eq_s3, Set ctu])
        val th_s2_eq_s2 =
          MP (InCtx c_u (Ident Fau fm_s3_eq_s3))
             (MP (Weak (ctx1 fm_s3_eq_s3) th_s2_set)
                 (Weak c_s3s3 (inst (lo_class (sng_c (sng_c cty))) (inst (lo_class (sng_c (sng_c ctu))) th_sng_inj_PQ))))
        val th_s1_eq_s1 =
          MP th_s2_eq_s2
             (MP (Weak (ctx1 fm_s3_eq_s3) th_s1_set)
                 (Weak c_s3s3 (inst (lo_class (sng_c cty)) (inst (lo_class (sng_c ctu)) th_sng_inj_PQ))))
        val th_u_eq_y =
          MP th_s1_eq_s1
             (MP (Weak (ctx1 fm_s3_eq_s3) (Ident Fau (Set ctu)))
                 (Weak c_s3s3 (inst (lo_class cty) (inst (lo_class ctu) th_sng_inj_PQ))))
      in
        (close_forall vu th_s3_set,
         close_forall vu th_t1_set,
         close_forall vu th_t2_set,
         close_forall vu (ImplR th_0s3_bot),
         close_forall vu (ImplR th_s3c1_bot),
         close_forall vu (ImplR th_c1s3_bot),
         close_forall vu (ImplR th_s3t2_bot),
         close_forall_direct vu (close_forall_direct vy (ImplR (ImplR th_u_eq_y))))
      end

    val th_tag1_not_hdr_un =
      let
        val e_hdr_n = sng_c (up_c (eEmptySet, ctn))
        val fm_in_hdr = In (tag1_c ctu) e_hdr_n
        val c_h = Ctx_EQuote (XCtx_of_formulas [fm_in_hdr, Set ctu])
        val th_eq_hdr =
          MP (InCtx (ctx1 (Set ctu)) (Ident Fau fm_in_hdr))
             (Weak c_h (inst (lo_class (tag1_c ctu)) (inst (lo_class (up_c (eEmptySet, ctn))) th_sng_elim_PQ)))
        val th_hdr_eq =
          MP th_eq_hdr
             (Weak c_h (inst (lo_class (up_c (eEmptySet, ctn))) (inst (lo_class (tag1_c ctu)) thm_eq_sym)))
        val th_0_in_upn =
          Weak c_h (MP th_emp_set (inst (lo_class ctn) (inst (lo_class eEmptySet) th_upair_self_left_PQ)))
        val th_lis =
          MP th_hdr_eq
             (Weak c_h (inst (lo_class (tag1_c ctu)) (inst (lo_class (up_c (eEmptySet, ctn))) (LeftInSoundAx lvX lvY lvz))))
        val th_0_in_t1 = def_to_elim (inst (lo_class eEmptySet) th_lis) th_0_in_upn
        val th_or =
          MP th_0_in_t1
             (Weak c_h (inst (lo_class eEmptySet) (inst (lo_class e_c1) (inst (lo_class (s3_c ctu)) th_upair_elim_PQz))))
        val c_b1 = Ctx_EQuote (XCtx_of_formulas [Eq eEmptySet (s3_c ctu), fm_in_hdr, Set ctu])
        val th_b1_bot =
          MP (InCtx c_h (Ident Fau (Eq eEmptySet (s3_c ctu))))
             (MP (Weak (Ctx_EQuote (XCtx_of_formulas [Eq eEmptySet (s3_c ctu), fm_in_hdr])) (Ident Fau (Set ctu)))
                 (Weak c_b1 (inst (lo_class ctu) th_c0_neq_s3_u)))
        val c_b2 = Ctx_EQuote (XCtx_of_formulas [Eq eEmptySet e_c1, fm_in_hdr, Set ctu])
        val th_b2_bot =
          MP (InCtx c_h (Ident Fau (Eq eEmptySet e_c1))) (Weak c_b2 th_c0_neq_c1)
        val th_bot = MP th_or (ImplR (OrL th_b1_bot th_b2_bot))
      in
        close_forall_direct vu (close_forall_direct vn (ImplR (ImplR th_bot)))
      end

    val th_tag2_not_hdr_un =
      let
        val e_hdr_n = sng_c (up_c (eEmptySet, ctn))
        val fm_in_hdr = In (tag2_c ctu) e_hdr_n
        val c_h = Ctx_EQuote (XCtx_of_formulas [fm_in_hdr, Set ctu])
        val th_eq_hdr =
          MP (InCtx (ctx1 (Set ctu)) (Ident Fau fm_in_hdr))
             (Weak c_h (inst (lo_class (tag2_c ctu)) (inst (lo_class (up_c (eEmptySet, ctn))) th_sng_elim_PQ)))
        val th_hdr_eq =
          MP th_eq_hdr
             (Weak c_h (inst (lo_class (up_c (eEmptySet, ctn))) (inst (lo_class (tag2_c ctu)) thm_eq_sym)))
        val th_0_in_upn =
          Weak c_h (MP th_emp_set (inst (lo_class ctn) (inst (lo_class eEmptySet) th_upair_self_left_PQ)))
        val th_lis =
          MP th_hdr_eq
             (Weak c_h (inst (lo_class (tag2_c ctu)) (inst (lo_class (up_c (eEmptySet, ctn))) (LeftInSoundAx lvX lvY lvz))))
        val th_0_in_t2 = def_to_elim (inst (lo_class eEmptySet) th_lis) th_0_in_upn
        val th_or =
          MP th_0_in_t2
             (Weak c_h (inst (lo_class eEmptySet) (inst (lo_class e_tag2) (inst (lo_class (s3_c ctu)) th_upair_elim_PQz))))
        val c_b1 = Ctx_EQuote (XCtx_of_formulas [Eq eEmptySet (s3_c ctu), fm_in_hdr, Set ctu])
        val th_b1_bot =
          MP (InCtx c_h (Ident Fau (Eq eEmptySet (s3_c ctu))))
             (MP (Weak (Ctx_EQuote (XCtx_of_formulas [Eq eEmptySet (s3_c ctu), fm_in_hdr])) (Ident Fau (Set ctu)))
                 (Weak c_b1 (inst (lo_class ctu) th_c0_neq_s3_u)))
        val c_b2 = Ctx_EQuote (XCtx_of_formulas [Eq eEmptySet e_tag2, fm_in_hdr, Set ctu])
        val th_b2_bot =
          MP (InCtx c_h (Ident Fau (Eq eEmptySet e_tag2))) (Weak c_b2 th_c0_neq_tag2)
        val th_bot = MP th_or (ImplR (OrL th_b1_bot th_b2_bot))
      in
        close_forall_direct vu (close_forall_direct vn (ImplR (ImplR th_bot)))
      end

    val th_tag1_inj_uy =
      let
        val fm_eq = Eq (tag1_c ctu) (tag1_c cty)
        val c_eq = Ctx_EQuote (XCtx_of_formulas [fm_eq, Set ctu])
        val th_u_set = Weak (ctx1 fm_eq) (Ident Fau (Set ctu))
        val th_s3u_set = MP th_u_set (Weak c_eq (inst (lo_class ctu) th_s3_set_u))
        val th_s3u_in_t1u =
          MP th_s3u_set (Weak c_eq (inst (lo_class e_c1) (inst (lo_class (s3_c ctu)) th_upair_self_left_PQ)))
        val th_lis =
          MP (InCtx (ctx1 (Set ctu)) (Ident Fau fm_eq))
             (Weak c_eq (inst (lo_class (tag1_c cty)) (inst (lo_class (tag1_c ctu)) (LeftInSoundAx lvX lvY lvz))))
        val th_s3u_in_t1y = def_to_elim (inst (lo_class (s3_c ctu)) th_lis) th_s3u_in_t1u
        val th_or =
          MP th_s3u_in_t1y
             (Weak c_eq (inst (lo_class (s3_c ctu)) (inst (lo_class e_c1) (inst (lo_class (s3_c cty)) th_upair_elim_PQz))))
        val c_b1 = Ctx_EQuote (XCtx_of_formulas [Eq (s3_c ctu) (s3_c cty), fm_eq, Set ctu])
        val th_b1_uy =
          MP (InCtx c_eq (Ident Fau (Eq (s3_c ctu) (s3_c cty))))
             (MP (Weak (Ctx_EQuote (XCtx_of_formulas [Eq (s3_c ctu) (s3_c cty), fm_eq])) (Ident Fau (Set ctu)))
                 (Weak c_b1 (inst (lo_class cty) (inst (lo_class ctu) th_s3_inj_uy))))
        val c_b2 = Ctx_EQuote (XCtx_of_formulas [Eq (s3_c ctu) e_c1, fm_eq, Set ctu])
        val th_b2_bot =
          MP (InCtx c_eq (Ident Fau (Eq (s3_c ctu) e_c1)))
             (MP (Weak (Ctx_EQuote (XCtx_of_formulas [Eq (s3_c ctu) e_c1, fm_eq])) (Ident Fau (Set ctu)))
                 (Weak c_b2 (inst (lo_class ctu) th_s3_neq_c1_u)))
        val th_b2_uy = MP th_b2_bot (A11 c_b2 (Eq ctu cty))
        val th_uy = MP th_or (ImplR (OrL th_b1_uy th_b2_uy))
      in
        close_forall_direct vu (close_forall_direct vy (ImplR (ImplR th_uy)))
      end

    val th_tag2_inj_uy =
      let
        val fm_eq = Eq (tag2_c ctu) (tag2_c cty)
        val c_eq = Ctx_EQuote (XCtx_of_formulas [fm_eq, Set ctu])
        val th_u_set = Weak (ctx1 fm_eq) (Ident Fau (Set ctu))
        val th_s3u_set = MP th_u_set (Weak c_eq (inst (lo_class ctu) th_s3_set_u))
        val th_s3u_in_t2u =
          MP th_s3u_set (Weak c_eq (inst (lo_class e_tag2) (inst (lo_class (s3_c ctu)) th_upair_self_left_PQ)))
        val th_lis =
          MP (InCtx (ctx1 (Set ctu)) (Ident Fau fm_eq))
             (Weak c_eq (inst (lo_class (tag2_c cty)) (inst (lo_class (tag2_c ctu)) (LeftInSoundAx lvX lvY lvz))))
        val th_s3u_in_t2y = def_to_elim (inst (lo_class (s3_c ctu)) th_lis) th_s3u_in_t2u
        val th_or =
          MP th_s3u_in_t2y
             (Weak c_eq (inst (lo_class (s3_c ctu)) (inst (lo_class e_tag2) (inst (lo_class (s3_c cty)) th_upair_elim_PQz))))
        val c_b1 = Ctx_EQuote (XCtx_of_formulas [Eq (s3_c ctu) (s3_c cty), fm_eq, Set ctu])
        val th_b1_uy =
          MP (InCtx c_eq (Ident Fau (Eq (s3_c ctu) (s3_c cty))))
             (MP (Weak (Ctx_EQuote (XCtx_of_formulas [Eq (s3_c ctu) (s3_c cty), fm_eq])) (Ident Fau (Set ctu)))
                 (Weak c_b1 (inst (lo_class cty) (inst (lo_class ctu) th_s3_inj_uy))))
        val c_b2 = Ctx_EQuote (XCtx_of_formulas [Eq (s3_c ctu) e_tag2, fm_eq, Set ctu])
        val th_b2_bot =
          MP (InCtx c_eq (Ident Fau (Eq (s3_c ctu) e_tag2)))
             (MP (Weak (Ctx_EQuote (XCtx_of_formulas [Eq (s3_c ctu) e_tag2, fm_eq])) (Ident Fau (Set ctu)))
                 (Weak c_b2 (inst (lo_class ctu) th_s3_neq_tag2_u)))
        val th_b2_uy = MP th_b2_bot (A11 c_b2 (Eq ctu cty))
        val th_uy = MP th_or (ImplR (OrL th_b1_uy th_b2_uy))
      in
        close_forall_direct vu (close_forall_direct vy (ImplR (ImplR th_uy)))
      end

    val th_tag1_neq_tag2_uy =
      let
        val fm_eq = Eq (tag1_c ctu) (tag2_c cty)
        val c_eq = Ctx_EQuote (XCtx_of_formulas [fm_eq, Set cty])
        val th_c1_in_t1u =
          Weak c_eq (MP th_c1_set (inst (lo_class e_c1) (inst (lo_class (s3_c ctu)) th_upair_self_right_PQ)))
        val th_lis =
          MP (InCtx (ctx1 (Set cty)) (Ident Fau fm_eq))
             (Weak c_eq (inst (lo_class (tag2_c cty)) (inst (lo_class (tag1_c ctu)) (LeftInSoundAx lvX lvY lvz))))
        val th_c1_in_t2y = def_to_elim (inst (lo_class e_c1) th_lis) th_c1_in_t1u
        val th_or =
          MP th_c1_in_t2y
             (Weak c_eq (inst (lo_class e_c1) (inst (lo_class e_tag2) (inst (lo_class (s3_c cty)) th_upair_elim_PQz))))
        val c_b1 = Ctx_EQuote (XCtx_of_formulas [Eq e_c1 (s3_c cty), fm_eq, Set cty])
        val th_b1_bot =
          MP (InCtx c_eq (Ident Fau (Eq e_c1 (s3_c cty))))
             (MP (Weak (Ctx_EQuote (XCtx_of_formulas [Eq e_c1 (s3_c cty), fm_eq])) (Ident Fau (Set cty)))
                 (Weak c_b1 (inst (lo_class cty) th_c1_neq_s3_u)))
        val c_b2 = Ctx_EQuote (XCtx_of_formulas [Eq e_c1 e_tag2, fm_eq, Set cty])
        val th_b2_bot =
          MP (InCtx c_eq (Ident Fau (Eq e_c1 e_tag2))) (Weak c_b2 th_c1_neq_tag2)
        val th_bot = MP th_or (ImplR (OrL th_b1_bot th_b2_bot))
      in
        close_forall_direct vu (close_forall_direct vy (ImplR (ImplR th_bot)))
      end

    val th_tag2_neq_tag1_uy =
      let
        val fm_eq = Eq (tag2_c ctu) (tag1_c cty)
        val c_eq = Ctx_EQuote (XCtx_of_formulas [fm_eq, Set ctu])
        val th_sym =
          MP (InCtx (ctx1 (Set ctu)) (Ident Fau fm_eq))
             (Weak c_eq (inst (lo_class (tag1_c cty)) (inst (lo_class (tag2_c ctu)) thm_eq_sym)))
        val th_c1_in_t1y =
          Weak c_eq (MP th_c1_set (inst (lo_class e_c1) (inst (lo_class (s3_c cty)) th_upair_self_right_PQ)))
        val th_lis =
          MP th_sym
             (Weak c_eq (inst (lo_class (tag2_c ctu)) (inst (lo_class (tag1_c cty)) (LeftInSoundAx lvX lvY lvz))))
        val th_c1_in_t2u = def_to_elim (inst (lo_class e_c1) th_lis) th_c1_in_t1y
        val th_or =
          MP th_c1_in_t2u
             (Weak c_eq (inst (lo_class e_c1) (inst (lo_class e_tag2) (inst (lo_class (s3_c ctu)) th_upair_elim_PQz))))
        val c_b1 = Ctx_EQuote (XCtx_of_formulas [Eq e_c1 (s3_c ctu), fm_eq, Set ctu])
        val th_b1_bot =
          MP (InCtx c_eq (Ident Fau (Eq e_c1 (s3_c ctu))))
             (MP (Weak (Ctx_EQuote (XCtx_of_formulas [Eq e_c1 (s3_c ctu), fm_eq])) (Ident Fau (Set ctu)))
                 (Weak c_b1 (inst (lo_class ctu) th_c1_neq_s3_u)))
        val c_b2 = Ctx_EQuote (XCtx_of_formulas [Eq e_c1 e_tag2, fm_eq, Set ctu])
        val th_b2_bot =
          MP (InCtx c_eq (Ident Fau (Eq e_c1 e_tag2))) (Weak c_b2 th_c1_neq_tag2)
        val th_bot = MP th_or (ImplR (OrL th_b1_bot th_b2_bot))
      in
        close_forall_direct vu (close_forall_direct vy (ImplR (ImplR th_bot)))
      end

    (* Unfold (A, B) = mark(A, 1) u mark(B, 2) and derive thm_dunaev_first_projection and thm_dunaev_second_projection *)
    val e_hdr1 = sng_c (up_c (eEmptySet, e_c1))
    val e_hdr2 = sng_c (up_c (eEmptySet, e_tag2))
    val b_body_A1 =
      (ClassBound vx (Exis (TyVariable_id (va, TClass))
          (And (In cta ctA) (Eq ctx (tag1_c cta)))))
    val e_body_A1 = EInject (HC (CpKappa (b_body_A1)))
    val e_mark_A1 = EInject (CHBinUnion (e_hdr1, e_body_A1))
    val b_body_B2 =
      (ClassBound vx (Exis (TyVariable_id (va, TClass))
          (And (In cta ctB) (Eq ctx (tag2_c cta)))))
    val e_body_B2 = EInject (HC (CpKappa (b_body_B2)))
    val e_mark_B2 = EInject (CHBinUnion (e_hdr2, e_body_B2))
    val e_rhs_pairAB = EInject (CHBinUnion (e_mark_A1, e_mark_B2))
    val e_pairAB = EInject (CHOPair (ctA, ctB))

    val th_dopair_AB =
      inst (lo_class ctB) (inst (lo_class ctA) (dunaev_opair_def_thm ()))
    val th_z_in_pairAB_iff_rhs =
      MP th_dopair_AB
         (inst (lo_class e_rhs_pairAB) (inst (lo_class e_pairAB) (LeftInSoundAx lvX lvY lvz)))
    val th_x_in_body_A1_iff = close_forall_direct vx (ComprAx b_body_A1)
    val th_x_in_body_B2_iff = close_forall_direct vx (ComprAx b_body_B2)

    (* Direction 1a: forall u, (u in A) -> (tag1(u) in (A, B)) *)
    val th_fa_u_in_A_to_tag1 =
      let
        val c_uA = ctx1 (In ctu ctA)
        val th_u_set = in_to_set ctu ctA (Ident Fau (In ctu ctA))
        val th_t1_set = MP th_u_set (Weak c_uA (inst (lo_class ctu) th_tag1_set_u))
        val th_refl = Weak c_uA (inst (lo_class (tag1_c ctu)) thm_eq_refl)
        val th_ex =
          ExisR (Fm_EQuote (And (In cta ctA) (Eq (tag1_c ctu) (tag1_c cta))))
            (lo_class ctu) va (AndR (Ident Fau (In ctu ctA)) th_refl)
        val th_in_body =
          def_to_intro
            (Weak c_uA (inst (lo_class (tag1_c ctu)) th_x_in_body_A1_iff))
            (AndR th_t1_set th_ex)
        val th_in_m1 =
          MP th_in_body
             (Weak c_uA (inst (lo_class (tag1_c ctu)) (inst (lo_class e_body_A1) (inst (lo_class e_hdr1) th_bunion_intro2_PQz))))
        val th_in_rhs =
          MP th_in_m1
             (Weak c_uA (inst (lo_class (tag1_c ctu)) (inst (lo_class e_mark_B2) (inst (lo_class e_mark_A1) th_bunion_intro1_PQz))))
        val th_in_pair =
          def_to_intro
            (Weak c_uA (inst (lo_class (tag1_c ctu)) th_z_in_pairAB_iff_rhs))
            th_in_rhs
      in
        close_forall vu th_in_pair
      end

    (* Direction 1b: forall u, ((u set /\ tag1(u) in (A, B)) -> (u in A)) *)
    val th_fa_u_tag1_to_in_A =
      let
        val fm_hyp = And (Set ctu) (In (tag1_c ctu) e_pairAB)
        val c_hyp = ctx1 fm_hyp
        val th_u_set = and_elim1_I (Ident Fau fm_hyp)
        val th_in_pair = and_elim2_I (Ident Fau fm_hyp)
        val th_in_rhs =
          def_to_elim (Weak c_hyp (inst (lo_class (tag1_c ctu)) th_z_in_pairAB_iff_rhs)) th_in_pair
        val th_or_m12 =
          MP th_in_rhs
             (Weak c_hyp (inst (lo_class (tag1_c ctu)) (inst (lo_class e_mark_B2) (inst (lo_class e_mark_A1) th_bunion_elim_PQz))))

        (* Branch m1: tag1(u) in e_mark_A1 *)
        val fm_in_m1 = In (tag1_c ctu) e_mark_A1
        val c_m1 = Ctx_EQuote (XCtx_of_formulas [fm_in_m1, fm_hyp])
        val th_or_m1 =
          MP (InCtx c_hyp (Ident Fau fm_in_m1))
             (Weak c_m1 (inst (lo_class (tag1_c ctu)) (inst (lo_class e_body_A1) (inst (lo_class e_hdr1) th_bunion_elim_PQz))))
        val fm_in_h1 = In (tag1_c ctu) e_hdr1
        val c_h1 = Ctx_EQuote (XCtx_of_formulas [fm_in_h1, fm_in_m1, fm_hyp])
        val th_h1_bot =
          MP (InCtx c_m1 (Ident Fau fm_in_h1))
             (MP (Weak (Ctx_EQuote (XCtx_of_formulas [fm_in_h1, fm_in_m1])) th_u_set)
                 (Weak c_h1 (inst (lo_class e_c1) (inst (lo_class ctu) th_tag1_not_hdr_un))))
        val th_h1_uA = MP th_h1_bot (A11 c_h1 (In ctu ctA))

        val fm_in_bA1 = In (tag1_c ctu) e_body_A1
        val c_bA1 = Ctx_EQuote (XCtx_of_formulas [fm_in_bA1, fm_in_m1, fm_hyp])
        val th_bA1_ex =
          and_elim2_I
            (def_to_elim (Weak c_bA1 (inst (lo_class (tag1_c ctu)) th_x_in_body_A1_iff))
              (InCtx c_m1 (Ident Fau fm_in_bA1)))
        val fm_wA1 = And (In cta ctA) (Eq (tag1_c ctu) (tag1_c cta))
        val c_wA1 = Ctx_EQuote (XCtx_of_formulas [fm_wA1, fm_in_bA1, fm_in_m1, fm_hyp])
        val th_wA1_id = InCtx c_bA1 (Ident Fau fm_wA1)
        val th_wA1_a_in_A = and_elim1_I th_wA1_id
        val th_wA1_eq = and_elim2_I th_wA1_id
        val th_wA1_u_eq_a =
          MP th_wA1_eq
             (MP (Weak (Ctx_EQuote (XCtx_of_formulas [fm_wA1, fm_in_bA1, fm_in_m1])) th_u_set)
                 (Weak c_wA1 (inst (lo_class cta) (inst (lo_class ctu) th_tag1_inj_uy))))
        val th_wA1_ris =
          MP th_wA1_u_eq_a
             (Weak c_wA1 (inst (lo_class cta) (inst (lo_class ctu) (RightInSoundAx lvX lvY lvW))))
        val th_wA1_u_in_A = def_to_intro (inst (lo_class ctA) th_wA1_ris) th_wA1_a_in_A
        val th_bA1_uA =
          MP th_bA1_ex (ImplR (ExisL (Fm_EQuote fm_wA1) va va TClass th_wA1_u_in_A))
        val th_m1_uA = MP th_or_m1 (ImplR (OrL th_h1_uA th_bA1_uA))

        (* Branch m2: tag1(u) in e_mark_B2 *)
        val fm_in_m2 = In (tag1_c ctu) e_mark_B2
        val c_m2 = Ctx_EQuote (XCtx_of_formulas [fm_in_m2, fm_hyp])
        val th_or_m2 =
          MP (InCtx c_hyp (Ident Fau fm_in_m2))
             (Weak c_m2 (inst (lo_class (tag1_c ctu)) (inst (lo_class e_body_B2) (inst (lo_class e_hdr2) th_bunion_elim_PQz))))
        val fm_in_h2 = In (tag1_c ctu) e_hdr2
        val c_h2 = Ctx_EQuote (XCtx_of_formulas [fm_in_h2, fm_in_m2, fm_hyp])
        val th_h2_bot =
          MP (InCtx c_m2 (Ident Fau fm_in_h2))
             (MP (Weak (Ctx_EQuote (XCtx_of_formulas [fm_in_h2, fm_in_m2])) th_u_set)
                 (Weak c_h2 (inst (lo_class e_tag2) (inst (lo_class ctu) th_tag1_not_hdr_un))))
        val th_h2_uA = MP th_h2_bot (A11 c_h2 (In ctu ctA))

        val fm_in_bB2 = In (tag1_c ctu) e_body_B2
        val c_bB2 = Ctx_EQuote (XCtx_of_formulas [fm_in_bB2, fm_in_m2, fm_hyp])
        val th_bB2_ex =
          and_elim2_I
            (def_to_elim (Weak c_bB2 (inst (lo_class (tag1_c ctu)) th_x_in_body_B2_iff))
              (InCtx c_m2 (Ident Fau fm_in_bB2)))
        val fm_wB2 = And (In cta ctB) (Eq (tag1_c ctu) (tag2_c cta))
        val c_wB2 = Ctx_EQuote (XCtx_of_formulas [fm_wB2, fm_in_bB2, fm_in_m2, fm_hyp])
        val th_wB2_id = InCtx c_bB2 (Ident Fau fm_wB2)
        val th_wB2_a_set = in_to_set cta ctB (and_elim1_I th_wB2_id)
        val th_wB2_eq = and_elim2_I th_wB2_id
        val th_wB2_bot =
          MP th_wB2_eq
             (MP th_wB2_a_set
                 (Weak c_wB2 (inst (lo_class cta) (inst (lo_class ctu) th_tag1_neq_tag2_uy))))
        val th_wB2_u_in_A = MP th_wB2_bot (A11 c_wB2 (In ctu ctA))
        val th_bB2_uA =
          MP th_bB2_ex (ImplR (ExisL (Fm_EQuote fm_wB2) va va TClass th_wB2_u_in_A))
        val th_m2_uA = MP th_or_m2 (ImplR (OrL th_h2_uA th_bB2_uA))

        val th_u_in_A = MP th_or_m12 (ImplR (OrL th_m1_uA th_m2_uA))
      in
        close_forall vu th_u_in_A
      end

    (* Direction 2a: forall u, (u in B) -> (tag2(u) in (A, B)) *)
    val th_fa_u_in_B_to_tag2 =
      let
        val c_uB = ctx1 (In ctu ctB)
        val th_u_set = in_to_set ctu ctB (Ident Fau (In ctu ctB))
        val th_t2_set = MP th_u_set (Weak c_uB (inst (lo_class ctu) th_tag2_set_u))
        val th_refl = Weak c_uB (inst (lo_class (tag2_c ctu)) thm_eq_refl)
        val th_ex =
          ExisR (Fm_EQuote (And (In cta ctB) (Eq (tag2_c ctu) (tag2_c cta))))
            (lo_class ctu) va (AndR (Ident Fau (In ctu ctB)) th_refl)
        val th_in_body =
          def_to_intro
            (Weak c_uB (inst (lo_class (tag2_c ctu)) th_x_in_body_B2_iff))
            (AndR th_t2_set th_ex)
        val th_in_m2 =
          MP th_in_body
             (Weak c_uB (inst (lo_class (tag2_c ctu)) (inst (lo_class e_body_B2) (inst (lo_class e_hdr2) th_bunion_intro2_PQz))))
        val th_in_rhs =
          MP th_in_m2
             (Weak c_uB (inst (lo_class (tag2_c ctu)) (inst (lo_class e_mark_B2) (inst (lo_class e_mark_A1) th_bunion_intro2_PQz))))
        val th_in_pair =
          def_to_intro
            (Weak c_uB (inst (lo_class (tag2_c ctu)) th_z_in_pairAB_iff_rhs))
            th_in_rhs
      in
        close_forall vu th_in_pair
      end

    (* Direction 2b: forall u, ((u set /\ tag2(u) in (A, B)) -> (u in B)) *)
    val th_fa_u_tag2_to_in_B =
      let
        val fm_hyp = And (Set ctu) (In (tag2_c ctu) e_pairAB)
        val c_hyp = ctx1 fm_hyp
        val th_u_set = and_elim1_I (Ident Fau fm_hyp)
        val th_in_pair = and_elim2_I (Ident Fau fm_hyp)
        val th_in_rhs =
          def_to_elim (Weak c_hyp (inst (lo_class (tag2_c ctu)) th_z_in_pairAB_iff_rhs)) th_in_pair
        val th_or_m12 =
          MP th_in_rhs
             (Weak c_hyp (inst (lo_class (tag2_c ctu)) (inst (lo_class e_mark_B2) (inst (lo_class e_mark_A1) th_bunion_elim_PQz))))

        (* Branch m1: tag2(u) in e_mark_A1 *)
        val fm_in_m1 = In (tag2_c ctu) e_mark_A1
        val c_m1 = Ctx_EQuote (XCtx_of_formulas [fm_in_m1, fm_hyp])
        val th_or_m1 =
          MP (InCtx c_hyp (Ident Fau fm_in_m1))
             (Weak c_m1 (inst (lo_class (tag2_c ctu)) (inst (lo_class e_body_A1) (inst (lo_class e_hdr1) th_bunion_elim_PQz))))
        val fm_in_h1 = In (tag2_c ctu) e_hdr1
        val c_h1 = Ctx_EQuote (XCtx_of_formulas [fm_in_h1, fm_in_m1, fm_hyp])
        val th_h1_bot =
          MP (InCtx c_m1 (Ident Fau fm_in_h1))
             (MP (Weak (Ctx_EQuote (XCtx_of_formulas [fm_in_h1, fm_in_m1])) th_u_set)
                 (Weak c_h1 (inst (lo_class e_c1) (inst (lo_class ctu) th_tag2_not_hdr_un))))
        val th_h1_uB = MP th_h1_bot (A11 c_h1 (In ctu ctB))

        val fm_in_bA1 = In (tag2_c ctu) e_body_A1
        val c_bA1 = Ctx_EQuote (XCtx_of_formulas [fm_in_bA1, fm_in_m1, fm_hyp])
        val th_bA1_ex =
          and_elim2_I
            (def_to_elim (Weak c_bA1 (inst (lo_class (tag2_c ctu)) th_x_in_body_A1_iff))
              (InCtx c_m1 (Ident Fau fm_in_bA1)))
        val fm_wA1 = And (In cta ctA) (Eq (tag2_c ctu) (tag1_c cta))
        val c_wA1 = Ctx_EQuote (XCtx_of_formulas [fm_wA1, fm_in_bA1, fm_in_m1, fm_hyp])
        val th_wA1_eq = and_elim2_I (InCtx c_bA1 (Ident Fau fm_wA1))
        val th_wA1_bot =
          MP th_wA1_eq
             (MP (Weak (Ctx_EQuote (XCtx_of_formulas [fm_wA1, fm_in_bA1, fm_in_m1])) th_u_set)
                 (Weak c_wA1 (inst (lo_class cta) (inst (lo_class ctu) th_tag2_neq_tag1_uy))))
        val th_wA1_u_in_B = MP th_wA1_bot (A11 c_wA1 (In ctu ctB))
        val th_bA1_uB =
          MP th_bA1_ex (ImplR (ExisL (Fm_EQuote fm_wA1) va va TClass th_wA1_u_in_B))
        val th_m1_uB = MP th_or_m1 (ImplR (OrL th_h1_uB th_bA1_uB))

        (* Branch m2: tag2(u) in e_mark_B2 *)
        val fm_in_m2 = In (tag2_c ctu) e_mark_B2
        val c_m2 = Ctx_EQuote (XCtx_of_formulas [fm_in_m2, fm_hyp])
        val th_or_m2 =
          MP (InCtx c_hyp (Ident Fau fm_in_m2))
             (Weak c_m2 (inst (lo_class (tag2_c ctu)) (inst (lo_class e_body_B2) (inst (lo_class e_hdr2) th_bunion_elim_PQz))))
        val fm_in_h2 = In (tag2_c ctu) e_hdr2
        val c_h2 = Ctx_EQuote (XCtx_of_formulas [fm_in_h2, fm_in_m2, fm_hyp])
        val th_h2_bot =
          MP (InCtx c_m2 (Ident Fau fm_in_h2))
             (MP (Weak (Ctx_EQuote (XCtx_of_formulas [fm_in_h2, fm_in_m2])) th_u_set)
                 (Weak c_h2 (inst (lo_class e_tag2) (inst (lo_class ctu) th_tag2_not_hdr_un))))
        val th_h2_uB = MP th_h2_bot (A11 c_h2 (In ctu ctB))

        val fm_in_bB2 = In (tag2_c ctu) e_body_B2
        val c_bB2 = Ctx_EQuote (XCtx_of_formulas [fm_in_bB2, fm_in_m2, fm_hyp])
        val th_bB2_ex =
          and_elim2_I
            (def_to_elim (Weak c_bB2 (inst (lo_class (tag2_c ctu)) th_x_in_body_B2_iff))
              (InCtx c_m2 (Ident Fau fm_in_bB2)))
        val fm_wB2 = And (In cta ctB) (Eq (tag2_c ctu) (tag2_c cta))
        val c_wB2 = Ctx_EQuote (XCtx_of_formulas [fm_wB2, fm_in_bB2, fm_in_m2, fm_hyp])
        val th_wB2_id = InCtx c_bB2 (Ident Fau fm_wB2)
        val th_wB2_a_in_B = and_elim1_I th_wB2_id
        val th_wB2_eq = and_elim2_I th_wB2_id
        val th_wB2_u_eq_a =
          MP th_wB2_eq
             (MP (Weak (Ctx_EQuote (XCtx_of_formulas [fm_wB2, fm_in_bB2, fm_in_m2])) th_u_set)
                 (Weak c_wB2 (inst (lo_class cta) (inst (lo_class ctu) th_tag2_inj_uy))))
        val th_wB2_ris =
          MP th_wB2_u_eq_a
             (Weak c_wB2 (inst (lo_class cta) (inst (lo_class ctu) (RightInSoundAx lvX lvY lvW))))
        val th_wB2_u_in_B = def_to_intro (inst (lo_class ctB) th_wB2_ris) th_wB2_a_in_B
        val th_bB2_uB =
          MP th_bB2_ex (ImplR (ExisL (Fm_EQuote fm_wB2) va va TClass th_wB2_u_in_B))
        val th_m2_uB = MP th_or_m2 (ImplR (OrL th_h2_uB th_bB2_uB))

        val th_u_in_B = MP th_or_m12 (ImplR (OrL th_m1_uB th_m2_uB))
      in
        close_forall vu th_u_in_B
      end

    (* Assemble thm_dunaev_first_projection:
       forall A B, ({ a : Class | {{{{a}}}, 1} in (A, B) } = A) *)
    val b_pr1_body = (ClassBound va (In (tag1_c cta) e_pairAB))
    val e_pr1_pair = EInject (HC (CpKappa (b_pr1_body)))
    val th_a_in_pr1_iff = ComprAx b_pr1_body
    val th_3_77_pr1 =
      let
        val c_in_pr1 = ctx1 (In cta e_pr1_pair)
        val th_pr1_unf =
          def_to_elim (Weak c_in_pr1 th_a_in_pr1_iff) (Ident Fau (In cta e_pr1_pair))
        val th_a_in_A =
          MP th_pr1_unf (Weak c_in_pr1 (inst (lo_class cta) th_fa_u_tag1_to_in_A))
        val th_pr1_sub_A =
          def_to_intro
            (inst (lo_class ctA) (inst (lo_class e_pr1_pair) (Thm.SubDef lvP lvQ lva)))
            (close_forall va th_a_in_A)

        val c_in_A = ctx1 (In cta ctA)
        val th_a_set = in_to_set cta ctA (Ident Fau (In cta ctA))
        val th_t1_in_pair =
          MP (Ident Fau (In cta ctA)) (Weak c_in_A (inst (lo_class cta) th_fa_u_in_A_to_tag1))
        val th_a_in_pr1 =
          def_to_intro (Weak c_in_A th_a_in_pr1_iff) (AndR th_a_set th_t1_in_pair)
        val th_A_sub_pr1 =
          def_to_intro
            (inst (lo_class e_pr1_pair) (inst (lo_class ctA) (Thm.SubDef lvP lvQ lva)))
            (close_forall va th_a_in_pr1)

        val th_eq =
          def_to_intro
            (inst (lo_class ctA) (inst (lo_class e_pr1_pair) (Thm.EqDef lvP lvQ)))
            (AndR th_pr1_sub_A th_A_sub_pr1)
      in
        close_forall_direct vA (close_forall_direct vB th_eq)
      end

    (* Assemble thm_dunaev_second_projection:
       forall A B, ({ b : Class | {{{{b}}}, 2} in (A, B) } = B) *)
    val b_pr2_body = (ClassBound vb (In (tag2_c ctb) e_pairAB))
    val e_pr2_pair = EInject (HC (CpKappa (b_pr2_body)))
    val th_b_in_pr2_iff = ComprAx b_pr2_body
    val th_3_78_pr2 =
      let
        val c_in_pr2 = ctx1 (In ctb e_pr2_pair)
        val th_pr2_unf =
          def_to_elim (Weak c_in_pr2 th_b_in_pr2_iff) (Ident Fau (In ctb e_pr2_pair))
        val th_b_in_B =
          MP th_pr2_unf (Weak c_in_pr2 (inst (lo_class ctb) th_fa_u_tag2_to_in_B))
        val th_pr2_sub_B =
          def_to_intro
            (inst (lo_class ctB) (inst (lo_class e_pr2_pair) (Thm.SubDef lvP lvQ lvb)))
            (close_forall vb th_b_in_B)

        val c_in_B = ctx1 (In ctb ctB)
        val th_b_set = in_to_set ctb ctB (Ident Fau (In ctb ctB))
        val th_t2_in_pair =
          MP (Ident Fau (In ctb ctB)) (Weak c_in_B (inst (lo_class ctb) th_fa_u_in_B_to_tag2))
        val th_b_in_pr2 =
          def_to_intro (Weak c_in_B th_b_in_pr2_iff) (AndR th_b_set th_t2_in_pair)
        val th_B_sub_pr2 =
          def_to_intro
            (inst (lo_class e_pr2_pair) (inst (lo_class ctB) (Thm.SubDef lvP lvQ lvb)))
            (close_forall vb th_b_in_pr2)

        val th_eq =
          def_to_intro
            (inst (lo_class ctB) (inst (lo_class e_pr2_pair) (Thm.EqDef lvP lvQ)))
            (AndR th_pr2_sub_B th_B_sub_pr2)
      in
        close_forall_direct vA (close_forall_direct vB th_eq)
      end

    (* Verify statement-exactness of thm_dunaev_first_projection and thm_dunaev_second_projection at load time *)
    val _ =
      let
        val exp_3_77 = EInject (HA (ApStmt (Fau, ectx, Fm_EQuote (dunaev_pr1_expanded_fm ()))))
        val exp_3_78 = EInject (HA (ApStmt (Fau, ectx, Fm_EQuote (dunaev_pr2_expanded_fm ()))))
      in
        if Thm.Stmt_Expression th_3_77_pr1 = exp_3_77 andalso
           Thm.Stmt_Expression th_3_78_pr2 = exp_3_78 then ()
        else raise Fail "Statement-exactness check failed for thm_dunaev_first_projection or thm_dunaev_second_projection"
      end

    (* Derive Dunaev Ordered Pair Injectivity from thm_dunaev_first_projection and thm_dunaev_second_projection:
       forall A B C D, (((A, B) = (C, D)) -> ((A = C) /\ (B = D))) *)
    val th_eq_trans_PQR =
      close_forall_direct vP
        (close_forall_direct vQ
          (close_forall_direct vR
            (inst (lo_class ctR) (inst (lo_class ctQ) (inst (lo_class ctP) thm_eq_trans)))))
    val th_dunaev_opair_inj =
      let
        val e_pairCD = EInject (CHOPair (ctC, ctD))
        val fm_pair_eq = Eq e_pairAB e_pairCD
        val c_peq = ctx1 fm_pair_eq
        val th_lis_pair =
          MP (Ident Fau fm_pair_eq)
             (Weak c_peq (inst (lo_class e_pairCD) (inst (lo_class e_pairAB) (LeftInSoundAx lvX lvY lvz))))

        val b_pr1_CD = (ClassBound va (In (tag1_c cta) e_pairCD))
        val e_pr1_CD = EInject (HC (CpKappa (b_pr1_CD)))
        val th_a_in_pr1_CD_iff = ComprAx b_pr1_CD

        val c_a_pr1AB = Ctx_EQuote (XCtx_of_formulas [In cta e_pr1_pair, fm_pair_eq])
        val th_a1_unf =
          def_to_elim (Weak c_a_pr1AB th_a_in_pr1_iff) (InCtx c_peq (Ident Fau (In cta e_pr1_pair)))
        val th_a1_t1_in_CD =
          def_to_elim
            (inst (lo_class (tag1_c cta)) (Weak (ctx1 (In cta e_pr1_pair)) th_lis_pair))
            (and_elim2_I th_a1_unf)
        val th_a1_in_pr1CD =
          def_to_intro (Weak c_a_pr1AB th_a_in_pr1_CD_iff) (AndR (and_elim1_I th_a1_unf) th_a1_t1_in_CD)
        val th_pr1AB_sub_pr1CD =
          def_to_intro
            (Weak c_peq (inst (lo_class e_pr1_CD) (inst (lo_class e_pr1_pair) (Thm.SubDef lvP lvQ lva))))
            (close_forall va th_a1_in_pr1CD)

        val c_a_pr1CD = Ctx_EQuote (XCtx_of_formulas [In cta e_pr1_CD, fm_pair_eq])
        val th_a2_unf =
          def_to_elim (Weak c_a_pr1CD th_a_in_pr1_CD_iff) (InCtx c_peq (Ident Fau (In cta e_pr1_CD)))
        val th_a2_t1_in_AB =
          def_to_intro
            (inst (lo_class (tag1_c cta)) (Weak (ctx1 (In cta e_pr1_CD)) th_lis_pair))
            (and_elim2_I th_a2_unf)
        val th_a2_in_pr1AB =
          def_to_intro (Weak c_a_pr1CD th_a_in_pr1_iff) (AndR (and_elim1_I th_a2_unf) th_a2_t1_in_AB)
        val th_pr1CD_sub_pr1AB =
          def_to_intro
            (Weak c_peq (inst (lo_class e_pr1_pair) (inst (lo_class e_pr1_CD) (Thm.SubDef lvP lvQ lva))))
            (close_forall va th_a2_in_pr1AB)

        val th_pr1AB_eq_pr1CD =
          def_to_intro
            (Weak c_peq (inst (lo_class e_pr1_CD) (inst (lo_class e_pr1_pair) (Thm.EqDef lvP lvQ))))
            (AndR th_pr1AB_sub_pr1CD th_pr1CD_sub_pr1AB)
        val th_pr1AB_eq_A = Weak c_peq (inst (lo_class ctB) (inst (lo_class ctA) th_3_77_pr1))
        val th_A_eq_pr1AB =
          MP th_pr1AB_eq_A
             (Weak c_peq (inst (lo_class ctA) (inst (lo_class e_pr1_pair) thm_eq_sym)))
        val th_pr1CD_eq_C = Weak c_peq (inst (lo_class ctD) (inst (lo_class ctC) th_3_77_pr1))
        val th_A_eq_pr1CD =
          MP (AndR th_A_eq_pr1AB th_pr1AB_eq_pr1CD)
             (Weak c_peq (inst (lo_class e_pr1_CD) (inst (lo_class e_pr1_pair) (inst (lo_class ctA) th_eq_trans_PQR))))
        val th_A_eq_C =
          MP (AndR th_A_eq_pr1CD th_pr1CD_eq_C)
             (Weak c_peq (inst (lo_class ctC) (inst (lo_class e_pr1_CD) (inst (lo_class ctA) th_eq_trans_PQR))))

        val b_pr2_CD = (ClassBound vb (In (tag2_c ctb) e_pairCD))
        val e_pr2_CD = EInject (HC (CpKappa (b_pr2_CD)))
        val th_b_in_pr2_CD_iff = ComprAx b_pr2_CD

        val c_b_pr2AB = Ctx_EQuote (XCtx_of_formulas [In ctb e_pr2_pair, fm_pair_eq])
        val th_b1_unf =
          def_to_elim (Weak c_b_pr2AB th_b_in_pr2_iff) (InCtx c_peq (Ident Fau (In ctb e_pr2_pair)))
        val th_b1_t2_in_CD =
          def_to_elim
            (inst (lo_class (tag2_c ctb)) (Weak (ctx1 (In ctb e_pr2_pair)) th_lis_pair))
            (and_elim2_I th_b1_unf)
        val th_b1_in_pr2CD =
          def_to_intro (Weak c_b_pr2AB th_b_in_pr2_CD_iff) (AndR (and_elim1_I th_b1_unf) th_b1_t2_in_CD)
        val th_pr2AB_sub_pr2CD =
          def_to_intro
            (Weak c_peq (inst (lo_class e_pr2_CD) (inst (lo_class e_pr2_pair) (Thm.SubDef lvP lvQ lvb))))
            (close_forall vb th_b1_in_pr2CD)

        val c_b_pr2CD = Ctx_EQuote (XCtx_of_formulas [In ctb e_pr2_CD, fm_pair_eq])
        val th_b2_unf =
          def_to_elim (Weak c_b_pr2CD th_b_in_pr2_CD_iff) (InCtx c_peq (Ident Fau (In ctb e_pr2_CD)))
        val th_b2_t2_in_AB =
          def_to_intro
            (inst (lo_class (tag2_c ctb)) (Weak (ctx1 (In ctb e_pr2_CD)) th_lis_pair))
            (and_elim2_I th_b2_unf)
        val th_b2_in_pr2AB =
          def_to_intro (Weak c_b_pr2CD th_b_in_pr2_iff) (AndR (and_elim1_I th_b2_unf) th_b2_t2_in_AB)
        val th_pr2CD_sub_pr2AB =
          def_to_intro
            (Weak c_peq (inst (lo_class e_pr2_pair) (inst (lo_class e_pr2_CD) (Thm.SubDef lvP lvQ lvb))))
            (close_forall vb th_b2_in_pr2AB)

        val th_pr2AB_eq_pr2CD =
          def_to_intro
            (Weak c_peq (inst (lo_class e_pr2_CD) (inst (lo_class e_pr2_pair) (Thm.EqDef lvP lvQ))))
            (AndR th_pr2AB_sub_pr2CD th_pr2CD_sub_pr2AB)
        val th_pr2AB_eq_B = Weak c_peq (inst (lo_class ctB) (inst (lo_class ctA) th_3_78_pr2))
        val th_B_eq_pr2AB =
          MP th_pr2AB_eq_B
             (Weak c_peq (inst (lo_class ctB) (inst (lo_class e_pr2_pair) thm_eq_sym)))
        val th_pr2CD_eq_D = Weak c_peq (inst (lo_class ctD) (inst (lo_class ctC) th_3_78_pr2))
        val th_B_eq_pr2CD =
          MP (AndR th_B_eq_pr2AB th_pr2AB_eq_pr2CD)
             (Weak c_peq (inst (lo_class e_pr2_CD) (inst (lo_class e_pr2_pair) (inst (lo_class ctB) th_eq_trans_PQR))))
        val th_B_eq_D =
          MP (AndR th_B_eq_pr2CD th_pr2CD_eq_D)
             (Weak c_peq (inst (lo_class ctD) (inst (lo_class e_pr2_CD) (inst (lo_class ctB) th_eq_trans_PQR))))
      in
        close_forall_direct vA
          (close_forall_direct vB
            (close_forall_direct vC
              (close_forall vD (AndR th_A_eq_C th_B_eq_D))))
      end

    (* The pair proof excludes equality by deriving bottom. Discharge each
       equality with negation introduction and state it with the named tags. *)
    fun tag_inequality i j exclusion =
      let
        val (same, _) = SeqKitBase.dest_impl (DefGen.concl exclusion)
        val absurd = SeqKitBase.use exclusion (Ident Fau same)
        val target = EInject (HP (TpNeg (Eq (set_numeral i) (set_numeral j))))
      in EqSubst.restate target (SeqKitBase.negI absurd) end
    val distinct = DefGen.verify "thm_numeral_tags_distinct"
      (AndR (tag_inequality 0 1 th_c0_neq_c1)
        (AndR (tag_inequality 0 2 th_c0_neq_tag2) (tag_inequality 1 2 th_c1_neq_tag2)))
  in
    (th_3_11_intensionality,
     th_3_37_fam_eval,
     th_3_58_v_ind,
     th_3_59_omega_ind,
     th_3_60_on_ind,
     th_3_61_omega_tr,
     th_3_62_omega_ord,
     th_3_63_omega_in_on,
     th_3_64_iscard,
     th_card_V,
     th_3_66_on_card,
     th_3_67_v_not_card,
     th_3_71_tci,
     th_3_77_pr1,
     th_3_78_pr2,
     th_dunaev_opair_inj,
     distinct,
     th_not_in_self,
     th_On_proper,
     th_V_proper)
  end;
local
  open GlobVar SeqKitBase
  val a = EVar vA and b = EVar vB
  fun projection_law name projection component construction =
    let
      val target = Eq (projection (COPair (a, b))) component
      val instance = allE (EqSubst.fold_terms numeral_tags construction) [a, b]
    in Thm.name_theorem name (allI vA (allI vB (EqSubst.restate target instance))) end
in
  val thm_dunaev_first_projection = projection_law "thm_dunaev_first_projection"
    CPr1 a thm_3_77_dunaev_pr1_sub
  val thm_dunaev_second_projection = projection_law "thm_dunaev_second_projection"
    CPr2 b thm_3_78_dunaev_pr2_sub
end;
fun dunaev_pr1_def_entry_fm () = thm_to_entry_fm thm_dunaev_first_projection ();
fun dunaev_pr2_def_entry_fm () = thm_to_entry_fm thm_dunaev_second_projection ();
val thm_3_37_family_eval_when_defined = Thm.name_theorem "thm_family_evaluation" thm_3_37_family_eval_when_defined;  (* #8220: cited by name *)
val thm_3_11_intensionality = Thm.name_theorem "thm_intensionality" thm_3_11_intensionality;  (* #8220: cited by name *)
val thm_3_63_omega_in_on = Thm.name_theorem "thm_omega_in_ordinals" thm_3_63_omega_in_on;  (* #8220: cited by name *)
val thm_3_59_omega_inductive = Thm.name_theorem "thm_omega_inductive" thm_3_59_omega_inductive;  (* #8220: cited by name *)
val thm_3_62_omega_ordinal = Thm.name_theorem "thm_omega_ordinal" thm_3_62_omega_ordinal;  (* #8220: cited by name *)
val thm_3_61_omega_transitive = Thm.name_theorem "thm_omega_transitive" thm_3_61_omega_transitive;  (* #8220: cited by name *)
val thm_3_66_on_card_sub_on = Thm.name_theorem "thm_ordinals_cardinal" thm_3_66_on_card_sub_on;  (* #8220: cited by name *)
val thm_3_60_on_inductive = Thm.name_theorem "thm_ordinals_inductive" thm_3_60_on_inductive;  (* #8220: cited by name *)
val thm_3_71_transitive_class_induction = Thm.name_theorem "thm_transitive_class_induction" thm_3_71_transitive_class_induction;  (* #8220: cited by name *)
val thm_3_58_v_inductive = Thm.name_theorem "thm_universal_class_inductive" thm_3_58_v_inductive;  (* #8220: cited by name *)
val thm_3_67_v_not_cardinal = Thm.name_theorem "thm_universal_class_not_cardinal" thm_3_67_v_not_cardinal;  (* #8220: cited by name *)

val _ =
  List.app
    (fn th => verify_meta_or_incompleteness_opt_prf (SOME th))
    [thm_3_11_intensionality,
     thm_3_37_family_eval_when_defined,
     thm_3_58_v_inductive,
     thm_3_59_omega_inductive,
     thm_3_60_on_inductive,
     thm_3_61_omega_transitive,
     thm_3_62_omega_ordinal,
     thm_3_63_omega_in_on,
     thm_3_64_is_cardinal_def,
     thm_3_66_on_card_sub_on,
     thm_3_67_v_not_cardinal,
     thm_3_71_transitive_class_induction,
     thm_3_77_dunaev_pr1_sub,
     thm_3_78_dunaev_pr2_sub,
     thm_dunaev_opair_injective,
     thm_not_in_self,
     thm_burali_forti_on_proper,
     thm_v_is_proper_class];

val _ = unmute ();
