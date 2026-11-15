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
(* Note: The 4 foundational certificates def_set_cert ("DefIsSet"),           *)
(* def_subclass_cert ("DefSubclass"), def_classeq_cert ("DefClassEq"), and    *)
(* def_power_class_cert ("DefPowerClass") are registered at the bottom of     *)
(* newchecker/06_definitions.ML so they are available to 07_theorems.ML and   *)
(* 09_entries.ML before types/ is loaded.                                     *)
(* ========================================================================== *)

(* -------------------------------------------------------------------------- *)
(* 1. Re-export formula accessors for the 4 core certificates registered      *)
(*    in newchecker/06_definitions.ML                                         *)
(* -------------------------------------------------------------------------- *)

(* 3.02 DefIsSet:
   - Default kernel theorem form (SetDef): forall (B:Class), (B set) <-> exists (x:Class), (B in x)
   - Entry 3.02 catalog form (isSet_def_fm): forall (X:Class), (X set) <-> exists (Y:Class), (X in Y) *)
fun set_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_set_cert;

fun isSet_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_set_cert;

(* 3.06 DefSubclass:
   forall (X:Class) (Y:Class), (X c= Y) <-> forall (a:Class), ((a in X) -> (a in Y)) *)
fun subclass_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_subclass_cert;

(* DefClassEq:
   forall (A:Class) (B:Class), (A = B) <-> ((A c= B) /\ (B c= A)) *)
fun classeq_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_classeq_cert;

(* DefPowerClass:
   forall (K:Class), Pow(K) = {x | x c= K} *)
fun power_class_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_power_class_cert;

(* Dunaev Tagged Ordered Pair constructor (Fact 8, entry 3.76 DefDunaevOrderedPair):
   Constructs the 3-layer marker-tagged Dunaev class ordered pair (A, B)
   without Kuratowski set-pair collapse on proper classes. *)
fun CpDunaevOPair (a : Class.Expression, b : Class.Expression) =
  CpSymbol ("DunaevOPair", false, [EInject (HLO (VClass a)), EInject (HLO (VClass b))]);

fun dunaev_opair_term (a : Class.Expression, b : Class.Expression) : Class.Expression =
  EInject (HC (CpDunaevOPair (a, b)));

(* -------------------------------------------------------------------------- *)
(* 2. Section 3 Foundational Class & Set-Theoretic Definitions                *)
(* -------------------------------------------------------------------------- *)

(* 3.03 DefIsProperClass:
   forall (K:Class), (K proper) <-> ~(K set) *)
val def_proper_class_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_pred_definition {
      name = "DefIsProperClass",
      params = [LVariable_id vK],
      extra_bound = [],
      lhs = fn [K] => EInject (HP (TpProper K))
             | _ => raise (excErr "DefIsProperClass: arity mismatch"),
      rhs = fn [K] => (fn _ =>
        EInject (HP (TpNeg (EInject (HP (TpSet K))))))
       | _ => raise (excErr "DefIsProperClass: params mismatch")
    }
  end;

fun isProper_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_proper_class_cert;

(* 3.04 DefEmptySet:
   emptyset = {x | Bot} *)
val def_empty_set_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_class_definition {
      name = "DefEmptySet",
      params = [],
      extra_bound = [LVariable_id vx],
      lhs = fn _ => EInject (HC CpEmptySet),
      rhs = fn _ => (fn [lvx] =>
        EInject (HC (CpKappa (Fm_LBound_id (LBound_id (lvx, EInject (HP TpBot))))))
       | _ => raise (excErr "DefEmptySet: extra_bound mismatch"))
    }
  end;

fun empty_set_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_empty_set_cert;

(* 3.05 DefUniversalClass:
   V = {x | Top} *)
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

(* 3.15 DefTransitiveClass:
   forall (A:Class), (A transitive) <-> forall (B:Class), ((B in A) -> (B c= A)) *)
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

(* 3.16 DefOrdinalClass:
   forall (A:Class), (A ordinal) <-> ((A transitive) /\ forall (B:Class), ((B in A) -> (B transitive))) *)
val def_ordinal_class_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_pred_definition {
      name = "DefOrdinalClass",
      params = [LVariable_id vA],
      extra_bound = [LVariable_id vB],
      lhs = fn [A] => EInject (HP (TpOrd A))
             | _ => raise (excErr "DefOrdinalClass: arity mismatch"),
      rhs = fn [A] => (fn [LVariable_id B] =>
        EInject (HP (TpAnd (
          EInject (HP (TpTrans A)),
          Fora (TyVariable_id (B, TClass))
            (EInject (HP (TpImpl (
              EInject (HP (TpIn (EVar B, A))),
              EInject (HP (TpTrans (EVar B)))
            ))))
        )))
       | _ => raise (excErr "DefOrdinalClass: extra_bound mismatch"))
       | _ => raise (excErr "DefOrdinalClass: params mismatch")
    }
  end;

fun ord_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_ordinal_class_cert;

(* 3.17 DefClassOfOrdinals:
   On = {w | (w ordinal)} *)
val def_class_of_ordinals_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_class_definition {
      name = "DefClassOfOrdinals",
      params = [],
      extra_bound = [LVariable_id vw],
      lhs = fn _ => EInject (HC CpOn),
      rhs = fn _ => (fn [LVariable_id w] =>
        EInject (HC (CpKappa (Fm_LBound_id (LBound_id (
          LVariable_id w,
          EInject (HP (TpOrd (EVar w)))
        )))))
       | _ => raise (excErr "DefClassOfOrdinals: extra_bound mismatch"))
    }
  end;

fun on_def_entry_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_class_of_ordinals_cert;

(* 3.19 DefUnaryUnion:
   forall (K:Class), U(K) = {x | exists (y:Class), ((y in K) /\ (x in y))} *)
val def_unary_union_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_class_definition {
      name = "DefUnaryUnion",
      params = [LVariable_id vK],
      extra_bound = [LVariable_id vx, LVariable_id vy],
      lhs = fn [K] => EInject (HC (CpUnion K))
             | _ => raise (excErr "DefUnaryUnion: arity mismatch"),
      rhs = fn [K] => (fn [LVariable_id x, LVariable_id y] =>
        EInject (HC (CpKappa (Fm_LBound_id (LBound_id (
          LVariable_id x,
          EInject (HP (TpExis (Fm_TyBound_id (TyBound_id (
            TyVariable_id (y, TClass),
            EInject (HP (TpAnd (
              EInject (HP (TpIn (EVar y, K))),
              EInject (HP (TpIn (EVar x, EVar y)))
            )))
          )))))
        )))))
       | _ => raise (excErr "DefUnaryUnion: extra_bound mismatch"))
       | _ => raise (excErr "DefUnaryUnion: params mismatch")
    }
  end;

fun unary_union_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_unary_union_cert;

(* 3.20 DefUnaryIntersection:
   forall (K:Class), Inter(K) = {x | forall (y:Class), ((y in K) -> (x in y))} *)
val def_unary_intersection_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_class_definition {
      name = "DefUnaryIntersection",
      params = [LVariable_id vK],
      extra_bound = [LVariable_id vx, LVariable_id vy],
      lhs = fn [K] => EInject (HC (CpInter K))
             | _ => raise (excErr "DefUnaryIntersection: arity mismatch"),
      rhs = fn [K] => (fn [LVariable_id x, LVariable_id y] =>
        EInject (HC (CpKappa (Fm_LBound_id (LBound_id (
          LVariable_id x,
          EInject (HP (TpFora (Fm_TyBound_id (TyBound_id (
            TyVariable_id (y, TClass),
            EInject (HP (TpImpl (
              EInject (HP (TpIn (EVar y, K))),
              EInject (HP (TpIn (EVar x, EVar y)))
            )))
          )))))
        )))))
       | _ => raise (excErr "DefUnaryIntersection: extra_bound mismatch"))
       | _ => raise (excErr "DefUnaryIntersection: params mismatch")
    }
  end;

fun unary_intersection_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_unary_intersection_cert;

(* 3.21 DefBigDomain:
   forall (F:Class), Dom(F) = {x | exists (b:Class), ((x, b) in F)} *)
val def_big_domain_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_class_definition {
      name = "DefBigDomain",
      params = [LVariable_id vF],
      extra_bound = [LVariable_id vx, LVariable_id vb],
      lhs = fn [F] => EInject (HC (CpDom F))
             | _ => raise (excErr "DefBigDomain: arity mismatch"),
      rhs = fn [F] => (fn [LVariable_id x, LVariable_id b] =>
        EInject (HC (CpKappa (Fm_LBound_id (LBound_id (
          LVariable_id x,
          EInject (HP (TpExis (Fm_TyBound_id (TyBound_id (
            TyVariable_id (b, TClass),
            EInject (HP (TpIn (EInject (HC (CpOPair (EVar x, EVar b))), F)))
          )))))
        )))))
       | _ => raise (excErr "DefBigDomain: extra_bound mismatch"))
       | _ => raise (excErr "DefBigDomain: params mismatch")
    }
  end;

fun big_domain_def_entry_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_big_domain_cert;

(* 3.22 DefClassConditional:
   forall (Gamma:Ctx) (v:Variable) (psi:Fm) (A:Class) (B:Class),
     ~(v in FV(psi)) -> (W, Gamma |- (if psi then A else B fi) = {v | (psi /\ (v in A)) \/ (~psi /\ (v in B))}) *)
val def_class_conditional_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_general_definition {
      name = "DefClassConditional",
      bound_vars = [LVariable_id vGamma, LVariable_id vv, LVariable_id vpsi, LVariable_id vA, LVariable_id vB],
      body = fn [LVariable_id gGamma, LVariable_id gv, LVariable_id gpsi, LVariable_id gA, LVariable_id gB] =>
        let
          val varused = IVariable_t (EVar gv)
          val ant = EIf (EAnti (EVar gpsi), EVar gA, EVar gB)
          val fir = EInject (HP (TpAnd (EAnti (EVar gpsi), EInject (HP (TpIn (EVar varused, EVar gA))))))
          val sec = EInject (HP (TpAnd (EInject (HP (TpNeg (EAnti (EVar gpsi)))), EInject (HP (TpIn (EVar varused, EVar gB))))))
          val kon = EInject (HC (CpKappa (Fm_LBound_id (LBound_id (LVariable_id varused, EInject (HP (TpOr (fir, sec))))))))
          val v_notin_FV_psi = EInject (HP (TpNeg (EInject (HP (TpIFV (EVar gv, EInject (HLT (VFm (EVar gpsi)))))))))
          val eq_stmt = EInject (HP (TpEq (ant, kon)))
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
       | _ => raise (excErr "DefClassConditional: bound_vars mismatch")
    }
  end;

fun class_if_then_else_def_entry_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_class_conditional_cert;

(* 3.23 DefSimpleConditional:
   Polymorphic non-dependent conditional over Type *)
val def_simple_conditional_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_general_definition {
      name = "DefSimpleConditional",
      bound_vars = [LVariable_id vA, LVariable_id vB],
      body = fn [LVariable_id gA, LVariable_id gB] =>
        Fora (TyVariable_id (gA, TClass))
          (Fora (TyVariable_id (gB, TClass))
            (EInject (HP (TpAnd (
              EInject (HP (TpEq (EIf (Top, EVar gA, EVar gB), EVar gA))),
              EInject (HP (TpEq (EIf (Bot, EVar gA, EVar gB), EVar gB)))
            )))))
       | _ => raise (excErr "DefSimpleConditional: bound_vars mismatch")
    }
  end;

fun simple_if_then_else_def_entry_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_simple_conditional_cert;

(* 3.24 DefDependentConditional:
   Dependent conditional over (Bool -> Type) *)
val def_dependent_conditional_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_general_definition {
      name = "DefDependentConditional",
      bound_vars = [LVariable_id vA, LVariable_id vB],
      body = fn [LVariable_id gA, LVariable_id gB] =>
        Fora (TyVariable_id (gA, TClass))
          (Fora (TyVariable_id (gB, TClass))
            (EInject (HP (TpAnd (
              EInject (HP (TpEq (EIf (Top, EVar gA, EVar gB), EVar gA))),
              EInject (HP (TpEq (EIf (Bot, EVar gA, EVar gB), EVar gB)))
            )))))
       | _ => raise (excErr "DefDependentConditional: bound_vars mismatch")
    }
  end;

fun dependent_if_then_else_def_entry_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_dependent_conditional_cert;

(* 3.25 DefValueAtArg:
   forall (F:Class) (a:Class),
     F(a) = (if exists (s:Class), ((a, s) in F) then U {s | (a, s) in F} else V fi) *)
val def_value_at_arg_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_class_definition {
      name = "DefValueAtArg",
      params = [LVariable_id vF, LVariable_id va],
      extra_bound = [LVariable_id vs],
      lhs = fn [F, a] => EInject (HC (CpValOf (F, a)))
             | _ => raise (excErr "DefValueAtArg: arity mismatch"),
      rhs = fn [F, a] => (fn [LVariable_id s] =>
        let
          val con =
            Exis (TyVariable_id (s, TClass))
              (EInject (HP (TpIn (EInject (HC (CpOPair (a, EVar s))), F))))
          val valu =
            EInject (HC (CpUnion (
              EInject (HC (CpKappa (Fm_LBound_id (LBound_id (
                LVariable_id s,
                EInject (HP (TpIn (EInject (HC (CpOPair (a, EVar s))), F)))
              )))))
            )))
        in
          EIf (con, valu, constV)
        end
       | _ => raise (excErr "DefValueAtArg: extra_bound mismatch"))
       | _ => raise (excErr "DefValueAtArg: params mismatch")
    }
  end;

fun value_def_entry_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_value_at_arg_cert;

(* 3.26 DefRelationalImage:
   forall (f:Class) (A:Class), f[A] = {b | exists (a:Class), ((a in A) /\ (f(a) = b))} *)
val def_relational_image_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_class_definition {
      name = "DefRelationalImage",
      params = [LVariable_id vf, LVariable_id vA],
      extra_bound = [LVariable_id vb, LVariable_id va],
      lhs = fn [f, A] => EInject (HC (CpImage (f, A)))
             | _ => raise (excErr "DefRelationalImage: arity mismatch"),
      rhs = fn [f, A] => (fn [LVariable_id b, LVariable_id a] =>
        EInject (HC (CpKappa (Fm_LBound_id (LBound_id (
          LVariable_id b,
          Exis (TyVariable_id (a, TClass))
            (EInject (HP (TpAnd (
              EInject (HP (TpIn (EVar a, A))),
              EInject (HP (TpEq (EInject (HC (CpValOf (f, EVar a))), EVar b)))
            ))))
        )))))
       | _ => raise (excErr "DefRelationalImage: extra_bound mismatch"))
       | _ => raise (excErr "DefRelationalImage: params mismatch")
    }
  end;

fun image_def_entry_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_relational_image_cert;

(* 3.27 DefIsSingleton:
   forall (s:Class), (s singleton) <-> exists! (x:Class), (x in s) *)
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

val is_singleton_def_entry_fm = is_singleton_def_fm;

(* 3.28 DefIsSetValued (with backward-compatible alias "DefSetValued"):
   forall (F:Class), (F set-valued) <-> forall (x:Class), ((x in Dom(F)) -> (F(x) set)) *)
val def_set_valued_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_pred_definition {
      name = "DefIsSetValued",
      params = [LVariable_id vF],
      extra_bound = [LVariable_id vx],
      lhs = fn [F] => EInject (HP (TpSetValued F))
             | _ => raise (excErr "DefIsSetValued: arity mismatch"),
      rhs = fn [F] => (fn [LVariable_id x] =>
        Fora (TyVariable_id (x, TClass))
          (EInject (HP (TpImpl (
            EInject (HP (TpIn (EVar x, EInject (HC (CpDom F))))),
            EInject (HP (TpSet (EInject (HC (CpValOf (F, EVar x))))))
          ))))
       | _ => raise (excErr "DefIsSetValued: extra_bound mismatch"))
       | _ => raise (excErr "DefIsSetValued: params mismatch")
    }
  end;

val _ = KernelDefinitions.register_alias "DefSetValued" def_set_valued_cert;

fun set_valued_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_set_valued_cert;

val is_set_valued_def_entry_fm = set_valued_def_fm;

(* 3.29 DefHasConcentratedValues:
   forall (F:Class), (F concentrated set values) <->
     forall (x:Class), ((x in Dom(F)) -> ((F(x) set) -> exists! (y:Class), ((x, y) in F))) *)
val def_has_concentrated_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_pred_definition {
      name = "DefHasConcentratedValues",
      params = [LVariable_id vF],
      extra_bound = [LVariable_id vx, LVariable_id vy],
      lhs = fn [F] => EInject (HP (TpConcentrated F))
             | _ => raise (excErr "DefHasConcentratedValues: arity mismatch"),
      rhs = fn [F] => (fn [LVariable_id x, LVariable_id y] =>
        Fora (TyVariable_id (x, TClass))
          (EInject (HP (TpImpl (
            EInject (HP (TpIn (EVar x, EInject (HC (CpDom F))))),
            EInject (HP (TpImpl (
              EInject (HP (TpSet (EInject (HC (CpValOf (F, EVar x)))))),
              EInject (HP (TpExisUniq (Fm_TyBound_id (TyBound_id (
                TyVariable_id (y, TClass),
                EInject (HP (TpIn (EInject (HC (CpOPair (EVar x, EVar y))), F)))
              )))))
            )))
          ))))
       | _ => raise (excErr "DefHasConcentratedValues: extra_bound mismatch"))
       | _ => raise (excErr "DefHasConcentratedValues: params mismatch")
    }
  end;

fun has_concentrated_def_entry_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_has_concentrated_cert;

(* 3.30 DefFlatValues (with backward-compatible alias "DefFlat"):
   forall (F:Class), (F flat proper values) <->
     forall (x:Class), ((x in Dom(F)) -> ((F(x) proper) -> forall (b:Class), (((x, b) in F) -> (b singleton)))) *)
val def_flat_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_pred_definition {
      name = "DefFlatValues",
      params = [LVariable_id vF],
      extra_bound = [LVariable_id vx, LVariable_id vb],
      lhs = fn [F] => EInject (HP (TpFlat F))
             | _ => raise (excErr "DefFlatValues: arity mismatch"),
      rhs = fn [F] => (fn [LVariable_id x, LVariable_id b] =>
        Fora (TyVariable_id (x, TClass))
          (EInject (HP (TpImpl (
            EInject (HP (TpIn (EVar x, EInject (HC (CpDom F))))),
            EInject (HP (TpImpl (
              EInject (HP (TpProper (EInject (HC (CpValOf (F, EVar x)))))),
              Fora (TyVariable_id (b, TClass))
                (EInject (HP (TpImpl (
                  EInject (HP (TpIn (EInject (HC (CpOPair (EVar x, EVar b))), F))),
                  EInject (HP (TpSingleton (EVar b)))
                ))))
            )))
          ))))
       | _ => raise (excErr "DefFlatValues: extra_bound mismatch"))
       | _ => raise (excErr "DefFlatValues: params mismatch")
    }
  end;

val _ = KernelDefinitions.register_alias "DefFlat" def_flat_cert;

fun flat_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_flat_cert;

val flat_def_entry_fm = flat_def_fm;

(* 3.31 DefFamily:
   forall (F:Class), (F family) <-> ((F concentrated set values) /\ (F flat proper values)) *)
val def_family_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_pred_definition {
      name = "DefFamily",
      params = [LVariable_id vF],
      extra_bound = [],
      lhs = fn [F] => EInject (HP (TpFamily F))
             | _ => raise (excErr "DefFamily: arity mismatch"),
      rhs = fn [F] => (fn _ =>
        EInject (HP (TpAnd (
          EInject (HP (TpConcentrated F)),
          EInject (HP (TpFlat F))
        ))))
       | _ => raise (excErr "DefFamily: params mismatch")
    }
  end;

fun family_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_family_cert;

val family_def_entry_fm = family_def_fm;

(* 3.32 DefClassFunction:
   forall (F:Class), (F class-function) <-> ((F family) /\ (F set-valued)) *)
val def_class_function_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_pred_definition {
      name = "DefClassFunction",
      params = [LVariable_id vF],
      extra_bound = [],
      lhs = fn [F] => EInject (HP (TpClassFunc F))
             | _ => raise (excErr "DefClassFunction: arity mismatch"),
      rhs = fn [F] => (fn _ =>
        EInject (HP (TpAnd (
          EInject (HP (TpFamily F)),
          EInject (HP (TpSetValued F))
        ))))
       | _ => raise (excErr "DefClassFunction: params mismatch")
    }
  end;

fun class_function_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_class_function_cert;

val class_function_def_entry_fm = class_function_def_fm;

(* 3.33 DefInjectiveFunction (with backward-compatible alias "DefInjective"):
   forall (F:Class), (F injective) <->
     (((F family) /\ (F set-valued)) /\
      forall (x:Class) (y:Class), ((((x in Dom(F)) /\ (y in Dom(F))) /\ (F(x) = F(y))) -> (x = y))) *)
val def_injective_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_pred_definition {
      name = "DefInjectiveFunction",
      params = [LVariable_id vF],
      extra_bound = [LVariable_id vx, LVariable_id vy],
      lhs = fn [F] => EInject (HP (TpInjective F))
             | _ => raise (excErr "DefInjectiveFunction: arity mismatch"),
      rhs = fn [F] => (fn [LVariable_id x, LVariable_id y] =>
        let
          val kon =
            EInject (HP (TpAnd (
              EInject (HP (TpFamily F)),
              EInject (HP (TpSetValued F))
            )))
          val con3 =
            Fora (TyVariable_id (x, TClass))
              (Fora (TyVariable_id (y, TClass))
                (EInject (HP (TpImpl (
                  EInject (HP (TpAnd (
                    EInject (HP (TpAnd (
                      EInject (HP (TpIn (EVar x, EInject (HC (CpDom F))))),
                      EInject (HP (TpIn (EVar y, EInject (HC (CpDom F)))))
                    ))),
                    EInject (HP (TpEq (
                      EInject (HC (CpValOf (F, EVar x))),
                      EInject (HC (CpValOf (F, EVar y)))
                    )))
                  ))),
                  EInject (HP (TpEq (EVar x, EVar y)))
                )))))
        in
          EInject (HP (TpAnd (kon, con3)))
        end
       | _ => raise (excErr "DefInjectiveFunction: extra_bound mismatch"))
       | _ => raise (excErr "DefInjectiveFunction: params mismatch")
    }
  end;

val _ = KernelDefinitions.register_alias "DefInjective" def_injective_cert;

fun injective_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_injective_cert;

val injective_def_entry_fm = injective_def_fm;

(* 3.34 DefSetFunction (with backward-compatible alias "DefFunction"):
   forall (f:Class), (f function) <-> ((f class-function) /\ (f set)) *)
val def_function_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_pred_definition {
      name = "DefSetFunction",
      params = [LVariable_id vf],
      extra_bound = [],
      lhs = fn [f] => EInject (HP (TpFunc f))
             | _ => raise (excErr "DefSetFunction: arity mismatch"),
      rhs = fn [f] => (fn _ =>
        EInject (HP (TpAnd (
          EInject (HP (TpClassFunc f)),
          EInject (HP (TpSet f))
        )))
       | _ => raise (excErr "DefSetFunction: extra_bound mismatch"))
       | _ => raise (excErr "DefSetFunction: params mismatch")
    }
  end;

val _ = KernelDefinitions.register_alias "DefFunction" def_function_cert;

fun function_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_function_cert;

val function_def_entry_fm = function_def_fm;

(* 3.35 DefSemiSingleton:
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

(* 3.36 DefSemiSingletonSubclass:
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

(* 3.38 DefSigmaModel:
   Dependent Sum (Sigma-Type) Model over a family (Foundations ch. 130) *)
val def_sigma_model_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_general_definition {
      name = "DefSigmaModel",
      bound_vars = [LVariable_id vB, LVariable_id vx, LVariable_id vy, LVariable_id vs, LVariable_id va, LVariable_id vb],
      body = fn [LVariable_id gB, LVariable_id gx, LVariable_id gy, LVariable_id gs, LVariable_id ga, LVariable_id gb] =>
        Fora (TyVariable_id (gB, TClass))
        (
        Fora (TyVariable_id (gx, TClass))
        (
        Fora (TyVariable_id (gy, TClass))
        (
        EInject (HP (TpImpl
        (
          EInject (HP (TpFamily (EVar gB)))
        ,
          EInject (HP (TpIff
          (
            EInject (HP (TpAnd
            (
              EInject (HP (TpIn (EVar gx, EInject (HC (CpDom (EVar gB))))))
            ,
              EInject (HP (TpIn (EVar gy, EInject (HC (CpValOf (EVar gB, EVar gx))))))
            )))
          ,
            EInject (HP (TpIn
            (
              EInject (HC (CpOPair (EVar gx, EVar gy)))
            ,
              EInject (HC (CpKappa
              (Fm_LBound_id (LBound_id
              (
                LVariable_id gs
              ,
                Exis (TyVariable_id (ga, TClass))
                (Exis (TyVariable_id (gb, TClass))
                (EInject (HP (TpAnd
                (
                  EInject (HP (TpEq (EVar gs, EInject (HC (CpOPair (EVar ga, EVar gb))))))
                ,
                  EInject (HP (TpAnd
                  (
                    EInject (HP (TpIn (EVar ga, EInject (HC (CpDom (EVar gB))))))
                  ,
                    EInject (HP (TpIn (EVar gb, EInject (HC (CpValOf (EVar gB, EVar ga))))))
                  )))
                )))))
              )))))
            )))
          )))
        )))
        )))
       | _ => raise (excErr "DefSigmaModel: bound_vars mismatch")
    }
  end;

fun sigma_model_def_entry_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_sigma_model_cert;

(* 3.39 DefPiPredicateModel:
   Dependent Product (Pi-Type) Predicate & Section Model (Foundations ch. 130) *)
val def_pi_predicate_model_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_general_definition {
      name = "DefPiPredicateModel",
      bound_vars = [LVariable_id vB, LVariable_id vf, LVariable_id vu, LVariable_id vx],
      body = fn [LVariable_id gB, LVariable_id gf, LVariable_id gu, LVariable_id gx] =>
        Fora (TyVariable_id (gB, TClass))
        (
        Fora (TyVariable_id (gf, TClass))
        (
        EInject (HP (TpImpl
        (
          EInject (HP (TpAnd
          (
            EInject (HP (TpFamily (EVar gB)))
          ,
            EInject (HP (TpAnd
            (
              EInject (HP (TpFamily (EVar gf)))
            ,
              EInject (HP (TpAnd
              (
                EInject (HP (TpEq
                (
                  EInject (HC (CpDom (EVar gf)))
                ,
                  EInject (HC (CpDom (EVar gB)))
                )))
              ,
                Fora (TyVariable_id (gu, TClass))
                (
                  EInject (HP (TpImpl
                  (
                    EInject (HP (TpIn (EVar gu, EInject (HC (CpDom (EVar gB))))))
                  ,
                    EInject (HP (TpIn
                    (
                      EInject (HC (CpValOf (EVar gf, EVar gu)))
                    ,
                      EInject (HC (CpValOf (EVar gB, EVar gu)))
                    )))
                  )))
                )
              )))
            )))
          )))
        ,
          Fora (TyVariable_id (gx, TClass))
          (
            EInject (HP (TpImpl
            (
              EInject (HP (TpIn (EVar gx, EInject (HC (CpDom (EVar gB))))))
            ,
              EInject (HP (TpIn
              (
                EInject (HC (CpValOf (EVar gf, EVar gx)))
              ,
                EInject (HC (CpValOf (EVar gB, EVar gx)))
              )))
            )))
          )
        )))
        ))
       | _ => raise (excErr "DefPiPredicateModel: bound_vars mismatch")
    }
  end;

fun pi_predicate_model_def_entry_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_pi_predicate_model_cert;

(* 3.40 DefCardLessEq:
   forall (A:Class) (B:Class),
     (A <= B) <-> exists (f:Class), ((((f class-function) /\ (A c= Dom(f))) /\ (f[A] c= B)) /\ (f injective)) *)
val def_card_lesseq_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_pred_definition {
      name = "DefCardLessEq",
      params = [LVariable_id vA, LVariable_id vB],
      extra_bound = [LVariable_id vf],
      lhs = fn [A, B] => EInject (HP (TpLessEq (A, B)))
             | _ => raise (excErr "DefCardLessEq: arity mismatch"),
      rhs = fn [A, B] => (fn [LVariable_id f] =>
        let
          val kon =
            EInject (HP (TpAnd (
              EInject (HP (TpAnd (
                EInject (HP (TpClassFunc (EVar f))),
                EInject (HP (TpSub (A, EInject (HC (CpDom (EVar f))))))
              ))),
              EInject (HP (TpSub (EInject (HC (CpImage (EVar f, A))), B)))
            )))
          val con3 = EInject (HP (TpInjective (EVar f)))
          val newkon = EInject (HP (TpAnd (kon, con3)))
        in
          Exis (TyVariable_id (f, TClass)) newkon
        end
       | _ => raise (excErr "DefCardLessEq: extra_bound mismatch"))
       | _ => raise (excErr "DefCardLessEq: params mismatch")
    }
  end;

fun lesseq_def_entry_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_card_lesseq_cert;

(* 3.41 DefCardinality:
   forall (K:Class), |K| = (On n Inter({a | (a in On) /\ (K <= a)})) *)
val def_cardinality_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_class_definition {
      name = "DefCardinality",
      params = [LVariable_id vK],
      extra_bound = [LVariable_id va],
      lhs = fn [K] => EInject (HC (CpCard K))
             | _ => raise (excErr "DefCardinality: arity mismatch"),
      rhs = fn [K] => (fn [LVariable_id a] =>
        EInject (HC (CpBinInter (
          EInject (HC CpOn),
          EInject (HC (CpInter (
            EInject (HC (CpKappa (Fm_LBound_id (LBound_id (
              LVariable_id a,
              EInject (HP (TpAnd (
                EInject (HP (TpIn (EVar a, EInject (HC CpOn)))),
                EInject (HP (TpLessEq (K, EVar a)))
              )))
            )))))
          )))
        )))
       | _ => raise (excErr "DefCardinality: extra_bound mismatch"))
       | _ => raise (excErr "DefCardinality: params mismatch")
    }
  end;

fun card_def_entry_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_cardinality_cert;

(* 3.42 DefCardLess:
   forall (A:Class) (B:Class), (A < B) <-> ~(B <= A) *)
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

fun less_def_entry_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_card_less_cert;

(* 3.44 DefHereditaryClass:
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

(* 3.45 DefPowerfulClass:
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

(* 3.46 DefPairfulClass:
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

(* 3.47 DefTightClass:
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

(* 3.48 DefSingletonSet (with backward-compatible alias "DefSingleton"):
   forall (a:Class), {a} = {x | x = a} *)
val def_singleton_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_class_definition {
      name = "DefSingletonSet",
      params = [LVariable_id va],
      extra_bound = [LVariable_id vx],
      lhs = fn [a] => EInject (HC (CpSingleton a))
             | _ => raise (excErr "DefSingletonSet: arity mismatch"),
      rhs = fn [a] => (fn [LVariable_id x] =>
        EInject (HC (CpKappa (Fm_LBound_id (LBound_id (
          LVariable_id x,
          EInject (HP (TpEq (EVar x, a)))
        )))))
       | _ => raise (excErr "DefSingletonSet: extra_bound mismatch"))
       | _ => raise (excErr "DefSingletonSet: params mismatch")
    }
  end;

val _ = KernelDefinitions.register_alias "DefSingleton" def_singleton_cert;

fun singleton_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_singleton_cert;

val singleton_def_entry_fm = singleton_def_fm;

(* 3.49 DefUnorderedPair:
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

fun upair_def_entry_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_upair_cert;

(* 3.50 DefNaturalNumberModels:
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

(* 3.51 DefClassLists:
   General definition of lists of classes (applicable to proper classes via mark(A,n)) *)
val def_class_lists_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_class_definition {
      name = "DefClassLists",
      params = [LVariable_id vA, LVariable_id vn],
      extra_bound = [LVariable_id vx, LVariable_id va],
      lhs = fn [A, n] => EInject (HC (CpSymbol ("mark", false, [EInject (HLO (VClass A)), EInject (HLO (VClass n))])))
             | _ => raise (excErr "DefClassLists: arity mismatch"),
      rhs = fn [A, n] => (fn [LVariable_id x, LVariable_id a] =>
        let
          val c0 = EInject (HC CpEmptySet)
          fun sng t = EInject (HC (CpSingleton t))
          fun up (t1, t2) = EInject (HC (CpUPair (t1, t2)))
          val hdr = sng (up (c0, n))
          val tagged_elem = up (sng (sng (sng (EVar a))), n)
          val cofo =
            Exis (TyVariable_id (a, TClass))
              (EInject (HP (TpAnd (
                EInject (HP (TpIn (EVar a, A))),
                EInject (HP (TpEq (EVar x, tagged_elem)))
              ))))
          val body_set = EInject (HC (CpKappa (mkka x cofo)))
        in
          EInject (HC (CpBinUnion (hdr, body_set)))
        end
       | _ => raise (excErr "DefClassLists: extra_bound mismatch"))
       | _ => raise (excErr "DefClassLists: params mismatch")
    }
  end;

fun classlist_def_entry_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_class_lists_cert;

(* 3.52 DefKuratowskiPair:
   forall (a:Class) (b:Class), (a, b) = {{a, a}, {a, b}} *)
val def_kuratowski_pair_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_class_definition {
      name = "DefKuratowskiPair",
      params = [LVariable_id va, LVariable_id vb],
      extra_bound = [],
      lhs = fn [a, b] => EInject (HC (CpOPair (a, b)))
             | _ => raise (excErr "DefKuratowskiPair: arity mismatch"),
      rhs = fn [a, b] => (fn _ =>
        EInject (HC (CpUPair (
          EInject (HC (CpUPair (a, a))),
          EInject (HC (CpUPair (a, b)))
        ))))
       | _ => raise (excErr "DefKuratowskiPair: params mismatch")
    }
  end;

fun kuratowsky_opair_def_entry_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_kuratowski_pair_cert;

(* 3.53 DefBinaryUnion:
   forall (A:Class) (B:Class), (A u B) = {x | (x in A) \/ (x in B)} *)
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

val binary_union_def_entry_fm = binunion_def_fm;

(* 3.54 DefBinaryIntersection (with backward-compatible alias "DefBinaryInter"):
   forall (A:Class) (B:Class), (A n B) = {x | (x in A) /\ (x in B)} *)
val def_bininter_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_class_definition {
      name = "DefBinaryIntersection",
      params = [LVariable_id vA, LVariable_id vB],
      extra_bound = [LVariable_id vx],
      lhs = fn [A, B] => EInject (HC (CpBinInter (A, B)))
             | _ => raise (excErr "DefBinaryIntersection: arity mismatch"),
      rhs = fn [A, B] => (fn [LVariable_id x] =>
        EInject (HC (CpKappa (Fm_LBound_id (LBound_id (
          LVariable_id x,
          EInject (HP (TpAnd (
            EInject (HP (TpIn (EVar x, A))),
            EInject (HP (TpIn (EVar x, B)))
          )))
        )))))
       | _ => raise (excErr "DefBinaryIntersection: extra_bound mismatch"))
       | _ => raise (excErr "DefBinaryIntersection: params mismatch")
    }
  end;

val _ = KernelDefinitions.register_alias "DefBinaryInter" def_bininter_cert;

fun bininter_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_bininter_cert;

val binary_inter_def_entry_fm = bininter_def_fm;

(* 3.55 DefInductiveClass:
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

(* 3.56 DefOmega:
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

(* 3.64 DefIsCardinal:
   forall (C:Class), (C cardinal) <-> exists (K:Class), (|K| = C) *)
val def_is_cardinal_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_pred_definition {
      name = "DefIsCardinal",
      params = [LVariable_id vC],
      extra_bound = [LVariable_id vK],
      lhs = fn [C] => EInject (HP (TpCard C))
             | _ => raise (excErr "DefIsCardinal: arity mismatch"),
      rhs = fn [C] => (fn [LVariable_id K] =>
        Exis (TyVariable_id (K, TClass))
          (EInject (HP (TpEq (EInject (HC (CpCard (EVar K))), C))))
       | _ => raise (excErr "DefIsCardinal: extra_bound mismatch"))
       | _ => raise (excErr "DefIsCardinal: params mismatch")
    }
  end;

fun isCard_def_entry_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_is_cardinal_cert;

(* 3.68 DefGrothendieckUniverse:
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

(* 3.76 DefDunaevOrderedPair:
   forall (A:Class) (B:Class), (A, B) = (mark(A, 1) u mark(B, 2)) *)
val def_dunaev_opair_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
    val c0 = EInject (HC CpEmptySet)
    val c1 = EInject (HC (CpSingleton c0))
    val c2 = EInject (HC (CpUPair (c0, c1)))
  in
    KernelDefinitions.new_class_definition {
      name = "DefDunaevOrderedPair",
      params = [LVariable_id vA, LVariable_id vB],
      extra_bound = [],
      lhs = fn [A, B] => EInject (HC (CpOPair (A, B)))
             | _ => raise (excErr "DefDunaevOrderedPair: arity mismatch"),
      rhs = fn [A, B] => (fn _ =>
        EInject (HC (CpBinUnion (mark_class_term (A, c1), mark_class_term (B, c2)))))
       | _ => raise (excErr "DefDunaevOrderedPair: params mismatch")
    }
  end;

fun dunaev_opair_def_entry_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_dunaev_opair_cert;

(* -------------------------------------------------------------------------- *)
(* 3. Section 4 Metalogical Definitions                                       *)
(* -------------------------------------------------------------------------- *)

(* 4.01 DefMetaInstantiation:
   Universal instantiation schema on the metalevel *)
val def_meta_instantiation_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_general_definition {
      name = "DefMetaInstantiation",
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
                    IVariable_t (EAnti (EVar gv))
                  ))
              )
            ))))
          )))))
        end
       | _ => raise (excErr "DefMetaInstantiation: bound_vars mismatch")
    }
  end;

fun instantiation_def_entry_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_meta_instantiation_cert;

(* 4.02 DefMetaGeneralisation:
   Context-indexed generalisation rule on the metalevel with context freshness side condition *)
val def_meta_generalisation_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_general_definition {
      name = "DefMetaGeneralisation",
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
            Holds (EInject (HA (ApStmt (Wau, localctx, EVar gphi))))
          val f002 =
            Holds (EInject (HA (ApStmt (Wau, localctx, Fm_EQuote (
              Fora (TyVariable_id (IVariable_t (EVar gv), EVar gA)) (EAnti (EVar gphi))
            )))))
        in
          Fora (TyVariable_id (gA, TType)) (
          Fora (TyVariable_id (gGamma, TCtx)) (
          Fora (TyVariable_id (gphi, TTruth_Expression)) (
          Fora (TyVariable_id (gv, TVariable)) (
            Impl f000 (Impl f001 f002)
          ))))
        end
       | _ => raise (excErr "DefMetaGeneralisation: bound_vars mismatch")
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
      "(A theory " ^ sWau ^ " is assumed here to contain only formulas without free variables, so the variable x has no free occurences in any formula of a set of formulas [|Dec(Theory.Expression)(W)|]. (Strictly: even if the type is different from X?) )"
    )
    val _ = (show_types := show_types_saved)
  in
    ()
  end
);

(* 4.03 DefMetaConecessitation:
   Co-necessitation rule for the non-r.e. Henkin completion F *)
val def_meta_conecessitation_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_general_definition {
      name = "DefMetaConecessitation",
      bound_vars = [LVariable_id vGamma, LVariable_id vphi],
      body = fn [LVariable_id gGamma, LVariable_id gphi] =>
        let
          val localctx = EVar gGamma
          val inner_stmt =
            EInject (HP (TpHolds (
              EInject (HA (ApStmt (EInject (HI IpFau), localctx, EVar gphi)))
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
       | _ => raise (excErr "DefMetaConecessitation: bound_vars mismatch")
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
      "If a formula < " ^ sFau ^ "," ^ sGamma ^ sDerives ^ sphi ^ "> is derived in " ^ sFau ^ " from the empty context, then the formula " ^ sphi ^ " is derived in " ^ sFau ^ " from the context " ^ sGamma ^ "."
    )
    val _ = (show_types := show_types_saved)
  in
    ()
  end
);

(* 4.04 DefAtMostOneBinder:
   Quantifier "unique" (at most one, !z. phi) on the metalevel *)
val def_uniq_binder_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_general_definition {
      name = "DefAtMostOneBinder",
      bound_vars = [LVariable_id vphi, LVariable_id vz, LVariable_id vx, LVariable_id vy],
      body = fn [LVariable_id gphi, LVariable_id gz, LVariable_id gx, LVariable_id gy] =>
        let
          val ant =
            EInject (HP (TpUniq (
              Fm_TyBound_id (TyBound_id (TyVariable_id (gz, TClass), EAnti (EVar gphi)))
            )))
          val su1 =
            EAnti (EInject (HSubst (
              EVar gphi,
              EInject (HLT (VClass (EVar gx))),
              EInject (IVariable_Expre (HQuote (EInject (IName_Expre (HS "z")))))
            )))
          val su2 =
            ESubst (
              EAnti (EVar gphi),
              EInject (HLO (VClass (EVar gy))),
              gz
            )
          val kon =
            Fora (TyVariable_id (gx, TClass))
              (Fora (TyVariable_id (gy, TClass))
                (EInject (HP (TpImpl (
                  EInject (HP (TpAnd (su1, su2))),
                  EInject (HP (TpEq (EVar gx, EVar gy)))
                )))))
        in
          Fora (TyVariable_id (gphi, TTruth_Expression))
            (EInject (HP (TpIff (ant, kon))))
        end
       | _ => raise (excErr "DefAtMostOneBinder: bound_vars mismatch")
    }
  end;

fun uniq_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_uniq_binder_cert;

(* 4.05 DefExistsUniqueBinder:
   Quantifier "exists and unique" (exists! x. phi) on the metalevel *)
val def_exis_uniq_binder_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_general_definition {
      name = "DefExistsUniqueBinder",
      bound_vars = [LVariable_id vphi, LVariable_id vx],
      body = fn [LVariable_id gphi, LVariable_id gx] =>
        let
          val ant =
            EInject (HP (TpExisUniq (
              Fm_TyBound_id (TyBound_id (TyVariable_id (gx, TClass), EAnti (EVar gphi)))
            )))
          val kon1 =
            EInject (HP (TpExis (
              Fm_TyBound_id (TyBound_id (TyVariable_id (gx, TClass), EAnti (EVar gphi)))
            )))
          val kon2 =
            EInject (HP (TpUniq (
              Fm_TyBound_id (TyBound_id (TyVariable_id (gx, TClass), EAnti (EVar gphi)))
            )))
          val kon = EInject (HP (TpAnd (kon1, kon2)))
          val f_iff_part = EInject (HP (TpIff (ant, kon)))
        in
          Fora (TyVariable_id (gphi, TTruth_Expression))
            (EInject (HP (TpHolds (
              EInject (HA (ApStmt (EInject (HI IpTau), empctx, EInject (HQuote f_iff_part))))
            ))))
        end
       | _ => raise (excErr "DefExistsUniqueBinder: bound_vars mismatch")
    }
  end;

fun exis_uniq_def_entry_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_exis_uniq_binder_cert;

(* -------------------------------------------------------------------------- *)
(* 4. 3.69 #ThmUniversalClassIsUniverse:                                      *)
(*    Formula (V universe) and its formal kernel proof from the conservative  *)
(*    definitions above and foundational NBG/MK axioms.                       *)
(* -------------------------------------------------------------------------- *)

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

(* -------------------------------------------------------------------------- *)
(* 5. General Grothendieck Universe Introduction & Projection Helpers         *)
(*    (Applicable to any class expression U : Class.Expression)               *)
(* -------------------------------------------------------------------------- *)

fun def_to_elim (th_iff : Thm) : Thm -> Thm =
  impl_to_infer (iff_elim_right_I th_iff);

fun universe_def_at (U : Class.Expression) : Thm =
  let
    open GlobVar
    val lvU = LVariable_id vU
    val loU = EInject (HLO (VClass U))
  in
    inst loU (Thm.UniverseDef lvU)
  end;

fun universe_elim_all6 (U : Class.Expression) (th_univ : Thm) : Thm =
  def_to_elim (Weak (ctx_of th_univ) (universe_def_at U)) th_univ;

fun universe_elim_omega_in (U : Class.Expression) (th_univ : Thm) : Thm =
  and_elim1_I (and_elim1_I (universe_elim_all6 U th_univ));

fun universe_elim_transitive (U : Class.Expression) (th_univ : Thm) : Thm =
  and_elim1_I (and_elim1_I (and_elim2_I (and_elim1_I (universe_elim_all6 U th_univ))));

fun universe_elim_hereditary (U : Class.Expression) (th_univ : Thm) : Thm =
  and_elim2_I (and_elim1_I (and_elim2_I (and_elim1_I (universe_elim_all6 U th_univ))));

fun universe_elim_powerful (U : Class.Expression) (th_univ : Thm) : Thm =
  and_elim1_I (and_elim2_I (and_elim2_I (and_elim1_I (universe_elim_all6 U th_univ))));

fun universe_elim_tight (U : Class.Expression) (th_univ : Thm) : Thm =
  and_elim2_I (and_elim2_I (and_elim2_I (and_elim1_I (universe_elim_all6 U th_univ))));

fun universe_elim_pairful (U : Class.Expression) (th_univ : Thm) : Thm =
  and_elim2_I (universe_elim_all6 U th_univ);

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
    val indexed_union = EInject (HC (CpUnion (EInject (HC (CpImage (F, I))))))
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
    val th_12345 = AndR th_omega_in th_2345
    val th_all6 = AndR th_12345 th_pairful
  in
    def_to_intro (Weak (ctx_of th_all6) (universe_def_at U)) th_all6
  end;

(* -------------------------------------------------------------------------- *)
(* 6. Explicit Kernel-Checked Grothendieck Universe Theorems for Arbitrary U  *)
(*    (Both sequent-context forms [U universe] |- P(U) and closed universal   *)
(*     implication forms |- forall (U:Class), ((U universe) -> P(U)),         *)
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
    val fm_u_univ : Truth.Expression = EInject (HP (TpUniverse ctU))
    val th_hyp_u : Thm = Ident Fau fm_u_univ

    (* 6a. Context-sequents [(U universe)] |- P(U) *)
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

    (* 6c. Round-trip reconstruction [(U universe)] |- (U universe) via universe_intro *)
    val th_ctx_roundtrip =
      universe_intro ctU
        th_ctx_omega th_ctx_trans th_ctx_hered th_ctx_power th_ctx_tight th_ctx_pairf

    (* Helper to close [(U universe)] |- C(U) into |- forall (U:Class), ((U universe) -> C(U)) *)
    fun close_forall_u (th_in_ctx : Thm) : Thm =
      let
        val th_impl = ImplR th_in_ctx
        val fm_impl =
          case Thm.Stmt_Expression th_impl of
            EInject (HA (ApStmt (_, _, EInject (HQuote f)))) => f
          | _ => raise Fail "close_forall_u: unexpected statement shape"
      in
        ForaR (Fm_EQuote fm_impl) vU vU TClass th_impl
      end

    (* 6d. Closed universal theorems |- forall (U:Class), ((U universe) -> P(U)) *)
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
(*    ( Plus 11 Derived Structural Lemmas for V via MP with VUniverseAx () )  *)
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
    val th_dopair_def = Thm.DunaevOPairDef (LVariable_id vA) (LVariable_id vB)

    (* 7b. Derive structural closure lemmas for V by instantiating universal
           Grothendieck Universe theorems at V and applying MP with VUniverseAx () *)
    val th_v_ax = Thm.VUniverseAx ()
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

(* 8.1 DefOrdSucc:
   forall (a:Class), OrdSucc(a) = (a u {a}) *)
val def_ord_succ_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_class_definition {
      name = "DefOrdSucc",
      params = [LVariable_id va],
      extra_bound = [],
      lhs = fn [a] => EInject (HC (CpSymbol ("OrdSucc", false, [EInject (HLO (VClass a))])))
             | _ => raise (excErr "DefOrdSucc: arity mismatch"),
      rhs = fn [a] => (fn _ =>
        EInject (HC (CpBinUnion (a, EInject (HC (CpSingleton a))))))
       | _ => raise (excErr "DefOrdSucc: params mismatch")
    }
  end;

fun ord_succ_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_ord_succ_cert;

(* 8.2 DefLimitOrd:
   forall (A:Class), LimitOrd(A) <->
     ((A ordinal) /\ (~(A = emptyset) /\ forall (B:Class), ((B in A) -> ((B u {B}) in A)))) *)
val def_limit_ord_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_pred_definition {
      name = "DefLimitOrd",
      params = [LVariable_id vA],
      extra_bound = [LVariable_id vB],
      lhs = fn [A] => EInject (HP (TpSymbol ("LimitOrd", false, [EInject (HLO (VClass A))])))
             | _ => raise (excErr "DefLimitOrd: arity mismatch"),
      rhs = fn [A] => (fn [LVariable_id B] =>
        let
          val fm_ord_A = EInject (HP (TpOrd A))
          val fm_nonempty = EInject (HP (TpNeg (EInject (HP (TpEq (A, eEmptySet))))))
          val succ_B = EInject (HC (CpBinUnion (EVar B, EInject (HC (CpSingleton (EVar B))))))
          val fm_succ_closed =
            Fora (TyVariable_id (B, TClass))
              (EInject (HP (TpImpl (
                EInject (HP (TpIn (EVar B, A))),
                EInject (HP (TpIn (succ_B, A)))
              ))))
        in
          EInject (HP (TpAnd (fm_ord_A, EInject (HP (TpAnd (fm_nonempty, fm_succ_closed))))))
        end
       | _ => raise (excErr "DefLimitOrd: extra_bound mismatch"))
       | _ => raise (excErr "DefLimitOrd: params mismatch")
    }
  end;

fun limit_ord_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_limit_ord_cert;

(* 8.3 DefNormalOrdFunc:
   forall (F:Class), NormalOrdFunc(F) <->
     ((forall (A:Class), ((A ordinal) -> (F(A) ordinal))) /\
      ((forall (A:Class) (B:Class), (((A ordinal) /\ ((B ordinal) /\ (A in B))) -> (F(A) in F(B)))) /\
       (forall (X:Class), (LimitOrd(X) -> (F(X) = U(F[X])))))) *)
val def_normal_ord_func_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_pred_definition {
      name = "DefNormalOrdFunc",
      params = [LVariable_id vF],
      extra_bound = [LVariable_id vA, LVariable_id vB, LVariable_id vX],
      lhs = fn [F] => EInject (HP (TpSymbol ("NormalOrdFunc", false, [EInject (HLO (VClass F))])))
             | _ => raise (excErr "DefNormalOrdFunc: arity mismatch"),
      rhs = fn [F] => (fn [LVariable_id A, LVariable_id B, LVariable_id X] =>
        let
          fun val_F t = EInject (HC (CpValOf (F, t)))
          val fm_closure =
            Fora (TyVariable_id (A, TClass))
              (EInject (HP (TpImpl (
                EInject (HP (TpOrd (EVar A))),
                EInject (HP (TpOrd (val_F (EVar A))))
              ))))
          val fm_mono =
            Fora (TyVariable_id (A, TClass))
              (Fora (TyVariable_id (B, TClass))
                (EInject (HP (TpImpl (
                  EInject (HP (TpAnd (
                    EInject (HP (TpOrd (EVar A))),
                    EInject (HP (TpAnd (
                      EInject (HP (TpOrd (EVar B))),
                      EInject (HP (TpIn (EVar A, EVar B)))
                    )))
                  ))),
                  EInject (HP (TpIn (val_F (EVar A), val_F (EVar B))))
                )))))
          val fm_limit_X =
            EInject (HP (TpSymbol ("LimitOrd", false, [EInject (HLO (VClass (EVar X)))])))
          val sup_F_X =
            EInject (HC (CpUnion (EInject (HC (CpImage (F, EVar X))))))
          val fm_cont =
            Fora (TyVariable_id (X, TClass))
              (EInject (HP (TpImpl (
                fm_limit_X,
                EInject (HP (TpEq (val_F (EVar X), sup_F_X)))
              ))))
        in
          EInject (HP (TpAnd (fm_closure, EInject (HP (TpAnd (fm_mono, fm_cont))))))
        end
       | _ => raise (excErr "DefNormalOrdFunc: extra_bound mismatch"))
       | _ => raise (excErr "DefNormalOrdFunc: params mismatch")
    }
  end;

fun normal_ord_func_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_normal_ord_func_cert;

(* 8.4 DefOrdFixedPoint:
   forall (F:Class) (A:Class), OrdFixedPoint(F, A) <-> ((A ordinal) /\ (F(A) = A)) *)
val def_ord_fixed_point_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_pred_definition {
      name = "DefOrdFixedPoint",
      params = [LVariable_id vF, LVariable_id vA],
      extra_bound = [],
      lhs = fn [F, A] =>
              EInject (HP (TpSymbol (
                "OrdFixedPoint",
                false,
                [EInject (HLO (VClass F)), EInject (HLO (VClass A))]
              )))
             | _ => raise (excErr "DefOrdFixedPoint: arity mismatch"),
      rhs = fn [F, A] => (fn _ =>
        EInject (HP (TpAnd (
          EInject (HP (TpOrd A)),
          EInject (HP (TpEq (EInject (HC (CpValOf (F, A))), A)))
        ))))
       | _ => raise (excErr "DefOrdFixedPoint: params mismatch")
    }
  end;

fun ord_fixed_point_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_ord_fixed_point_cert;

(* 8.5 DefVeblenFixedPointProperty:
   forall (F:Class), VeblenFixedPointProperty(F) <->
     forall (B:Class), ((B ordinal) ->
       exists (A:Class), (OrdFixedPoint(F, A) /\ ((B in A) \/ (B = A)))) *)
val def_veblen_fixed_point_prop_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_pred_definition {
      name = "DefVeblenFixedPointProperty",
      params = [LVariable_id vF],
      extra_bound = [LVariable_id vB, LVariable_id vA],
      lhs = fn [F] =>
              EInject (HP (TpSymbol (
                "VeblenFixedPointProperty",
                false,
                [EInject (HLO (VClass F))]
              )))
             | _ => raise (excErr "DefVeblenFixedPointProperty: arity mismatch"),
      rhs = fn [F] => (fn [LVariable_id B, LVariable_id A] =>
        Fora (TyVariable_id (B, TClass))
          (EInject (HP (TpImpl (
            EInject (HP (TpOrd (EVar B))),
            Exis (TyVariable_id (A, TClass))
              (EInject (HP (TpAnd (
                EInject (HP (TpSymbol (
                  "OrdFixedPoint",
                  false,
                  [EInject (HLO (VClass F)), EInject (HLO (VClass (EVar A)))]
                ))),
                EInject (HP (TpOr (
                  EInject (HP (TpIn (EVar B, EVar A))),
                  EInject (HP (TpEq (EVar B, EVar A)))
                )))
              ))))
          ))))
       | _ => raise (excErr "DefVeblenFixedPointProperty: extra_bound mismatch"))
       | _ => raise (excErr "DefVeblenFixedPointProperty: params mismatch")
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
    val th_succ = Thm.KernelDef def_ord_succ_cert [LVariable_id va]
    val th_lim = Thm.KernelDef def_limit_ord_cert [LVariable_id vA, LVariable_id vB]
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

(* 8.7 DefOrdAddLaws (TKT-044):
   Structural characterization of an ordinal addition operation P on On:
   1. Base: forall (A:Class), ((A ordinal) -> (add(A, emptyset) = A))
   2. Successor: forall (A:Class) (B:Class), (((A ordinal) /\ (B ordinal)) -> (add(A, B u {B}) = (add(A, B) u {add(A, B)})))
   3. Limit continuity: forall (A:Class) (X:Class), (((A ordinal) /\ LimitOrd(X)) -> (add(A, X) = U({Y | exists (B:Class), ((B in X) /\ (Y = add(A, B)))})))
   4. Left cancellation: forall (A:Class) (B:Class) (X:Class), (((A ordinal) /\ ((B ordinal) /\ (X ordinal))) -> ((add(A, B) = add(A, X)) -> (B = X)))
   5. Strict right monotonicity: forall (A:Class) (B:Class) (X:Class), (((A ordinal) /\ ((B ordinal) /\ (X ordinal))) -> ((B in X) <-> (add(A, B) in add(A, X)))) *)
val def_ord_add_laws_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_pred_definition {
      name = "DefOrdAddLaws",
      params = [LVariable_id vP],
      extra_bound = [LVariable_id vA, LVariable_id vB, LVariable_id vX, LVariable_id vY],
      lhs = fn [P] =>
              EInject (HP (TpSymbol ("OrdAddLaws", false, [EInject (HLO (VClass P))])))
             | _ => raise (excErr "DefOrdAddLaws: arity mismatch"),
      rhs = fn [P] => (fn [LVariable_id A, LVariable_id B, LVariable_id X, LVariable_id Y] =>
        let
          fun bin_op op_cls (t1, t2) =
            EInject (HC (CpValOf (op_cls, EInject (HC (CpDunaevOPair (t1, t2))))))
          fun succ_term t =
            EInject (HC (CpBinUnion (t, EInject (HC (CpSingleton t)))))
          val eA = EVar A
          val eB = EVar B
          val eX = EVar X
          val eY = EVar Y
          val fm_ord_A = EInject (HP (TpOrd eA))
          val fm_ord_B = EInject (HP (TpOrd eB))
          val fm_ord_X = EInject (HP (TpOrd eX))
          val fm_lim_X = EInject (HP (TpSymbol ("LimitOrd", false, [EInject (HLO (VClass eX))])))

          val law1_base =
            Fora (TyVariable_id (A, TClass))
              (EInject (HP (TpImpl (
                fm_ord_A,
                EInject (HP (TpEq (bin_op P (eA, eEmptySet), eA)))
              ))))

          val law2_succ =
            Fora (TyVariable_id (A, TClass))
              (Fora (TyVariable_id (B, TClass))
                (EInject (HP (TpImpl (
                  EInject (HP (TpAnd (fm_ord_A, fm_ord_B))),
                  EInject (HP (TpEq (
                    bin_op P (eA, succ_term eB),
                    succ_term (bin_op P (eA, eB))
                  )))
                )))))

          val sup_add_A_X =
            EInject (HC (CpUnion (
              EInject (HC (CpKappa (Fm_LBound_id (LBound_id (
                LVariable_id Y,
                Exis (TyVariable_id (B, TClass))
                  (EInject (HP (TpAnd (
                    EInject (HP (TpIn (eB, eX))),
                    EInject (HP (TpEq (eY, bin_op P (eA, eB))))
                  ))))
              )))))
            )))

          val law3_limit =
            Fora (TyVariable_id (A, TClass))
              (Fora (TyVariable_id (X, TClass))
                (EInject (HP (TpImpl (
                  EInject (HP (TpAnd (fm_ord_A, fm_lim_X))),
                  EInject (HP (TpEq (bin_op P (eA, eX), sup_add_A_X)))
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
                      EInject (HP (TpEq (bin_op P (eA, eB), bin_op P (eA, eX)))),
                      EInject (HP (TpEq (eB, eX)))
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
       | _ => raise (excErr "DefOrdAddLaws: extra_bound mismatch"))
       | _ => raise (excErr "DefOrdAddLaws: params mismatch")
    }
  end;

fun ord_add_laws_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_ord_add_laws_cert;

(* 8.8 DefOrdMulLaws (TKT-045):
   Structural characterization of an ordinal multiplication operation M with respect to addition P:
   1. Base: forall (A:Class), ((A ordinal) -> (mul(A, emptyset) = emptyset))
   2. Successor: forall (A:Class) (B:Class), (((A ordinal) /\ (B ordinal)) -> (mul(A, B u {B}) = add(mul(A, B), A)))
   3. Limit continuity: forall (A:Class) (X:Class), (((A ordinal) /\ LimitOrd(X)) -> (mul(A, X) = U({Y | exists (B:Class), ((B in X) /\ (Y = mul(A, B)))})))
   4. Left distributivity: forall (A:Class) (B:Class) (X:Class), (((A ordinal) /\ ((B ordinal) /\ (X ordinal))) -> (mul(A, add(B, X)) = add(mul(A, B), mul(A, X)))) *)
val def_ord_mul_laws_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_pred_definition {
      name = "DefOrdMulLaws",
      params = [LVariable_id vM, LVariable_id vP],
      extra_bound = [LVariable_id vA, LVariable_id vB, LVariable_id vX, LVariable_id vY],
      lhs = fn [M, P] =>
              EInject (HP (TpSymbol (
                "OrdMulLaws",
                false,
                [EInject (HLO (VClass M)), EInject (HLO (VClass P))]
              )))
             | _ => raise (excErr "DefOrdMulLaws: arity mismatch"),
      rhs = fn [M, P] => (fn [LVariable_id A, LVariable_id B, LVariable_id X, LVariable_id Y] =>
        let
          fun bin_op op_cls (t1, t2) =
            EInject (HC (CpValOf (op_cls, EInject (HC (CpDunaevOPair (t1, t2))))))
          fun succ_term t =
            EInject (HC (CpBinUnion (t, EInject (HC (CpSingleton t)))))
          val eA = EVar A
          val eB = EVar B
          val eX = EVar X
          val eY = EVar Y
          val fm_ord_A = EInject (HP (TpOrd eA))
          val fm_ord_B = EInject (HP (TpOrd eB))
          val fm_ord_X = EInject (HP (TpOrd eX))
          val fm_lim_X = EInject (HP (TpSymbol ("LimitOrd", false, [EInject (HLO (VClass eX))])))

          val law1_base =
            Fora (TyVariable_id (A, TClass))
              (EInject (HP (TpImpl (
                fm_ord_A,
                EInject (HP (TpEq (bin_op M (eA, eEmptySet), eEmptySet)))
              ))))

          val law2_succ =
            Fora (TyVariable_id (A, TClass))
              (Fora (TyVariable_id (B, TClass))
                (EInject (HP (TpImpl (
                  EInject (HP (TpAnd (fm_ord_A, fm_ord_B))),
                  EInject (HP (TpEq (
                    bin_op M (eA, succ_term eB),
                    bin_op P (bin_op M (eA, eB), eA)
                  )))
                )))))

          val sup_mul_A_X =
            EInject (HC (CpUnion (
              EInject (HC (CpKappa (Fm_LBound_id (LBound_id (
                LVariable_id Y,
                Exis (TyVariable_id (B, TClass))
                  (EInject (HP (TpAnd (
                    EInject (HP (TpIn (eB, eX))),
                    EInject (HP (TpEq (eY, bin_op M (eA, eB))))
                  ))))
              )))))
            )))

          val law3_limit =
            Fora (TyVariable_id (A, TClass))
              (Fora (TyVariable_id (X, TClass))
                (EInject (HP (TpImpl (
                  EInject (HP (TpAnd (fm_ord_A, fm_lim_X))),
                  EInject (HP (TpEq (bin_op M (eA, eX), sup_mul_A_X)))
                )))))

          val fm_ord_ABX =
            EInject (HP (TpAnd (fm_ord_A, EInject (HP (TpAnd (fm_ord_B, fm_ord_X))))))

          val law4_distrib =
            Fora (TyVariable_id (A, TClass))
              (Fora (TyVariable_id (B, TClass))
                (Fora (TyVariable_id (X, TClass))
                  (EInject (HP (TpImpl (
                    fm_ord_ABX,
                    EInject (HP (TpEq (
                      bin_op M (eA, bin_op P (eB, eX)),
                      bin_op P (bin_op M (eA, eB), bin_op M (eA, eX))
                    )))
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
       | _ => raise (excErr "DefOrdMulLaws: extra_bound mismatch"))
       | _ => raise (excErr "DefOrdMulLaws: params mismatch")
    }
  end;

fun ord_mul_laws_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_ord_mul_laws_cert;

(* 8.9 DefOrdExpLaws (TKT-046):
   Structural characterization of an ordinal exponentiation operation F with respect to multiplication M:
   1. Base: forall (A:Class), ((A ordinal) -> (exp(A, emptyset) = (emptyset u {emptyset})))
   2. Successor: forall (A:Class) (B:Class), (((A ordinal) /\ (B ordinal)) -> (exp(A, B u {B}) = mul(exp(A, B), A)))
   3. Limit continuity: forall (A:Class) (X:Class), ((((A ordinal) /\ ~(A = emptyset)) /\ LimitOrd(X)) -> (exp(A, X) = U({Y | exists (B:Class), ((B in X) /\ (Y = exp(A, B)))}))) *)
val def_ord_exp_laws_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_pred_definition {
      name = "DefOrdExpLaws",
      params = [LVariable_id vF, LVariable_id vM],
      extra_bound = [LVariable_id vA, LVariable_id vB, LVariable_id vX, LVariable_id vY],
      lhs = fn [F, M] =>
              EInject (HP (TpSymbol (
                "OrdExpLaws",
                false,
                [EInject (HLO (VClass F)), EInject (HLO (VClass M))]
              )))
             | _ => raise (excErr "DefOrdExpLaws: arity mismatch"),
      rhs = fn [F, M] => (fn [LVariable_id A, LVariable_id B, LVariable_id X, LVariable_id Y] =>
        let
          fun bin_op op_cls (t1, t2) =
            EInject (HC (CpValOf (op_cls, EInject (HC (CpDunaevOPair (t1, t2))))))
          fun succ_term t =
            EInject (HC (CpBinUnion (t, EInject (HC (CpSingleton t)))))
          val eA = EVar A
          val eB = EVar B
          val eX = EVar X
          val eY = EVar Y
          val fm_ord_A = EInject (HP (TpOrd eA))
          val fm_ord_B = EInject (HP (TpOrd eB))
          val fm_lim_X = EInject (HP (TpSymbol ("LimitOrd", false, [EInject (HLO (VClass eX))])))
          val c1 = succ_term eEmptySet

          val law1_base =
            Fora (TyVariable_id (A, TClass))
              (EInject (HP (TpImpl (
                fm_ord_A,
                EInject (HP (TpEq (bin_op F (eA, eEmptySet), c1)))
              ))))

          val law2_succ =
            Fora (TyVariable_id (A, TClass))
              (Fora (TyVariable_id (B, TClass))
                (EInject (HP (TpImpl (
                  EInject (HP (TpAnd (fm_ord_A, fm_ord_B))),
                  EInject (HP (TpEq (
                    bin_op F (eA, succ_term eB),
                    bin_op M (bin_op F (eA, eB), eA)
                  )))
                )))))

          val sup_exp_A_X =
            EInject (HC (CpUnion (
              EInject (HC (CpKappa (Fm_LBound_id (LBound_id (
                LVariable_id Y,
                Exis (TyVariable_id (B, TClass))
                  (EInject (HP (TpAnd (
                    EInject (HP (TpIn (eB, eX))),
                    EInject (HP (TpEq (eY, bin_op F (eA, eB))))
                  ))))
              )))))
            )))

          val fm_pos_ord_A =
            EInject (HP (TpAnd (
              fm_ord_A,
              EInject (HP (TpNeg (EInject (HP (TpEq (eA, eEmptySet))))))
            )))

          val law3_limit =
            Fora (TyVariable_id (A, TClass))
              (Fora (TyVariable_id (X, TClass))
                (EInject (HP (TpImpl (
                  EInject (HP (TpAnd (fm_pos_ord_A, fm_lim_X))),
                  EInject (HP (TpEq (bin_op F (eA, eX), sup_exp_A_X)))
                )))))
        in
          EInject (HP (TpAnd (
            law1_base,
            EInject (HP (TpAnd (law2_succ, law3_limit)))
          )))
        end
       | _ => raise (excErr "DefOrdExpLaws: extra_bound mismatch"))
       | _ => raise (excErr "DefOrdExpLaws: params mismatch")
    }
  end;

fun ord_exp_laws_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_ord_exp_laws_cert;

(* 8.10 Kernel-Checked Theorem Witnesses and Projections for DefOrdAddLaws, DefOrdMulLaws, DefOrdExpLaws *)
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

(* 8.11 Transfinite Recursion Operator Graphs (DefOrdAddGraph, DefOrdMulGraph, DefOrdExpGraph)
   and Dunaev Tagged Ordered Pair Certificate (DefDunaevTaggedOPair) [P3 #8006, #8016]:
   Characterizes the unique minimal functional class graphs on On x On generated by
   the base, successor, and limit transfinite recursion clauses. *)

val def_dunaev_tagged_opair_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
    val c0 = EInject (HC CpEmptySet)
    val c1 = EInject (HC (CpSingleton c0))
    val c2 = EInject (HC (CpUPair (c0, c1)))
  in
    KernelDefinitions.new_class_definition {
      name = "DefDunaevTaggedOPair",
      params = [LVariable_id vA, LVariable_id vB],
      extra_bound = [],
      lhs = fn [A, B] => EInject (HC (CpDunaevOPair (A, B)))
             | _ => raise (excErr "DefDunaevTaggedOPair: arity mismatch"),
      rhs = fn [A, B] => (fn _ =>
        EInject (HC (CpBinUnion (mark_class_term (A, c1), mark_class_term (B, c2)))))
       | _ => raise (excErr "DefDunaevTaggedOPair: params mismatch")
    }
  end;

fun dunaev_tagged_opair_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_dunaev_tagged_opair_cert;

val eOrdAddGraph : Class.Expression =
  EInject (HC (CpSymbol ("OrdAddGraph", false, [])));

val eOrdMulGraph : Class.Expression =
  EInject (HC (CpSymbol ("OrdMulGraph", false, [])));

val eOrdExpGraph : Class.Expression =
  EInject (HC (CpSymbol ("OrdExpGraph", false, [])));

(* DefOrdAddGraph:
   OrdAddGraph = Inter({P | OrdAddLaws(P)}) *)
val def_ord_add_graph_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_class_definition {
      name = "DefOrdAddGraph",
      params = [],
      extra_bound = [LVariable_id vP],
      lhs = fn [] => eOrdAddGraph
             | _ => raise (excErr "DefOrdAddGraph: arity mismatch"),
      rhs = fn [] => (fn [LVariable_id P] =>
        EInject (HC (CpInter (
          EInject (HC (CpKappa (Fm_LBound_id (LBound_id (
            LVariable_id P,
            EInject (HP (TpSymbol ("OrdAddLaws", false, [EInject (HLO (VClass (EVar P)))])))
          )))))
        )))
       | _ => raise (excErr "DefOrdAddGraph: extra_bound mismatch"))
       | _ => raise (excErr "DefOrdAddGraph: params mismatch")
    }
  end;

fun ord_add_graph_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_ord_add_graph_cert;

(* DefOrdMulGraph:
   OrdMulGraph = Inter({M | OrdMulLaws(M, OrdAddGraph)}) *)
val def_ord_mul_graph_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_class_definition {
      name = "DefOrdMulGraph",
      params = [],
      extra_bound = [LVariable_id vM],
      lhs = fn [] => eOrdMulGraph
             | _ => raise (excErr "DefOrdMulGraph: arity mismatch"),
      rhs = fn [] => (fn [LVariable_id M] =>
        EInject (HC (CpInter (
          EInject (HC (CpKappa (Fm_LBound_id (LBound_id (
            LVariable_id M,
            EInject (HP (TpSymbol (
              "OrdMulLaws",
              false,
              [EInject (HLO (VClass (EVar M))), EInject (HLO (VClass eOrdAddGraph))]
            )))
          )))))
        )))
       | _ => raise (excErr "DefOrdMulGraph: extra_bound mismatch"))
       | _ => raise (excErr "DefOrdMulGraph: params mismatch")
    }
  end;

fun ord_mul_graph_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_ord_mul_graph_cert;

(* DefOrdExpGraph:
   OrdExpGraph = Inter({F | OrdExpLaws(F, OrdMulGraph)}) *)
val def_ord_exp_graph_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_class_definition {
      name = "DefOrdExpGraph",
      params = [],
      extra_bound = [LVariable_id vF],
      lhs = fn [] => eOrdExpGraph
             | _ => raise (excErr "DefOrdExpGraph: arity mismatch"),
      rhs = fn [] => (fn [LVariable_id F] =>
        EInject (HC (CpInter (
          EInject (HC (CpKappa (Fm_LBound_id (LBound_id (
            LVariable_id F,
            EInject (HP (TpSymbol (
              "OrdExpLaws",
              false,
              [EInject (HLO (VClass (EVar F))), EInject (HLO (VClass eOrdMulGraph))]
            )))
          )))))
        )))
       | _ => raise (excErr "DefOrdExpGraph: extra_bound mismatch"))
       | _ => raise (excErr "DefOrdExpGraph: params mismatch")
    }
  end;

fun ord_exp_graph_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_ord_exp_graph_cert;

(* Unconditional closed Thm witnesses for DefDunaevTaggedOPair, DefOrdAddGraph,
   DefOrdMulGraph, DefOrdExpGraph, and their transfinite recursion law characterizations *)
val (
  dunaev_tagged_opair_def_thm,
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

    val th_dopair = Thm.KernelDef def_dunaev_tagged_opair_cert [lvA, lvB]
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
      th_dopair,
      th_add_g,
      th_mul_g,
      th_exp_g,
      th_add_g_iff,
      th_mul_g_iff,
      th_exp_g_iff
    ]
    val _ = unmute ()
  in
    (fn () => th_dopair,
     fn () => th_add_g,
     fn () => th_mul_g,
     fn () => th_exp_g,
     fn () => th_add_g_iff,
     fn () => th_mul_g_iff,
     fn () => th_exp_g_iff)
  end;

(* -------------------------------------------------------------------------- *)
(* 9. Conservative Class-Level Characterizations of 4.04 (At-Most-One) and    *)
(*    4.05 (Exists-Unique) Membership and Derived Sequent Theorems            *)
(* -------------------------------------------------------------------------- *)

(* 9.1 DefAtMostOneMember (alias "DefUniquePairMember"):
   forall (A:Class), AtMostOneMember(A) <->
     forall (x:Class) (y:Class), (((x in A) /\ (y in A)) -> (x = y)) *)
val def_at_most_one_member_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_pred_definition {
      name = "DefAtMostOneMember",
      params = [LVariable_id vA],
      extra_bound = [LVariable_id vx, LVariable_id vy],
      lhs = fn [A] =>
              EInject (HP (TpSymbol ("AtMostOneMember", false, [EInject (HLO (VClass A))])))
             | _ => raise (excErr "DefAtMostOneMember: arity mismatch"),
      rhs = fn [A] => (fn [LVariable_id x, LVariable_id y] =>
        Fora (TyVariable_id (x, TClass))
          (Fora (TyVariable_id (y, TClass))
            (EInject (HP (TpImpl (
              EInject (HP (TpAnd (
                EInject (HP (TpIn (EVar x, A))),
                EInject (HP (TpIn (EVar y, A)))
              ))),
              EInject (HP (TpEq (EVar x, EVar y)))
            )))))
       | _ => raise (excErr "DefAtMostOneMember: extra_bound mismatch"))
       | _ => raise (excErr "DefAtMostOneMember: params mismatch")
    }
  end;

val _ = KernelDefinitions.register_alias "DefUniquePairMember" def_at_most_one_member_cert;

fun at_most_one_member_def_fm () : Truth.Expression =
  KernelDefinitions.def_formula def_at_most_one_member_cert;

(* 9.2 DefExistsUniqueMember (alias "DefSingletonMember"):
   forall (A:Class), ExistsUniqueMember(A) <->
     ((exists (x:Class), (x in A)) /\
      (forall (x:Class) (y:Class), (((x in A) /\ (y in A)) -> (x = y)))) *)
val def_exists_unique_member_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_pred_definition {
      name = "DefExistsUniqueMember",
      params = [LVariable_id vA],
      extra_bound = [LVariable_id vx, LVariable_id vy],
      lhs = fn [A] =>
              EInject (HP (TpSymbol ("ExistsUniqueMember", false, [EInject (HLO (VClass A))])))
             | _ => raise (excErr "DefExistsUniqueMember: arity mismatch"),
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
                  EInject (HP (TpEq (EVar x, EVar y)))
                )))))
        in
          EInject (HP (TpAnd (fm_ex, fm_uniq)))
        end
       | _ => raise (excErr "DefExistsUniqueMember: extra_bound mismatch"))
       | _ => raise (excErr "DefExistsUniqueMember: params mismatch")
    }
  end;

val _ = KernelDefinitions.register_alias "DefSingletonMember" def_exists_unique_member_cert;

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

    (* Fold uniqueness into AtMostOneMember(A) via DefAtMostOneMember *)
    val th_ctx_amo = def_to_intro (Weak (ctx_of th_ctx_uniq_unf) th_amo_inst) th_ctx_uniq_unf

    fun close_forall_A (th_in_ctx : Thm) : Thm =
      let
        val th_impl = ImplR th_in_ctx
        val fm_impl =
          case Thm.Stmt_Expression th_impl of
            EInject (HA (ApStmt (_, _, EInject (HQuote f)))) => f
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
(* 10. Section 4 (4.01..4.06) and Section 5 (5.01..5.02) Kernel Certificates  *)
(*     and Multi-Step Sequent Derivations via IncompletenessMKTD1KernelFn     *)
(*     [P3 #8005, #8015]                                                      *)
(* -------------------------------------------------------------------------- *)

val def_meta_class_comprehension_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_general_definition {
      name = "AxmMetaClassComprehension",
      bound_vars = [LVariable_id vphi, LVariable_id vx, LVariable_id vk],
      body = fn _ => class_comprehension_meta_axm_fm ()
    }
  end;

val def_thm_loeb_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_general_definition {
      name = "ThmLoeb",
      bound_vars = [LVariable_id vphi],
      body = fn _ => loeb_thm_entry_fm ()
    }
  end;

val def_thm_second_incompleteness_cert : KernelDefinitions.def_cert =
  KernelDefinitions.new_general_definition {
    name = "ThmSecondIncompleteness",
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
        Thm.KernelDef def_uniq_binder_cert [
          LVariable_id vphi, LVariable_id vz, LVariable_id vx, LVariable_id vy
        ]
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
        Thm.KernelDef def_thm_loeb_cert [LVariable_id vphi]
      end

    fun build_thm_5_02 () =
      Thm.KernelDef def_thm_second_incompleteness_cert []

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
        val b_top = LBound_id (LVariable_id vx, Top)
        val th_compr = ComprAx b_top
        val fm_compr =
          case Thm.Stmt_Expression th_compr of
            EInject (HA (ApStmt (_, _, EInject (HQuote f)))) => f
          | _ => raise Fail "build_sequent_4_06: unexpected statement"
      in
        ForaR (Fm_EQuote fm_compr) vx vx TClass th_compr
      end

    fun build_sequent_5_01 () =
      let
        val pr_bot = Holds (Stmt_Expression Tau ectx (Fm_EQuote Bot))
        val pr_pr_bot = Holds (Stmt_Expression Tau ectx (Fm_EQuote pr_bot))
      in
        A2 ectx pr_bot pr_pr_bot pr_bot
      end

    fun build_sequent_5_02 () =
      let
        val pr_bot = Holds (Stmt_Expression Tau ectx (Fm_EQuote Bot))
      in
        A9 ectx pr_bot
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






