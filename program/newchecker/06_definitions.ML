(**
  program/newchecker/06_definitions.ML
  Component lines 9650..10276 of newchecker architecture.
**)

signature KERNEL_DEFINITIONS =
sig
  type def_cert
  exception KernelDefinitionError of string

  val new_pred_definition :
    {
      name : string,
      params : LVariable list,
      extra_bound : LVariable list,
      lhs : Class.Expression list -> Truth.Expression,
      rhs : Class.Expression list -> LVariable list -> Truth.Expression
    } -> def_cert

  val new_class_definition :
    {
      name : string,
      params : LVariable list,
      extra_bound : LVariable list,
      lhs : Class.Expression list -> Class.Expression,
      rhs : Class.Expression list -> LVariable list -> Class.Expression
    } -> def_cert

  val new_membership_class_definition :
    {
      name : string,
      params : LVariable list,
      elem_var : LVariable,
      extra_bound : LVariable list,
      lhs_class : Class.Expression list -> Class.Expression,
      rhs : Class.Expression list -> Class.Expression -> LVariable list -> Truth.Expression
    } -> def_cert

  val new_general_definition :
    {
      name : string,
      bound_vars : LVariable list,
      body : LVariable list -> Truth.Expression
    } -> def_cert

  (* names whose GeneralDef body is an unchecked postulate (see new_general_definition) *)
  val general_definition_allowlist : string list
  val register_alias : string -> def_cert -> def_cert
  val lookup_cert : string -> def_cert
  val def_unchecked_assumption : def_cert -> string option
  val def_name : def_cert -> string
  val def_arity : def_cert -> int
  val def_total_bound : def_cert -> int
  val def_is_predicate : def_cert -> bool
  val def_formula : def_cert -> Truth.Expression
  (* [WHY] Read-only accessor for derived-proof generators (types/def_generators.ML):
     the canonical instantiation variables params @ [elem_var] @ extra_bound, in the
     exact order expected by def_stmt / PKernelDef_prf.  Exposes no way to forge a cert. *)
  val def_vars : def_cert -> LVariable list
  (* All variable names, including internal binders, in ordinary definition syntax. *)
  val def_used_vars : def_cert -> Variable list
  val def_stmt : def_cert -> LVariable list -> Stmt.Expression
  val lookup_formula : string -> Truth.Expression
  val lookup_stmt : string -> LVariable list -> Stmt.Expression
  (* the bound variables of a registered definition, in the order def_stmt uses them;
     KernelDefByName name (lookup_vars name) states exactly lookup_formula name *)
  val lookup_vars : string -> LVariable list
  val is_registered : string -> bool
  val is_object_level_class0 : Class.Expression -> bool
  val is_object_level_fm0 : Truth.Expression -> bool
  val def_count : unit -> int
  val list_registered_names : unit -> string list
end;

structure KernelDefinitions :> KERNEL_DEFINITIONS =
struct
  exception KernelDefinitionError of string

  datatype def_kind =
      PredDef of {
        params : LVariable list,
        extra_bound : LVariable list,
        lhs : Truth.Expression,
        rhs : Truth.Expression
      }
    | ClassDef of {
        params : LVariable list,
        extra_bound : LVariable list,
        lhs : Class.Expression,
        rhs : Class.Expression
      }
    | MembershipClassDef of {
        params : LVariable list,
        elem_var : LVariable,
        extra_bound : LVariable list,
        lhs_class : Class.Expression,
        rhs : Truth.Expression
      }
    | GeneralDef of {
        bound_vars : LVariable list,
        body : LVariable list -> Truth.Expression
      }

  type def_cert = {
    name : string,
    unchecked_assumption : string option,
    kind : def_kind
  }

  val registry : (string * def_cert) list ref = ref []

  fun mem_var (v: Variable) (vs: Variable list) : bool =
    List.exists (fn w => Variable_eq v w) vs

  fun dedup_vars ([] : Variable list) : Variable list = []
    | dedup_vars (v :: vs) =
        if mem_var v vs then dedup_vars vs else v :: dedup_vars vs

  fun has_dup_vars ([] : Variable list) : bool = false
    | has_dup_vars (v :: vs) =
        mem_var v vs orelse has_dup_vars vs

  fun lvar_to_var (LVariable_id v : LVariable) : Variable = v

  fun has_dup_lvars (lvs: LVariable list) : bool =
    has_dup_vars (List.map lvar_to_var lvs)

  fun free_vars_class (bound: Variable list) (t: Class.Expression) : Variable list =
    case t of
        EVar v =>
          if mem_var v bound then [] else [v]
      | EInject (HC hc) =>
          (case hc of
               CpKappa (Fm_LBound_id (LBound_id (LVariable_id b, phi))) =>
                 free_vars_truth (b :: bound) phi
             | CpEps (Fm_LBound_id (LBound_id (LVariable_id b, phi))) =>
                 free_vars_truth (b :: bound) phi
             | CpIota (Fm_LBound_id (LBound_id (LVariable_id b, phi))) =>
                 free_vars_truth (b :: bound) phi
             | CpSingleton a => free_vars_class bound a
             | CpDom a => free_vars_class bound a
             | CpPower a => free_vars_class bound a
             | CpUnion a => free_vars_class bound a
             | CpInter a => free_vars_class bound a
             | CpCard a => free_vars_class bound a
             | CpImage (a, b) => free_vars_class bound a @ free_vars_class bound b
             | CpUPair (a, b) => free_vars_class bound a @ free_vars_class bound b
             | CpOPair (a, b) => free_vars_class bound a @ free_vars_class bound b
             | CpValOf (a, b) => free_vars_class bound a @ free_vars_class bound b
             | CpBinUnion (a, b) => free_vars_class bound a @ free_vars_class bound b
             | CpBinInter (a, b) => free_vars_class bound a @ free_vars_class bound b
             | CpSymbol (_, _, vals) =>
                 List.concat
                   (List.map
                      (fn EInject (HLO (VClass c)) => free_vars_class bound c | _ => [])
                      vals)
             | _ => [])
      | EIf (p, a, b) =>
          free_vars_truth bound p @ free_vars_class bound a @ free_vars_class bound b
      | ESubst (ct, EInject (HLO (VClass repl_c)), b) =>
          free_vars_class bound repl_c @ free_vars_class (b :: bound) ct
      | ESubst (ct, EInject (HLO (VTruth repl_f)), b) =>
          free_vars_truth bound repl_f @ free_vars_class (b :: bound) ct
      | ESubst (ct, _, b) =>
          free_vars_class (b :: bound) ct
      | ELet (ct, EInject (HLO (VClass repl_c)), b) =>
          free_vars_class bound repl_c @ free_vars_class (b :: bound) ct
      | ELet (ct, EInject (HLO (VTruth repl_f)), b) =>
          free_vars_truth bound repl_f @ free_vars_class (b :: bound) ct
      | ELet (ct, _, b) =>
          free_vars_class (b :: bound) ct
      (* [WHY] #8112: a variable directly under an antiquotation or evaluation, or free in a
         quoted class term, is a free occurrence; before 2026-11-28 these returned [] *)
      | EAnti (EVar v) => if mem_var v bound then [] else [v]
      | EEval (EVar v) => if mem_var v bound then [] else [v]
      | EAnti (EInject (HQuote c)) => free_vars_class bound c
      | EEval (EInject (HQuote c)) => free_vars_class bound c
      | _ => []

  and free_vars_truth (bound: Variable list) (f: Truth.Expression) : Variable list =
    case f of
        EVar v =>
          if mem_var v bound then [] else [v]
      | EInject (HP hp) =>
          (case hp of
               TpBot => []
             | TpTop => []
             | TpNeg p => free_vars_truth bound p
             | TpImpl (p, q) => free_vars_truth bound p @ free_vars_truth bound q
             | TpIff (p, q) => free_vars_truth bound p @ free_vars_truth bound q
             | TpAnd (p, q) => free_vars_truth bound p @ free_vars_truth bound q
             | TpOr (p, q) => free_vars_truth bound p @ free_vars_truth bound q
             | TpFora (Fm_TyBound_id (TyBound_id (TyVariable_id (b, _), p))) =>
                 free_vars_truth (b :: bound) p
             | TpExis (Fm_TyBound_id (TyBound_id (TyVariable_id (b, _), p))) =>
                 free_vars_truth (b :: bound) p
             | TpUniq (Fm_TyBound_id (TyBound_id (TyVariable_id (b, _), p))) =>
                 free_vars_truth (b :: bound) p
             | TpExisUniq (Fm_TyBound_id (TyBound_id (TyVariable_id (b, _), p))) =>
                 free_vars_truth (b :: bound) p
             | TpEq (a, b) => free_vars_class bound a @ free_vars_class bound b
             | TpIn (a, b) => free_vars_class bound a @ free_vars_class bound b
             | TpSub (a, b) => free_vars_class bound a @ free_vars_class bound b
             | TpLess (a, b) => free_vars_class bound a @ free_vars_class bound b
             | TpLessEq (a, b) => free_vars_class bound a @ free_vars_class bound b
             | TpSet a => free_vars_class bound a
             | TpProper a => free_vars_class bound a
             | TpUniverse a => free_vars_class bound a
             | TpTrans a => free_vars_class bound a
             | TpHereditary a => free_vars_class bound a
             | TpPowerful a => free_vars_class bound a
             | TpPairful a => free_vars_class bound a
             | TpTight a => free_vars_class bound a
             | TpInd a => free_vars_class bound a
             | TpOrd a => free_vars_class bound a
             | TpCard a => free_vars_class bound a
             | TpSingleton a => free_vars_class bound a
             | TpFlat a => free_vars_class bound a
             | TpConcentrated a => free_vars_class bound a
             | TpFamily a => free_vars_class bound a
             | TpSetValued a => free_vars_class bound a
             | TpInjective a => free_vars_class bound a
             | TpClassFunc a => free_vars_class bound a
             | TpFunc a => free_vars_class bound a
             | TpSymbol (_, _, vals) =>
                 List.concat
                   (List.map
                      (fn EInject (HLO (VClass c)) => free_vars_class bound c
                        | EInject (HLO (VTruth p)) => free_vars_truth bound p
                        | _ => [])
                      vals)
             (* [WHY] #8112: the context and the formula of a Holds statement *)
             | TpHolds (EVar v) => if mem_var v bound then [] else [v]
             | TpHolds (EInject (HA (ApStmt (_, ctx, fe)))) =>
                 (case ctx of
                      EVar v => if mem_var v bound then [] else [v]
                    | EAnti (EVar v) => if mem_var v bound then [] else [v]
                    | _ => [])
                 @ free_vars_fcode bound fe
             | _ => [])
      | EIf (p, q, r) =>
          free_vars_truth bound p @ free_vars_truth bound q @ free_vars_truth bound r
      | EAnti u => free_vars_fcode bound u
      | EEval u => free_vars_fcode bound u
      | ESubst (p, EInject (HLO (VClass repl_c)), b) =>
          free_vars_class bound repl_c @ free_vars_truth (b :: bound) p
      | ESubst (p, EInject (HLO (VTruth repl_f)), b) =>
          free_vars_truth bound repl_f @ free_vars_truth (b :: bound) p
      | ESubst (p, _, b) =>
          free_vars_truth (b :: bound) p
      | ELet (p, EInject (HLO (VClass repl_c)), b) =>
          free_vars_class bound repl_c @ free_vars_truth (b :: bound) p
      | ELet (p, EInject (HLO (VTruth repl_f)), b) =>
          free_vars_truth bound repl_f @ free_vars_truth (b :: bound) p
      | ELet (p, _, b) =>
          free_vars_truth (b :: bound) p
      | _ => []

  (* free variables of a formula code (Fm.Expression): a variable, or a quoted formula *)
  and free_vars_fcode (bound: Variable list) (u: Truth.Expression expression) : Variable list =
    case u of
        EVar v => if mem_var v bound then [] else [v]
      | EInject (HQuote f) => free_vars_truth bound f
      | _ => []

  (* Two-level stratification guard (FACTBOOK section 6, strata):
     Verifies that an object-level class term or formula in Fm_0 (the pure
     set/class language of T and F) contains no reflective node: reflection,
     valuation, or syntactic side-condition nodes (TpHolds, TpFFI, TpIFV,
     TpCtxIFV, EEval, EAnti, CpFV, CpCtxFV, CpEnc). Enforced on all
     object-level definitions and on PComprAx_prf class comprehension. *)
  fun is_object_level_class0 (t: Class.Expression) : bool =
    case t of
        EVar _ => true
      | EInject (HC hc) =>
          (case hc of
               Cpc => true
             | CpEmptySet => true
             | CpSets => true
             | CpOn => true
             | CpOmega => true
             | CpKappa (Fm_LBound_id (LBound_id (_, phi))) => is_object_level_fm0 phi
             | CpEps (Fm_LBound_id (LBound_id (_, phi))) => is_object_level_fm0 phi
             | CpIota (Fm_LBound_id (LBound_id (_, phi))) => is_object_level_fm0 phi
             | CpSingleton a => is_object_level_class0 a
             | CpDom a => is_object_level_class0 a
             | CpPower a => is_object_level_class0 a
             | CpUnion a => is_object_level_class0 a
             | CpInter a => is_object_level_class0 a
             | CpCard a => is_object_level_class0 a
             | CpImage (a, b) => is_object_level_class0 a andalso is_object_level_class0 b
             | CpUPair (a, b) => is_object_level_class0 a andalso is_object_level_class0 b
             | CpOPair (a, b) => is_object_level_class0 a andalso is_object_level_class0 b
             | CpValOf (a, b) => is_object_level_class0 a andalso is_object_level_class0 b
             | CpBinUnion (a, b) => is_object_level_class0 a andalso is_object_level_class0 b
             | CpBinInter (a, b) => is_object_level_class0 a andalso is_object_level_class0 b
             | CpSymbol (_, _, vals) =>
                 List.all
                   (fn EInject (HLO (VClass c)) => is_object_level_class0 c
                     | EInject (HLO (VTruth p)) => is_object_level_fm0 p
                     | _ => false)
                   vals
             | _ => false)
      | EIf (p, a, b) =>
          is_object_level_fm0 p andalso is_object_level_class0 a andalso is_object_level_class0 b
      | ESubst (ct, EInject (HLO (VClass repl_c)), _) =>
          is_object_level_class0 repl_c andalso is_object_level_class0 ct
      | ESubst (ct, EInject (HLO (VTruth repl_f)), _) =>
          is_object_level_fm0 repl_f andalso is_object_level_class0 ct
      | ELet (ct, EInject (HLO (VClass repl_c)), _) =>
          is_object_level_class0 repl_c andalso is_object_level_class0 ct
      | ELet (ct, EInject (HLO (VTruth repl_f)), _) =>
          is_object_level_fm0 repl_f andalso is_object_level_class0 ct
      | _ => false

  and is_object_level_fm0 (f: Truth.Expression) : bool =
    case f of
        EVar _ => true
      | EInject (HP hp) =>
          (case hp of
               TpBot => true
             | TpTop => true
             | TpNeg p => is_object_level_fm0 p
             | TpImpl (p, q) => is_object_level_fm0 p andalso is_object_level_fm0 q
             | TpIff (p, q) => is_object_level_fm0 p andalso is_object_level_fm0 q
             | TpAnd (p, q) => is_object_level_fm0 p andalso is_object_level_fm0 q
             | TpOr (p, q) => is_object_level_fm0 p andalso is_object_level_fm0 q
             | TpFora (Fm_TyBound_id (TyBound_id (_, p))) => is_object_level_fm0 p
             | TpExis (Fm_TyBound_id (TyBound_id (_, p))) => is_object_level_fm0 p
             | TpUniq (Fm_TyBound_id (TyBound_id (_, p))) => is_object_level_fm0 p
             | TpExisUniq (Fm_TyBound_id (TyBound_id (_, p))) => is_object_level_fm0 p
             | TpEq (a, b) => is_object_level_class0 a andalso is_object_level_class0 b
             | TpIn (a, b) => is_object_level_class0 a andalso is_object_level_class0 b
             | TpSub (a, b) => is_object_level_class0 a andalso is_object_level_class0 b
             | TpLess (a, b) => is_object_level_class0 a andalso is_object_level_class0 b
             | TpLessEq (a, b) => is_object_level_class0 a andalso is_object_level_class0 b
             | TpSet a => is_object_level_class0 a
             | TpProper a => is_object_level_class0 a
             | TpUniverse a => is_object_level_class0 a
             | TpTrans a => is_object_level_class0 a
             | TpHereditary a => is_object_level_class0 a
             | TpPowerful a => is_object_level_class0 a
             | TpPairful a => is_object_level_class0 a
             | TpTight a => is_object_level_class0 a
             | TpInd a => is_object_level_class0 a
             | TpOrd a => is_object_level_class0 a
             | TpCard a => is_object_level_class0 a
             | TpSingleton a => is_object_level_class0 a
             | TpFlat a => is_object_level_class0 a
             | TpConcentrated a => is_object_level_class0 a
             | TpFamily a => is_object_level_class0 a
             | TpSetValued a => is_object_level_class0 a
             | TpInjective a => is_object_level_class0 a
             | TpClassFunc a => is_object_level_class0 a
             | TpFunc a => is_object_level_class0 a
             | TpSymbol (_, _, vals) =>
                 List.all
                   (fn EInject (HLO (VClass c)) => is_object_level_class0 c
                     | EInject (HLO (VTruth p)) => is_object_level_fm0 p
                     | _ => false)
                   vals
             | TpHolds _ => false
             | TpFFI _ => false
             | TpIFV _ => false
             | TpCtxIFV _ => false)
      | EIf (p, q, r) =>
          is_object_level_fm0 p andalso is_object_level_fm0 q andalso is_object_level_fm0 r
      | ESubst (p, EInject (HLO (VClass repl_c)), _) =>
          is_object_level_class0 repl_c andalso is_object_level_fm0 p
      | ESubst (p, EInject (HLO (VTruth repl_f)), _) =>
          is_object_level_fm0 repl_f andalso is_object_level_fm0 p
      | ELet (p, EInject (HLO (VClass repl_c)), _) =>
          is_object_level_class0 repl_c andalso is_object_level_fm0 p
      | ELet (p, EInject (HLO (VTruth repl_f)), _) =>
          is_object_level_fm0 repl_f andalso is_object_level_fm0 p
      | _ => false

  fun same_class_head (lhs_sample: Class.Expression) (t: Class.Expression) : bool =
    case (lhs_sample, t) of
        (EInject (HC hc1), EInject (HC hc2)) =>
          (case (hc1, hc2) of
               (CpEmptySet, CpEmptySet) => true
             | (CpSets, CpSets) => true
             | (CpOn, CpOn) => true
             | (CpOmega, CpOmega) => true
             | (CpPower _, CpPower _) => true
             | (CpDom _, CpDom _) => true
             | (CpSingleton _, CpSingleton _) => true
             | (CpImage _, CpImage _) => true
             | (CpUPair _, CpUPair _) => true
             | (CpOPair _, CpOPair _) => true
             | (CpValOf _, CpValOf _) => true
             | (CpBinInter _, CpBinInter _) => true
             | (CpBinUnion _, CpBinUnion _) => true
             | (CpInter _, CpInter _) => true
             | (CpUnion _, CpUnion _) => true
             | (CpCard _, CpCard _) => true
             | (CpSymbol (s1, _, _), CpSymbol (s2, _, _)) => s1 = s2
             | _ => lhs_sample = t)
      | _ => lhs_sample = t

  fun class_contains_class (target: Class.Expression) (t: Class.Expression) : bool =
    if same_class_head target t then true
    else
      case t of
          EInject (HC hc) =>
            (case hc of
                 CpKappa (Fm_LBound_id (LBound_id (_, phi))) => truth_contains_class target phi
               | CpEps (Fm_LBound_id (LBound_id (_, phi))) => truth_contains_class target phi
               | CpIota (Fm_LBound_id (LBound_id (_, phi))) => truth_contains_class target phi
               | CpSingleton a => class_contains_class target a
               | CpDom a => class_contains_class target a
               | CpPower a => class_contains_class target a
               | CpUnion a => class_contains_class target a
               | CpInter a => class_contains_class target a
               | CpCard a => class_contains_class target a
               | CpImage (a, b) => class_contains_class target a orelse class_contains_class target b
               | CpUPair (a, b) => class_contains_class target a orelse class_contains_class target b
               | CpOPair (a, b) => class_contains_class target a orelse class_contains_class target b
               | CpValOf (a, b) => class_contains_class target a orelse class_contains_class target b
               | CpBinUnion (a, b) => class_contains_class target a orelse class_contains_class target b
               | CpBinInter (a, b) => class_contains_class target a orelse class_contains_class target b
               | CpSymbol (_, _, vals) =>
                   List.exists
                     (fn EInject (HLO (VClass c)) => class_contains_class target c
                       | EInject (HLO (VTruth p)) => truth_contains_class target p
                       | _ => false)
                     vals
               | _ => false)
        | EIf (p, a, b) =>
            truth_contains_class target p orelse class_contains_class target a orelse class_contains_class target b
        | ESubst (ct, EInject (HLO (VClass repl_c)), _) =>
            class_contains_class target repl_c orelse class_contains_class target ct
        | ESubst (ct, EInject (HLO (VTruth repl_f)), _) =>
            truth_contains_class target repl_f orelse class_contains_class target ct
        | ESubst (ct, _, _) =>
            class_contains_class target ct
        | ELet (ct, EInject (HLO (VClass repl_c)), _) =>
            class_contains_class target repl_c orelse class_contains_class target ct
        | ELet (ct, EInject (HLO (VTruth repl_f)), _) =>
            truth_contains_class target repl_f orelse class_contains_class target ct
        | ELet (ct, _, _) =>
            class_contains_class target ct
        | _ => false

  and truth_contains_class (target: Class.Expression) (f: Truth.Expression) : bool =
    case f of
        EInject (HP hp) =>
          (case hp of
               TpNeg p => truth_contains_class target p
             | TpImpl (p, q) => truth_contains_class target p orelse truth_contains_class target q
             | TpIff (p, q) => truth_contains_class target p orelse truth_contains_class target q
             | TpAnd (p, q) => truth_contains_class target p orelse truth_contains_class target q
             | TpOr (p, q) => truth_contains_class target p orelse truth_contains_class target q
             | TpFora (Fm_TyBound_id (TyBound_id (_, p))) => truth_contains_class target p
             | TpExis (Fm_TyBound_id (TyBound_id (_, p))) => truth_contains_class target p
             | TpUniq (Fm_TyBound_id (TyBound_id (_, p))) => truth_contains_class target p
             | TpExisUniq (Fm_TyBound_id (TyBound_id (_, p))) => truth_contains_class target p
             | TpEq (a, b) => class_contains_class target a orelse class_contains_class target b
             | TpIn (a, b) => class_contains_class target a orelse class_contains_class target b
             | TpSub (a, b) => class_contains_class target a orelse class_contains_class target b
             | TpLess (a, b) => class_contains_class target a orelse class_contains_class target b
             | TpLessEq (a, b) => class_contains_class target a orelse class_contains_class target b
             | TpSet a => class_contains_class target a
             | TpProper a => class_contains_class target a
             | TpUniverse a => class_contains_class target a
             | TpTrans a => class_contains_class target a
             | TpHereditary a => class_contains_class target a
             | TpPowerful a => class_contains_class target a
             | TpPairful a => class_contains_class target a
             | TpTight a => class_contains_class target a
             | TpInd a => class_contains_class target a
             | TpOrd a => class_contains_class target a
             | TpCard a => class_contains_class target a
             | TpSingleton a => class_contains_class target a
             | TpFlat a => class_contains_class target a
             | TpConcentrated a => class_contains_class target a
             | TpFamily a => class_contains_class target a
             | TpSetValued a => class_contains_class target a
             | TpInjective a => class_contains_class target a
             | TpClassFunc a => class_contains_class target a
             | TpFunc a => class_contains_class target a
             | TpSymbol (_, _, vals) =>
                 List.exists
                   (fn EInject (HLO (VClass c)) => class_contains_class target c
                     | EInject (HLO (VTruth p)) => truth_contains_class target p
                     | _ => false)
                   vals
             | _ => false)
      | EIf (p, q, r) =>
          truth_contains_class target p orelse truth_contains_class target q orelse truth_contains_class target r
      | ESubst (p, EInject (HLO (VClass repl_c)), _) =>
          class_contains_class target repl_c orelse truth_contains_class target p
      | ESubst (p, EInject (HLO (VTruth repl_f)), _) =>
          truth_contains_class target repl_f orelse truth_contains_class target p
      | ESubst (p, _, _) =>
          truth_contains_class target p
      | ELet (p, EInject (HLO (VClass repl_c)), _) =>
          class_contains_class target repl_c orelse truth_contains_class target p
      | ELet (p, EInject (HLO (VTruth repl_f)), _) =>
          truth_contains_class target repl_f orelse truth_contains_class target p
      | ELet (p, _, _) =>
          truth_contains_class target p
      | _ => false

  (* [WHY] Definition identity is the head constructor, not the choice of formal
     parameters. In particular renamed equality parameters cannot define Eq twice. *)
  fun same_pred_head (lhs_sample: Truth.Expression) (f: Truth.Expression) : bool =
    case (lhs_sample, f) of
        (EInject (HP hp1), EInject (HP hp2)) =>
          (case (hp1, hp2) of
               (TpEq _, TpEq _) => true
             | (TpSet _, TpSet _) => true
             | (TpProper _, TpProper _) => true
             | (TpUniverse _, TpUniverse _) => true
             | (TpTrans _, TpTrans _) => true
             | (TpHereditary _, TpHereditary _) => true
             | (TpPowerful _, TpPowerful _) => true
             | (TpPairful _, TpPairful _) => true
             | (TpTight _, TpTight _) => true
             | (TpInd _, TpInd _) => true
             | (TpOrd _, TpOrd _) => true
             | (TpCard _, TpCard _) => true
             | (TpSingleton _, TpSingleton _) => true
             | (TpFlat _, TpFlat _) => true
             | (TpConcentrated _, TpConcentrated _) => true
             | (TpFamily _, TpFamily _) => true
             | (TpSetValued _, TpSetValued _) => true
             | (TpInjective _, TpInjective _) => true
             | (TpClassFunc _, TpClassFunc _) => true
             | (TpFunc _, TpFunc _) => true
             | (TpSub _, TpSub _) => true
             | (TpLess _, TpLess _) => true
             | (TpLessEq _, TpLessEq _) => true
             | (TpSymbol (s1, _, _), TpSymbol (s2, _, _)) => s1 = s2
             | _ => lhs_sample = f)
      | _ => lhs_sample = f

  fun class_contains_pred_head (lhs_sample: Truth.Expression) (t: Class.Expression) : bool =
    case t of
        EInject (HC hc) =>
          (case hc of
               CpKappa (Fm_LBound_id (LBound_id (_, phi))) => truth_contains_pred_head lhs_sample phi
             | CpEps (Fm_LBound_id (LBound_id (_, phi))) => truth_contains_pred_head lhs_sample phi
             | CpIota (Fm_LBound_id (LBound_id (_, phi))) => truth_contains_pred_head lhs_sample phi
             | CpSingleton a => class_contains_pred_head lhs_sample a
             | CpDom a => class_contains_pred_head lhs_sample a
             | CpPower a => class_contains_pred_head lhs_sample a
             | CpUnion a => class_contains_pred_head lhs_sample a
             | CpInter a => class_contains_pred_head lhs_sample a
             | CpCard a => class_contains_pred_head lhs_sample a
             | CpImage (a, b) => class_contains_pred_head lhs_sample a orelse class_contains_pred_head lhs_sample b
             | CpUPair (a, b) => class_contains_pred_head lhs_sample a orelse class_contains_pred_head lhs_sample b
             | CpOPair (a, b) => class_contains_pred_head lhs_sample a orelse class_contains_pred_head lhs_sample b
             | CpValOf (a, b) => class_contains_pred_head lhs_sample a orelse class_contains_pred_head lhs_sample b
             | CpBinUnion (a, b) => class_contains_pred_head lhs_sample a orelse class_contains_pred_head lhs_sample b
             | CpBinInter (a, b) => class_contains_pred_head lhs_sample a orelse class_contains_pred_head lhs_sample b
             | CpSymbol (_, _, vals) =>
                 List.exists
                   (fn EInject (HLO (VClass c)) => class_contains_pred_head lhs_sample c
                     | EInject (HLO (VTruth p)) => truth_contains_pred_head lhs_sample p
                     | _ => false)
                   vals
             | _ => false)
      | EIf (p, a, b) =>
          truth_contains_pred_head lhs_sample p orelse
          class_contains_pred_head lhs_sample a orelse
          class_contains_pred_head lhs_sample b
      | ESubst (ct, EInject (HLO (VClass repl_c)), _) =>
          class_contains_pred_head lhs_sample repl_c orelse class_contains_pred_head lhs_sample ct
      | ESubst (ct, EInject (HLO (VTruth repl_f)), _) =>
          truth_contains_pred_head lhs_sample repl_f orelse class_contains_pred_head lhs_sample ct
      | ESubst (ct, _, _) =>
          class_contains_pred_head lhs_sample ct
      | ELet (ct, EInject (HLO (VClass repl_c)), _) =>
          class_contains_pred_head lhs_sample repl_c orelse class_contains_pred_head lhs_sample ct
      | ELet (ct, EInject (HLO (VTruth repl_f)), _) =>
          truth_contains_pred_head lhs_sample repl_f orelse class_contains_pred_head lhs_sample ct
      | ELet (ct, _, _) =>
          class_contains_pred_head lhs_sample ct
      | _ => false

  and truth_contains_pred_head (lhs_sample: Truth.Expression) (f: Truth.Expression) : bool =
    if same_pred_head lhs_sample f then true
    else
      case f of
          EInject (HP hp) =>
            (case hp of
                 TpNeg p => truth_contains_pred_head lhs_sample p
               | TpImpl (p, q) => truth_contains_pred_head lhs_sample p orelse truth_contains_pred_head lhs_sample q
               | TpIff (p, q) => truth_contains_pred_head lhs_sample p orelse truth_contains_pred_head lhs_sample q
               | TpAnd (p, q) => truth_contains_pred_head lhs_sample p orelse truth_contains_pred_head lhs_sample q
               | TpOr (p, q) => truth_contains_pred_head lhs_sample p orelse truth_contains_pred_head lhs_sample q
               | TpFora (Fm_TyBound_id (TyBound_id (_, p))) => truth_contains_pred_head lhs_sample p
               | TpExis (Fm_TyBound_id (TyBound_id (_, p))) => truth_contains_pred_head lhs_sample p
               | TpUniq (Fm_TyBound_id (TyBound_id (_, p))) => truth_contains_pred_head lhs_sample p
               | TpExisUniq (Fm_TyBound_id (TyBound_id (_, p))) => truth_contains_pred_head lhs_sample p
               | TpEq (a, b) => class_contains_pred_head lhs_sample a orelse class_contains_pred_head lhs_sample b
               | TpIn (a, b) => class_contains_pred_head lhs_sample a orelse class_contains_pred_head lhs_sample b
               | TpSub (a, b) => class_contains_pred_head lhs_sample a orelse class_contains_pred_head lhs_sample b
               | TpLess (a, b) => class_contains_pred_head lhs_sample a orelse class_contains_pred_head lhs_sample b
               | TpLessEq (a, b) => class_contains_pred_head lhs_sample a orelse class_contains_pred_head lhs_sample b
               | TpSet a => class_contains_pred_head lhs_sample a
               | TpProper a => class_contains_pred_head lhs_sample a
               | TpUniverse a => class_contains_pred_head lhs_sample a
               | TpTrans a => class_contains_pred_head lhs_sample a
               | TpHereditary a => class_contains_pred_head lhs_sample a
               | TpPowerful a => class_contains_pred_head lhs_sample a
               | TpPairful a => class_contains_pred_head lhs_sample a
               | TpTight a => class_contains_pred_head lhs_sample a
               | TpInd a => class_contains_pred_head lhs_sample a
               | TpOrd a => class_contains_pred_head lhs_sample a
               | TpCard a => class_contains_pred_head lhs_sample a
               | TpSingleton a => class_contains_pred_head lhs_sample a
               | TpFlat a => class_contains_pred_head lhs_sample a
               | TpConcentrated a => class_contains_pred_head lhs_sample a
               | TpFamily a => class_contains_pred_head lhs_sample a
               | TpSetValued a => class_contains_pred_head lhs_sample a
               | TpInjective a => class_contains_pred_head lhs_sample a
               | TpClassFunc a => class_contains_pred_head lhs_sample a
               | TpFunc a => class_contains_pred_head lhs_sample a
               | TpSymbol (_, _, vals) =>
                   List.exists
                     (fn EInject (HLO (VClass c)) => class_contains_pred_head lhs_sample c
                       | EInject (HLO (VTruth p)) => truth_contains_pred_head lhs_sample p
                       | _ => false)
                     vals
               | _ => false)
        | EIf (p, q, r) =>
            truth_contains_pred_head lhs_sample p orelse
            truth_contains_pred_head lhs_sample q orelse
            truth_contains_pred_head lhs_sample r
        | ESubst (p, EInject (HLO (VClass repl_c)), _) =>
            class_contains_pred_head lhs_sample repl_c orelse truth_contains_pred_head lhs_sample p
        | ESubst (p, EInject (HLO (VTruth repl_f)), _) =>
            truth_contains_pred_head lhs_sample repl_f orelse truth_contains_pred_head lhs_sample p
        | ESubst (p, _, _) =>
            truth_contains_pred_head lhs_sample p
        | ELet (p, EInject (HLO (VClass repl_c)), _) =>
            class_contains_pred_head lhs_sample repl_c orelse truth_contains_pred_head lhs_sample p
        | ELet (p, EInject (HLO (VTruth repl_f)), _) =>
            truth_contains_pred_head lhs_sample repl_f orelse truth_contains_pred_head lhs_sample p
        | ELet (p, _, _) =>
            truth_contains_pred_head lhs_sample p
        | _ => false

  fun is_bare_var_class (EVar _) : bool = true
    | is_bare_var_class _ = false

  fun all_bare_vars_class (ts: Class.Expression list) : bool =
    List.all is_bare_var_class ts

  fun all_lo_bare_vars (vals: Large.Obj.Expression list) : bool =
    List.all (fn EInject (HLO (VClass (EVar _))) => true | _ => false) vals

  fun is_pred_head_registered (lhs_sample: Truth.Expression) : bool =
    List.exists
      (fn (_, c) => case #kind c of
         PredDef {lhs, ...} => same_pred_head lhs_sample lhs
       | _ => false) (!registry)

  fun is_class_head_registered (lhs_sample: Class.Expression) : bool =
    List.exists
      (fn (_, c) => case #kind c of
         ClassDef {lhs, ...} => same_class_head lhs_sample lhs
       | MembershipClassDef {lhs_class, ...} => same_class_head lhs_sample lhs_class
       | _ => false) (!registry)

  fun is_user_pred_symbol_registered (sym: string) : bool =
    is_pred_head_registered (EInject (HP (TpSymbol (sym, false, []))))

  fun is_user_class_symbol_registered (sym: string) : bool =
    is_class_head_registered (EInject (HC (CpSymbol (sym, false, []))))

  fun validate_pred_lhs_head (name: string) (lhs_expr: Truth.Expression) : unit =
    case lhs_expr of
        EInject (HP hp) =>
          (case hp of
               TpSet a =>
                 if is_bare_var_class a then ()
                 else raise KernelDefinitionError ("Predicate definition '" ^ name ^ "' LHS argument must be a variable.")
             | TpProper a =>
                 if is_bare_var_class a then ()
                 else raise KernelDefinitionError ("Predicate definition '" ^ name ^ "' LHS argument must be a variable.")
             | TpUniverse a =>
                 if is_bare_var_class a then ()
                 else raise KernelDefinitionError ("Predicate definition '" ^ name ^ "' LHS argument must be a variable.")
             | TpTrans a =>
                 if is_bare_var_class a then ()
                 else raise KernelDefinitionError ("Predicate definition '" ^ name ^ "' LHS argument must be a variable.")
             | TpHereditary a =>
                 if is_bare_var_class a then ()
                 else raise KernelDefinitionError ("Predicate definition '" ^ name ^ "' LHS argument must be a variable.")
             | TpPowerful a =>
                 if is_bare_var_class a then ()
                 else raise KernelDefinitionError ("Predicate definition '" ^ name ^ "' LHS argument must be a variable.")
             | TpPairful a =>
                 if is_bare_var_class a then ()
                 else raise KernelDefinitionError ("Predicate definition '" ^ name ^ "' LHS argument must be a variable.")
             | TpTight a =>
                 if is_bare_var_class a then ()
                 else raise KernelDefinitionError ("Predicate definition '" ^ name ^ "' LHS argument must be a variable.")
             | TpInd a =>
                 if is_bare_var_class a then ()
                 else raise KernelDefinitionError ("Predicate definition '" ^ name ^ "' LHS argument must be a variable.")
             | TpOrd a =>
                 if is_bare_var_class a then ()
                 else raise KernelDefinitionError ("Predicate definition '" ^ name ^ "' LHS argument must be a variable.")
             | TpCard a =>
                 if is_bare_var_class a then ()
                 else raise KernelDefinitionError ("Predicate definition '" ^ name ^ "' LHS argument must be a variable.")
             | TpSingleton a =>
                 if is_bare_var_class a then ()
                 else raise KernelDefinitionError ("Predicate definition '" ^ name ^ "' LHS argument must be a variable.")
             | TpFlat a =>
                 if is_bare_var_class a then ()
                 else raise KernelDefinitionError ("Predicate definition '" ^ name ^ "' LHS argument must be a variable.")
             | TpConcentrated a =>
                 if is_bare_var_class a then ()
                 else raise KernelDefinitionError ("Predicate definition '" ^ name ^ "' LHS argument must be a variable.")
             | TpFamily a =>
                 if is_bare_var_class a then ()
                 else raise KernelDefinitionError ("Predicate definition '" ^ name ^ "' LHS argument must be a variable.")
             | TpSetValued a =>
                 if is_bare_var_class a then ()
                 else raise KernelDefinitionError ("Predicate definition '" ^ name ^ "' LHS argument must be a variable.")
             | TpInjective a =>
                 if is_bare_var_class a then ()
                 else raise KernelDefinitionError ("Predicate definition '" ^ name ^ "' LHS argument must be a variable.")
             | TpClassFunc a =>
                 if is_bare_var_class a then ()
                 else raise KernelDefinitionError ("Predicate definition '" ^ name ^ "' LHS argument must be a variable.")
             | TpFunc a =>
                 if is_bare_var_class a then ()
                 else raise KernelDefinitionError ("Predicate definition '" ^ name ^ "' LHS argument must be a variable.")
             | TpEq (a, b) =>
                 if all_bare_vars_class [a, b] then ()
                 else raise KernelDefinitionError ("Predicate definition '" ^ name ^ "' LHS arguments must be variables.")
             | TpSub (a, b) =>
                 if all_bare_vars_class [a, b] then ()
                 else raise KernelDefinitionError ("Predicate definition '" ^ name ^ "' LHS arguments must be variables.")
             | TpLess (a, b) =>
                 if all_bare_vars_class [a, b] then ()
                 else raise KernelDefinitionError ("Predicate definition '" ^ name ^ "' LHS arguments must be variables.")
             | TpLessEq (a, b) =>
                 if all_bare_vars_class [a, b] then ()
                 else raise KernelDefinitionError ("Predicate definition '" ^ name ^ "' LHS arguments must be variables.")
             | TpSymbol (sym, _, vals) =>
                 if String.size sym = 0 then
                   raise KernelDefinitionError ("Predicate definition '" ^ name ^ "' has empty symbol name.")
                 else if is_user_pred_symbol_registered sym then
                   raise KernelDefinitionError ("Predicate symbol '" ^ sym ^ "' is already defined.")
                 else if all_lo_bare_vars vals then ()
                 else raise KernelDefinitionError ("Predicate definition '" ^ name ^ "' LHS arguments must be variables.")
             | _ =>
                 raise KernelDefinitionError ("Predicate definition '" ^ name ^ "' LHS must be a definable predicate head, not a logical connective or primitive membership.")
          )
      | _ =>
          raise KernelDefinitionError ("Predicate definition '" ^ name ^ "' LHS must be an atomic predicate head.")

  fun validate_class_lhs_head (name: string) (lhs_expr: Class.Expression) : unit =
    case lhs_expr of
        EInject (HC hc) =>
          (case hc of
               CpEmptySet => ()
             | CpSets => ()
             | CpOn => ()
             | CpOmega => ()
             | CpPower a =>
                 if is_bare_var_class a then ()
                 else raise KernelDefinitionError ("Class definition '" ^ name ^ "' LHS argument must be a variable.")
             | CpDom a =>
                 if is_bare_var_class a then ()
                 else raise KernelDefinitionError ("Class definition '" ^ name ^ "' LHS argument must be a variable.")
             | CpSingleton a =>
                 if is_bare_var_class a then ()
                 else raise KernelDefinitionError ("Class definition '" ^ name ^ "' LHS argument must be a variable.")
             | CpUnion a =>
                 if is_bare_var_class a then ()
                 else raise KernelDefinitionError ("Class definition '" ^ name ^ "' LHS argument must be a variable.")
             | CpInter a =>
                 if is_bare_var_class a then ()
                 else raise KernelDefinitionError ("Class definition '" ^ name ^ "' LHS argument must be a variable.")
             | CpCard a =>
                 if is_bare_var_class a then ()
                 else raise KernelDefinitionError ("Class definition '" ^ name ^ "' LHS argument must be a variable.")
             | CpImage (a, b) =>
                 if all_bare_vars_class [a, b] then ()
                 else raise KernelDefinitionError ("Class definition '" ^ name ^ "' LHS arguments must be variables.")
             | CpUPair (a, b) =>
                 if all_bare_vars_class [a, b] then ()
                 else raise KernelDefinitionError ("Class definition '" ^ name ^ "' LHS arguments must be variables.")
             | CpOPair (a, b) =>
                 if all_bare_vars_class [a, b] then ()
                 else raise KernelDefinitionError ("Class definition '" ^ name ^ "' LHS arguments must be variables.")
             | CpValOf (a, b) =>
                 if all_bare_vars_class [a, b] then ()
                 else raise KernelDefinitionError ("Class definition '" ^ name ^ "' LHS arguments must be variables.")
             | CpBinInter (a, b) =>
                 if all_bare_vars_class [a, b] then ()
                 else raise KernelDefinitionError ("Class definition '" ^ name ^ "' LHS arguments must be variables.")
             | CpBinUnion (a, b) =>
                 if all_bare_vars_class [a, b] then ()
                 else raise KernelDefinitionError ("Class definition '" ^ name ^ "' LHS arguments must be variables.")
             | CpSymbol (sym, _, vals) =>
                 if String.size sym = 0 then
                   raise KernelDefinitionError ("Class definition '" ^ name ^ "' has empty symbol name.")
                 else if is_user_class_symbol_registered sym then
                   raise KernelDefinitionError ("Class symbol '" ^ sym ^ "' is already defined.")
                 else if all_lo_bare_vars vals then ()
                 else raise KernelDefinitionError ("Class definition '" ^ name ^ "' LHS arguments must be variables.")
             | _ =>
                 raise KernelDefinitionError ("Class definition '" ^ name ^ "' LHS must be a class constant/operator head, not a binder or conditional.")
          )
      | _ =>
          raise KernelDefinitionError ("Class definition '" ^ name ^ "' LHS must be a class constant/operator head, not a bare variable.")

  fun lookup_raw (name: string) : def_cert option =
    case List.find (fn (nm, _) => nm = name) (!registry) of
        SOME (_, c) => SOME c
      | NONE => NONE

  fun is_registered (name: string) : bool =
    Option.isSome (lookup_raw name)

  fun list_registered_names () : string list =
    List.map #1 (!registry)

  fun validate_name_and_vars (name: string) (all_lvars: LVariable list) : unit =
    if String.size name = 0 then
      raise KernelDefinitionError "Definition name must not be empty."
    else if is_registered name then
      raise KernelDefinitionError ("Symbol/definition '" ^ name ^ "' is already registered.")
    else if has_dup_lvars all_lvars then
      raise KernelDefinitionError ("Definition '" ^ name ^ "' has duplicate parameter or bound variables.")
    else ()

  fun validate_lhs_and_rhs_vars (name: string) (param_vars: Variable list) (lhs_fvs: Variable list) (rhs_fvs: Variable list) : unit =
    let
      val missing_on_lhs = List.filter (fn pv => not (mem_var pv lhs_fvs)) param_vars
      val extra_on_lhs = List.filter (fn lv => not (mem_var lv param_vars)) lhs_fvs
      val extra_on_rhs = List.filter (fn rv => not (mem_var rv param_vars)) rhs_fvs
    in
      if not (List.null missing_on_lhs) then
        raise KernelDefinitionError ("Definition '" ^ name ^ "' has formal parameter not occurring free on LHS.")
      else if not (List.null extra_on_lhs) then
        raise KernelDefinitionError ("Definition '" ^ name ^ "' has undeclared free variable on LHS.")
      else if not (List.null extra_on_rhs) then
        raise KernelDefinitionError ("Definition '" ^ name ^ "' is not closed: RHS contains free variable not present in LHS parameters.")
      else ()
    end

  fun new_pred_definition {name, params, extra_bound, lhs, rhs} : def_cert =
    let
      val _ = validate_name_and_vars name (params @ extra_bound)
      val param_vars = List.map lvar_to_var params
      val param_terms = List.map (fn v => CEVar v) param_vars
      val lhs_expr = lhs param_terms
      val _ =
        if is_pred_head_registered lhs_expr then
          raise KernelDefinitionError ("Predicate head in '" ^ name ^ "' is already defined.")
        else ()
      val _ = validate_pred_lhs_head name lhs_expr
      val rhs_expr = rhs param_terms extra_bound
      (* [WHY] A registration callback can re-enter the store. Recheck freshness
         after the last caller function, before admitting its sampled syntax. *)
      val _ = validate_name_and_vars name (params @ extra_bound)
      val _ =
        if not (is_object_level_fm0 lhs_expr andalso is_object_level_fm0 rhs_expr) then
          raise KernelDefinitionError ("Object-level predicate definition '" ^ name ^ "' must belong to Fm_0 (no reflective TpHolds/EEval/FFI/IFV).")
        else ()
      val lhs_fvs = dedup_vars (free_vars_truth [] lhs_expr)
      val rhs_fvs = dedup_vars (free_vars_truth [] rhs_expr)
      val _ = validate_lhs_and_rhs_vars name param_vars lhs_fvs rhs_fvs
      val _ =
        if truth_contains_pred_head lhs_expr rhs_expr then
          raise KernelDefinitionError ("Circular / recursive predicate definition '" ^ name ^ "' is forbidden.")
        else ()
      val _ = if is_pred_head_registered lhs_expr then
        raise KernelDefinitionError ("Definition head in '" ^ name ^ "' was registered by a callback.")
        else ()
      val cert : def_cert = {
        name = name,
        unchecked_assumption = NONE,
        kind = PredDef {params = params, extra_bound = extra_bound, lhs = lhs_expr, rhs = rhs_expr}
      }
      val _ = registry := (!registry) @ [(name, cert)]
    in
      cert
    end

  fun new_class_definition {name, params, extra_bound, lhs, rhs} : def_cert =
    let
      val _ = validate_name_and_vars name (params @ extra_bound)
      val param_vars = List.map lvar_to_var params
      val param_terms = List.map (fn v => CEVar v) param_vars
      val lhs_expr = lhs param_terms
      val _ =
        if is_class_head_registered lhs_expr then
          raise KernelDefinitionError ("Class head in '" ^ name ^ "' is already defined.")
        else ()
      val _ = validate_class_lhs_head name lhs_expr
      val rhs_expr = rhs param_terms extra_bound
      (* [WHY] A registration callback can re-enter the store. Recheck freshness
         after the last caller function, before admitting its sampled syntax. *)
      val _ = validate_name_and_vars name (params @ extra_bound)
      val _ =
        if not (is_object_level_class0 lhs_expr andalso is_object_level_class0 rhs_expr) then
          raise KernelDefinitionError ("Object-level class definition '" ^ name ^ "' must belong to Class_0/Fm_0 (no reflective TpHolds/EEval/FFI/IFV).")
        else ()
      val lhs_fvs = dedup_vars (free_vars_class [] lhs_expr)
      val rhs_fvs = dedup_vars (free_vars_class [] rhs_expr)
      val _ = validate_lhs_and_rhs_vars name param_vars lhs_fvs rhs_fvs
      val _ =
        if class_contains_class lhs_expr rhs_expr then
          raise KernelDefinitionError ("Circular / recursive class definition '" ^ name ^ "' is forbidden.")
        else ()
      val _ = if is_class_head_registered lhs_expr then
        raise KernelDefinitionError ("Definition head in '" ^ name ^ "' was registered by a callback.")
        else ()
      val cert : def_cert = {
        name = name,
        unchecked_assumption = NONE,
        kind = ClassDef {params = params, extra_bound = extra_bound, lhs = lhs_expr, rhs = rhs_expr}
      }
      val _ = registry := (!registry) @ [(name, cert)]
    in
      cert
    end

  fun new_membership_class_definition {name, params, elem_var, extra_bound, lhs_class, rhs} : def_cert =
    let
      val _ = validate_name_and_vars name (params @ [elem_var] @ extra_bound)
      val param_vars = List.map lvar_to_var params
      val elem_v = lvar_to_var elem_var
      val param_terms = List.map (fn v => CEVar v) param_vars
      val elem_term = CEVar elem_v
      val lhs_c = lhs_class param_terms
      val _ =
        if is_class_head_registered lhs_c then
          raise KernelDefinitionError ("Class head in '" ^ name ^ "' is already defined.")
        else ()
      val _ = validate_class_lhs_head name lhs_c
      val rhs_expr = rhs param_terms elem_term extra_bound
      val _ = validate_name_and_vars name (params @ [elem_var] @ extra_bound)
      val _ =
        if not (is_object_level_class0 lhs_c andalso is_object_level_fm0 rhs_expr) then
          raise KernelDefinitionError ("Object-level membership class definition '" ^ name ^ "' must belong to Class_0/Fm_0 (no reflective TpHolds/EEval/FFI/IFV).")
        else ()
      (* [WHY] Closure and nonrecursion alone admit forall x. x in C <-> Top,
         including proper classes. User membership definitions must expose the
         sethood restriction of class comprehension. Preserve only the exact
         built-in omega formula, whose existence is part of the trusted theory. *)
      fun is_member_guard (EInject (HP (TpSet candidate))) = candidate = elem_term
        | is_member_guard _ = false
      val has_member_guard =
        case rhs_expr of
            EInject (HP (TpAnd (left, right))) => is_member_guard left orelse is_member_guard right
          | _ => false
      val is_core_omega = name = "DefOmega" andalso List.null params andalso
        lhs_c = EInject (HC CpOmega) andalso
        (case extra_bound of
            [LVariable_id q] => rhs_expr = Fora (TyVariable_id (q, TClass))
              (Impl (EInject (HP (TpInd (EVar q)))) (In elem_term (EVar q)))
          | _ => false)
      val _ = if has_member_guard orelse is_core_omega then ()
              else raise KernelDefinitionError
                ("Membership definition '" ^ name ^ "' requires Set(element) as a top-level conjunct.")
      val lhs_fvs = dedup_vars (free_vars_class [] lhs_c)
      val rhs_fvs = dedup_vars (free_vars_truth [] rhs_expr)
      val _ = validate_lhs_and_rhs_vars name param_vars lhs_fvs (List.filter (fn v => not (Variable_eq v elem_v)) rhs_fvs)
      val _ =
        if truth_contains_class lhs_c rhs_expr then
          raise KernelDefinitionError ("Circular / recursive membership class definition '" ^ name ^ "' is forbidden.")
        else ()
      val _ = if is_class_head_registered lhs_c then
        raise KernelDefinitionError ("Definition head in '" ^ name ^ "' was registered by a callback.")
        else ()
      val cert : def_cert = {
        name = name,
        unchecked_assumption = NONE,
        kind = MembershipClassDef {
          params = params,
          elem_var = elem_var,
          extra_bound = extra_bound,
          lhs_class = lhs_c,
          rhs = rhs_expr
        }
      }
      val _ = registry := (!registry) @ [(name, cert)]
    in
      cert
    end

  (* [WHY] A GeneralDef is not checked for conservativity: its closed body is emitted
     as a theorem by PKernelDef_prf, so it is an axiom schema in all but name (a body
     FBot would make the kernel inconsistent).  The names allowed to use it are therefore
     fixed here, inside the kernel: adding one is a reviewed kernel change, never a side
     effect of loading a theory file.  Every name below is an UNCHECKED POSTULATE of the
     MKTD1-theory; reports must not call the corresponding entries "verified". *)
  val general_definition_allowlist : string list =
    [ (* conditionals 3.22-3.24 (3.23/3.24 also follow from IfTrueAx/IfFalseAx) *)
      "DefClassConditional", "DefSimpleConditional", "DefDependentConditional",
      (* 3.38 ThmSigmaModel and 3.39 ThmPiPredicateModel left this list on 2026-11-28: they are
         object-level theorems (types/family_models.ML, universe_definitions.ML section 14). *)
      (* reflective principles 4.01-4.06 *)
      "AxmMetaInstantiation", "AxmMetaGeneralisation", "AxmMetaConecessitation",
      "DefAtMostOneBinder", "DefExistsUniqueBinder", "AxmMetaClassComprehension",
      (* 5.01 / 5.02 are POSTULATED here, not derived (2026-11-24 audit) *)
      "ThmLoeb", "ThmSecondIncompleteness" ]

  fun new_general_definition {name, bound_vars, body} : def_cert =
    let
      val _ =
        if List.exists (fn n => n = name) general_definition_allowlist then ()
        else raise KernelDefinitionError
          ("General definition '" ^ name ^ "' is not in the kernel allowlist: an unchecked closed body is an axiom (06_definitions.ML).")
      val _ = validate_name_and_vars name bound_vars
      val b_vars = List.map lvar_to_var bound_vars
      val fm = body bound_vars
      val _ = validate_name_and_vars name bound_vars
      (* [WHY] #8112: the body must be closed by its own quantifiers; counting the names in
         bound_vars as bound accepted a body in which a listed variable was never bound *)
      val fvs = dedup_vars (free_vars_truth [] fm)
      val _ =
        if not (List.null fvs) then
          raise KernelDefinitionError ("General definition '" ^ name ^ "' is not closed: free variables remain.")
        else ()
      val cert : def_cert = {
        name = name,
        unchecked_assumption = SOME name,
        kind = GeneralDef {bound_vars = bound_vars, body = body}
      }
      val _ = registry := (!registry) @ [(name, cert)]
    in
      cert
    end

  fun register_alias (alias_name: string) (c: def_cert) : def_cert =
    let
      val _ =
        if String.size alias_name = 0 then
          raise KernelDefinitionError "Alias name must not be empty."
        else if is_registered alias_name then
          raise KernelDefinitionError ("Symbol/definition '" ^ alias_name ^ "' is already registered.")
        else ()
      (* [WHY] Aliases must preserve the canonical postulate dependency, even
         through multiple aliases; a new display name is not a checked proof. *)
      val cert : def_cert = {name = alias_name, kind = #kind c,
                            unchecked_assumption = #unchecked_assumption c}
      val _ = registry := (!registry) @ [(alias_name, cert)]
    in
      cert
    end

  fun lookup_cert (name: string) : def_cert =
    case lookup_raw name of
        SOME c => c
      | NONE => raise KernelDefinitionError ("Unregistered kernel definition: " ^ name)

  fun def_unchecked_assumption (c: def_cert) = #unchecked_assumption c

  fun def_name (c: def_cert) : string = #name c

  fun def_arity (c: def_cert) : int =
    case #kind c of
        PredDef r => List.length (#params r)
      | ClassDef r => List.length (#params r)
      | MembershipClassDef r => List.length (#params r)
      | GeneralDef r => List.length (#bound_vars r)

  fun def_total_bound (c: def_cert) : int =
    case #kind c of
        PredDef r => List.length (#params r) + List.length (#extra_bound r)
      | ClassDef r => List.length (#params r) + List.length (#extra_bound r)
      | MembershipClassDef r => List.length (#params r) + 1 + List.length (#extra_bound r)
      | GeneralDef r => List.length (#bound_vars r)

  fun def_is_predicate (c: def_cert) : bool =
    case #kind c of
        PredDef _ => true
      | _ => false

  fun wrap_foralls ([] : LVariable list) (body: Truth.Expression) : Truth.Expression = body
    | wrap_foralls (LVariable_id v :: rest) (body: Truth.Expression) =
        Fora (TyVariable_id (v, TClass)) (wrap_foralls rest body)

  (* [WHY] Ordinary definition callbacks are evaluated exactly once, before
     validation. Certificates retain only those checked ASTs. Instantiation is
     an injective simultaneous renaming of all occurrences and binders, never
     another invocation of caller code. A target colliding with an unlisted
     internal name is refused rather than captured. *)
  fun definition_renaming from_vars to_vars =
    let
      val pairs = ListPair.zip (List.map lvar_to_var from_vars, List.map lvar_to_var to_vars)
      val targets = List.map #2 pairs
    in
      fn v => case List.find (fn (old, _) => Variable_eq old v) pairs of
          SOME (_, replacement) => replacement
        | NONE => if mem_var v targets then
            raise KernelDefinitionError "Definition instantiation would capture an internal variable."
          else v
    end

  fun rename_class (rv: Variable -> Variable) (t: Class.Expression) : Class.Expression =
    case t of
        EVar v => EVar (rv v)
      | EInject (HC hc) => EInject (HC
          (case hc of
               Cpc => Cpc
             | CpEmptySet => CpEmptySet
             | CpSets => CpSets
             | CpOn => CpOn
             | CpOmega => CpOmega
             | CpKappa (Fm_LBound_id (LBound_id (LVariable_id v, phi))) =>
                 CpKappa (Fm_LBound_id (LBound_id (LVariable_id (rv v), rename_truth rv phi)))
             | CpEps (Fm_LBound_id (LBound_id (LVariable_id v, phi))) =>
                 CpEps (Fm_LBound_id (LBound_id (LVariable_id (rv v), rename_truth rv phi)))
             | CpIota (Fm_LBound_id (LBound_id (LVariable_id v, phi))) =>
                 CpIota (Fm_LBound_id (LBound_id (LVariable_id (rv v), rename_truth rv phi)))
             | CpSingleton a => CpSingleton (rename_class rv a)
             | CpDom a => CpDom (rename_class rv a)
             | CpPower a => CpPower (rename_class rv a)
             | CpUnion a => CpUnion (rename_class rv a)
             | CpInter a => CpInter (rename_class rv a)
             | CpCard a => CpCard (rename_class rv a)
             | CpImage (a, b) => CpImage (rename_class rv a, rename_class rv b)
             | CpUPair (a, b) => CpUPair (rename_class rv a, rename_class rv b)
             | CpOPair (a, b) => CpOPair (rename_class rv a, rename_class rv b)
             | CpValOf (a, b) => CpValOf (rename_class rv a, rename_class rv b)
             | CpBinUnion (a, b) => CpBinUnion (rename_class rv a, rename_class rv b)
             | CpBinInter (a, b) => CpBinInter (rename_class rv a, rename_class rv b)
             | CpSymbol (name, flag, args) => CpSymbol (name, flag, List.map (rename_value rv) args)
             | _ => raise KernelDefinitionError "Unsupported class syntax in definition instantiation."))
      | EIf (p, a, b) => EIf (rename_truth rv p, rename_class rv a, rename_class rv b)
      | ESubst (body, value, v) => ESubst (rename_class rv body, rename_value rv value, rv v)
      | ELet (body, value, v) => ELet (rename_class rv body, rename_value rv value, rv v)
      | _ => raise KernelDefinitionError "Unsupported class expression in definition instantiation."

  and rename_truth rv (f: Truth.Expression) : Truth.Expression =
    case f of
        EVar v => EVar (rv v)
      | EInject (HP hp) => EInject (HP
          (case hp of
               TpBot => TpBot
             | TpTop => TpTop
             | TpNeg p => TpNeg (rename_truth rv p)
             | TpImpl (p, q) => TpImpl (rename_truth rv p, rename_truth rv q)
             | TpIff (p, q) => TpIff (rename_truth rv p, rename_truth rv q)
             | TpAnd (p, q) => TpAnd (rename_truth rv p, rename_truth rv q)
             | TpOr (p, q) => TpOr (rename_truth rv p, rename_truth rv q)
             | TpFora bound => TpFora (rename_bound rv bound)
             | TpExis bound => TpExis (rename_bound rv bound)
             | TpUniq bound => TpUniq (rename_bound rv bound)
             | TpExisUniq bound => TpExisUniq (rename_bound rv bound)
             | TpEq (a, b) => TpEq (rename_class rv a, rename_class rv b)
             | TpIn (a, b) => TpIn (rename_class rv a, rename_class rv b)
             | TpSub (a, b) => TpSub (rename_class rv a, rename_class rv b)
             | TpLess (a, b) => TpLess (rename_class rv a, rename_class rv b)
             | TpLessEq (a, b) => TpLessEq (rename_class rv a, rename_class rv b)
             | TpSet a => TpSet (rename_class rv a)
             | TpProper a => TpProper (rename_class rv a)
             | TpUniverse a => TpUniverse (rename_class rv a)
             | TpTrans a => TpTrans (rename_class rv a)
             | TpHereditary a => TpHereditary (rename_class rv a)
             | TpPowerful a => TpPowerful (rename_class rv a)
             | TpPairful a => TpPairful (rename_class rv a)
             | TpTight a => TpTight (rename_class rv a)
             | TpInd a => TpInd (rename_class rv a)
             | TpOrd a => TpOrd (rename_class rv a)
             | TpCard a => TpCard (rename_class rv a)
             | TpSingleton a => TpSingleton (rename_class rv a)
             | TpFlat a => TpFlat (rename_class rv a)
             | TpConcentrated a => TpConcentrated (rename_class rv a)
             | TpFamily a => TpFamily (rename_class rv a)
             | TpSetValued a => TpSetValued (rename_class rv a)
             | TpInjective a => TpInjective (rename_class rv a)
             | TpClassFunc a => TpClassFunc (rename_class rv a)
             | TpFunc a => TpFunc (rename_class rv a)
             | TpSymbol (name, flag, args) => TpSymbol (name, flag, List.map (rename_value rv) args)
             | _ => raise KernelDefinitionError "Unsupported formula syntax in definition instantiation."))
      | EIf (p, q, r) => EIf (rename_truth rv p, rename_truth rv q, rename_truth rv r)
      | ESubst (body, value, v) => ESubst (rename_truth rv body, rename_value rv value, rv v)
      | ELet (body, value, v) => ELet (rename_truth rv body, rename_value rv value, rv v)
      | _ => raise KernelDefinitionError "Unsupported formula expression in definition instantiation."

  and rename_value rv value =
    case value of
        EInject (HLO (VClass c)) => EInject (HLO (VClass (rename_class rv c)))
      | EInject (HLO (VTruth p)) => EInject (HLO (VTruth (rename_truth rv p)))
      | _ => raise KernelDefinitionError "Unsupported definition argument in instantiation."

  and rename_bound rv (Fm_TyBound_id (TyBound_id (TyVariable_id (v, ty), body))) =
    (* Ordinary definitions quantify over classes. Reflective type annotations
       need a separate traversal; never pretend they contain no variable names. *)
    if ty = TClass then
      Fm_TyBound_id (TyBound_id (TyVariable_id (rv v, ty), rename_truth rv body))
    else raise KernelDefinitionError "Definition renaming requires Class-sorted quantifiers."

  fun def_used_vars (c: def_cert) : Variable list =
    let
      val seen = ref ([] : Variable list)
      fun collect v = (seen := v :: !seen; v)
      val _ = case #kind c of
          PredDef {lhs, rhs, ...} =>
            (ignore (rename_truth collect lhs); ignore (rename_truth collect rhs))
        | ClassDef {lhs, rhs, ...} =>
            (ignore (rename_class collect lhs); ignore (rename_class collect rhs))
        | MembershipClassDef {lhs_class, rhs, ...} =>
            (ignore (rename_class collect lhs_class); ignore (rename_truth collect rhs))
        | GeneralDef _ => raise KernelDefinitionError
            "Variable enumeration is supported only for ordinary definitions."
    in dedup_vars (!seen) end

  fun build_formula_with_vars (c: def_cert) (vars: LVariable list) : Truth.Expression =
    let
      val _ =
        if has_dup_lvars vars then
          raise KernelDefinitionError ("Instantiation of definition '" ^ #name c ^ "' has colliding bound variables.")
        else ()
    in
      case #kind c of
          PredDef {params, extra_bound, lhs, rhs} =>
            let
              val np = List.length params
              val ne = List.length extra_bound
              val _ =
                if List.length vars <> np + ne then
                  raise KernelDefinitionError ("Arity mismatch instantiating predicate definition '" ^ #name c ^ "'.")
                else ()
              val p_lvars = List.take (vars, np)
              val rv = definition_renaming (params @ extra_bound) vars
              val core = if params @ extra_bound = vars then Iff lhs rhs
                         else Iff (rename_truth rv lhs) (rename_truth rv rhs)
            in
              wrap_foralls p_lvars core
            end
        | ClassDef {params, extra_bound, lhs, rhs} =>
            let
              val np = List.length params
              val ne = List.length extra_bound
              val _ =
                if List.length vars <> np + ne then
                  raise KernelDefinitionError ("Arity mismatch instantiating class definition '" ^ #name c ^ "'.")
                else ()
              val p_lvars = List.take (vars, np)
              val rv = definition_renaming (params @ extra_bound) vars
              val core = if params @ extra_bound = vars then Eq lhs rhs
                         else Eq (rename_class rv lhs) (rename_class rv rhs)
            in
              wrap_foralls p_lvars core
            end
        | MembershipClassDef {params, elem_var, extra_bound, lhs_class, rhs} =>
            let
              val np = List.length params
              val ne = List.length extra_bound
              val _ =
                if List.length vars <> np + 1 + ne then
                  raise KernelDefinitionError ("Arity mismatch instantiating membership class definition '" ^ #name c ^ "'.")
                else ()
              val p_lvars = List.take (vars, np)
              val elem_lvar = List.nth (vars, np)
              val elem_term = CEVar (lvar_to_var elem_lvar)
              val canonical = params @ [elem_var] @ extra_bound
              val rv = definition_renaming canonical vars
              val core = if canonical = vars then Iff (In elem_term lhs_class) rhs
                         else Iff (In elem_term (rename_class rv lhs_class)) (rename_truth rv rhs)
            in
              wrap_foralls (p_lvars @ [elem_lvar]) core
            end
        | GeneralDef {bound_vars, body} =>
            let
              val use_vars = if List.null vars then bound_vars else vars
              val _ =
                if List.length use_vars <> List.length bound_vars then
                  raise KernelDefinitionError ("Arity mismatch instantiating general definition '" ^ #name c ^ "'.")
                else ()
            in
              body use_vars
            end
    end

  fun def_formula (c: def_cert) : Truth.Expression =
    case #kind c of
        PredDef {params, extra_bound, ...} =>
          build_formula_with_vars c (params @ extra_bound)
      | ClassDef {params, extra_bound, ...} =>
          build_formula_with_vars c (params @ extra_bound)
      | MembershipClassDef {params, elem_var, extra_bound, ...} =>
          build_formula_with_vars c (params @ [elem_var] @ extra_bound)
      | GeneralDef {bound_vars, ...} =>
          build_formula_with_vars c bound_vars

  fun def_vars (c: def_cert) : LVariable list =
    case #kind c of
        PredDef {params, extra_bound, ...} => params @ extra_bound
      | ClassDef {params, extra_bound, ...} => params @ extra_bound
      | MembershipClassDef {params, elem_var, extra_bound, ...} => params @ [elem_var] @ extra_bound
      | GeneralDef {bound_vars, ...} => bound_vars

  fun def_stmt (c: def_cert) (vars: LVariable list) : Stmt.Expression =
    Stmt_Expression Fau (Ctx_EQuote (XCtx [])) (Fm_EQuote (build_formula_with_vars c vars))

  fun lookup_vars (name: string) : LVariable list =
    def_vars (lookup_cert name)

  fun lookup_formula (name: string) : Truth.Expression =
    def_formula (lookup_cert name)

  fun lookup_stmt (name: string) (vars: LVariable list) : Stmt.Expression =
    case lookup_raw name of
        SOME c => def_stmt c vars
      | NONE => raise KernelDefinitionError ("Unregistered kernel definition: " ^ name)

  fun def_count () : int =
    List.length (!registry)
end;

(* Core foundational certificates registered at kernel load time so SetDef, SubDef, EqDef, and PowClassDef
   work immediately via PKernelDef_prf in 07_theorems.ML and 09_entries.ML before types/ is loaded: *)
val def_set_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_pred_definition {
      name = "DefIsSet",
      params = [LVariable_id vX],
      extra_bound = [LVariable_id vY],
      lhs = fn [X] => EInject (HP (TpSet X))
             | _ => raise (excErr "DefIsSet: arity mismatch"),
      rhs = fn [X] => (fn [LVariable_id Y] =>
        Exis (TyVariable_id (Y, TClass))
          (EInject (HP (TpIn (X, EVar Y))))
       | _ => raise (excErr "DefIsSet: extra_bound mismatch"))
       | _ => raise (excErr "DefIsSet: params mismatch")
    }
  end;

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

(* ------------------------------------------------------------------------------------------
   Symbols mentioned by the primitive axioms, and everything their definitions use (TKT-8105).
   [WHY] OmegaSetAx speaks about omega, PairSetAx about {a, b}, UnionSetAx about U, SizeLimAx and
   CardLessOrderAx about |.| and <, TarskiAx about "universe", EpsIndAx about V.  The meaning of
   such an axiom is fixed by the definition of the symbol, so that definition is part of the
   trusted theory: it is registered here, at kernel load time, and the "already defined" check in
   KernelDefinitions refuses any later definition of the same head (e.g. omega := V).  The list is
   the dependency closure of those heads; the library refers to these certificates by name.
   ------------------------------------------------------------------------------------------ *)

(* the binder of the comprehension {vx | cofo} *)
fun mkka (vx : Variable) (cofo : Truth.Expression) = Fm_LBound_id (LBound_id (LVariable_id vx, cofo));

val eOmega : Class.Expression = EInject (HC CpOmega);
val eOn : Class.Expression = EInject (HC CpOn);
val eSets : Class.Expression = EInject (HC CpSets);
val eEmptySet : Class.Expression = EInject (HC CpEmptySet);

(* mark(A, n) = {{0, n}} u {x | exists a. a in A /\ x = {{{a}}, n}}  (tag layer of the Dunaev pair) *)
fun mark_class_term (cA : Class.Expression, cn : Class.Expression) : Class.Expression =
  let
    open GlobVar
    val c0 = EInject (HC CpEmptySet)
    fun sng t = EInject (HC (CpSingleton t))
    fun up (t1, t2) = EInject (HC (CpUPair (t1, t2)))
    val hdr = sng (up (c0, cn))
    val tagged_elem = up (sng (sng (sng (EVar va))), cn)
    val cofo =
      Exis (TyVariable_id (va, TClass))
        (EInject (HP (TpAnd (
          EInject (HP (TpIn (EVar va, cA))),
          EInject (HP (TpEq (EVar vx, tagged_elem)))
        ))))
    val body_set = EInject (HC (CpKappa (mkka vx cofo)))
  in
    EInject (HC (CpBinUnion (hdr, body_set)))
  end;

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
          EIf (con, valu, eSets)
        end
       | _ => raise (excErr "DefValueAtArg: extra_bound mismatch"))
       | _ => raise (excErr "DefValueAtArg: params mismatch")
    }
  end;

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

(* 3.33 DefInjectiveClassFunction (with backward-compatible aliases "DefInjectiveFunction" and "DefInjective"):
   forall (F:Class), (F injective) <->
     ((F class-function) /\
      forall (x:Class) (y:Class), ((((x in Dom(F)) /\ (y in Dom(F))) /\ (F(x) = F(y))) -> (x = y))) *)
val def_injective_cert : KernelDefinitions.def_cert =
  let
    open GlobVar
  in
    KernelDefinitions.new_pred_definition {
      name = "DefInjectiveClassFunction",
      params = [LVariable_id vF],
      extra_bound = [LVariable_id vx, LVariable_id vy],
      lhs = fn [F] => EInject (HP (TpInjective F))
             | _ => raise (excErr "DefInjectiveClassFunction: arity mismatch"),
      rhs = fn [F] => (fn [LVariable_id x, LVariable_id y] =>
        let
          (** PREVIOUS (expanded inline before adaptation to DefInjectiveClassFunction):
          val kon =
            EInject (HP (TpAnd (
              EInject (HP (TpFamily F)),
              EInject (HP (TpSetValued F))
            )))
          **)
          val kon = EInject (HP (TpClassFunc F))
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
       | _ => raise (excErr "DefInjectiveClassFunction: extra_bound mismatch"))
       | _ => raise (excErr "DefInjectiveClassFunction: params mismatch")
    }
  end;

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

(* ---------------- end of the definitions of axiom symbols (TKT-8105) ---------------- *)

(** PREVIOUS (now registered via opaque KernelDefinitions in types/universe_definitions.ML):
(** Rule: UnivClassDef (3.05 DefUniversalClass: V = {x | Top}) **)
fun UnivClassDef_Stmt_Expression (LVariable_id x': LVariable) : Stmt.Expression =
  Stmt_Expression Fau (Ctx_EQuote (XCtx []))
    (Fm_EQuote (Eq Sets (CKappa (Fm_LBound_id (LBound_id (LVariable_id x', Top))))));
**)

(** Rule: LeftInSoundAx (3.08 AxmLeftInSound: forall X Y, (X = Y) -> forall Z, ((Z in X) <-> (Z in Y))) **)
fun LeftInSoundAx_Stmt_Expression (LVariable_id X': LVariable) (LVariable_id Y': LVariable) (LVariable_id Z': LVariable) : Stmt.Expression =
  if (Z' = X') orelse (Z' = Y') orelse (X' = Y') then
    ERROR "LeftInSoundAx: bound variables must be distinct"
  else
    let
      val X = CEVar X'
      val Y = CEVar Y'
      val Z = CEVar Z'
    in
      Stmt_Expression Fau (Ctx_EQuote (XCtx []))
        (Fm_EQuote (Fora (TyVariable_id (X', TClass)) (Fora (TyVariable_id (Y', TClass))
          (Impl (Eq X Y) (Fora (TyVariable_id (Z', TClass)) (Iff (In Z X) (In Z Y)))))))
    end;

(** Rule: RightInSoundAx (3.09 AxmRightInSound: forall X Y, (X = Y) -> forall W, ((X in W) <-> (Y in W))) **)
fun RightInSoundAx_Stmt_Expression (LVariable_id X': LVariable) (LVariable_id Y': LVariable) (LVariable_id W': LVariable) : Stmt.Expression =
  if (W' = X') orelse (W' = Y') orelse (X' = Y') then
    ERROR "RightInSoundAx: bound variables must be distinct"
  else
    let
      val X = CEVar X'
      val Y = CEVar Y'
      val W = CEVar W'
    in
      Stmt_Expression Fau (Ctx_EQuote (XCtx []))
        (Fm_EQuote (Fora (TyVariable_id (X', TClass)) (Fora (TyVariable_id (Y', TClass))
          (Impl (Eq X Y) (Fora (TyVariable_id (W', TClass)) (Iff (In X W) (In Y W)))))))
    end;

(** Rule: HeredityAx (3.12 AxmHeredity: forall A B, ((A C B) /\ (B set)) -> (A set)) **)
fun HeredityAx_Stmt_Expression (LVariable_id A': LVariable) (LVariable_id B': LVariable) : Stmt.Expression =
  if A' = B' then
    ERROR "HeredityAx: bound variables must be distinct"
  else
    let
      val A = CEVar A'
      val B = CEVar B'
    in
      Stmt_Expression Fau (Ctx_EQuote (XCtx []))
        (Fm_EQuote (Fora (TyVariable_id (A', TClass)) (Fora (TyVariable_id (B', TClass))
          (Impl (And (Sub A B) (Set B)) (Set A)))))
    end;

(** PREVIOUS (now registered via opaque KernelDefinitions in types/universe_definitions.ML):
(** Rule: TransDef (3.15 DefTransitiveClass: forall A, (A transitive) <-> forall B, (B in A) -> (B C A)) **)
fun TransDef_Stmt_Expression (LVariable_id A': LVariable) (LVariable_id B': LVariable) : Stmt.Expression = ...
**)

(** Rule: SizeLimAx (3.43 AxmSizeLimitation: forall X, (X in V) <-> (|X| < |V|)) **)
fun SizeLimAx_Stmt_Expression (LVariable_id X': LVariable) : Stmt.Expression =
  let
    val X = CEVar X'
  in
    Stmt_Expression Fau (Ctx_EQuote (XCtx []))
      (Fm_EQuote (Fora (TyVariable_id (X', TClass))
        (Iff (In X Sets) (EInject (HP (TpLess (CCard X, CCard Sets)))))))
  end;

(** Rule: CardLessOrderAx (3.41/3.42 DefCardinality/DefCardLess: forall A B, (|A| < |B|) <-> (A < B)) **)
fun CardLessOrderAx_Stmt_Expression (LVariable_id A': LVariable) (LVariable_id B': LVariable) : Stmt.Expression =
  if A' = B' then
    ERROR "CardLessOrderAx: bound variables must be distinct"
  else
    let
      val A = CEVar A'
      val B = CEVar B'
    in
      Stmt_Expression Fau (Ctx_EQuote (XCtx []))
        (Fm_EQuote (Fora (TyVariable_id (A', TClass)) (Fora (TyVariable_id (B', TClass))
          (Iff (EInject (HP (TpLess (CCard A, CCard B)))) (EInject (HP (TpLess (A, B))))))))
    end;

(** PREVIOUS (now registered via opaque KernelDefinitions in types/universe_definitions.ML):
fun HereditaryDef_Stmt_Expression ...
fun PowerfulDef_Stmt_Expression ...
fun PairfulDef_Stmt_Expression ...
**)

(** Rule: PairSetAx (3.49 Unordered pair sethood: forall A B, ((A set) /\ (B set)) -> ({A,B} set)) **)
fun PairSetAx_Stmt_Expression (LVariable_id A': LVariable) (LVariable_id B': LVariable) : Stmt.Expression =
  if A' = B' then
    ERROR "PairSetAx: bound variables must be distinct"
  else
    let
      val A = CEVar A'
      val B = CEVar B'
    in
      Stmt_Expression Fau (Ctx_EQuote (XCtx []))
        (Fm_EQuote (Fora (TyVariable_id (A', TClass)) (Fora (TyVariable_id (B', TClass))
          (Impl (And (Set A) (Set B)) (Set (EInject (HC (CpUPair (A, B)))))))))
    end;

(** PREVIOUS (now registered via opaque KernelDefinitions in types/universe_definitions.ML):
fun TightDef_Stmt_Expression ...
fun UniverseDef_Stmt_Expression ...
**)

(** Rule: OmegaSetAx (3.57 AxmOmegaIsSet: (omega set)) **)
fun OmegaSetAx_Stmt_Expression () : Stmt.Expression =
  Stmt_Expression Fau (Ctx_EQuote (XCtx [])) (Fm_EQuote (Set (EInject (HC CpOmega))));

(** Rules: IfTrueAx / IfFalseAx (3.22a / 3.22b conditional elimination):
      |- phi --> ((IF phi THEN A ELSE B FI) = A)
      |- (~phi) --> ((IF phi THEN A ELSE B FI) = B)
    [WHY] Before these rules the class conditional EIf was characterised only by the
    reflective schema 3.22 DefClassConditional (under TpHolds), so no object-level proof could
    reason about F(a) (DefValueAtArg) or anything built on it.  Soundness / conservativity:
    in MK, IF phi THEN A ELSE B FI is eliminable as { v | (phi /\ v in A) \/ (~phi /\ v in B) }
    (exactly 3.22), and both rules hold for that class by ComprAx and extensionality.
    Guard: phi, A, B must be object-level (Fm_0 / Class_0), as for ComprAx, so no reflection
    (TpHolds, FFI, IFV, Enc, ...) can enter through the conditional. **)
fun if_ax_guard (rule: string) (phi: Truth.Expression) (A: Class.Expression) (B: Class.Expression) : unit =
  if KernelDefinitions.is_object_level_fm0 phi
     andalso KernelDefinitions.is_object_level_class0 A
     andalso KernelDefinitions.is_object_level_class0 B
  then ()
  else ERROR (rule ^ ": phi, A, B must be object-level (Fm_0 / Class_0)");

fun IfTrueAx_Stmt_Expression (phi: Truth.Expression) (A: Class.Expression) (B: Class.Expression) : Stmt.Expression =
  (if_ax_guard "IfTrueAx" phi A B;
   Stmt_Expression Fau (Ctx_EQuote (XCtx []))
     (Fm_EQuote (Impl phi (Eq (EIf (phi, A, B)) A))));

fun IfFalseAx_Stmt_Expression (phi: Truth.Expression) (A: Class.Expression) (B: Class.Expression) : Stmt.Expression =
  (if_ax_guard "IfFalseAx" phi A B;
   Stmt_Expression Fau (Ctx_EQuote (XCtx []))
     (Fm_EQuote (Impl (Neg phi) (Eq (EIf (phi, A, B)) B))));

(** Rule: VUniverseAx (Backup axiom for 3.69: (V universe)) **)
fun VUniverseAx_Stmt_Expression () : Stmt.Expression =
  Stmt_Expression Fau (Ctx_EQuote (XCtx [])) (Fm_EQuote (EInject (HP (TpUniverse Sets))));

(** Rule: TarskiAx (3.70 AxmTarskiUniverses, part of MKTD by definition, FACTBOOK section 1):
    forall (x:Class), (x set) --> exists (u:Class), (((u universe) /\ (x in u)) /\ (u set)) **)
fun TarskiAx_Stmt_Expression () : Stmt.Expression =
  let
    val vx = GlobVar.vx
    val vu = GlobVar.vu
    fun hp t = EInject (HP t)
    val x = EVar vx
    val u = EVar vu
    val body =
      hp (TpImpl (hp (TpSet x),
        Exis (TyVariable_id (vu, TClass))
          (hp (TpAnd (hp (TpAnd (hp (TpUniverse u), hp (TpIn (x, u)))), hp (TpSet u))))))
  in
    Stmt_Expression Fau (Ctx_EQuote (XCtx [])) (Fm_EQuote (Fora (TyVariable_id (vx, TClass)) body))
  end;


(** Rule: UnionSetAx (3.100 AxmUnion): forall (x:Class), (x set) --> (U(x) set)
    [WHY] The union axiom is not independent: it is derivable from limitation of size, powerset,
    heredity and pairing by Azriel Levy's argument (Levy, "On Von Neumann's Axiom System for Set
    Theory", Amer. Math. Monthly 75 (1968); foundations/080_azriel_levi_union_thm.tex, theorem
    "union of a set is a set", label thm:unionisset). It is a primitive here only until that
    derivation is formalised in the kernel; once it is, this rule becomes a theorem and is retired.
    Every proof that uses it is listed under AxmUnion in the axiom footprint. **)
fun UnionSetAx_Stmt_Expression () : Stmt.Expression =
  let
    val vx = GlobVar.vx
    fun hp t = EInject (HP t)
    val x = EVar vx
  in
    Stmt_Expression Fau (Ctx_EQuote (XCtx []))
      (Fm_EQuote (Fora (TyVariable_id (vx, TClass))
        (hp (TpImpl (hp (TpSet x), hp (TpSet (EInject (HC (CpUnion x)))))))))
  end;

(** Rules for the explicit substitution e(|t/x|) (ESubst) and the explicit let-binder
    (let x = t in e) (ELet), operator decision 2026-11-26 (four constructs: explicit/implicit
    let, explicit/implicit substitution; FACTBOOK section 4).
      SigmaAx      |- phi(|t/x|) <-> phi[t/x]
      SigmaClassAx |- A(|t/x|) = A[t/x]
      ZetaAx       |- (let x = t in phi) <-> exists (x:Class), ((x = t) /\ phi)        x not free in t
      ZetaClassAx  |- (let x = t in A) = {z | exists (x:Class), ((x = t) /\ (z in A))}
                                              x not free in t; z <> x; z not free in A, t
    Here phi[t/x], A[t/x] is the kernel's implicit capture-avoiding substitution (04_subst.ML);
    the rule is refused when it would capture or reach into a quotation (it returns NONE).
    [WHY] Soundness: sigma only names the implicit substitution; zeta is the semantic clause of
    let (evaluate the body with x bound to the value of t), and x not free in t keeps t outside
    the scope of the new binder. All arguments must be object-level (Fm_0 / Class_0), as for
    ComprAx, so no reflection enters through these rules. **)
fun let_subst_guard (rule: string) (body_ok: bool) (t: Class.Expression) : unit =
  if body_ok andalso KernelDefinitions.is_object_level_class0 t then ()
  else ERROR (rule ^ ": body and t must be object-level (Fm_0 / Class_0)");

fun var_free_in_class (v: Variable) (t: Class.Expression) : bool =
  Class.Expression.isFree (isFree_cons [] (TyVariable_id (v, TClass)) Nat.zero) t;

fun var_free_in_truth (v: Variable) (p: Truth.Expression) : bool =
  Truth.Expression.isFree (isFree_cons [] (TyVariable_id (v, TClass)) Nat.zero) p;

fun lo_of_class (t: Class.Expression) : Large.Obj.Expression = EInject (HLO (VClass t));

fun SigmaAx_Stmt_Expression (phi: Truth.Expression) (t: Class.Expression) (x: Variable) : Stmt.Expression =
  (let_subst_guard "SigmaAx" (KernelDefinitions.is_object_level_fm0 phi) t;
   case Truth_Expression_subst (lo_of_class t) Nat.zero x phi of
     NONE => ERROR "SigmaAx: the substitution would capture a variable or enter a quotation"
   | SOME phi' =>
       Stmt_Expression Fau (Ctx_EQuote (XCtx []))
         (Fm_EQuote (EInject (HP (TpIff (ESubst (phi, lo_of_class t, x), phi'))))));

fun SigmaClassAx_Stmt_Expression (A: Class.Expression) (t: Class.Expression) (x: Variable) : Stmt.Expression =
  (let_subst_guard "SigmaClassAx" (KernelDefinitions.is_object_level_class0 A) t;
   case Class.Expression.simSubst (ssz_cons [] [RSubst (x, lo_of_class t)] Nat.zero) A of
     NONE => ERROR "SigmaClassAx: the substitution would capture a variable or enter a quotation"
   | SOME A' =>
       Stmt_Expression Fau (Ctx_EQuote (XCtx []))
         (Fm_EQuote (EInject (HP (TpEq (ESubst (A, lo_of_class t, x), A'))))));

fun ZetaAx_Stmt_Expression (phi: Truth.Expression) (t: Class.Expression) (x: Variable) : Stmt.Expression =
  (let_subst_guard "ZetaAx" (KernelDefinitions.is_object_level_fm0 phi) t;
   if var_free_in_class x t then ERROR "ZetaAx: the let-variable must not occur free in t" else
   Stmt_Expression Fau (Ctx_EQuote (XCtx []))
     (Fm_EQuote (EInject (HP (TpIff (
       ELet (phi, lo_of_class t, x),
       Exis (TyVariable_id (x, TClass))
         (EInject (HP (TpAnd (EInject (HP (TpEq (EVar x, t))), phi))))))))));

fun ZetaClassAx_Stmt_Expression (A: Class.Expression) (t: Class.Expression) (x: Variable) (z: Variable) : Stmt.Expression =
  (let_subst_guard "ZetaClassAx" (KernelDefinitions.is_object_level_class0 A) t;
   if var_free_in_class x t then ERROR "ZetaClassAx: the let-variable must not occur free in t"
   else if Variable_eq z x orelse var_free_in_class z A orelse var_free_in_class z t
   then ERROR "ZetaClassAx: the member variable z must be fresh (z <> x, not free in A or t)"
   else
     let
       fun hp p = EInject (HP p)
       val body = Exis (TyVariable_id (x, TClass))
                    (hp (TpAnd (hp (TpEq (EVar x, t)), hp (TpIn (EVar z, A)))))
       val rhs = EInject (HC (CpKappa (Fm_LBound_id (LBound_id (LVariable_id z, body)))))
     in
       Stmt_Expression Fau (Ctx_EQuote (XCtx []))
         (Fm_EQuote (hp (TpEq (ELet (A, lo_of_class t, x), rhs))))
     end);

(** Definitional rules for the uniqueness binders (ticket #8094). Before them, TpUniq (!) and
    TpExisUniq (exists!) were syntax with no object-level meaning in this kernel: only the separate
    reflective mechanisation (incompleteness.ML, 4.04/4.05) described them, so no Thm could unfold
    them.
      UniqDef      |- (!(x:Class), phi) <-> forall (x:Class) (y:Class), ((phi /\ phi[y/x]) --> (x = y))
                                              x <> y; y not free in phi
      ExisUniqDef  |- (exists!(x:Class), phi) <-> ((exists (x:Class), phi) /\ (!(x:Class), phi))
    [WHY] These are the defining equivalences of entries 4.04 DefAtMostOneBinder and
    4.05 DefExistsUniqueBinder, stated as object-level rules in the style of IffDef. No other
    kernel rule mentions TpUniq or TpExisUniq, so each binder is fixed by its rule and the
    extension is conservative (eliminable by rewriting with the equivalences). y must be fresh
    for phi so that the inner forall y binds only the copy phi[y/x]. As for ComprAx and ZetaAx,
    phi must be object-level (Fm_0) and the binder ranges over Class. **)
fun UniqDef_Stmt_Expression (phi: Truth.Expression) (x: Variable) (y: Variable) : Stmt.Expression =
  if not (KernelDefinitions.is_object_level_fm0 phi)
  then ERROR "UniqDef: the body must be object-level (Fm_0)"
  else if Variable_eq x y then ERROR "UniqDef: the two variables must be distinct"
  else if var_free_in_truth y phi then ERROR "UniqDef: the second variable must not occur free in the body"
  else
    case Truth_Expression_subst (lo_of_class (EVar y)) Nat.zero x phi of
      NONE => ERROR "UniqDef: the substitution phi[y/x] would capture a variable or enter a quotation"
    | SOME phi_y =>
        let
          fun hp p = EInject (HP p)
          val vtx = TyVariable_id (x, TClass)
          val vty = TyVariable_id (y, TClass)
          val lhs = hp (TpUniq (Fm_TyBound_id (TyBound_id (vtx, phi))))
          val rhs = Fora vtx (Fora vty
                      (hp (TpImpl (hp (TpAnd (phi, phi_y)), hp (TpEq (EVar x, EVar y))))))
        in
          Stmt_Expression Fau (Ctx_EQuote (XCtx [])) (Fm_EQuote (hp (TpIff (lhs, rhs))))
        end;

fun ExisUniqDef_Stmt_Expression (phi: Truth.Expression) (x: Variable) : Stmt.Expression =
  if not (KernelDefinitions.is_object_level_fm0 phi)
  then ERROR "ExisUniqDef: the body must be object-level (Fm_0)"
  else
    let
      fun hp p = EInject (HP p)
      val vtx = TyVariable_id (x, TClass)
      fun bnd () = Fm_TyBound_id (TyBound_id (vtx, phi))
      val lhs = hp (TpExisUniq (bnd ()))
      val rhs = hp (TpAnd (Exis vtx phi, hp (TpUniq (bnd ()))))
    in
      Stmt_Expression Fau (Ctx_EQuote (XCtx [])) (Fm_EQuote (hp (TpIff (lhs, rhs))))
    end;

(*** END OF RULES ***)




