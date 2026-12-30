(* Definitions of classes that no axiom of the pedestal uses: conditional, function, cardinal; and second names of others.
    The certificates that the pedestal needs itself are in mktd1/pedestal/06_definitions.ML. PedestalDefinitions accepts only
    conservative definitions: distinct variables, no free variable on the right that is not on the left, no circle. *)

(* def_class_conditional:
   forall (W:Theory) (Gamma:Ctx) (v:Variable) (psi:Fm) (A:Class) (B:Class),
     (~(v in FV(psi)) /\ ~(v in FV(A)) /\ ~(v in FV(B))) ->
     (W, Gamma |- (if psi then A else B fi) = {v | (psi /\ (v in A)) \/ (~psi /\ (v in B))})
   [WHY] v names a variable, and it may name A or B. With psi = Top and v = A the equation says
   A = {A | A in A}, which is false, so v must not be free in the class terms <A> and <B> either.
   These are the conditions of the rule IfDef, which derives the instances. *)
val def_class_conditional_cert : PedestalDefinitions.def_cert =
  let
    open GlobVar
  in
    PedestalDefinitions.new_general_definition {
      name = "def_class_conditional",
      bound_vars = [vTheory, vGamma, vv, vpsi, vA, vB],
      body = fn [gW, gGamma, gv, gpsi, gA, gB] =>
        let
          val varused = IVariable_t (EVar gv)
          val ant = EIf (EAnti (EVar gpsi), EVar gA, EVar gB)
          val fir = EInject (HP (TpConj [EAnti (EVar gpsi), EInject (HP (TpIn (EVar varused, EVar gA)))]))
          val sec = EInject (HP (TpConj [EInject (HP (TpNeg (EAnti (EVar gpsi)))), EInject (HP (TpIn (EVar varused, EVar gB)))]))
          val kon = EInject (HC (CpKappa (ClassBound varused (EInject (HP (TpDisj [fir, sec]))))))
          fun not_free_in e = EInject (HP (TpNeg (EInject (HP (TpIFV (EVar gv, EInject (HLT e)))))))
          val v_is_fresh = EInject (HP (TpConj [not_free_in (VFm (EVar gpsi)),
                                                not_free_in (VClass_Expr (mk_quote (EVar gA))),
                                                not_free_in (VClass_Expr (mk_quote (EVar gB)))]))
          val eq_stmt = EInject (HPEq (ant, kon))
          val localctx = EVar gGamma
          val holds_stmt = Holds (EInject (HA (ApStmt (EVar gW, localctx, Fm_EQuote eq_stmt))))
          val body_fm = Impl v_is_fresh holds_stmt
        in
          Fora (TyVariable_id (gW, TTheory)) (
          Fora (TyVariable_id (gGamma, TCtx)) (
          Fora (TyVariable_id (gv, TVariable)) (
          Fora (TyVariable_id (gpsi, TTruth_Expression)) (
          Fora (TyVariable_id (gA, TClass)) (
          Fora (TyVariable_id (gB, TClass)) (
            body_fm
          ))))))
        end
       | _ => raise (excErr "def_class_conditional: bound_vars mismatch")
    }
  end;

val _ = PedestalDefinitions.register_alias "def_set_valued" def_set_valued_cert;
val _ = PedestalDefinitions.register_alias "def_flat" def_flat_cert;

(* def_set_function (with backward-compatible alias "def_function"):
   forall (f:Class), (f function) <-> ((f class-function) /\ (f set)) *)
val def_function_cert : PedestalDefinitions.def_cert =
  let
    open GlobVar
  in
    PedestalDefinitions.new_pred_definition {
      name = "def_set_function",
      params = [vf],
      extra_bound = [],
      lhs = fn [f] => EInject (HPFunc f)
             | _ => raise (excErr "def_set_function: arity mismatch"),
      rhs = fn [f] => (fn _ =>
        EInject (HP (TpConj [
          EInject (HPClassFunc f),
          EInject (HPSet f)
        ]))
       | _ => raise (excErr "def_set_function: extra_bound mismatch"))
       | _ => raise (excErr "def_set_function: params mismatch")
    }
  end;

val _ = PedestalDefinitions.register_alias "def_function" def_function_cert;
val _ = PedestalDefinitions.register_alias "def_singleton" def_singleton_cert;
val _ = PedestalDefinitions.register_alias "def_binary_inter" def_bininter_cert;

(* def_is_cardinal:
   forall (C:Class), (C cardinal) <-> exists (K:Class), (|K| = C) *)
val def_is_cardinal_cert : PedestalDefinitions.def_cert =
  let
    open GlobVar
  in
    PedestalDefinitions.new_pred_definition {
      name = "def_is_cardinal",
      params = [vC],
      extra_bound = [vK],
      lhs = fn [C] => EInject (HPCard C)
             | _ => raise (excErr "def_is_cardinal: arity mismatch"),
      rhs = fn [C] => (fn [K] =>
        Exis (TyVariable_id (K, TClass))
          (EInject (HPEq (EInject (CHCard (EVar K)), C)))
       | _ => raise (excErr "def_is_cardinal: extra_bound mismatch"))
       | _ => raise (excErr "def_is_cardinal: params mismatch")
    }
  end;
