(* Definitions of classes that no axiom of the pedestal uses: conditional, function, cardinal; and second names of others.
    The certificates that the pedestal needs itself are in mktd1/pedestal/06_definitions.ML. PedestalDefinitions accepts only
    conservative definitions: distinct variables, no free variable on the right that is not on the left, no circle.
    The conditional is defined by the pedestal rule IfDef. *)

(* def_class_conditional: the rule IfDef for a Boolean variable p and class variables A, B, closed:
     forall (p:Bool) (A:Class) (B:Class), (if p then A else B fi) = {z | (p /\ (z in A)) \/ (~p /\ (z in B))}
   [WHY] IfDef also gives the equation for each object-level formula and class terms in the places of p, A and B, if z is
   not free in them. Here no condition is needed, because p, A, B are variables other than z. *)
val class_conditional_definition : Thm =
  let
    open GlobVar
    fun close (v, ty, th) =
      case Thm.Stmt_Expression th of
        EInject (HA (ApStmt (_, _, formula))) => Thm.ForaR formula v v ty th
      | _ => raise (excErr "def_class_conditional: not a sequent")
  in
    List.foldl (fn ((v, ty), th) => close (v, ty, th)) (Thm.IfDef (EVar vp) (EVar vA) (EVar vB) vz)
      [(vB, TClass), (vA, TClass), (vp, TTruth)]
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
