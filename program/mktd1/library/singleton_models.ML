(* Definitions about singletons and models of the natural numbers. *)
use "mktd1/library/eq_subst.ML";

(* def_semi_singleton:
   forall (s:Class), (s semi-singleton) <-> forall (x:Class) (y:Class), (((x in s) /\ (y in s)) -> (x = y)) *)
val def_semi_singleton_cert : PedestalDefinitions.def_cert =
  let
    open GlobVar
  in
    PedestalDefinitions.new_pred_definition {
      name = "def_semi_singleton",
      params = [vs],
      extra_bound = [vx, vy],
      lhs = fn [s] => EInject (HP (TpSymbol ("isSemiSingleton", true, [EInject (HLO (VClass s))])))
             | _ => raise (excErr "def_semi_singleton: arity mismatch"),
      rhs = fn [s] => (fn [x, y] =>
        Fora (TyVariable_id (x, TClass))
          (Fora (TyVariable_id (y, TClass))
            (EInject (HP (TpImpl (
              EInject (HP (TpConj [
                EInject (HP (TpIn (EVar x, s))),
                EInject (HP (TpIn (EVar y, s)))
              ])),
              EInject (HPEq (EVar x, EVar y))
            )))))
       | _ => raise (excErr "def_semi_singleton: extra_bound mismatch"))
       | _ => raise (excErr "def_semi_singleton: params mismatch")
    }
  end;

(* def_semi_singleton_subclass:
   forall (s:Class) (A:Class), (s sss A) <-> (((s semi-singleton) /\ (s c= A))) *)
val def_sss_cert : PedestalDefinitions.def_cert =
  let
    open GlobVar
  in
    PedestalDefinitions.new_pred_definition {
      name = "def_semi_singleton_subclass",
      params = [vs, vA],
      extra_bound = [],
      lhs = fn [s, A] => EInject (HP (TpSymbol ("sss", true, [EInject (HLO (VClass s)), EInject (HLO (VClass A))])))
             | _ => raise (excErr "def_semi_singleton_subclass: arity mismatch"),
      rhs = fn [s, A] => (fn _ =>
        EInject (HP (TpConj [
          EInject (HP (TpSymbol ("isSemiSingleton", true, [EInject (HLO (VClass s))]))),
          EInject (HPSub (s, A))
        ])))
       | _ => raise (excErr "def_semi_singleton_subclass: params mismatch")
    }
  end;

(* def_natural_number_models:
   forall (M:Class), isNatModel(M) <-> ((emptyset in M) /\ forall (n:Class), ((n in M) -> (Succ(n) in M))) *)
val def_natural_number_models_cert : PedestalDefinitions.def_cert =
  let
    open GlobVar
  in
    PedestalDefinitions.new_pred_definition {
      name = "def_natural_number_models",
      params = [vM],
      extra_bound = [vn],
      lhs = fn [M] => EInject (HP (TpSymbol ("isNatModel", false, [EInject (HLO (VClass M))])))
             | _ => raise (excErr "def_natural_number_models: arity mismatch"),
      rhs = fn [M] => (fn [n] =>
        EInject (HP (TpConj [
          EInject (HP (TpIn (eEmptySet, M))),
          Fora (TyVariable_id (n, TClass))
            (EInject (HP (TpImpl (
              EInject (HP (TpIn (EVar n, M))),
              EInject (HP (TpIn (ord_succ_of (EVar n), M)))
            ))))
        ]))
       | _ => raise (excErr "def_natural_number_models: extra_bound mismatch"))
       | _ => raise (excErr "def_natural_number_models: params mismatch")
    }
  end;
val () = EqSubst.expand_on_unfold def_natural_number_models_cert;  (* why: the end of eq_subst.ML *)
