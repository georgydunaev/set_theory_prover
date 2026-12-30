(* Limit ordinals and nonempty limit ordinals. *)
use "mktd1/library/eq_subst.ML";

(* Limit ordinal classes include the empty ordinal. Normality and the hierarchy's
   nonzero limit clause keep their explicit nonemptiness condition. *)
val def_limit_ord_cert : PedestalDefinitions.def_cert =
  let open GlobVar in
    PedestalDefinitions.new_pred_definition {
      name = "def_limit_ordinal", params = [vA], extra_bound = [vB],
      lhs = fn [a] => EInject (HPLimitOrd a) | _ => raise (excErr "isLimitOrd arity"),
      rhs = fn [a] => (fn [b] =>
        And (EInject (HPOrd a)) (Fora (TyVariable_id (b,TClass))
          (Impl (In (EVar b) a) (In (ord_succ_of (EVar b)) a)))
        | _ => raise (excErr "isLimitOrd binder")) | _ => raise (excErr "isLimitOrd argument")
    }
  end;

val _ = EqSubst.expand_on_unfold def_limit_ord_cert;

val def_nonempty_limit_ord_cert : PedestalDefinitions.def_cert =
  let open GlobVar in
    PedestalDefinitions.new_pred_definition {
      name = "def_nonempty_limit_ordinal_class", params = [vA], extra_bound = [],
      lhs = fn [a] => EInject (HP (TpSymbol ("isNonemptyLimitOrd", false, [EInject (HLO (VClass a))])))
             | _ => raise (excErr "isNonemptyLimitOrd arity"),
      rhs = fn [a] => (fn [] => And (FLimitOrd a) (Neg (Eq a eEmptySet))
                        | _ => raise (excErr "isNonemptyLimitOrd binders"))
             | _ => raise (excErr "isNonemptyLimitOrd argument")
    }
  end;
