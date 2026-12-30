(* The definitions of the sum, the product and the power of two ordinals, each an iteration (OrdIteration) of a map:
     a + b = OrdIteration(x |-> x u+ {x}, a)(b),
     a * b = OrdIteration(x |-> x + a, 0)(b),
     a ^ b = OrdIteration(x |-> x * a, 1)(b).
   The laws are in mktd1/theories/ordinal_sums.mktd1, ordinal_products.mktd1, ordinal_powers.mktd1 and
   ordinal_limits.mktd1; the steps for library files written in SML are in ordinal_arithmetic_steps.ML. *)
use "mktd1/library/ordinal_arithmetic_iteration.ML";
local
  open GlobVar ThmWithPrf SeqKit VonNeumannStageKit OrdinalIterationKit
in
  val eOrdinalSuccessorMap = classSymbol ("OrdSuccessorMap",[])
  fun ordSum (a,b) = classSymbol ("OrdSum",[a,b])
  val def_ordinal_successor_map_cert = PedestalDefinitions.new_class_definition {
    name = "def_ordinal_successor_map", params = [], extra_bound = [vx,vp],
    lhs = fn [] => eOrdinalSuccessorMap | _ => raise (excErr "OrdSuccessorMap arity"),
    rhs = fn [] => (fn [x,p] => CKappa (ClassBound p (Ex x (And (In (EVar x) on)
        (Eq (EVar p) (pr (EVar x,ord_succ_of (EVar x)))))))
      | _ => raise (excErr "OrdSuccessorMap binders"))
      | _ => raise (excErr "OrdSuccessorMap arguments") }
  val _ = EqSubst.expand_on_unfold def_ordinal_successor_map_cert
  val def_ordinal_sum_cert = PedestalDefinitions.new_class_definition {
    name = "def_ordinal_sum", params = [va,vb], extra_bound = [],
    lhs = fn [a,b] => ordSum (a,b) | _ => raise (excErr "OrdSum arity"),
    rhs = fn [a,b] => (fn [] => app (iteration (eOrdinalSuccessorMap,a)) b
      | _ => raise (excErr "OrdSum binders")) | _ => raise (excErr "OrdSum arguments") }
  fun ordProductMap a = classSymbol ("OrdProductMap",[a])
  fun ordProd (a,b) = classSymbol ("OrdProd",[a,b])
  val def_ordinal_product_map_cert = PedestalDefinitions.new_class_definition {
    name = "def_ordinal_product_map", params = [va], extra_bound = [vx,vp],
    lhs = fn [a] => ordProductMap a | _ => raise (excErr "OrdProductMap arity"),
    rhs = fn [a] => (fn [x,p] => CKappa (ClassBound p (Ex x (And (In (EVar x) on)
        (Eq (EVar p) (pr (EVar x,ordSum (EVar x,a)))))))
      | _ => raise (excErr "OrdProductMap binders"))
      | _ => raise (excErr "OrdProductMap arguments") }
  val def_ordinal_product_cert = PedestalDefinitions.new_class_definition {
    name = "def_ordinal_product", params = [va,vb], extra_bound = [],
    lhs = fn [a,b] => ordProd (a,b) | _ => raise (excErr "OrdProd arity"),
    rhs = fn [a,b] => (fn [] => app (iteration (ordProductMap a,emp)) b
      | _ => raise (excErr "OrdProd binders")) | _ => raise (excErr "OrdProd arguments") }
  fun ordPowerMap a = classSymbol ("OrdPowerMap",[a])
  fun ordPow (a,b) = classSymbol ("OrdPow",[a,b])
  val def_ordinal_power_map_cert = PedestalDefinitions.new_class_definition {
    name = "def_ordinal_power_map", params = [va], extra_bound = [vx,vp],
    lhs = fn [a] => ordPowerMap a | _ => raise (excErr "OrdPowerMap arity"),
    rhs = fn [a] => (fn [x,p] => CKappa (ClassBound p (Ex x (And (In (EVar x) on)
        (Eq (EVar p) (pr (EVar x,ordProd (EVar x,a)))))))
      | _ => raise (excErr "OrdPowerMap binders"))
      | _ => raise (excErr "OrdPowerMap arguments") }
  val def_ordinal_power_cert = PedestalDefinitions.new_class_definition {
    name = "def_ordinal_power", params = [va,vb], extra_bound = [],
    lhs = fn [a,b] => ordPow (a,b) | _ => raise (excErr "OrdPow arity"),
    rhs = fn [a,b] => (fn [] => app (iteration (ordPowerMap a,ord_succ_of emp)) b
      | _ => raise (excErr "OrdPow binders")) | _ => raise (excErr "OrdPow arguments") }
  val _ = EqSubst.expand_on_unfold def_ordinal_power_cert
end;
