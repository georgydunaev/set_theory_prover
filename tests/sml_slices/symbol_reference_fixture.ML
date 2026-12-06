(* Register these symbols only in a disposable generator process. *)
local open KernelDefinitions GlobVar
  fun arg t = EInject (HLO (VClass t))
in
val symbol_fixture_constant = new_class_definition {
  name="def_fixture_constant", params=[], extra_bound=[],
  lhs=fn [] => EInject (HC (CpSymbol ("FixtureZero",false,[]))) | _ => raise Match,
  rhs=fn [] => (fn [] => EInject CHEmptySet | _ => raise Match) | _ => raise Match}
val symbol_fixture_function = new_class_definition {
  name="def_fixture_function", params=[LVariable_id vx], extra_bound=[],
  lhs=fn [x] => EInject (HC (CpSymbol ("FixtureFunction",true,[arg x]))) | _ => raise Match,
  rhs=fn [x] => (fn [] => x | _ => raise Match) | _ => raise Match}
val symbol_fixture_predicate = new_pred_definition {
  name="def_fixture_predicate", params=[LVariable_id vx,LVariable_id vy], extra_bound=[],
  lhs=fn [x,y] => EInject (HP (TpSymbol ("FixturePredicate",true,[arg x,arg y]))) | _ => raise Match,
  rhs=fn [x,y] => (fn [] => Eq x y | _ => raise Match) | _ => raise Match}
val symbol_fixture_alias = register_alias "def_fixture_alternate" symbol_fixture_constant
val symbol_fixture_binder = new_formula_binder_definition {
  name="def_fixture_binder",symbol="FixtureBinder",var=vx,body_var=vP,aux_bound=[],
  rhs=Fora (TyVariable_id(vx,TClass)) (EVar vP)}
end;
