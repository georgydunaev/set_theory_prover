(* Run after newchecker/all.ML with cwd program/. No new axioms are needed. *)
structure GuardedDefinitionsExample =
struct
  fun head name args = EInject (HC (CpSymbol (name, false,
    List.map (fn c => EInject (HLO (VClass c))) args)))
  fun set c = EInject (HP (TpSet c))
  fun unary f [x] = (fn _ => f x)
    | unary _ _ = raise Fail "Expected one class argument"
  val x = EVar GlobVar.vx
  val params = [LVariable_id GlobVar.vx]

  (* Keep a class when it is a set, otherwise return the empty set. *)
  val choose_set = GuardedDefinitions.define_conditional {
    name = "ExampleChooseSet", params = params, extra_bound = [],
    lhs = head "ExampleChooseSet", condition = unary set,
    when_true = unary (fn x => x),
    when_false = fn _ => fn _ => EInject (HC CpEmptySet)}
  val true_branch = GuardedDefinitions.unfold_true choose_set [x]
  val false_branch = GuardedDefinitions.unfold_false choose_set [x]

  (* Identity with an explicit domain of sets. Off-domain value is V. *)
  val set_identity = GuardedDefinitions.define_partial {
    name = "ExampleSetIdentity", params = params, extra_bound = [],
    lhs = head "ExampleSetIdentity", domain = unary set,
    value = unary (fn x => x)}
  val domain_formula = GuardedDefinitions.domain set_identity [x]
  val under_assumption = GuardedDefinitions.apply_partial set_identity [x]
    (Thm.Ident Fau domain_formula)
  (* Discharge the assumption: Set(x) -> ExampleSetIdentity(x) = x. *)
  val identity_rule = Thm.ImplR under_assumption
  val _ = if DefGen.concl identity_rule =
    Impl (set x) (Eq (head "ExampleSetIdentity" [x]) x) then ()
    else raise Fail "Unexpected partial-definition rule"
  val _ = List.app (fn th => ignore (Thm.slow_check (Thm.prf th)))
    [true_branch, false_branch, identity_rule]
  val _ = print "guarded_definitions example: passed\n"
end;
