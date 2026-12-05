(* Load after newchecker/all.ML, with cwd program/. The full gate reuses that load. *)
structure SliceT =
struct
  open GlobVar
  fun lv v = LVariable_id v
  fun lo c = EInject (HLO (VClass c))
  fun head name args = EInject (HC (CpSymbol (name, false, List.map lo args)))
  val empty = EInject (CHEmptySet)
  val universe = EInject (CHSets)
  fun set x = EInject (HPSet x)
  fun neg p = EInject (HP (TpNeg p))
  fun rejected f = (f (); false) handle _ => true
  fun checked th = Thm.derive (Thm.prf th) = Thm.Stmt_Expression th andalso
    Thm.Stmt_Expression (Thm.slow_check (Thm.prf th)) = Thm.Stmt_Expression th
  val mutable = ref false
  val conditional = GuardedDefinitions.define_conditional {
    name = "TestConditional", params = [lv vx], extra_bound = [], lhs = head "TestConditional",
    condition = fn [x] => (fn _ => if !mutable then Bot else set x) | _ => raise Fail "arity",
    when_true = fn [x] => (fn _ => if !mutable then universe else x) | _ => raise Fail "arity",
    when_false = fn _ => fn _ => empty}
  val partial = GuardedDefinitions.define_partial {
    name = "TestPartial", params = [lv vx], extra_bound = [], lhs = head "TestPartial",
    domain = fn [x] => (fn _ => set x) | _ => raise Fail "arity",
    value = fn [x] => (fn _ => x) | _ => raise Fail "arity"}
  val value_is_v = GuardedDefinitions.define_partial {
    name = "TestPartialV", params = [], extra_bound = [], lhs = head "TestPartialV",
    domain = fn _ => fn _ => Top, value = fn _ => fn _ => universe}
  val _ = mutable := true
  val x = EVar vx
  val y = EVar vy
  val true_thm = GuardedDefinitions.unfold_true conditional [y]
  val false_thm = GuardedDefinitions.unfold_false conditional [y]
  val partial_thm = GuardedDefinitions.unfold_partial partial [y]
  val applied = GuardedDefinitions.apply_partial partial [y] (Thm.Ident Fau (set y))
  val false_applied = GuardedDefinitions.apply_false conditional [y] (Thm.Ident Fau (neg (set y)))
  val binary = GuardedDefinitions.define_conditional {
    name = "ExtraChoose", params = [lv vx, lv vy], extra_bound = [],
    lhs = head "ExtraChoose",
    condition = fn [a,b] => (fn _ => In a b) | _ => raise Fail "arity",
    when_true = fn [a,b] => (fn _ => a) | _ => raise Fail "arity",
    when_false = fn [a,b] => (fn _ => b) | _ => raise Fail "arity"}
  val swapped = GuardedDefinitions.unfold_true binary [EVar vy, EVar vx]
  val quantified = GuardedDefinitions.define_partial {
    name = "ExtraQuantified", params = [lv vx], extra_bound = [lv vy],
    lhs = head "ExtraQuantified",
    domain = fn [a] => (fn [LVariable_id b] =>
      Exis (TyVariable_id (b,TClass)) (In a (EVar b)) | _ => raise Fail "bound")
      | _ => raise Fail "arity",
    value = fn [a] => (fn _ => a) | _ => raise Fail "arity"}
  val instantiated = GuardedDefinitions.unfold_partial quantified [EVar vy]
  val guard = GuardedDefinitions.domain quantified [EVar vy]
  val quantified_applied = GuardedDefinitions.apply_partial quantified [EVar vy] (Thm.Ident Fau guard)
  val results = [
    ("binary parameter permutation avoids capture", DefGen.concl swapped =
      Impl (In (EVar vy) (EVar vx)) (Eq (head "ExtraChoose" [EVar vy, EVar vx]) (EVar vy))),
    ("quantified domain is stable across calls",
      GuardedDefinitions.domain quantified [EVar vy] = guard),
    ("quantified domain proof applies after freshening",
      DefGen.concl quantified_applied = Eq (head "ExtraQuantified" [EVar vy]) (EVar vy)),
    ("freshened branch proofs replay", List.all checked [swapped, instantiated, quantified_applied]),
    ("conditional true branch keeps its premise",
      DefGen.concl true_thm = Impl (set y) (Eq (head "TestConditional" [y]) y)),
    ("conditional false branch keeps its premise",
      DefGen.concl false_thm = Impl (neg (set y)) (Eq (head "TestConditional" [y]) empty)),
    ("partial unfolding retains the domain premise",
      DefGen.concl partial_thm = Impl (set y) (Eq (head "TestPartial" [y]) y)),
    ("condition is immutable", GuardedDefinitions.condition conditional [y] = set y),
    ("partial domain is exposed", GuardedDefinitions.domain partial [y] = set y),
    ("domain proof yields branch equality", DefGen.concl applied = Eq (head "TestPartial" [y]) y),
    ("domain proof context is retained", ctx_of applied = Ctx_EQuote (XCtx_of_formulas [set y])),
    ("negative premise yields explicit fallback", DefGen.concl false_applied = Eq (head "TestConditional" [y]) empty),
    ("wrong domain proof rejected", rejected (fn () => ignore
      (GuardedDefinitions.apply_partial partial [y] (Thm.Ident Fau (set x))))),
    ("wrong argument count rejected", rejected (fn () => ignore (GuardedDefinitions.domain partial []))),
    ("V is a legitimate defined value, not a domain test",
      GuardedDefinitions.domain value_is_v [] = Top andalso
      DefGen.concl (GuardedDefinitions.unfold_partial value_is_v []) = Impl Top (Eq (head "TestPartialV" []) universe)),
    ("partial totalization uses V off-domain",
      DefGen.concl (DefGen.unfold (GuardedDefinitions.partial_certificate partial) [y]) =
      Eq (head "TestPartial" [y]) (EIf (set y, y, universe))),
    ("all derived proofs replay in the kernel", List.all checked [true_thm, false_thm, partial_thm, applied, false_applied]),
    ("no unchecked postulate dependencies",
      List.all (fn th => List.null (Thm.unchecked_assumptions (Thm.prf th))) [true_thm, false_thm, partial_thm]),
    ("free variable in domain rejected", rejected (fn () => ignore (GuardedDefinitions.define_partial {
      name = "BadPartialDomain", params = [lv vx], extra_bound = [], lhs = head "BadPartialDomain",
      domain = fn _ => fn _ => set y, value = fn [a] => (fn _ => a) | _ => raise Fail "arity"}))),
    ("recursive fallback rejected", rejected (fn () => ignore (GuardedDefinitions.define_conditional {
      name = "BadConditionalCycle", params = [], extra_bound = [], lhs = head "BadConditionalCycle",
      condition = fn _ => fn _ => Top, when_true = fn _ => fn _ => empty,
      when_false = fn _ => fn _ => head "BadConditionalCycle" []})))
  ]
  val _ = List.app (fn (name, ok) => if ok then () else print ("[FAIL] " ^ name ^ "\n")) results
  val passed = List.length (List.filter #2 results)
  val _ = print ("slice_t: " ^ Int.toString passed ^ "/" ^ Int.toString (List.length results) ^ " passed\n")
  val _ = if passed = List.length results then () else raise Fail "guarded definition regressions"
end;
