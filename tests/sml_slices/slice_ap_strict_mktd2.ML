use "program/libs/unicodedefs.ML"; use "program/libs/system_names.ML";
use "program/dependent_syntax.ML";
use "program/dependent_eval.ML";
use "program/dependent_typechecker.ML";
(* The strict rules of MKTD2 (#8231, docs/models/mktd2_model.tex, approved 2026-12-09): every type
   is a predicate on classes. Each term is first accepted by the liberal (MKTD3) checker; the strict
   pass then must find no violation (accept) or at least one (reject). *)
structure SliceAP =
struct
  open DependentSyntax DependentEval DependentTypeChecker
  val ctx = [("A", SmallUniverse 0)]
  fun arrow (a, b) = Pi ("_", a, b)
  fun liberal t = (ignore (infer ctx t); true) handle TypeError _ => false
  fun strict t = liberal t andalso null (strictViolations ctx t)
  fun rejected t = liberal t andalso not (null (strictViolations ctx t))
  fun scheme t = liberal t andalso (case strictScheme ctx t of (_ :: _, []) => true | _ => false)
  fun schemeRejected t = liberal t andalso not (null (#2 (strictScheme ctx t)))
  val eqClass = Pi ("x", TClass, Id (TClass, Var "x", Var "x"))

  val checks = [
    ("family type Pi (x : Set). Class", strict (Pi ("x", TSet, TClass))),
    ("Sigma (x : Class). Class (Dunaev pairs)", strict (Sigma ("x", TClass, TClass))),
    ("statement over all classes into Prop", strict eqClass),
    ("function on Nat", strict (Lam ("n", TNat, Var "n"))),
    ("function on a small type A", strict (Lam ("a", Var "A", Var "a"))),
    ("W Nat (fn _ => Nat): small arities", strict (TW (TNat, Lam ("n", TNat, TNat)))),
    ("List Class (families on finite index sets)", strict (TList TClass)),
    ("Pi (x : Set). Set is a type", strict (Pi ("x", TSet, TSet))),
    ("scheme over a type X: a statement for every x : X", scheme (Pi ("X", Universe 0, Pi ("x", Var "X", Id (Var "X", Var "x", Var "x"))))),
    ("scheme X -> X rejected: X may be Class (R1)", schemeRejected (Pi ("X", Universe 0, arrow (Var "X", Var "X")))),
    ("Set is set-elemented", setElemented ctx TSet),
    ("Class -> Nat rejected (R1)", rejected (arrow (TClass, TNat))),
    ("Class -> Prop rejected: a predicate on classes is not a class (R1)", rejected (arrow (TClass, TProp))),
    ("fn (x : Class) => x rejected (R1)", rejected (Lam ("x", TClass, Var "x"))),
    ("LargeType 0 in a term rejected (R5)", rejected (Pi ("X", Universe 0, Var "X"))),
    ("type parameter after a data binder rejected (R5)", schemeRejected (Pi ("n", TNat, Pi ("X", Universe 0, Var "X")))),
    ("W arity Class rejected (R4)", rejected (TW (TNat, Lam ("n", TNat, TClass)))),
    ("W arity Set rejected: set-elemented is not enough (R4)", rejected (TW (TNat, Lam ("n", TNat, TSet)))),
    ("Pi (x : Set). Set is not set-elemented", not (setElemented ctx (Pi ("x", TSet, TSet)))),
    ("Class is not set-elemented", not (setElemented ctx TClass))
  ]
  val passed = List.length (List.filter #2 checks)
  val _ = List.app (fn (n, ok) => if ok then () else print ("slice_ap FAILED: " ^ n ^ "\n")) checks
  val _ = print ("slice_ap: " ^ Int.toString passed ^ "/" ^ Int.toString (List.length checks) ^ " passed\n")
  val _ = if passed = List.length checks then () else raise Fail "strict MKTD2 regression"
end;
