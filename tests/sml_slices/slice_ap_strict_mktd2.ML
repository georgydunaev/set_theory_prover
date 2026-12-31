use "program/shared/libs/unicodedefs.ML"; use "program/shared/libs/system_names.ML"; use "program/mktd3/pedestal/mktd3_pedestal.ML";
(* The strict rules of MKTD2 (#8231, docs/reference/rules/mktd2_rules.tex, approved 2026-12-09): every type
   is a predicate on classes. Each term is first accepted by the liberal (MKTD3) checker; the strict
   pass then must find no violation (accept) or at least one (reject). *)
structure SliceAP =
struct
  open DependentSyntax DependentEval DependentTypeChecker
  (* the W data constants (with the strict variants, #8231) and one predicate symbol Pr *)
  val ctx = [("A", SmallUniverse 0), ("Pr", Pi ("_", TClass, TProp)), ("c", TClass),
             ("Rel", Pi ("_", TClass, Pi ("_", TClass, TProp))),
             ("OfPred", Pi ("_", Pi ("_", TClass, TProp), TProp))] @
            List.mapPartial (fn DefTerm (c, ty, _) => SOME (c, ty) | _ => NONE) (definitionTable ())
  fun arrow (a, b) = Pi ("_", a, b)
  fun liberal t = (ignore (infer ctx t); true) handle TypeError _ => false
  fun strict t = liberal t andalso null (strictViolations ctx t)
  fun rejected t = liberal t andalso not (null (strictViolations ctx t))
  fun schema t = liberal t andalso (case strictSchema ctx t of (_ :: _, []) => true | _ => false)
  fun symbolSchema t = liberal t andalso (case strictSchema ctx t of (ps as _ :: _, []) => List.all (fn (_, k) => k = "symbol") ps | _ => false)
  fun schemaRejected t = liberal t andalso not (null (#2 (strictSchema ctx t)))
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
    ("schema over a type X: a statement for every x : X", schema (Pi ("X", Universe 0, Pi ("x", Var "X", Id (Var "X", Var "x", Var "x"))))),
    ("schema X -> X rejected: X may be Class (R1)", schemaRejected (Pi ("X", Universe 0, arrow (Var "X", Var "X")))),
    ("Set is set-elemented", setElemented ctx TSet),
    ("Class -> Nat rejected (R1)", rejected (arrow (TClass, TNat))),
    ("Class -> Prop rejected: a predicate on classes is not a class (R1)", rejected (arrow (TClass, TProp))),
    ("fn (x : Class) => x rejected (R1)", rejected (Lam ("x", TClass, Var "x"))),
    ("LargeType 0 in a term rejected (R5)", rejected (Pi ("X", Universe 0, Var "X"))),
    ("type parameter after a data binder rejected (R5)", schemaRejected (Pi ("n", TNat, Pi ("X", Universe 0, Var "X")))),
    ("W arity Class rejected (R4)", rejected (TW (TNat, Lam ("n", TNat, TClass)))),
    ("W arity Set rejected: set-elemented is not enough (R4)", rejected (TW (TNat, Lam ("n", TNat, TSet)))),
    (* docs/explain/papers/math/extension_by_definitions.tex: unfolding a symbol that is applied to
       some of its arguments leaves a function over Class, until the beta step is done *)
    ("R7: a partly applied symbol as a symbol argument", strict (App (Const "OfPred", App (Const "Rel", Const "c")))),
    ("R1: the same with the symbol unfolded is rejected",
       rejected (App (Const "OfPred", App (Lam ("x", TClass, Lam ("y", TClass, App (App (Const "Rel", Var "y"), Var "x"))), Const "c")))),
    ("R7: the same after the beta step", strict (App (Const "OfPred", Lam ("y", TClass, App (App (Const "Rel", Var "y"), Const "c"))))),
    ("R7: a symbol applied, Pi (x : Class). Pr x", strict (Pi ("x", TClass, App (Const "Pr", Var "x")))),
    ("R7: schema over a predicate symbol Q", symbolSchema (Pi ("Q", arrow (TClass, TProp), Pi ("x", TClass, arrow (App (Var "Q", Var "x"), App (Var "Q", Var "x")))))),
    ("R7: a symbol parameter after an independent data binder moves to the front",
       symbolSchema (Pi ("B", TProp, Pi ("Q", arrow (TClass, TProp), arrow (Var "B", Var "B"))))),
    ("R7: an inlined lemma (fn (Q : Class -> Prop) => ...) Pr",
       strict (Pi ("x", TClass, App (App (Lam ("Q", arrow (TClass, TProp), Lam ("y", TClass, arrow (App (Var "Q", Var "y"), App (Var "Q", Var "y")))), Const "Pr"), Var "x")))),
    ("R7: a symbol used as a value rejected, fn (n : Nat) => Pr", rejected (Lam ("n", TNat, Const "Pr"))),
    ("R7: Pr is a symbol type", symbolType ctx (Pi ("_", TClass, TProp))),
    ("strict W data: W Bool NatArityS has small arities (R4)", strict (TW (Const "Bool", Const "NatArityS"))),
    ("liberal W data: W Bool NatArity rejected (R4: arity motive into LargeType 0)", rejected (TW (Const "Bool", Const "NatArity"))),
    (* docs/reference/models/mktd2_categorical_semantics.tex, section 1: the pass refuses some terms that the rules allow, so what it
       accepts is not closed under substitution. [WHY] If one of these changes, that section has to change too. *)
    ("R5: fn (y : Nat) => X with X : SmallType 1", null (strictViolations (("X", SmallUniverse 1) :: ctx) (Lam ("y", TNat, Var "X")))),
    ("R5: Nat put for X there is refused, though it has the same type",
       rejected (Lam ("y", TNat, TNat)) andalso
       ((check ctx (Lam ("y", TNat, TNat)) (arrow (TNat, SmallUniverse 1)); true) handle TypeError _ => false)),
    ("R5: with an ascription it is accepted", strict (Lam ("y", TNat, App (Lam ("k", SmallUniverse 1, Var "k"), TNat)))),
    ("a variable can be refused though its type is strict",
       let val f = App (Lam ("z", SmallUniverse 1, Lam ("y", TNat, Var "z")), TNat)
           val ty = Id (arrow (TNat, SmallUniverse 1), f, f)
       in strict ty andalso not (null (strictViolations (("p", ty) :: ctx) (Var "p"))) end),
    ("NatWS is a small type", setElemented ctx (Const "NatWS")),
    ("Pi (x : Set). Set is not set-elemented", not (setElemented ctx (Pi ("x", TSet, TSet)))),
    ("Class is not set-elemented", not (setElemented ctx TClass))
  ]
  val passed = List.length (List.filter #2 checks)
  val _ = List.app (fn (n, ok) => if ok then () else print ("slice_ap FAILED: " ^ n ^ "\n")) checks
  val _ = print ("slice_ap: " ^ Int.toString passed ^ "/" ^ Int.toString (List.length checks) ^ " passed\n")
  val _ = if passed = List.length checks then () else raise Fail "strict MKTD2 regression"
end;
