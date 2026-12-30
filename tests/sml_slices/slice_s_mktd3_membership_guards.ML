(* Class membership cannot introduce proper classes as members. *)
use "program/shared/libs/unicodedefs.ML"; use "program/shared/libs/system_names.ML"; use "program/mktd3/pedestal/dependent_syntax.ML";
use "program/mktd3/pedestal/dependent_substitution.ML";
use "program/mktd3/pedestal/dependent_reduction.ML";
use "program/mktd3/pedestal/dependent_definitions.ML";
use "program/mktd3/pedestal/dependent_eval.ML";
use "program/mktd3/pedestal/dependent_typechecker.ML";
(* Dom is defined in membership.mktd3 *)
use "program/mktd3/library/verified_theorems.ML";
structure SliceS =
struct
  open DependentSyntax
  open DependentEval
  open DependentTypeChecker
  fun member x y = App (App (Const "In", x), y)
  fun isSet x = App (Const "isSet", x)
  fun upair x y = App (App (Const "UPair", x), y)
  fun rejects f = (f (); false) handle TypeError _ => true
  val a = Var "A"
  val b = Var "B"
  val z = Var "z"
  val ctx = [("In", Pi ("x", TClass, Pi ("A", TClass, TProp))),
             ("isSet", Pi ("A", TClass, TProp)),
             ("UPair", Pi ("A", TClass, Pi ("B", TClass, TClass))),
             ("Inter", Pi ("A", TClass, TClass)),
             ("DOPair", Pi ("A", TClass, Pi ("B", TClass, TClass))),
             ("Dom", Pi ("A", TClass, TClass))]
  fun leftProof a b =
    Lam ("P", TProp, Lam ("left", Pi ("_", Id (TClass, a, a), Var "P"),
      Lam ("right", Pi ("_", Id (TClass, a, b), Var "P"), App (Var "left", Refl a))))
  val allSetProof = Lam ("A", TClass, Lam ("C", TProp,
    Lam ("k", Pi ("Y", TClass, Pi ("_", member a (Var "Y"), Var "C")),
      App (App (Var "k", upair a a), leftProof a a))))
  val localCtx = [("A", TClass), ("B", TClass), ("z", TClass), ("sz", isSet z)] @ ctx
  fun unfolded t = case lookupDefinition t of SOME u => u | NONE => raise Fail "no definition"
  fun hasGuard t = case unfolded t of
    Sigma (_, guard, _) => guard = isSet z | _ => false
  val inter = member z (App (Const "Inter", a))
  val domain = member z (App (Const "Dom", a))
  val interCondition = Pi ("y", TClass, Pi ("_", member (Var "y") a, member z (Var "y")))
  val domainCondition = case unfolded domain of
      Sigma (_, _, condition) => condition | _ => raise Fail "Dom is not guarded"
  (* GitHub #316: z in Russ == there is h : not (z in z), and some class is a set *)
  val libraryCtx = VerifiedTheorems.globalTheoremContext
  val m0 = Var "%0"
  fun neg p = Pi ("_", p, Const "False")
  fun someSet name = Sigma (name, TClass, isSet (Var name))
  fun existential name z goal = Pi ("h", neg (member z z), Pi ("_", someSet name, goal))
  fun russellBody name z = Pi ("C", TProp, Pi ("_", existential name z (Var "C"), Var "C"))
  fun notInItself c =
    let val r = Const c
    in Lam ("p", member r r, App (App (Let ("q", russellBody "s" r, Var "p", Var "q"), Const "False"),
         Lam ("h", neg (member r r), Lam ("b", someSet "s", App (Var "h", Var "p"))))) end
  fun inItself c =
    Lam ("C", TProp, Lam ("f", existential "s" (Const c) (Var "C"),
      App (App (Var "f", notInItself c), Pair (Const "omega", Const "axm_omega_set"))))
  fun refusedBody body = membershipGuardViolation (DefMember ("Bad", 1, body)) <> NONE
  val results = [
    ("pair definition cannot prove all classes are sets", rejects (fn () =>
      check ctx allSetProof (Pi ("A", TClass, isSet a)))),
    ("unguarded pair introduction rejected", rejects (fn () =>
      check localCtx (leftProof a b) (member a (upair a b)))),
    ("set element enters pair without sethood of the other component",
      (check (("sa", isSet a) :: localCtx) (Pair (Var "sa", leftProof a b)) (member a (upair a b)); true)),
    ("UPair guards its candidate member", hasGuard (member z (upair a b))),
    ("Inter guards its candidate member", hasGuard inter),
    ("Dom guards its candidate member", hasGuard domain),
    ("intersection condition alone is insufficient", rejects (fn () =>
      check (("condition", interCondition) :: localCtx) (Var "condition") inter)),
    ("guarded intersection introduction accepted",
      (check (("condition", interCondition) :: localCtx) (Pair (Var "sz", Var "condition")) inter; true)),
    ("having a value alone is insufficient", rejects (fn () =>
      check (("condition", domainCondition) :: localCtx) (Var "condition") domain)),
    ("guarded domain introduction accepted",
      (check (("condition", domainCondition) :: localCtx) (Pair (Var "sz", Var "condition")) domain; true)),
    (* #8193: every membership definition is false for a proper-class member *)
    ("every registered membership definition passes the proper-class guard check",
      List.all (fn d => membershipGuardViolation d = NONE) (definitionTable ())),
    ("unguarded membership definition rejected",
      membershipGuardViolation (DefMember ("Bad", 0, Const "True")) <> NONE),
    ("equality without sethood of the other side rejected",
      membershipGuardViolation (DefMember ("Bad", 1, Id (TClass, Var "%0", Var "%1"))) <> NONE),
    ("guard on a parameter instead of the member rejected",
      membershipGuardViolation (DefMember ("Bad", 1, Sigma ("_", isSet (Var "%1"), Const "True"))) <> NONE),
    ("disjunction with one unguarded side rejected",
      membershipGuardViolation (DefMember ("Bad", 1,
        Pi ("C", TProp, Pi ("_", Pi ("_", isSet (Var "%0"), Var "C"),
          Pi ("_", Pi ("_", Const "True", Var "C"), Var "C"))))) <> NONE),
    ("pair membership needs both components guarded",
      membershipGuardViolation (DefPairMember ("Bad", 1, member (Var "%x") (Var "%1"))) <> NONE),
    (* GitHub #316: a bound variable with the name of the member is not the member *)
    ("Russell's class of all classes is refused, with every name for the bound variable", List.all (fn name =>
      rejects (fn () => define libraryCtx (DefMember ("Russ", 0, russellBody name (Var "%0"))))) ["%0", "s", "%b", "%b1", "%1"]),
    ("no proof of False from it", rejects (fn () =>
      let val ctx = define libraryCtx (DefMember ("RussB", 0, russellBody "%0" (Var "%0")))
      in check ctx (App (notInItself "RussB", inItself "RussB")) (Const "False") end)),
    ("the parts of that proof are right: with sets only, Russell's class is no member of itself",
      let val ctx = define libraryCtx (DefMember ("RussSets", 0, Sigma ("_", isSet (Var "%0"), russellBody "s" (Var "%0"))))
          val r = Const "RussSets"
          val inside = member r r
          val proof = Lam ("p", inside, App (App (Snd (Let ("q", Sigma ("_", isSet r, russellBody "s" r), Var "p", Var "q")), Const "False"),
                        Lam ("h", neg inside, Lam ("b", someSet "s", App (Var "h", Var "p")))))
      in (check ctx proof (neg inside); true) end),
    ("every shape of a guard: the member bound again", List.all refusedBody
      [Sigma ("%0", TClass, isSet m0), Sigma ("%0", TClass, member m0 (Var "%1")),
       Sigma ("%0", TClass, Sigma ("_", isSet (Var "%1"), Id (TClass, m0, Var "%1"))),
       existsP ("%0", TClass, isSet m0),
       Sigma ("X", TClass, existsP ("%0", TClass, member m0 (Var "X"))),
       App (App (Const "Or", Sigma ("%0", TClass, isSet m0)), isSet m0)]),
    ("isSet a and m = a: the a of the equation is bound by the Sigma",
      refusedBody (Sigma ("a", isSet (Var "a"), Id (TClass, m0, Var "a")))),
    ("a pair: a component bound again", membershipGuardViolation (DefPairMember ("Bad", 1,
      Sigma ("_", isSet (Var "%x"), Sigma ("%y", TClass, isSet (Var "%y"))))) <> NONE),
    ("the names of the other bound variables do not matter", List.all (not o refusedBody)
      [Sigma ("%0", isSet m0, Const "True"), existsP ("a", TClass, isSet m0), Sigma ("%b", TClass, isSet m0),
       Sigma ("_", isSet (App (Const "Kappa", Lam ("z", TClass, Const "True"))),
                   Id (TClass, m0, App (Const "Kappa", Lam ("w", TClass, Const "True"))))]),
    ("a theory file cannot write a name with %", (ignore (TheoryReader.tokenize "%0"); false) handle TheoryReader.TheoryReadError _ => true)
  ]
  val _ = List.app (fn (name, ok) => if ok then () else print ("[FAIL] " ^ name ^ "\n")) results
  val passed = List.length (List.filter #2 results)
  val _ = print ("slice_s: " ^ Int.toString passed ^ "/" ^ Int.toString (List.length results) ^ " passed\n")
  val _ = if passed = List.length results then () else raise Fail "membership guard regressions"
end;
