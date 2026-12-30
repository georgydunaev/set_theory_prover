(* The kernel reports GitHub #206 to #213 and #124: definitions and signatures, one type for a name that a definition uses, levels of propositions, uniqueness of pairs,
   large types as values in MKTD2. The library is not loaded: the first checks need omega to be a new name. *)
use "program/shared/libs/unicodedefs.ML"; use "program/shared/libs/system_names.ML";
use "program/mktd3/pedestal/dependent_syntax.ML";
use "program/mktd3/pedestal/dependent_substitution.ML";
use "program/mktd3/pedestal/dependent_reduction.ML";
use "program/mktd3/pedestal/dependent_definitions.ML";
use "program/mktd3/pedestal/dependent_eval.ML";
use "program/mktd3/pedestal/dependent_typechecker.ML";
use "tests/two_threads.ML";
structure SliceAS =
struct
  open DependentSyntax DependentDefinitions DependentEval DependentTypeChecker
  fun accepts ctx t ty = (check ctx t ty; true) handle TypeError _ => false
  fun refused part f = (ignore (f ()); false) handle TypeError m => String.isSubstring part m
  fun member x y = App (App (Const "In", x), y)
  fun arrow (a, b) = Pi ("_", a, b)
  val bot = Const "False"
  (* d applied to itself proves False when r is convertible to r -> False *)
  fun selfApplied r =
    let val d = Lam ("x", r, App (Lam ("f", Pi ("h", r, bot), App (Var "f", Var "x")), Var "x")) in App (d, d) end

  (* #206: the body of omega decides, not its name *)
  val base = assume [] ("In", membershipType)
  val m = Var "%0" and a = Var "%1"
  val leastBody = Pi ("Q", TClass, arrow (App (Const "isIndClass", Var "Q"), member m (Var "Q")))
  val omega = DefMember ("omega", 0, leastBody)
  val russell = arrow (member m m, bot)
  val proper = "not false for a proper-class member"
  val omegaBefore = [
    ("omega with Russell's body", refused proper (fn () => define base (DefMember ("omega", 0, russell)))),
    ("another name with Russell's body", refused proper (fn () => define base (DefMember ("OtherName", 0, russell)))),
    ("the body of omega without a definition of isIndClass", refused proper (fn () =>
      define (assume base ("isIndClassFree", arrow (TClass, TProp)))
        (DefMember ("omega", 0, Pi ("Q", TClass, arrow (App (Const "isIndClassFree", Var "Q"), member m (Var "Q")))))))
  ]
  val pedestal = List.foldl (fn (d, ctx) => ctx @ [(definitionHead d, definitionType d)]) base (definitionTable ())
  val withSucc = define pedestal (DefOperator ("Succ", 1, App (App (Const "BinUnion", a), App (Const "Singleton", a))))
  val withInd = define withSucc (DefPred ("isIndClass", 1, Sigma ("_", member (Const "EmptySet") a,
    Pi ("y", TClass, arrow (member (Var "y") a, member (App (Const "Succ", Var "y")) a)))))
  val omegaAfter = [
    ("Russell's body, also with the definitions omega needs", refused proper (fn () => define withInd (DefMember ("omega", 0, russell)))),
    ("the least inductive class is accepted", List.length (define withInd omega) = List.length withInd + 1)
  ]

  (* #207: a name is declared or defined, never both, whatever the signature *)
  val leftCtx = assume [] ("TestP", TProp)
  val rightCtx = assume [] ("TestQ", TProp)
  val negP = Pi ("h", Const "TestP", bot)
  val handP = [("HandP", TProp)] and handQ = [("HandQ", TProp)]
  val _ = define handP (DefPred ("HandQ", 0, Pi ("h", Const "HandP", bot)))
  val signatures = [
    ("a name declared in another signature gets no definition", refused "in another signature" (fn () =>
      define leftCtx (DefPred ("TestQ", 0, negP)))),
    ("the same in the other direction", refused "in another signature" (fn () =>
      define rightCtx (DefPred ("TestP", 0, Const "TestQ")))),
    ("no proof of False from the two", not (accepts leftCtx (selfApplied (Const "TestP")) bot)),
    ("contexts written by hand make no cycle either", refused "in the definition of HandQ" (fn () =>
      define handQ (DefPred ("HandP", 0, Const "HandQ")))),
    ("no proof of False from these", not (accepts handP (selfApplied (Const "HandP")) bot)),
    ("a name of checkDecl gets no definition", (ignore (checkDecl [] (ValDecl ("TestVal", TNat, NatLit 0)));
      refused "in another signature" (fn () => define [] (DefTerm ("TestVal", TNat, NatLit 1))))),
    ("a defined name is not declared in another signature", (ignore (define [] (DefTerm ("TestDef", TNat, NatLit 1)));
      refused "already used" (fn () => assume [] ("TestDef", TNat)))),
    ("two signatures may declare the same name", List.length (assume [] ("TestP", TNat)) = 1)
  ]

  (* A name that a definition uses has one type in every context. KindK : Prop makes KindP := KindK a proposition; with
     KindK : LargeType 0 its two elements would be two proofs of KindP, and proof irrelevance would give False. *)
  val kindK = Const "KindK"
  val propCtx = define (assume [] ("KindK", TProp)) (DefPred ("KindP", 0, kindK))
  val irrelevance = Pi ("A", TProp, Pi ("a", Var "A", Pi ("b", Var "A", Id (Var "A", Var "a", Var "b"))))
  fun twoElements sort = [("KindIrr", irrelevance), ("KindK", sort), ("kindU", kindK), ("kindV", kindK),
    ("kindNe", arrow (Id (kindK, Const "kindU", Const "kindV"), bot)), ("KindP", TProp)]
  val equalProofs = App (Const "kindNe", App (App (App (Const "KindIrr", Const "KindP"), Const "kindU"), Const "kindV"))
  val _ = define [("KindB", Universe 0), ("kindC", Const "KindB")]
            (DefPred ("KindQ", 0, Id (Const "KindB", Const "kindC", Const "kindC")))
  val oneType = [
    ("two elements of a type are not two proofs of a definition", not (accepts (twoElements (Universe 0)) equalProofs bot)),
    ("the context is reported", List.exists (fn (n, _) => n = "KindK") (illFormedContextEntries (twoElements (Universe 0)))),
    ("with the type of the definition the proof is right", accepts (twoElements TProp) equalProofs bot),
    ("assume refuses the other type", refused "used in a definition" (fn () => assume [] ("KindK", Universe 0))),
    ("assume accepts the same type", List.length (assume [] ("KindK", TProp)) = 1),
    ("a name in the type of a used name keeps its type too", refused "used in a definition" (fn () => assume [] ("KindB", TProp))),
    ("a context without a name that a definition uses is reported",
      List.exists (fn (n, _) => n = "KindP") (illFormedContextEntries [("KindP", TProp)])),
    ("the context of the definition is well formed", null (illFormedContextEntries propCtx))
  ]

  (* #208: a proposition is at level 0 whatever it quantifies over *)
  fun reflexive ty = Pi ("X", ty, Id (ty, Var "X", Var "X"))
  val levels = [
    ("a proposition over all classes is in SmallType 0", accepts [] (reflexive TClass) (SmallUniverse 0)),
    ("a proposition over SmallType 4 is in SmallType 0", accepts [] (reflexive (SmallUniverse 4)) (SmallUniverse 0)),
    ("a function type from Nat to such a proposition", accepts [] (Pi ("n", TNat, TSum (reflexive TClass, TNat))) (SmallUniverse 0)),
    ("a conjunction of two", accepts [] (Sigma ("_", reflexive TClass, reflexive TClass)) (SmallUniverse 0)),
    ("Class -> Nat is not small", not (accepts [] (arrow (TClass, TNat)) (SmallUniverse 5))),
    ("SmallType 4 -> Nat is not in SmallType 4", not (accepts [] (arrow (SmallUniverse 4, TNat)) (SmallUniverse 4))),
    ("a pair of a class and a proof is not small", not (accepts [] (Sigma ("X", TClass, Id (TClass, Var "X", Var "X"))) (SmallUniverse 5)))
  ]

  (* #209: (fst p, snd p) is p, also for a constant p *)
  val s = Sigma ("n", TNat, TNat)
  val pairCtx = define (assume [] ("TestPair", s)) (DefTerm ("TestKnown", s, Pair (NatLit 1, NatLit 2)))
  fun rebuilt p = Pair (Fst p, Snd p)
  fun swapped p = Pair (Snd p, Fst p)
  fun equal x y = accepts pairCtx (Refl x) (Id (s, x, y))
  val pairs = [
    ("a constant is its pair", equal (Const "TestPair") (rebuilt (Const "TestPair"))),
    ("the same from the other side", equal (rebuilt (Const "TestPair")) (Const "TestPair")),
    ("a variable is its pair", equal (Var "TestPair") (rebuilt (Var "TestPair"))),
    ("a defined constant is its pair", equal (Const "TestKnown") (rebuilt (Const "TestKnown"))),
    ("a defined constant is its value", equal (Const "TestKnown") (Pair (NatLit 1, NatLit 2))),
    ("a constant is not its swapped pair", not (equal (Const "TestPair") (swapped (Const "TestPair")))),
    ("a defined constant is not its swapped pair", not (equal (Const "TestKnown") (swapped (Const "TestKnown"))))
  ]

  (* #211: in MKTD2 a large type is no component of a pair and no subject of refl, also inside a proof *)
  val zero = NatLit 0
  fun strict t = (ignore (infer [] t); null (strictViolations [] t))
  val values = [
    ("snd (Class, refl 0) is not strict", not (strict (Snd (Pair (TClass, Refl zero))))),
    ("fst (refl 0, Class) is not strict", not (strict (Fst (Pair (Refl zero, TClass))))),
    ("fst (refl 0, refl Class) is not strict", not (strict (Fst (Pair (Refl zero, Refl TClass))))),
    ("snd (Set, refl 0) is not strict", not (strict (Snd (Pair (TSet, Refl zero))))),
    ("snd (0, refl 0) is strict", strict (Snd (Pair (zero, Refl zero)))),
    ("snd (Nat, refl 0) is strict: Nat is small", strict (Snd (Pair (TNat, Refl zero)))),
    ("fst (refl 0, refl Nat) is strict", strict (Fst (Pair (Refl zero, Refl TNat))))
  ]

  (* #212: the innermost binder decides, so the two projections are not equal *)
  val left = Lam ("A", TNat, Lam ("B", TNat, Var "A"))
  val right = Lam ("X", TNat, Lam ("Y", TNat, Var "Y"))
  val names = [
    ("the projections differ", not (alphaEq left right)),
    ("the projections differ, the other way", not (alphaEq right left)),
    ("the first projection under other names", alphaEq left (Lam ("X", TNat, Lam ("Y", TNat, Var "X"))))
  ]

  (* #213: a declaration stands after the ones it depends on *)
  val typed = checkDecl [] (TypeDecl ("TestA", [], TNat))
  val ta = Const "TestA"
  val x = Var "x"
  fun grows d = let val out = checkDecl typed d
                in null (illFormedContextEntries out) andalso List.take (out, List.length typed) = typed end
  val order = [
    ("a function", grows (FunDecl ("testIdentity", [("x", ta)], ta, x))),
    ("a value", grows (ValDecl ("testId", Pi ("x", ta, ta), Lam ("x", ta, x)))),
    ("a type", grows (TypeDecl ("TestSame", [("x", ta)], Id (ta, x, x))))
  ]

  (* GitHub #317: definitions by two threads, and a definition during a check *)
  val truth = arrow (bot, bot)
  fun race kind pair = TwoThreads.exclude 1000 (fn i => pair (kind ^ Int.toString i))
  fun defined ctx c body () = define ctx (DefPred (c, 0, body))
  val runs = ref 0
  val threads = [
    ("two threads: a proposition as true and as false", race "RaceP" (fn c => (defined [] c truth, defined [] c bot))),
    ("two threads: declared and defined", race "RaceD" (fn c => (fn () => assume [] (c, TProp), defined [] c bot))),
    ("two threads: two definitions that use each other", race "RaceC" (fn c =>
      let val (p, q) = (c ^ "p", c ^ "q")
      in (defined [(q, TProp)] p (arrow (Const q, bot)), defined [(p, TProp)] q (Const p)) end)),
    ("a check during which a definition is added is done again",
      withOneTable (fn () => (runs := !runs + 1; if !runs = 1 then ignore (defined [] "Meanwhile" truth ()) else (); !runs)) = 2)
  ]

  val checks = threads @ omegaBefore @ omegaAfter @ signatures @ oneType @ levels @ pairs @ values @ names @ order
  val passed = List.length (List.filter #2 checks)
  val _ = List.app (fn (n, ok) => if ok then () else print ("slice_as FAILED: " ^ n ^ "\n")) checks
  val _ = print ("slice_as: " ^ Int.toString passed ^ "/" ^ Int.toString (List.length checks) ^ " passed\n")
  val _ = if passed = List.length checks then () else raise Fail "signature regression"
end;
