(* Shared front-end elaboration must reach the MKTD3 pedestal. *)
use "program/shared/libs/unicodedefs.ML"; use "program/shared/libs/system_names.ML"; use "program/mktd3/pedestal/dependent_syntax.ML";
use "program/mktd3/pedestal/dependent_substitution.ML";
use "program/mktd3/pedestal/dependent_reduction.ML";
use "program/mktd3/pedestal/dependent_definitions.ML";
use "program/mktd3/pedestal/dependent_eval.ML";
use "program/mktd3/pedestal/dependent_typechecker.ML";
use "program/mktd3/library/verified_theorems.ML";
use "program/mktd3/surface/proof_expressions.ML";
use "program/mktd3/surface/proof_expression_reader.ML";
use "program/mktd3/surface/proof_expression_to_pedestal.ML";

structure SliceW =
struct
  open ProofExpressions
  open ProofExpressionReader
  open ProofExpressionToPedestal
  fun accepted (_, NONE) = true | accepted _ = false
  fun allAccepted src =
    let val text = if String.isPrefix "theory " src then src else "theory MKTD3; " ^ src
        val results = elaborateDeclarations (extractCheckedTheoremsFromString text)
    in not (null results) andalso List.all accepted results end
  val aliases = extractCheckedTheoremsFromString
    ("theory MKTD3; formula Identity = Top -> Top; " ^
     "theorem first : (Identity) = fn (h : Top) => h; " ^
     "theorem second : (Identity) = first; " ^
     "theorem third : Top = second unit;")
  val unsupported = extractCheckedTheoremsFromString
    "theory MKTD3; theorem unknown_symbol : forall (x : Class). mystery(x) = mystery(x) = Lam (x : Class) => refl(mystery(x));"
  val mismatch = elaborateExpectedWith []
    ("wrong_statement", NBG_Predicative, TEq (CUniv, CEmpty), ERefl CUniv)
  val bad : CheckedTheorem = {
    name = "bad", theoryName = "NBGT", theory = NBG_Predicative, formula = TBottom,
    proofTerm = EUnit, proofSize = 1, normalizedSize = 1
  }
  val dependent : CheckedTheorem = {
    name = "dependent", theoryName = "NBGT", theory = NBG_Predicative, formula = TBottom,
    proofTerm = EVar "bad", proofSize = 1, normalizedSize = 1
  }
  val many = String.concat (List.tabulate (30, fn i =>
    "theorem independent" ^ Int.toString i ^ " : Top = unit; "))
  val hygienePrograms = [
    ("heredity with class named Y", ETLam ("Y", ClassSort, ETLam ("Z", ClassSort, EAxHeredity (FVar "Y", FVar "Z")))),
    ("left injection with hypothesis named _f", ELam ("_f", TTop, EInl (EVar "_f", TBottom))),
    ("right injection with hypothesis named _g", ELam ("_g", TTop, EInr (EVar "_g", TBottom))),
    ("injection with class named _Ci", ETLam ("_Ci", ClassSort, EInl (ERefl (FVar "_Ci"), TBottom))),
    ("excluded middle with class named _n", ETLam ("_n", ClassSort, ELEM (TEq (FVar "_n", FVar "_n")))),
    ("heredity with class named _h", ETLam ("_h", ClassSort, ETLam ("Z", ClassSort, EAxHeredity (FVar "_h", FVar "Z")))),
    ("existential introduction with hypothesis named C", ELam ("C", TTop, EPack (CEmpty, EVar "C", TSigma ("x", ClassSort, TTop)))),
    ("implication with class named underscore", ETLam ("_", ClassSort, ELam ("h", TTop, ERefl (FVar "_"))))
  ]
  val results = [
    ("resolved formula aliases and earlier lemmas", List.all accepted (elaborateDeclarations aliases)),
    ("a second theory line is refused (decision mktd3/one-theory)",
      (ignore (extractCheckedTheoremsFromString
         "theory MKTD3; theorem first : Top = unit; theory MKTD3; theorem second : Top = unit;"); false)
      handle ParseError _ => true | TypeError _ => true),
    ("another theory than MKTD3 is refused (decision mktd3/one-theory)",
      (ignore (extractCheckedTheoremsFromString "theory NBGT; theorem first : Top = unit;"); false)
      handle ParseError _ => true | TypeError _ => true),
    ("pedestal checks the declared statement", Option.isSome (#2 mismatch)),
    ("tag-indexed projection and its two specializations",
      allAccepted ("theorem first_at_tag : forall (L:Class). pr1(L) = pr(set1)(L) = Lam (L:Class) => refl(pr1(L)); " ^
                   "theorem second_at_tag : forall (L:Class). pr2(L) = pr(set2)(L) = Lam (L:Class) => refl(pr2(L)); " ^
                   "theorem at_tag : forall (s:Class). forall (L:Class). pr(s)(L) = { a | TaggedElement(a, s) in L } = " ^
                   "Lam (s:Class) => Lam (L:Class) => refl(pr(s)(L));")),
    ("family equality has equal domains and equal values on their intersection",
      allAccepted ("theorem family_eq : forall (F:Class). forall (G:Class). " ^
        "FamEq(F,G) -> ((Dom(F) = Dom(G)) /\\ FamEqOver(F,G,(Dom(F) n Dom(G)))) = Lam (F:Class) => Lam (G:Class) => " ^
        "fn (h:FamEq(F,G)) => unfold(h,((Dom(F) = Dom(G)) /\\ FamEqOver(F,G,(Dom(F) n Dom(G)))));")),
    ("family membership applies at an index in the specified class",
      allAccepted ("theorem family_mem : forall (F:Class). forall (G:Class). forall (A:Class). " ^
        "FamInOver(F,G,A) -> forall (x:Class). (x in A) -> (ValOf(F,x) in ValOf(G,x)) = " ^
        "Lam (F:Class) => Lam (G:Class) => Lam (A:Class) => fn (h:FamInOver(F,G,A)) => " ^
        "unfold(h, forall (x:Class). (x in A) -> (ValOf(F,x) in ValOf(G,x)));")),
    ("class universe supplies preuniverse closure",
      allAccepted ("theorem preuniverse : forall (U:Class). isClassUniverse(U) -> isClassPreuniverse(U) = " ^
        "Lam (U:Class) => fn (h:isClassUniverse(U)) => snd(unfold(h, ((omega in U) /\\ isClassPreuniverse(U))));")),
    ("a nonempty limit ordinal supplies a limit ordinal",
      allAccepted ("theorem limit : forall (A:Class). isNonemptyLimitOrd(A) -> isLimitOrd(A) = " ^
        "Lam (A:Class) => fn (h:isNonemptyLimitOrd(A)) => fst(unfold(h, (isLimitOrd(A) /\\ ((A = 0) -> Bot))));")),
    ("relational image binds its witnesses without capturing parameters",
      allAccepted ("theorem image_def : forall (y:Class). forall (x:Class). " ^
        "Image(y,x) = { z | exists (a:Class). ((a in x) /\\ (ValOf(y,a) = z)) } = " ^
        "Lam (y:Class) => Lam (x:Class) => refl(Image(y,x));")),
    ("specialized extensionality uses the existing pedestal proof",
      elaborateAndCheck ("extensionality", NBG_Predicative, EAxExt (CEmpty, CUniv)) = NONE),
    ("unknown symbols cannot be certified by front-end reflexivity",
      not (List.exists accepted (elaborateDeclarations unsupported))),
    ("failed proofs never become assumptions for later declarations",
      not (List.exists accepted (elaborateDeclarations [bad, dependent]))),
    ("the strict check of MKTD2 refuses a proof through a large type",
      not (#1 (strictVerdict (TTop, DependentSyntax.Let ("T", DependentSyntax.Universe 1, DependentSyntax.Universe 0,
                                                         DependentSyntax.Refl (DependentSyntax.NatLit 0)))))),
    ("newest declaration shadows an older theorem",
      allAccepted ("theorem lemma : Top -> Top = fn (h : Top) => h; " ^
                   "theorem lemma : Top = unit; theorem latest : Top = lemma;")),
    ("unrelated earlier proofs do not cause exponential rechecking", allAccepted many),
    ("ASCII True and False are read back as they are printed (#128)",
      List.all (fn (ty, text) => typeToStrategy StratAscii ty = text andalso #1 (parseFormula (tokenize text)) = ty)
        [(TTop, "True"), (TBottom, "False"), (TArrow (TTop, TBottom), "(True -> False)")]),
    ("valid set-sorted quantifier elaborates with its sethood guard",
      allAccepted "theorem set_refl : forall (x : Set). x = x = Lam (x : Set) => refl(x);")
  ]
  val results = results @ List.map (fn (name, proof) =>
    (name, elaborateAndCheck (name, NBG_Predicative, proof) = NONE)) hygienePrograms
  val _ = List.app (fn (name, ok) => if ok then () else print ("[FAIL] " ^ name ^ "\n")) results
  val passed = List.length (List.filter #2 results)
  val _ = print ("slice_w: " ^ Int.toString passed ^ "/" ^ Int.toString (List.length results) ^ " passed\n")
  val _ = if passed = List.length results then () else raise Fail "NBG pedestal bridge regressions"
end;
