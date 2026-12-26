use "program/shared/libs/unicodedefs.ML"; use "program/shared/libs/system_names.ML";
use "program/mktd3/pedestal/dependent_syntax.ML";
use "program/mktd3/pedestal/dependent_substitution.ML";
use "program/mktd3/pedestal/dependent_reduction.ML";
use "program/mktd3/pedestal/dependent_definitions.ML";
use "program/mktd3/pedestal/dependent_eval.ML";
use "program/mktd3/pedestal/dependent_typechecker.ML";
use "program/mktd3/odl/dependent_lexer.ML";
use "program/mktd3/odl/dependent_parser.ML";
(* Small types in MKTD3 (#8228, FACTBOOK 6a): SmallType n is modelled by the n-th Tarski universe
   U_n, a set. Nat, Prop and propositions are small; small types are closed under the type
   formers; a small type is accepted where a large sort is expected, never the other way. *)
structure SliceAO =
struct
  open DependentSyntax DependentEval DependentTypeChecker
  val S0 = SmallUniverse 0
  val ctx = [("A", S0), ("B", Universe 0)]
  fun accepts (t, ty) = (check ctx t ty; true) handle TypeError _ => false
  fun rejects (t, ty) = not (accepts (t, ty))
  fun inferRejects t = (ignore (infer ctx t); false) handle TypeError _ => true
  fun arrow (a, b) = Pi ("_", a, b)
  val polyId = Lam ("X", Universe 0, Lam ("x", Var "X", Var "x"))
  val smallId = Lam ("X", S0, Lam ("x", Var "X", Var "x"))

  val sortPi = Pi ("x", TSet, TProp)
  fun readOdl t = DependentParser.parseTerm (DependentLexer.tokenize (termToString t))

  val checks = [
    ("SmallType 0 : SmallType 1", conv [] (infer ctx S0) (SmallUniverse 1)),
    ("Nat : SmallType 0", accepts (TNat, S0)),
    ("Prop : SmallType 0", accepts (TProp, S0)),
    ("Nat -> Nat : SmallType 0", accepts (arrow (TNat, TNat), S0)),
    ("W over Nat : SmallType 0", accepts (TW (TNat, Lam ("n", TNat, TNat)), S0)),
    ("List A : SmallType 0 for A : SmallType 0", accepts (TList (Var "A"), S0)),
    ("Sum A Nat : SmallType 0", accepts (TSum (Var "A", TNat), S0)),
    ("Pi (X : SmallType 0) X : SmallType 1", accepts (Pi ("X", S0, Var "X"), SmallUniverse 1)),
    ("Nat : SmallType 3 (U_0 is a subset of U_3)", accepts (TNat, SmallUniverse 3)),
    ("small A where a large sort is expected", accepts (Var "A", Universe 0)),
    ("large polymorphic identity applied to small A", conv [] (infer ctx (App (polyId, Var "A"))) (arrow (Var "A", Var "A"))),
    ("printer writes the small word", termToString (SmallUniverse 2) = smallTypeWord ^ " 2"),
    ("the sort of sets and the predicate Set print apart (#8431)", termToString TSet <> termToString (Const "isSet")),
    ("ODL reads the printed sort of sets", readOdl sortPi = (sortPi, [DependentLexer.EOF])),
    ("ODL reads Set as a name, not as the sort", #1 (readOdl (App (Const "isSet", Var "x"))) = App (Var "isSet", Var "x")),
    ("SmallType 0 is not of type SmallType 0", rejects (S0, S0)),
    ("Pi (X : SmallType 0) X is not in SmallType 0", rejects (Pi ("X", S0, Var "X"), S0)),
    ("Set is not small", rejects (TSet, SmallUniverse 5)),
    ("Class is not small", rejects (TClass, SmallUniverse 5)),
    ("Class -> Prop is not small", rejects (arrow (TClass, TProp), SmallUniverse 5)),
    ("LargeType 0 is not small", rejects (Universe 0, SmallUniverse 5)),
    ("a variable of a large sort is not small", rejects (Var "B", SmallUniverse 5)),
    ("List B is not small for B : LargeType 0", rejects (TList (Var "B"), SmallUniverse 5)),
    ("no reverse subsumption: large B passed for a small type", inferRejects (App (smallId, Var "B"))),
    ("negative small level rejected", inferRejects (SmallUniverse ~1))
  ]
  val passed = List.length (List.filter #2 checks)
  val _ = List.app (fn (n, ok) => if ok then () else print ("slice_ao FAILED: " ^ n ^ "\n")) checks
  val _ = print ("slice_ao: " ^ Int.toString passed ^ "/" ^ Int.toString (List.length checks) ^ " passed\n")
  val _ = if passed = List.length checks then () else raise Fail "small-type regression"
end;
