use "program/shared/libs/unicodedefs.ML"; use "program/shared/libs/system_names.ML";
use "program/mktd3/pedestal/dependent_syntax.ML";
use "program/mktd3/pedestal/dependent_substitution.ML";
use "program/mktd3/pedestal/dependent_reduction.ML";
use "program/mktd3/pedestal/dependent_definitions.ML";
use "program/mktd3/pedestal/dependent_eval.ML";
use "program/mktd3/pedestal/dependent_typechecker.ML";
use "program/mktd3/odl/dependent_computation.ML";
use "program/mktd3/odl/dependent_lexer.ML";
use "program/mktd3/odl/dependent_parser.ML";
structure SliceAI =
struct
  open DependentSyntax DependentEval DependentTypeChecker
  val st = TSum (TNat, TList TNat)
  val tt = TTree TNat
  val tree = Branch (TNat, Leaf (TNat, NatLit 2), Leaf (TNat, NatLit 3))
  val sumP = Lam ("s", st, TNat)
  val left = Lam ("n", TNat, Succ (Var "n"))
  val right = Lam ("xs", TList TNat, NatLit 0)
  fun sumRec v = SumRec (TNat, TList TNat, sumP, left, right, v)
  val size = TreeRec (TNat, Lam ("t", tt, TNat), Lam ("x", TNat, NatLit 1),
    Lam ("l", tt, Lam ("r", tt, Lam ("il", TNat, Lam ("ir", TNat, Succ (Var "il"))))), tree)
  val treeP = Lam ("t", tt, Id (tt, Var "t", Var "t"))
  val treeProof = TreeRec (TNat, treeP,
    Lam ("x", TNat, Refl (Leaf (TNat, Var "x"))),
    Lam ("l", tt, Lam ("r", tt, Lam ("il", Id (tt, Var "l", Var "l"),
      Lam ("ir", Id (tt, Var "r", Var "r"), Refl (Branch (TNat, Var "l", Var "r")))))), tree)
  val sumProof = SumRec (TNat, TList TNat, Lam ("s", st, Id (st, Var "s", Var "s")),
    Lam ("x", TNat, Refl (InL (TNat, TList TNat, Var "x"))),
    Lam ("x", TList TNat, Refl (InR (TNat, TList TNat, Var "x"))),
    InL (TNat, TList TNat, NatLit 2))
  fun rejects t = (ignore (infer [] t); false) handle TypeError _ => true
  fun roundtrip t = #1 (DependentParser.parseTerm (DependentLexer.tokenize (termToString t))) = t
  val checks = [
    ("sum universe", infer [] st = Universe 0),
    ("sum maximum universe", infer [] (TSum (TNat, TClass)) = Universe 1),
    ("tree universe", infer [] (TTree TClass) = Universe 1),
    ("proof labels stay data", infer [] (TTree (Id (TNat, NatLit 0, NatLit 0))) = Universe 0),
    ("sum rejects term carrier", rejects (TSum (TNat, NatLit 0))),
    ("tree rejects term carrier", rejects (TTree (NatLit 0))),
    ("left injection checked", infer [] (InL (TNat, TList TNat, NatLit 2)) = st),
    ("right injection checked", infer [] (InR (TNat, TList TNat, Nil TNat)) = st),
    ("wrong injection payload", rejects (InR (TNat, TList TNat, NatLit 2))),
    ("tree typed", infer [] tree = tt),
    ("wrong leaf payload", rejects (Leaf (TNat, Nil TNat))),
    ("wrong branch child", rejects (Branch (TNat, NatLit 2, Leaf (TNat, NatLit 3)))),
    ("sum left beta", normalize [] (sumRec (InL (TNat, TList TNat, NatLit 2))) = NatLit 3),
    ("sum right beta", normalize [] (sumRec (InR (TNat, TList TNat, Nil TNat))) = NatLit 0),
    ("sum recursion typed", infer [] (sumRec (InL (TNat, TList TNat, NatLit 2))) = TNat),
    ("tree recursion typed", infer [] size = TNat),
    ("tree recursion computes", normalize [] size = NatLit 2),
    ("tree weak evaluation agrees", eval [] size = normalize [] size),
    ("dependent tree induction typed", (check [] treeProof (Id (tt, tree, tree)); true)),
    ("dependent tree induction computes", normalize [] treeProof = Refl tree),
    ("dependent sum elimination typed", (check [] sumProof (Id (st, InL (TNat, TList TNat, NatLit 2), InL (TNat, TList TNat, NatLit 2))); true)),
    ("dependent sum elimination computes", normalize [] sumProof = Refl (InL (TNat, TList TNat, NatLit 2))),
    ("wrong sum motive", rejects (SumRec (TNat, TList TNat, Lam ("n", TNat, TNat), left, right, InL (TNat, TList TNat, NatLit 0)))),
    ("wrong sum branch", rejects (SumRec (TNat, TList TNat, sumP, right, right, InL (TNat, TList TNat, NatLit 0)))),
    ("wrong tree motive", rejects (TreeRec (TNat, Lam ("n", TNat, TNat), left, right, tree))),
    ("wrong tree branch", rejects (TreeRec (TNat, Lam ("t", tt, TNat), left, right, tree))),
    ("tree parser printer", roundtrip tree),
    ("recursor parser printer", roundtrip treeProof andalso roundtrip sumProof),
    ("tree inspection", #kind (DependentComputation.inspect 20000 [] tree) = DependentComputation.TreeForm),
    ("sum inspection", #kind (DependentComputation.inspect 20000 [] (InL (TNat, TNat, NatLit 2))) = DependentComputation.SumForm),
    ("traversal constants", constsOf (TreeRec (Const "A", Const "P", Const "L", Const "B", Const "T")) = ["A","P","L","B","T"]),
    ("substitution traversal", subst "x" (NatLit 7) (InL (TNat, TNat, Var "x")) = InL (TNat, TNat, NatLit 7)),
    ("open tree stays neutral", #kind (DependentComputation.inspect 20000 [("t", tt)] (Branch (TNat, Var "t", Leaf (TNat, NatLit 0)))) = DependentComputation.Neutral)
  ]
  val passed = List.length (List.filter #2 checks)
  val _ = List.app (fn (n, ok) => if ok then () else print ("slice_ai FAILED: " ^ n ^ "\n")) checks
  val _ = print ("slice_ai: " ^ Int.toString passed ^ "/" ^ Int.toString (List.length checks) ^ " passed\n")
  val _ = if passed = List.length checks then () else raise Fail "sum/tree regressions"
end;
