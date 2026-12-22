use "program/shared/libs/unicodedefs.ML"; use "program/shared/libs/system_names.ML";
use "program/mktd3/kernel/dependent_syntax.ML";
use "program/mktd3/kernel/dependent_substitution.ML";
use "program/mktd3/kernel/dependent_reduction.ML";
use "program/mktd3/kernel/dependent_definitions.ML";
use "program/mktd3/kernel/dependent_eval.ML";
use "program/mktd3/kernel/dependent_typechecker.ML";
use "program/mktd3/odl/dependent_lexer.ML";
use "program/mktd3/odl/dependent_parser.ML";

structure SliceAD =
struct
  open DependentSyntax DependentEval
  val motive = Lam ("n", TNat, TNat)
  val increment = Lam ("n", TNat, Lam ("acc", TNat, Succ (Var "acc")))
  fun add n = NatRec (motive, NatLit 3, increment, n)
  fun rejects f = (f (); false) handle DependentTypeChecker.TypeError _ => true
  fun lexReject s = (ignore (DependentLexer.tokenize s); false)
    handle DependentLexer.LexError _ => true
  val input = TextIO.openIn "examples/natural_numbers_theorems.odl"
  val source = TextIO.inputAll input
  val _ = TextIO.closeIn input
  val decls = DependentParser.parseProgram (DependentLexer.tokenize source)
  val _ = List.foldl (fn (d, ctx) => DependentTypeChecker.checkDecl ctx d) [] decls
  val result = List.find (fn ValDecl (n, _, _) => n = "two_plus_three" | _ => false) decls
  val checks = [
    ("successor numeral conversion", conv [] (Succ (NatLit 1)) (NatLit 2)),
    ("literal recursion", eval [] (add (NatLit 2)) = NatLit 5),
    ("constructor recursion", eval [] (add (Succ (Succ (NatLit 0)))) = NatLit 5),
    ("zero recursion", eval [] (add (NatLit 0)) = NatLit 3),
    ("open recursion remains neutral", case eval [] (add (Var "n")) of NatRec _ => true | _ => false),
    ("computed equality checks", (DependentTypeChecker.check [] (Refl (NatLit 5)) (Id (TNat, add (NatLit 2), NatLit 5)); true)),
    ("wrong computed equality rejected", rejects (fn () => DependentTypeChecker.check [] (Refl (NatLit 4)) (Id (TNat, add (NatLit 2), NatLit 4)))),
    ("large literal consumes fuel", (ignore (evalFuel 50 [] (add (NatLit 10000))); false) handle EvalFuelExhausted _ => true),
    ("negative raw literal rejected", rejects (fn () => ignore (DependentTypeChecker.infer [] (NatLit (~1))))),
    ("ODL declarations all check", List.length decls = 9),
    ("ODL program executes", case result of SOME (ValDecl (_, _, body)) => eval [] body = NatLit 5 | _ => false),
    ("illegal character rejected", lexReject "val x : Nat = -1;"),
    ("truncated comment rejected", lexReject "val x : Nat = 0; (*"),
    ("nested comments accepted", DependentLexer.tokenize "(* outer (* inner *) outer *) 2" = [DependentLexer.INT_LIT 2, DependentLexer.EOF]),
    ("oversized numeral rejected", lexReject "9999999999999999999999999999999999999999999999"),
    ("successor overflow stays symbolic", case Int.maxInt of NONE => true | SOME n => eval [] (Succ (NatLit n)) = Succ (NatLit n))
  ]
  val passed = List.length (List.filter #2 checks)
  val _ = List.app (fn (n, ok) => if ok then () else print ("slice_ad FAILED: " ^ n ^ "\n")) checks
  val _ = print ("slice_ad: " ^ Int.toString passed ^ "/" ^ Int.toString (List.length checks) ^ " passed\n")
  val _ = if passed = List.length checks then () else raise Fail "computation regressions"
end;
