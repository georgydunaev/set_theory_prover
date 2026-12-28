use "program/shared/libs/unicodedefs.ML"; use "program/shared/libs/system_names.ML";
use "program/mktd3/pedestal/dependent_syntax.ML";
use "program/mktd3/pedestal/dependent_substitution.ML";
use "program/mktd3/pedestal/dependent_reduction.ML";
use "program/mktd3/pedestal/dependent_definitions.ML";
use "program/mktd3/pedestal/dependent_eval.ML";
use "program/mktd3/pedestal/dependent_typechecker.ML";
use "program/mktd3/odl/dependent_lexer.ML";
use "program/mktd3/odl/dependent_parser.ML";
use "program/shared/libs/display_name.ML"; use "program/mktd3/theories/theory_reader.ML";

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
    ("nested comments accepted", DependentLexer.tokenize "(* outer (* inner *) outer *) 2" = [DependentLexer.NAT_LIT 2, DependentLexer.EOF]),
    ("a literal beyond 63 bits is read and computed with", DependentLexer.tokenize "9223372036854775808" = [DependentLexer.NAT_LIT 9223372036854775808, DependentLexer.EOF]
       andalso eval [] (Succ (NatLit 9223372036854775807)) = NatLit 9223372036854775808
       andalso (case iotaStep (NatRec (Var "P", Var "b", Var "s", NatLit 9223372036854775808)) of
                  SOME (App (App (_, k), _)) => k = NatLit 9223372036854775807 | _ => false)),
    ("a theory file may hold a literal beyond 63 bits", eval [] (TheoryReader.readTerm "(succ 9223372036854775807)") = NatLit 9223372036854775808),
    ("the level of a universe is not bounded", DependentTypeChecker.infer [] (Universe 9223372036854775807) = Universe 9223372036854775808)
  ]
  val passed = List.length (List.filter #2 checks)
  val _ = List.app (fn (n, ok) => if ok then () else print ("slice_ad FAILED: " ^ n ^ "\n")) checks
  val _ = print ("slice_ad: " ^ Int.toString passed ^ "/" ^ Int.toString (List.length checks) ^ " passed\n")
  val _ = if passed = List.length checks then () else raise Fail "computation regressions"
end;
