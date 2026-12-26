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
use "program/mktd3/odl/odl_module.ML";
structure SliceAH =
struct
  open DependentSyntax DependentEval DependentTypeChecker
  val listTy = TList TNat
  val xs = Cons (TNat, NatLit 2, Cons (TNat, NatLit 3, Nil TNat))
  val length = ListRec (TNat, Lam ("xs", listTy, TNat), NatLit 0,
    Lam ("h", TNat, Lam ("t", listTy, Lam ("ih", TNat, Succ (Var "ih")))), xs)
  val motive = Lam ("xs", listTy, Id (listTy, Var "xs", Var "xs"))
  val proof = ListRec (TNat, motive, Refl (Nil TNat),
    Lam ("h", TNat, Lam ("t", listTy, Lam ("ih", Id (listTy, Var "t", Var "t"),
      Refl (Cons (TNat, Var "h", Var "t"))))), xs)
  fun rejects t = (ignore (infer [] t); false) handle TypeError _ => true
  fun read path = let val input = TextIO.openIn path in TextIO.inputAll input before TextIO.closeIn input end
  val ccSource = read "examples/bootstrap/instruction_compiler.odl"
  val cc = ODLModule.loadSource ccSource
  val checker = ODLModule.loadSource (read "examples/bootstrap/propositional_checker.odl")
  fun value m name = #normal (ODLModule.inspect 2000000 m name)
  fun natList [] = Nil TNat | natList (n :: ns) = Cons (TNat, NatLit n, natList ns)
  val invalid = ODLModule.loadSource (ccSource ^ "\nval underflow : State = runCode (cons Nat 2 (nil Nat));\nval badOpcode : State = runCode (cons Nat 9 (nil Nat));\nval propagated : State = runCode (cons Nat 9 (cons Nat 0 (nil Nat)));\n")
  val checks = [
    ("list universe", infer [] listTy = Universe 0),
    ("large carrier stays large", infer [] (TList TClass) = Universe 1),
    ("list of proofs is data", infer [] (TList (Id (TNat, NatLit 0, NatLit 0))) = Universe 0),
    ("nil type", infer [] (Nil TNat) = listTy),
    ("cons type", infer [] xs = listTy),
    ("invalid carrier rejected", rejects (TList (NatLit 0))),
    ("wrong head rejected", rejects (Cons (TNat, TNat, Nil TNat))),
    ("wrong tail rejected", rejects (Cons (TNat, NatLit 0, NatLit 0))),
    ("length computes", normalize [] length = NatLit 2),
    ("length typed", infer [] length = TNat),
    ("dependent Prop recursor typed", (check [] proof (Id (listTy, xs, xs)); true)),
    ("dependent recursor computes", normalize [] proof = Refl xs),
    ("wrong base rejected", rejects (ListRec (TNat, Lam ("xs", listTy, TNat), TNat,
      Lam ("h", TNat, Lam ("t", listTy, Lam ("ih", TNat, Var "ih"))), Nil TNat))),
    ("wrong motive domain rejected", rejects (ListRec (TNat, Lam ("n", TNat, TNat), NatLit 0, Var "step", Nil TNat))),
    ("parser/printer list roundtrip", #1 (DependentParser.parseTerm (DependentLexer.tokenize (termToString xs))) = xs),
    ("constants traversal", constsOf (ListRec (Const "A", Const "P", Const "z", Const "step", Const "xs")) = ["A", "P", "z", "step", "xs"]),
    ("compiler emits explicit instructions", value cc "bytecode" = natList [0,1,1,0,1,1,1,2]),
    ("VM produces singleton result", value cc "compiledStack" = natList [5]),
    ("VM rejects underflow", value invalid "underflow" = Pair (NatLit 0, Nil TNat)),
    ("VM rejects invalid opcode", value invalid "badOpcode" = Pair (NatLit 0, Nil TNat)),
    ("VM failure persists", value invalid "propagated" = Pair (NatLit 0, Nil TNat)),
    ("checker derives identity", value checker "accepted" = NatLit 1),
    ("checker compares requested conclusion", value checker "rejected" = NatLit 0),
    ("checker rejects malformed formula", value checker "malformed" = NatLit 0),
    ("checker rejects invalid MP", value checker "badMP" = NatLit 0)
  ]
  val passed = List.length (List.filter #2 checks)
  val _ = List.app (fn (n, ok) => if ok then () else print ("slice_ah FAILED: " ^ n ^ "\n")) checks
  val _ = print ("slice_ah: " ^ Int.toString passed ^ "/" ^ Int.toString (List.length checks) ^ " passed\n")
  val _ = if passed = List.length checks then () else raise Fail "list/bootstrap regressions"
end;
