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
structure SliceAM =
struct
  open DependentSyntax DependentEval DependentTypeChecker
  fun read path = let val input = TextIO.openIn path in TextIO.inputAll input before TextIO.closeIn input end
  val source = read "examples/bootstrap/certified_equality.odl" ^ "\n" ^
    read "examples/bootstrap/certified_arithmetic_compiler.odl"
  val extra = "\nval underflow : MachineState = machineStep addInstruction (goodState (nil Nat));\n" ^
    "val oneUnderflow : MachineState = machineStep addInstruction (goodState (cons Nat 2 (nil Nat)));\n" ^
    "val persistent : MachineState = executeInstructions (cons Instruction (push 3) (nil Instruction)) (badState 7);\n" ^
    "val literalRun : MachineState = executeInstructions (compileExpression (leaf Nat 0)) (goodState (nil Nat));\n" ^
    "val errorAppend : Id MachineState (executeInstructions (appendInstructions sampleCode sampleCode) (badState 7)) (executeInstructions sampleCode (executeInstructions sampleCode (badState 7))) = executionAppend sampleCode sampleCode (badState 7);\n"
  val m = ODLModule.loadSource (source ^ extra)
  fun value name = #normal (ODLModule.inspect 2000000 m name)
  fun list [] = Nil TNat | list (x::xs) = Cons (TNat, NatLit x, list xs)
  val expected = InR (TNat, TList TNat, list [9,17,23])
  val instructionTy = TSum (TNat, TNat)
  fun push n = InL (TNat, TNat, NatLit n)
  val add = InR (TNat, TNat, NatLit 0)
  fun code [] = Nil instructionTy | code (x::xs) = Cons (instructionTy, x, code xs)
  val proof = value "sampleCorrectness"
  val checks = [
    ("compiled code is explicit", value "sampleCode" = code [push 2,push 3,push 4,add,add]),
    ("compiler preserves nonempty stack", value "sampleRun" = expected),
    ("generic theorem instance computes", proof = Refl expected),
    ("normal proof independently checked", (check [] proof (Id (TSum (TNat, TList TNat), expected, expected)); true)),
    ("theorem has no opaque constants", null (constsOf (ODLModule.entryType m "compilerCorrect"))),
    ("generic theorem is closed", null (freeVars (ODLModule.entryType m "compilerCorrect"))),
    ("empty stack underflow", value "underflow" = InL (TNat, TList TNat, NatLit 0)),
    ("singleton stack underflow", value "oneUnderflow" = InL (TNat, TList TNat, NatLit 0)),
    ("failure is absorbing", value "persistent" = InL (TNat, TList TNat, NatLit 7)),
    ("literal zero compilation", value "literalRun" = InR (TNat, TList TNat, list [0])),
    ("append law includes errors", value "errorAppend" = Refl (InL (TNat, TList TNat, NatLit 7)))
  ]
  val passed = List.length (List.filter #2 checks)
  val _ = List.app (fn (n, ok) => if ok then () else print ("slice_am FAILED: " ^ n ^ "\n")) checks
  val _ = print ("slice_am: " ^ Int.toString passed ^ "/" ^ Int.toString (List.length checks) ^ " passed\n")
  val _ = if passed = List.length checks then () else raise Fail "certified compiler regressions"
end;
