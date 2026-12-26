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
use "program/mktd3/odl/obelisk_compiler.ML";
structure SliceAN =
struct
  open DependentSyntax ObeliskCompiler
  fun accepted src = case compileString src of CompileSuccess _ => true | _ => false
  fun rejected src = not (accepted src)
  fun reported src name = case compileString src of
      CompileSuccess entries => #2 (valOf (List.find (fn (n,_) => n = name) entries))
    | CompileError msg => raise Fail msg
  val source = "type A = Nat; val zero : A = 0; val proof : Id Nat zero 0 = refl 0;"
  val m = ODLModule.loadSource source
  val checks = [
    ("transparent source definitions", accepted source),
    ("same checked type as executable loader", reported source "proof" = ODLModule.entryType m "proof"),
    ("Class alias reports Type1", reported "type Large = Class;" "Large" = Universe 1),
    ("universe alias reports successor", reported "type U = LargeType 1;" "U" = Universe 2),
    ("dependent pair annotation retained", accepted "val p : Sigma (n : Nat) * Id Nat n 0 = pair 0 (refl 0); val q : Id Nat (fst p) 0 = snd p;"),
    ("duplicate declaration fails", rejected "val n : Nat = 0; val n : Nat = 1;"),
    ("forward reference fails", rejected "val n : Nat = m; val m : Nat = 0;"),
    ("recursion fails", rejected "fun f (n : Nat) : Nat = f n;"),
    ("bad type alias fails", rejected "type Bad = 0;"),
    ("wrong universe fails", rejected "val Bad : LargeType 0 = Class;"),
    ("false equality fails", rejected "val bad : Id Nat 0 1 = refl 0;"),
    ("unsupported lexical input fails", rejected "val n : Nat = 0; @"),
    ("unterminated comment fails", rejected "val n : Nat = 0; (*"),
    ("failed syntax returns report", rejected "val n : Nat = ;")
  ]
  val passed = List.length (List.filter #2 checks)
  val _ = List.app (fn (n,ok) => if ok then () else print ("slice_an FAILED: " ^ n ^ "\n")) checks
  val _ = print ("slice_an: " ^ Int.toString passed ^ "/" ^ Int.toString (List.length checks) ^ " passed\n")
  val _ = if passed = List.length checks then () else raise Fail "ODL facade regressions"
end;
