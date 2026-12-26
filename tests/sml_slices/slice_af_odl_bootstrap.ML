use "program/shared/libs/unicodedefs.ML"; use "program/shared/libs/system_names.ML";
use "program/mktd3/pedestal/dependent_syntax.ML";
use "program/mktd3/pedestal/dependent_substitution.ML";
use "program/mktd3/pedestal/dependent_reduction.ML";
use "program/mktd3/pedestal/dependent_definitions.ML";
use "program/mktd3/pedestal/dependent_eval.ML";
use "program/mktd3/pedestal/dependent_typechecker.ML";
use "program/mktd3/odl/dependent_lexer.ML";
use "program/mktd3/odl/dependent_parser.ML";
use "program/mktd3/odl/dependent_computation.ML";
use "program/mktd3/odl/odl_module.ML";
structure SliceAF =
struct
  open DependentSyntax
  val input = TextIO.openIn "examples/bootstrap/arithmetic_compiler.odl"
  val source = TextIO.inputAll input before TextIO.closeIn input
  val m = ODLModule.loadSource source
  fun reject s = (ignore (ODLModule.loadSource s); false)
    handle ODLModule.ModuleError _ => true | DependentTypeChecker.TypeError _ => true
  fun agrees expr n =
    let val extra = "\nval actual : Nat = run (compile (" ^ expr ^ "));\n" ^
          "val expected : Nat = interpret (" ^ expr ^ ");\n" ^
          "val agreement : Id Nat actual expected = refl " ^ IntInf.toString n ^ ";\n"
        val loaded = ODLModule.loadSource (source ^ extra)
    in ODLModule.run loaded "actual" = NatLit n andalso ODLModule.run loaded "expected" = NatLit n end
  val checks = [
    ("compiler is ODL and produces five", ODLModule.run m "compiled" = NatLit 5),
    ("independent source interpreter", ODLModule.run m "interpreted" = NatLit 5),
    ("zero", agrees "ezero" 0),
    ("successor", agrees "esucc ezero" 1),
    ("nested addition", agrees "eadd (esucc ezero) (eadd (esucc ezero) (esucc ezero))" 3),
    ("empty operands", agrees "eadd ezero ezero" 0),
    ("duplicate declaration rejected", reject "val x : Nat = 0; val x : Nat = 1;"),
    ("forward reference rejected", reject "val x : Nat = y; val y : Nat = 0;"),
    ("recursion rejected", reject "fun f (x : Nat) : Nat = f x;"),
    ("false equality rejected", reject "val bad : Id Nat 0 1 = refl 0;"),
    ("non-type alias rejected", reject "type Bad = 0;"),
    ("transparent type and value aliases", ODLModule.run (ODLModule.loadSource "type N = Nat; val x : N = 2; val y : Id N x 2 = refl x;") "x" = NatLit 2),
    ("local shadowing preserved", ODLModule.run (ODLModule.loadSource "val x : Nat = 9; val y : Nat = (fn (x : Nat) => x) 2;") "y" = NatLit 2)
  ]
  val passed = List.length (List.filter #2 checks)
  val _ = List.app (fn (n, ok) => if ok then () else print ("slice_af FAILED: " ^ n ^ "\n")) checks
  val _ = print ("slice_af: " ^ Int.toString passed ^ "/" ^ Int.toString (List.length checks) ^ " passed\n")
  val _ = if passed = List.length checks then () else raise Fail "bootstrap regressions"
end;
