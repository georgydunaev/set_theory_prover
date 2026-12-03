(**
  set_theory_prover/program/obelisk_compiler.ML
  Top-Level Verification Compiler for the Obelisk Dependent Language.

  This facade checks a complete ODL module and reports its checked declarations.
  ODLModule is the shared source elaboration path used by the executable runner.
  The facade does not emit code; checked ODL programs can themselves compile
  finite syntax to instruction data and run explicit VMs. Classical library
  postulates and the pure core's computation rules are separate concerns.

  PIPELINE:
    Source Code (SML-like syntax with dependent types)
       |
       v
    DependentLexer  (Token stream)
       |
       v
    DependentParser (AST Declarations)
       |
       v
    DependentTypeChecker (Type checks types depending on values via conversion)
       |
       v
    Compilation Report: Checked Declarations with Certified Dependent Types
    (Static verification only: bytecode is never produced!)
**)

structure ObeliskCompiler =
struct

  open DependentSyntax
  open DependentLexer
  open DependentParser
  open DependentTypeChecker

  datatype CompileReport =
      CompileSuccess of (string * Term) list
    | CompileError of string

  (* Primitive types are AST constructors, not assumed named declarations. *)
  val initialContext : Context = []

  fun compileString (source: string) : CompileReport =
    let
      val m = ODLModule.loadSource source
    in
      CompileSuccess (List.map (fn name => (name, ODLModule.entryType m name))
        (ODLModule.names m))
    end
    handle LexError msg => CompileError ("Lexical Error: " ^ msg)
         | ParseError msg => CompileError ("Parse Error: " ^ msg)
         | TypeError msg => CompileError ("Type Error: " ^ msg)
         | ODLModule.ModuleError msg => CompileError ("Module Error: " ^ msg)
         | DependentEval.EvalFuelExhausted fuel =>
             CompileError ("Resource limit exhausted: " ^ Int.toString fuel)

  (* Pretty-print compilation result *)
  fun reportToString (r: CompileReport) : string =
    case r of
      CompileSuccess decls =>
        let
          val lines = List.map (fn (name, ty) => "  val " ^ name ^ " : " ^ termToString ty) decls
        in
          "======================================================================\n" ^
          "[OBELISK COMPILER: COMPILE-TO-CHECK SUCCESS]\n" ^
          "All declarations strictly type-checked with value-dependent types:\n" ^
          String.concatWith "\n" lines ^ "\n" ^
          "Code Generation: SKIPPED (Pure compile-time verification)\n" ^
          "======================================================================"
        end
    | CompileError err =>
        "======================================================================\n" ^
        "[OBELISK COMPILER: COMPILATION FAILURE]\n" ^
        err ^ "\n" ^
        "======================================================================"

end;
