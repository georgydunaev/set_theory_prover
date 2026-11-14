(**
  set_theory_prover/program/obelisk_compiler.ML
  Top-Level Verification Compiler for the Obelisk Dependent Language.

  ARCHITECTURAL PRINCIPLE:
    - The semantics of this dependent type theory is NOT computational.
    - We develop a verification compiler, which strictly checks proofs and types.
    - Bytecode is NEVER produced. There is no bytecode VM or runtime code generator.
    - Technically dependent type theory may be computational if without the choice axiom,
      but classical set theory (NBG / MK) fundamentally requires the Axiom of Choice
      (Global Choice) and full classical logic.
    - Proof terms serve strictly as compile-time derivation witnesses.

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

  (* Initial Standard Context: Predefined types and constructors *)
  val initialContext : Context = [
    ("Nat", Universe 0),
    ("Set", Universe 0),
    ("Class", Universe 1),
    ("Prop", Universe 0)
  ]

  (* Compile a source code string *)
  fun compileString (source: string) : CompileReport =
    let
      val tokens = tokenize source
      val decls = parseProgram tokens
      fun checkAll [] ctx acc = CompileSuccess (rev acc)
        | checkAll (d :: ds) ctx acc =
            let
              val newCtx = checkDecl ctx d
              val declInfo =
                case d of
                  ValDecl (name, ty, _) => (name, ty)
                | FunDecl (name, params, retTy, _) =>
                    (name, List.foldr (fn ((p, pty), acc) => Pi (p, pty, acc)) retTy params)
                | TypeDecl (name, params, _) =>
                    (name, List.foldr (fn ((p, pty), acc) => Pi (p, pty, acc)) (Universe 0) params)
            in
              checkAll ds newCtx (declInfo :: acc)
            end
    in
      checkAll decls initialContext []
    end
    handle ParseError msg => CompileError ("Parse Error: " ^ msg)
         | TypeError msg => CompileError ("Type Error: " ^ msg)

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
