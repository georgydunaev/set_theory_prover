(**
  program/newchecker.ML
  Master Entrypoint for Obelisk MKTD1-system / MKTD1-prover (MKTD1-framework, MKTD1-theory).

  Modular Architecture (program/newchecker/):
    - 00_preamble.ML       : Compiler pragmas, color codes, print utilities (lines 1..162)
    - 01_core_ast.ML       : Core AST expressions, types, de Bruijn operators (lines 163..2530)
    - 02_globvars.ML       : Global variables (GlobVar) & ASCII formula helpers (lines 2531..3226)
    - 03_printers.ML       : Pretty printers (dStr, Truth_Expre_dStr, Class_Expre_dStr) (lines 3227..6383)
    - 04_subst.ML          : Free variable inspection (isFree), simultaneous substitution (simSubst) (lines 6384..8343)
    - 05_rules.ML          : Axioms A01-A13, inference rules, verification passes (lines 8344..9649)
    - 06_definitions.ML    : KernelDefinitions opaque conservative definition store (lines 9650..10276)
    - 07_theorems.ML       : LCF theorem encapsulation (ThmWithPrf, Thm) (lines 10277..11226)
    - 08_tactics.ML        : Backward proof tactics, tacticals, GoalTree engine (lines 11227..12465)
    - 09_entries.ML        : Catalog entry builders and Sortnames (lines 12466..13938)
    - 10_pdf_generator.ML  : PDF / LaTeX extraction engine (copyContentBetweenMarkers) (lines 13939..13966)
    - 11_meta_and_main.ML  : Meta expression helpers, demo loader, structure NewChecker (lines 13967..14033)
    - all.ML               : Monolithic loader compiling all 12 units in order.

  Historical Invariant & Preserved Commented Block References:
    - Category A: MK + Tarski Mathematical Foundation (program/newchecker/09_entries.ML):
        "Complete Presentation of underlying theory of Class-Theoretic Foundations"
        "Morse-Kelley class theory + Tarski's axiom"
        "super global choice"
    - Category B: Hilbert Calculus Transition (program/newchecker/05_rules.ML):
        "Bernay's rule 1"
        "Bernay's rule 2"
        "A1 (Gamma:Ctx)"
    - Category C: Performance Optimization ThmWithoutPrf (program/newchecker/07_theorems.ML):
        "structure ThmWithoutPrf"
        "TODO! WIP, UNCOMMENT"
**)

val _ = PolyML.use "newchecker/all.ML";

structure NewChecker = struct
  val framework = "MKTD1-framework";
  val system    = "MKTD1-system";
  val prover    = "MKTD1-prover";
  val theory    = "MKTD1-theory";
  val main      = NewChecker.main;
end;
