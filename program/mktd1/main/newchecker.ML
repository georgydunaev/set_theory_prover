(**
  program/mktd1/main/newchecker.ML
  Master Entrypoint for Obelisk MKTD1-system / MKTD1-prover (MKTD1-framework, MKTD1-theory).

  Modular Architecture (program/mktd1/kernel/ 00-07, tactics/08, main/09 and 11, site/10):
    - 00_preamble.ML       : Compiler pragmas, color codes, print utilities
    - 01_core_ast.ML       : Core AST expressions, types, de Bruijn operators
    - 02_globvars.ML       : Global variables (GlobVar) & ASCII formula helpers
    - 03_printers.ML       : Pretty printers (dStr, Truth_Expre_dStr, Class_Expre_dStr)
    - 04_subst.ML          : Free variable inspection (isFree), simultaneous substitution (simSubst)
    - 05_rules.ML          : Axioms A01-A13, inference rules, verification passes
    - 06_definitions.ML    : KernelDefinitions opaque conservative definition store
    - 07_theorems.ML       : LCF theorem encapsulation (ThmWithPrf, Thm)
    - 08_tactics.ML        : Backward proof tactics, tacticals, GoalTree engine
    - 09_entries.ML        : Index entry builders and Sortnames
    - 10_pdf_generator.ML  : PDF / LaTeX extraction engine (copyContentBetweenMarkers)
    - 11_meta_and_main.ML  : The constant constV, demo loader, structure NewChecker
    - all.ML               : Monolithic loader compiling all 12 units in order.

**)

val _ = PolyML.use "mktd1/main/all.ML";

structure NewChecker = struct
  val framework = (nameMKTD1 ^ "-framework");
  val system    = (nameMKTD1 ^ "-system");
  val prover    = (nameMKTD1 ^ "-prover");
  val theory    = (nameMKTD1 ^ "-theory");
  val main      = NewChecker.main;
end;
