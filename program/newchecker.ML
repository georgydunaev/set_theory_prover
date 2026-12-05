(**
  program/newchecker.ML
  Master Entrypoint for Obelisk MKTD1-system / MKTD1-prover (MKTD1-framework, MKTD1-theory).

  Modular Architecture (program/newchecker/):
    - 00_preamble.ML       : Compiler pragmas, color codes, print utilities
    - 01_core_ast.ML       : Core AST expressions, types, de Bruijn operators
    - 02_globvars.ML       : Global variables (GlobVar) & ASCII formula helpers
    - 03_printers.ML       : Pretty printers (dStr, Truth_Expre_dStr, Class_Expre_dStr)
    - 04_subst.ML          : Free variable inspection (isFree), simultaneous substitution (simSubst)
    - 05_rules.ML          : Axioms A01-A13, inference rules, verification passes
    - 06_definitions.ML    : KernelDefinitions opaque conservative definition store
    - 07_theorems.ML       : LCF theorem encapsulation (ThmWithPrf, Thm)
    - 08_tactics.ML        : Backward proof tactics, tacticals, GoalTree engine
    - 09_entries.ML        : Catalog entry builders and Sortnames
    - 10_pdf_generator.ML  : PDF / LaTeX extraction engine (copyContentBetweenMarkers)
    - 11_meta_and_main.ML  : Meta expression helpers, demo loader, structure NewChecker
    - all.ML               : Monolithic loader compiling all 12 units in order.

  The former commented-out blocks (MK + Tarski presentation, Hilbert/Bernays rules,
  ThmWithoutPrf, the PreChar alphabet) are in archive/commented_blocks/ (#8188, option a);
  tests/test_commented_blocks_audit.py checks them there.
**)

val _ = PolyML.use "newchecker/all.ML";

structure NewChecker = struct
  val framework = "MKTD1-framework";
  val system    = "MKTD1-system";
  val prover    = "MKTD1-prover";
  val theory    = "MKTD1-theory";
  val main      = NewChecker.main;
end;
