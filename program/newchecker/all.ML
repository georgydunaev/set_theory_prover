(**
  program/newchecker/all.ML
  Master Loader for modular newchecker components.
**)

val _ = PolyML.use "newchecker/00_preamble.ML";
val _ = PolyML.use "newchecker/01_core_ast.ML";
val _ = PolyML.use "newchecker/02_globvars.ML";
val _ = PolyML.use "newchecker/03_printers.ML";
val _ = PolyML.use "newchecker/04_subst.ML";
val _ = PolyML.use "newchecker/05_rules.ML";
val _ = PolyML.use "newchecker/06_definitions.ML";
val _ = PolyML.use "newchecker/07_theorems.ML";
val _ = PolyML.use "newchecker/08_tactics.ML";
val _ = PolyML.use "newchecker/09_entries.ML";
val _ = PolyML.use "newchecker/10_pdf_generator.ML";
val _ = PolyML.use "newchecker/11_meta_and_main.ML";
