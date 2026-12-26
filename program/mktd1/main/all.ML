(**
  program/mktd1/main/all.ML
  Loads MKTD1: the pedestal (mktd1/pedestal/), the tactics, the index entries and the library, in this order.
**)

val _ = PolyML.use "mktd1/pedestal/00_preamble.ML";
val _ = PolyML.use "mktd1/pedestal/01_core_ast.ML";
val _ = PolyML.use "mktd1/pedestal/02_globvars.ML";
val _ = PolyML.use "mktd1/pedestal/03_printers.ML";
val _ = PolyML.use "mktd1/pedestal/04_subst.ML";
val _ = PolyML.use "mktd1/pedestal/05_rules.ML";
val _ = PolyML.use "mktd1/pedestal/06_definitions.ML";
val _ = PolyML.use "mktd1/pedestal/07_theorems.ML";
val _ = PolyML.use "mktd1/tactics/08_tactics.ML";
val _ = PolyML.use "mktd1/main/09_entries.ML";
val _ = PolyML.use "mktd1/site/10_pdf_generator.ML";
val _ = PolyML.use "mktd1/main/11_meta_and_main.ML";
