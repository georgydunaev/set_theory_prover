(**
  program/mktd1/main/all.ML
  Loads MKTD1: the kernel (mktd1/kernel/), the tactics, the index entries and the library, in this order.
**)

val _ = PolyML.use "mktd1/kernel/00_preamble.ML";
val _ = PolyML.use "mktd1/kernel/01_core_ast.ML";
val _ = PolyML.use "mktd1/kernel/02_globvars.ML";
val _ = PolyML.use "mktd1/kernel/03_printers.ML";
val _ = PolyML.use "mktd1/kernel/04_subst.ML";
val _ = PolyML.use "mktd1/kernel/05_rules.ML";
val _ = PolyML.use "mktd1/kernel/06_definitions.ML";
val _ = PolyML.use "mktd1/kernel/07_theorems.ML";
val _ = PolyML.use "mktd1/tactics/08_tactics.ML";
val _ = PolyML.use "mktd1/main/09_entries.ML";
val _ = PolyML.use "mktd1/site/10_pdf_generator.ML";
val _ = PolyML.use "mktd1/main/11_meta_and_main.ML";
