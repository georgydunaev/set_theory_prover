(* ========================================================================= *)
(* export_theory_db.ML                                                       *)
(* Dedicated SML Theory Database Exporter Utility                            *)
(* Exports structured theory database JSON records for both Variant 1        *)
(* (theory_db_raw.json) and Variant 2 (nbg_library.json) directly from SML   *)
(* ASTs without requiring Python or manual edits.                            *)
(* Fulfills User Directives #15 (coexistence of variants) and #17 (pure SML) *)
(* Usage: cd set_theory_prover/program && poly -q --use export_theory_db.ML  *)
(* ========================================================================= *)

val _ = print "\n[STP EXPORT] ================================================================\n";
val _ = print "[STP EXPORT] Stage 1: Exporting Variant 1 (MKTD1 1st-Order) Theory Database...\n";
val _ = print "[STP EXPORT] ================================================================\n";
use "html_generator.ML";

val _ = print "\n[STP EXPORT] ================================================================\n";
val _ = print "[STP EXPORT] Stage 2: Exporting Variant 2 (MKTD2 Higher-Order) Library Database...\n";
val _ = print "[STP EXPORT] ================================================================\n";
use "nbg_html_generator.ML";

val _ = print "\n[STP EXPORT] ================================================================\n";
val _ = print "[STP EXPORT] SML Theory Database Export Completed Successfully.\n";
val _ = print "[STP EXPORT] Generated: data/theory_db_raw.json & data/nbg_library.json\n";
val _ = print "[STP EXPORT] ================================================================\n\n";
