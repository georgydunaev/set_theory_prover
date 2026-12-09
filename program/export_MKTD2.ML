(* ========================================================================= *)
(* set_theory_prover/program/export_MKTD2.ML: the MKTD2 site export.         *)
(* Pages under MKTD2/; data files MKTD2_library.json, MKTD2_outline.txt.     *)
(* Usage: cd set_theory_prover/program && poly -q --maxheap 1500 --use export_MKTD2.ML *)
(* All three exports with the report certificate: bash tools/export_site.sh  *)
(* ========================================================================= *)

use "export_common.ML";
val _ = exportBanner ("Exporting " ^ nameMKTD2 ^ " (dependent-type kernel, pages)");
use "MKTD2_html_generator.ML";
val _ = exportMark (nameMKTD2 ^ " pages done");
