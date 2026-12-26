(* ========================================================================= *)
(* set_theory_prover/program/mktd2/site/export_MKTD2.ML: the MKTD2 site export.         *)
(* Pages under MKTD2/; data files MKTD2_library.json, MKTD2.mktd2,    *)
(* MKTD2_outline.txt.                                                       *)
(* Usage: cd set_theory_prover/program && poly -q --maxheap 1500 --use mktd2/site/export_MKTD2.ML *)
(* All exports with the report certificate: bash tools/export_site.sh        *)
(* ========================================================================= *)

use "shared/html/export_common.ML";
val _ = exportBanner ("Exporting " ^ nameMKTD2 ^ " (dependent-type pedestal, pages)");
use "mktd2/site/MKTD2_html_generator.ML";
val _ = exportMark (nameMKTD2 ^ " pages done");
