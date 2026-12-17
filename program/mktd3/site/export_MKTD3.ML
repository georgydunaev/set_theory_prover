(* ========================================================================= *)
(* set_theory_prover/program/mktd3/site/export_MKTD3.ML: the MKTD3 site export.         *)
(* Pages under MKTD3/; data files MKTD3_library.*, MKTD3_outline.txt.        *)
(* Usage: cd set_theory_prover/program && poly -q --maxheap 1500 --use mktd3/site/export_MKTD3.ML *)
(* All exports with the report certificate: bash tools/export_site.sh        *)
(* ========================================================================= *)

use "shared/html/export_common.ML";
val _ = exportBanner ("Exporting " ^ nameMKTD3 ^ " (dependent-type kernel, pages)");
use "mktd3/site/MKTD3_html_generator.ML";
val _ = exportMark (nameMKTD3 ^ " pages done");
