(* program/rocq/site/export_ROCQ.ML: the ROCQ site export: the ROCQ pages (index, outline, entries, one page per record) and ROCQ_library.json, ROCQ_outline.txt.
   Usage: bash tools/export_site.sh --only ROCQ *)

use "shared/html/export_common.ML";
val _ = exportBanner ("Exporting " ^ nameROCQ);
use "rocq/site/ROCQ_html_generator.ML";
val _ = exportMark (nameROCQ ^ " page done");
