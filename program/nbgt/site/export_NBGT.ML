(* program/nbgt/site/export_NBGT.ML: the NBGT site export: the NBGT pages (index, outline, entries, one page per record) and NBGT_library.json, NBGT_outline.txt.
   Usage: bash tools/export_site.sh --only NBGT *)

use "shared/html/export_common.ML";
val _ = exportBanner ("Exporting " ^ nameNBGT ^ ")");
use "nbgt/site/NBGT_html_generator.ML";
val _ = exportMark (nameNBGT ^ " page done");
