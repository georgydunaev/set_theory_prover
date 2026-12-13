(* program/site/export_NBGT.ML: the NBGT site export, the page NBGT/index.html.
   Usage: bash tools/export_site.sh --only NBGT *)

use "site/export_common.ML";
val _ = exportBanner ("Exporting " ^ nameNBGT ^ " (one page)");
use "site/NBGT_html_generator.ML";
val _ = exportMark (nameNBGT ^ " page done");
