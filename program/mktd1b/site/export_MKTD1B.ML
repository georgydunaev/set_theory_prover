(* program/mktd1b/site/export_MKTD1B.ML: the MKTD1B site export: the MKTD1B pages (index, outline, entries, one page per record) and MKTD1B_library.json, MKTD1B.obt.
   Usage: bash tools/export_site.sh --only MKTD1B *)

use "shared/html/export_common.ML";
val _ = exportBanner ("Exporting " ^ nameMKTD1B);
use "mktd1b/site/MKTD1B_html_generator.ML";
val _ = exportMark (nameMKTD1B ^ " page done");
