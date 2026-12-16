(* program/base/site/export_BASE.ML: the BASE site export: the BASE pages (index, outline, entries, one page per record) and BASE_library.json, BASE_outline.txt.
   Usage: bash tools/export_site.sh --only BASE *)

use "shared/html/export_common.ML";
val _ = exportBanner ("Exporting " ^ nameBASE ^ ")");
use "base/site/BASE_html_generator.ML";
val _ = exportMark (nameBASE ^ " page done");
