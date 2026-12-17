(* program/lean/site/export_LEAN.ML: the LEAN site export: the LEAN pages (index, outline, entries, one page per record) and LEAN_library.json, LEAN_outline.txt.
   Usage: bash tools/export_site.sh --only LEAN *)

use "shared/html/export_common.ML";
val _ = exportBanner ("Exporting " ^ nameLEAN);
use "lean/site/LEAN_html_generator.ML";
val _ = exportMark (nameLEAN ^ " page done");
