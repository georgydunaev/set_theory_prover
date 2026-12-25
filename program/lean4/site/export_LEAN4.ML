(* program/lean4/site/export_LEAN4.ML: the LEAN4 site export: the LEAN4 pages (index, outline, entries, one page per record) and LEAN4_library.json, LEAN4.obt.
   Usage: bash tools/export_site.sh --only LEAN4 *)

use "shared/html/export_common.ML";
val _ = exportBanner ("Exporting " ^ nameLEAN4);
use "lean4/site/LEAN4_html_generator.ML";
val _ = exportMark (nameLEAN4 ^ " page done");
