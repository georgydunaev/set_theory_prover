(* program/lean3/site/export_LEAN3.ML: the LEAN3 site export: the LEAN3 pages (index, outline, entries, one page per record) and LEAN3_library.json, LEAN3.obt.
   Usage: bash tools/export_site.sh --only LEAN3 *)

use "shared/html/export_common.ML";
val _ = exportBanner ("Exporting " ^ nameLEAN3);
use "lean3/site/LEAN3_html_generator.ML";
val _ = exportMark (nameLEAN3 ^ " page done");
