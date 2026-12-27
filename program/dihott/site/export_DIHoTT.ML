(* program/dihott/site/export_DIHoTT.ML: the DIHoTT site export: the DIHoTT pages (index, outline, entries, one page per record) and DIHoTT_library.json, DIHoTT.obt.
   Usage: bash tools/export_site.sh --only DIHoTT *)

use "shared/html/export_common.ML";
val _ = exportBanner ("Exporting " ^ nameDIHOTT);
use "dihott/site/DIHoTT_html_generator.ML";
val _ = exportMark (nameDIHOTT ^ " page done");
