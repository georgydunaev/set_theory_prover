(* program/shott/site/export_SHoTT.ML: the SHoTT site export: the SHoTT pages (index, outline, entries, one page per record) and SHoTT_library.json, SHoTT.obt.
   Usage: bash tools/export_site.sh --only SHoTT *)

use "shared/html/export_common.ML";
val _ = exportBanner ("Exporting " ^ nameSHOTT);
use "shott/site/SHoTT_html_generator.ML";
val _ = exportMark (nameSHOTT ^ " page done");
