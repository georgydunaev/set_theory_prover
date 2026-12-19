(* program/hott/site/export_HoTT.ML: the HoTT site export: the HoTT pages (index, outline, entries, one page per record) and HoTT_library.json, HoTT.obt.
   Usage: bash tools/export_site.sh --only HoTT *)

use "shared/html/export_common.ML";
val _ = exportBanner ("Exporting " ^ nameHOTT);
use "hott/site/HoTT_html_generator.ML";
val _ = exportMark (nameHOTT ^ " page done");
