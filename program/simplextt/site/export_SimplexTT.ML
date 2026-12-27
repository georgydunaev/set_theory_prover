(* program/simplextt/site/export_SimplexTT.ML: the SimplexTT site export: the SimplexTT pages (index, outline, entries, one page per record) and SimplexTT_library.json, SimplexTT.obt.
   Usage: bash tools/export_site.sh --only SimplexTT *)

use "shared/html/export_common.ML";
val _ = exportBanner ("Exporting " ^ nameSIMPLEXTT);
use "simplextt/site/SimplexTT_html_generator.ML";
val _ = exportMark (nameSIMPLEXTT ^ " page done");
