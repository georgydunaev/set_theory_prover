(* program/antt/site/export_AnTT.ML: the AnTT site export: the AnTT pages (index, outline, entries, one page per record) and AnTT_library.json, AnTT.obt.
   Usage: bash tools/export_site.sh --only AnTT *)

use "shared/html/export_common.ML";
val _ = exportBanner ("Exporting " ^ nameANTT);
use "antt/site/AnTT_html_generator.ML";
val _ = exportMark (nameANTT ^ " page done");
