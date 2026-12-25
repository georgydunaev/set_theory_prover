(* program/hiobtt/site/export_HiObTT.ML: the HiObTT site export: the HiObTT pages (index, outline, entries, one page per record) and HiObTT_library.json, HiObTT.obt.
   Usage: bash tools/export_site.sh --only HiObTT *)

use "shared/html/export_common.ML";
val _ = exportBanner ("Exporting " ^ nameHIOBTT);
use "hiobtt/site/HiObTT_html_generator.ML";
val _ = exportMark (nameHIOBTT ^ " page done");
