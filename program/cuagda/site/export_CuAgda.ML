(* program/cuagda/site/export_CuAgda.ML: the CuAgda site export: the CuAgda pages (index, outline, entries, one page per record) and CuAgda_library.json, CuAgda.obt.
   Usage: bash tools/export_site.sh --only CuAgda *)

use "shared/html/export_common.ML";
val _ = exportBanner ("Exporting " ^ nameCUAGDA);
use "cuagda/site/CuAgda_html_generator.ML";
val _ = exportMark (nameCUAGDA ^ " page done");
