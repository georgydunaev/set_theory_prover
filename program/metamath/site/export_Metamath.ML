(* program/metamath/site/export_Metamath.ML: the Metamath site export: the Metamath pages (index, outline, entries, one page per record) and Metamath_library.json, Metamath.obt.
   Usage: bash tools/export_site.sh --only Metamath *)

use "shared/html/export_common.ML";
val _ = exportBanner ("Exporting " ^ nameMETAMATH);
use "metamath/site/Metamath_html_generator.ML";
val _ = exportMark (nameMETAMATH ^ " page done");
