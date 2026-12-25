(* program/isabelle/site/export_ISABELLE.ML: the ISABELLE site export: the ISABELLE pages (index, outline, entries, one page per record) and ISABELLE_library.json, ISABELLE.obt.
   Usage: bash tools/export_site.sh --only ISABELLE *)

use "shared/html/export_common.ML";
val _ = exportBanner ("Exporting " ^ nameISABELLE);
use "isabelle/site/ISABELLE_html_generator.ML";
val _ = exportMark (nameISABELLE ^ " page done");
