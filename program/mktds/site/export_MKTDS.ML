(* program/mktds/site/export_MKTDS.ML: the MKTDS site export: the MKTDS pages (index, outline, entries, one page per record) and MKTDS_library.json.
   Usage: bash tools/export_site.sh --only MKTDS *)

use "shared/html/export_common.ML";
val _ = exportBanner ("Exporting " ^ nameMKTDS);
use "mktds/site/MKTDS_html_generator.ML";
val _ = exportMark (nameMKTDS ^ " page done");
