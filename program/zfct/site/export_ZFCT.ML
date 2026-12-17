(* program/zfct/site/export_ZFCT.ML: the ZFCT site export: the ZFCT pages (index, outline, entries, one page per record) and ZFCT_library.json, ZFCT_outline.txt.
   Usage: bash tools/export_site.sh --only ZFCT *)

use "shared/html/export_common.ML";
val _ = exportBanner ("Exporting " ^ nameZFCT);
use "zfct/site/ZFCT_html_generator.ML";
val _ = exportMark (nameZFCT ^ " page done");
