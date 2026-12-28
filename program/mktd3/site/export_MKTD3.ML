(* ========================================================================= *)
(* set_theory_prover/program/mktd3/site/export_MKTD3.ML: the MKTD3 site export: the pages under MKTD3/ and the data files MKTD3_library.json, *)
(* MKTD3.obt and MKTD3.mktd3. Stage 2 of decision mktd3/two-stages: it prints the theory file MKTD3.obt that stage 1,                       *)
(* tools/mktd3_library_to_obt.py --theories --write, has written in the folder OBELISK_STAGE_DIR.                                       *)
(* All exports with the report certificate, and both stages: bash tools/export_site.sh --only MKTD3                                       *)
(* ========================================================================= *)

use "shared/html/export_common.ML";
val _ = exportBanner ("Exporting " ^ nameMKTD3 ^ " (from its theory file)");
use "shared/libs/000_use_all_libs.ML";
use "shared/html/html_common.ML";
use "shared/html/minimal_system_pages.ML";
use "obt/obt_type_checker.ML";
use "obt/site/mktd3_pages.ML";
val _ = MKTD3Pages.publish (valOf (OS.Process.getEnv "OBELISK_STAGE_DIR"));
val _ = exportMark (nameMKTD3 ^ " pages done");
