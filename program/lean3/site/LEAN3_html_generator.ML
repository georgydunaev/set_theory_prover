(* program/lean3/site/LEAN3_html_generator.ML: the pages and data files of LEAN3, read from the theory file
   program/obt/lean3.obt by obt/site/type_theory_pages.ML. LEAN3 has no pedestal.
   Run through lean3/site/export_LEAN3.ML: bash tools/export_site.sh --only LEAN3 *)

use "shared/libs/000_use_all_libs.ML";
use "shared/html/html_common.ML";
use "shared/html/minimal_system_pages.ML";
use "obt/obt_type_checker.ML";
use "obt/site/type_theory_pages.ML";
use "obt/site/lean_pages.ML";

val _ = publish_lean
  {system = nameLEAN3, version = "3", subtitle = "the type theory of the proof assistant Lean 3",
   differences = "Pairs are taken apart by their recursor only, recursion along an accessible relation computes, and a quotient of a proposition is a proposition."};
