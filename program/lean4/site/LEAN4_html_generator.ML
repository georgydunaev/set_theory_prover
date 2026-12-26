(* program/lean4/site/LEAN4_html_generator.ML: the pages and data files of LEAN4, read from the theory file
   program/obt/lean4.obt by obt/site/type_theory_pages.ML. LEAN4 has no pedestal.
   Run through lean4/site/export_LEAN4.ML: bash tools/export_site.sh --only LEAN4 *)

use "shared/libs/000_use_all_libs.ML";
use "shared/html/html_common.ML";
use "shared/html/minimal_system_pages.ML";
use "obt/obt_type_checker.ML";
use "obt/site/type_theory_pages.ML";
use "obt/site/lean_pages.ML";

val _ = publish_lean
  {system = nameLEAN4, version = "4", subtitle = "the type theory of the proof assistant Lean 4",
   differences = "The rules are those of its version 4.38: a pair is made of its projections by computing, accessibility is eliminated only into propositions, and a quotient is never a proposition."};
