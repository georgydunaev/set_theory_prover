(* program/rocq/site/ROCQ_html_generator.ML: the pages and data files of ROCQ, read from the theory file
   program/obt/rocq.obt by obt/site/type_theory_pages.ML. ROCQ has no kernel.
   Run through rocq/site/export_ROCQ.ML: bash tools/export_site.sh --only ROCQ *)

use "shared/libs/000_use_all_libs.ML";
use "shared/html/html_common.ML";
use "shared/html/minimal_system_pages.ML";
use "obt/obt_checker.ML";
use "obt/site/type_theory_pages.ML";

local
  fun title block =
    case block of
        "Level" => "Universe levels"
      | "Max" => "The maximum of two levels"
      | "Sort" => "Sorts"
      | "SortFunctions" => "Functions on sorts"
      | "U" => "Universes"
      | "Lift" => "Cumulativity"
      | "Pi" => "Functions"
      | "False" => "The proposition without proofs"
      | "eq" => "Equality"
      | "ex" => "Existence"
      | "nat" => "Natural numbers"
      | _ => raise Fail ("ROCQ generator: no title of the block " ^ block)
in
  val _ = TypeTheoryPages.publish_theory
    {system = nameROCQ, file = "rocq.obt", generator = "set_theory_prover/program/rocq/site/ROCQ_html_generator.ML",
     subtitle = "the type theory of the proof assistant Rocq", title = title, axiom_block = NONE,
     about = htP (nameROCQ ^ " is the type theory of the proof assistant Rocq (called Coq until 2025): dependent functions, the proposition universe, an infinite sequence of universes of types, and inductive types. It has no kernel here: it is given by its rules. Rocq has one rule scheme for all inductive types; the file has some instances.")}
end;
