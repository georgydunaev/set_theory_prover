(* program/lean/site/LEAN_html_generator.ML: the pages and data files of LEAN, read from the theory file
   program/obt/lean.obt by obt/site/type_theory_pages.ML. LEAN has no kernel.
   Run through lean/site/export_LEAN.ML: bash tools/export_site.sh --only LEAN *)

use "shared/libs/000_use_all_libs.ML";
use "shared/html/html_common.ML";
use "shared/html/minimal_system_pages.ML";
use "obt/obt_type_checker.ML";
use "obt/site/type_theory_pages.ML";

local
  fun title block =
    case block of
        "Level" => "Universe levels"
      | "Sort" => "Universes"
      | "Pi" => "Functions"
      | "False" => "The proposition without proofs"
      | "Eq" => "Equality"
      | "proof_irrel" => "Proof irrelevance"
      | "Exists" => "Existence"
      | "Nonempty" => "Nonempty types"
      | "Nat" => "Natural numbers"
      | "Quot" => "Quotients"
      | "propext" => "Axioms" | "Quot_sound" => "Axioms" | "choice" => "Axioms"
      | _ => raise Fail ("LEAN generator: no title of the block " ^ block)
in
  val _ = TypeTheoryPages.publish_theory
    {system = nameLEAN, file = "lean.obt", generator = "set_theory_prover/program/lean/site/LEAN_html_generator.ML",
     subtitle = "the type theory of the proof assistant Lean 4", articles = ["syntax", "rules", "model"], title = title, axioms = ["propext", "Quot_sound", "choice"], operations = [],
     about = htP (nameLEAN ^ " is the type theory of the proof assistant Lean 4: dependent functions, the universe of propositions, an infinite sequence of universes of types, inductive types, quotients and three axioms. It has no kernel here: it is given by its rules. Lean has one rule scheme for all inductive types; the file has some instances.")}
end;
