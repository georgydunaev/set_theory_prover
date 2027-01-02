(* program/obt/site/lean_pages.ML: what the pages of LEAN3 and LEAN4 share. Their generators
   (lean3/site/LEAN3_html_generator.ML, lean4/site/LEAN4_html_generator.ML) call publish_lean. *)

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
      | "And" => "Conjunction"
      | "Or" => "Disjunction"
      | "Subtype" => "Subtypes" | "Subtype_val" => "Subtypes" | "Subtype_property" => "Subtypes"
      | "Unit" => "The type with one element"
      | "Prod" => "Pairs" | "Prod_rec" => "Pairs"
      | "Below" => "Accessibility" | "Acc" => "Accessibility" | "Acc_below" => "Accessibility" | "Acc_rec" => "Accessibility"
      | "propext" => "Axioms" | "Quot_sound" => "Axioms" | "choice" => "Axioms"
      | _ => raise Fail ("LEAN3 and LEAN4 generator: no title of the block " ^ block)
in
  (* version: "3" or "4"; differences: html, what tells the system apart from the other one *)
  fun publish_lean {system, version, subtitle, differences} =
    TypeTheoryPages.publish_theory
      {system = system, file = "lean" ^ version ^ ".obt",
       generator = "set_theory_prover/program/lean" ^ version ^ "/site/" ^ system ^ "_html_generator.ML",
       subtitle = subtitle, articles = ["syntax", "rules", "model"], title = title,
       axioms = ["propext", "Quot_sound", "choice"], operations = ["choice"],
       about = htP (system ^ " is the type theory of the proof assistant Lean " ^ version ^ ": dependent functions, the universe of propositions, an infinite sequence of universes of types, inductive types, quotients and three axioms. " ^ differences ^ " It has no pedestal here: it is given by its rules. Lean has one rule scheme for all inductive types; the file has some instances.")}
end;
