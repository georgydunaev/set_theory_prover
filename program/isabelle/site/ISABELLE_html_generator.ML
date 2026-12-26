(* program/isabelle/site/ISABELLE_html_generator.ML: the pages and data files of ISABELLE, read from the theory file
   program/obt/isabelle.obt by obt/site/type_theory_pages.ML. ISABELLE has no pedestal.
   Run through isabelle/site/export_ISABELLE.ML: bash tools/export_site.sh --only ISABELLE *)

use "shared/libs/000_use_all_libs.ML";
use "shared/html/html_common.ML";
use "shared/html/minimal_system_pages.ML";
use "obt/obt_type_checker.ML";
use "obt/site/type_theory_pages.ML";

local
  (* [WHY] In Isabelle the rules of HOL are axioms of a theory over Pure, so they are axioms here too. *)
  val axioms =
    [("Axioms of HOL: equality and implication", ["refl", "subst", "ext", "the_eq_trivial", "impI", "mp", "True_or_False", "eq_reflection"]),
     ("Axioms of HOL: sets", ["mem_Collect_eq", "Collect_mem_eq"]),
     ("Axiom of HOL: choice", ["someI"]),
     ("Axioms of HOL: infinity", ["Suc_Rep_inject", "Suc_Rep_not_Zero_Rep"]),
     ("The axiom of the type definition of nat", ["typedef_nat"])]
  fun title block =
    case List.find (fn (_, names) => List.exists (fn name => name = block) names) axioms of
        SOME (t, _) => t
      | NONE =>
    case block of
        "Sort" => "Pure: sorts"
      | "Typ" => "Pure: types"
      | "fun" => "Pure: functions"
      | "prop" => "Pure: propositions"
      | "Pure_imp" => "Pure: implication"
      | "Pure_all" => "Pure: for all"
      | "Pure_eq" => "Pure: equality"
      | "bool" => "HOL: formulas"
      | "Trueprop" => "HOL: formulas"
      | "implies" => "HOL: implication and equality"
      | "eq" => "HOL: implication and equality"
      | "The" => "HOL: description and choice"
      | "Eps" => "HOL: description and choice"
      | "set" => "HOL: sets"
      | "ind" => "HOL: individuals"
      | "nat" => "HOL: natural numbers"
      | _ => raise Fail ("ISABELLE generator: no title of the block " ^ block)
in
  val _ = TypeTheoryPages.publish_theory
    {system = nameISABELLE, file = "isabelle.obt", generator = "set_theory_prover/program/isabelle/site/ISABELLE_html_generator.ML",
     subtitle = "the logic of the proof assistant Isabelle", articles = ["syntax", "rules", "model"], title = title,
     axioms = List.concat (List.map #2 axioms), operations = [],
     about = htP (nameISABELLE ^ " is the logic of the proof assistant Isabelle: the framework Pure, which is intuitionistic higher-order logic with implication, universal quantification and equality, and in it the object logic HOL, classical higher-order logic, given by types, constants and axioms. It has no pedestal here: it is given by its rules. Of the type classes the file has only the class of the types of HOL, and of the type definitions only that of the natural numbers.")}
end;
