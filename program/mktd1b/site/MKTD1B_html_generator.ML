(* program/mktd1b/site/MKTD1B_html_generator.ML: the pages and data files of MKTD1B, read from the theory file
   program/obt/mktd1b.obt by obt/site/type_theory_pages.ML. MKTD1B has no pedestal.
   Run through mktd1b/site/export_MKTD1B.ML: bash tools/export_site.sh --only MKTD1B *)

use "shared/libs/000_use_all_libs.ML";
use "shared/html/html_common.ML";
use "shared/html/minimal_system_pages.ML";
use "obt/obt_type_checker.ML";
use "obt/site/type_theory_pages.ML";

local
  (* the sections of the file *)
  fun title block =
    let fun is_in names = List.exists (fn n => n = block) names in
      if is_in ["prop", "Class"] then "Judgements"
      else if is_in ["True", "False", "Implies", "And", "Or", "Not", "Iff"] then "Connectives"
      else if is_in ["All", "Ex"] then "Quantifiers over classes"
      else if is_in ["In", "isSet", "Kappa", "Bounded", "Subclass", "Eq"] then "Membership, sets, comprehension"
      else if is_in ["Description", "Choose", "If", "Let"] then "Binders and conditionals"
      else if is_in ["EmptySet", "Power", "V", "Union", "Inter", "BinUnion", "BinInter", "Singleton", "UPair", "Succ", "Numeral"] then "Classes"
      else if is_in ["isIndClass", "omega"] then "The natural numbers"
      else if is_in ["DOPair"] then "Dunaev pairs"
      else if is_in ["Graph", "Function"] then "Functions"
      else if is_in ["isOrdClass", "ON", "Cardinality", "CardLess"] then "Ordinals and cardinals"
      else if is_in ["isUniverse"] then "Universes"
      else raise Fail ("MKTD1B generator: no title of the block " ^ block)
    end
in
  val _ = TypeTheoryPages.publish_theory
    {system = nameMKTD1B, file = "mktd1b.obt", generator = "set_theory_prover/program/mktd1b/site/MKTD1B_html_generator.ML",
     subtitle = "the class theory of MKTD1A written with Type blocks, an experiment", articles = [], title = title, axioms = [], operations = [],
     about = htP (nameMKTD1B ^ " is an experiment: the class theory of " ^ nameMKTD1A ^ " with proofs as terms and definitions that compute. Each connective, each defined symbol and each axiom is a rule in the block of a symbol. " ^
                  "The " ^ htAA [htAttr "href" (system_file nameMKTD1A "outline.html")] (nameMKTD1A ^ " outline") ^ " has the traditional form, the sequent calculus. " ^
                  "The rules of " ^ nameMKTD1B ^ " are assumptions: the pedestal of " ^ nameMKTD1A ^ " does not check them, and no proof says that both have the same theorems.")}
end;
