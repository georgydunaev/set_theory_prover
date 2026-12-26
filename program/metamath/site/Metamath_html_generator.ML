(* program/metamath/site/Metamath_html_generator.ML: the pages and data files of Metamath, read from the theory file
   program/obt/metamath.obt by obt/site/type_theory_pages.ML. Metamath has no pedestal here.
   Run through metamath/site/export_Metamath.ML: bash tools/export_site.sh --only Metamath *)

use "shared/libs/000_use_all_libs.ML";
use "shared/html/html_common.ML";
use "shared/html/minimal_system_pages.ML";
use "obt/obt_type_checker.ML";
use "obt/site/type_theory_pages.ML";

local
  (* the constructors of expressions, which are axioms of set.mm about syntax; each has a rule d_NAME for disjoint variables *)
  val constructors = ["wn", "wi", "wb", "wa", "wo", "wal", "wex", "cv", "cab", "wceq", "wcel", "wsb"]
  val constructor_rules = List.concat (List.map (fn c => [c, "d_" ^ c]) constructors)

  val propositional = ["ax_1", "ax_2", "ax_3"]
  val connectives = ["df_bi", "df_an", "df_or", "df_ex"]
  val predicate = ["ax_4", "ax_5", "ax_6", "ax_7", "ax_8", "ax_9", "ax_10", "ax_11", "ax_12", "ax_13"]
  val classes = ["df_sb", "df_clab", "df_cleq", "df_clel"]
  val sets = ["ax_ext", "ax_rep", "ax_sep", "ax_nul", "ax_pow", "ax_pr", "ax_un", "ax_reg", "ax_inf", "ax_ac"]

  fun title block =
    let fun is_in names = List.exists (fn n => n = block) names in
      if is_in ["typecode", "Expr", "Setvar", "Exprs"] then "Expressions"
      else if is_in ["Disjoint", "Apart", "Distinct"] then "Disjoint variables"
      else if is_in ["Proof", "dummy"] then "Proofs"
      else if is_in constructor_rules then "Formulas and classes"
      else if is_in ["ax_mp", "ax_gen"] then "Rules of inference"
      else if is_in propositional then "Propositional calculus"
      else if is_in connectives then "Definitions of the connectives"
      else if is_in predicate then "Predicate calculus"
      else if is_in classes then "Substitution and classes"
      else if is_in sets then "Set theory"
      else raise Fail ("Metamath generator: no title of the block " ^ block)
    end
in
  val _ = TypeTheoryPages.publish_theory
    {system = nameMETAMATH, file = "metamath.obt", generator = "set_theory_prover/program/metamath/site/Metamath_html_generator.ML",
     subtitle = "the language Metamath with the axioms of set.mm", articles = ["syntax", "rules", "model"], title = title,
     axioms = propositional @ connectives @ predicate @ classes @ sets, operations = "dummy" :: constructor_rules,
     about = htP (nameMETAMATH ^ " is the language of N. Megill for proofs of any formal system. It has one rule, substitution under conditions on disjoint variables, and knows no logic. Logic and set theory are the axioms of its database " ^
                  htAA [htAttr "href" "https://us.metamath.org/mpeuni/mmset.html"] "set.mm" ^
                  "; a part of them is given here, under the names they have there. Nothing binds a variable. The article on the rules compares the two and says what is left out. The authors of Metamath did not check it. It has no pedestal here: it is given by its rules.")}
end;
