(* program/dihott/site/DIHoTT_html_generator.ML: the pages and data files of DIHoTT, read from the theory file
   program/obt/dihott.obt, with the file hott.obt that it uses, by obt/site/type_theory_pages.ML. DIHoTT has no pedestal.
   Run through dihott/site/export_DIHoTT.ML: bash tools/export_site.sh --only DIHoTT *)

use "shared/libs/000_use_all_libs.ML";
use "shared/html/html_common.ML";
use "shared/html/minimal_system_pages.ML";
use "obt/obt_type_checker.ML";
use "obt/site/type_theory_pages.ML";
use "obt/site/hott_titles.ML";

local
  val order = ["leq_isProp", "leq_refl", "leq_trans", "leq_antisym", "leq_first", "leq_last", "ends_differ", "leq_total"]
  fun title block =
    case hott_title block of
        SOME t => t
      | NONE =>
          if block = "I" orelse block = "Leq" then "The directed interval"
          else if List.exists (fn a => a = block) order then "The order of the interval"
          else if block = "nat_discrete" then "The natural numbers are discrete"
          else raise Fail ("DIHoTT generator: no title of the block " ^ block)
  fun paper address name = htAA [htAttr "href" address] name
in
  val _ = TypeTheoryPages.publish_theory
    {system = nameDIHOTT, file = "dihott.obt", generator = "set_theory_prover/program/dihott/site/DIHoTT_html_generator.ML",
     subtitle = "simplicial homotopy type theory, a directed type theory", articles = ["rules"], title = title,
     axioms = ["univalence", "nat_discrete"] @ order, operations = [],
     about = htP (nameDIHOTT ^ " is simplicial homotopy type theory, a directed type theory: " ^ nameHOTT ^
                  " with an interval that has a first and a last point. A path can be reversed; an arrow, a function on the interval, need not be. The theory is by E. Riehl and M. Shulman, " ^
                  paper "https://arxiv.org/abs/1705.07442" "A type theory for synthetic infinity-categories" ^
                  "; the rules follow Definition 2.1 of D. Gratzer, J. Weinberger and U. Buchholtz, " ^
                  paper "https://arxiv.org/abs/2407.09146" "Directed univalence in simplicial homotopy type theory" ^
                  ". This is a part of the theory, without modalities and without directed univalence, and its authors did not check it. It has no pedestal here: it is given by its rules.") ^
             htP ("Excluded middle contradicts these rules; the proof is the theorem " ^
                  htAA [htAttr "href" (nameDIHOTT ^ "/theorems/no_excluded_middle.html")] (htCode "no_excluded_middle") ^
                  ". The entries begin with those of " ^ nameHOTT ^ ", which the file uses.")}
end;
