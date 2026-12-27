(* program/simplextt/site/SimplexTT_html_generator.ML: the pages and data files of SimplexTT, read from the theory file
   program/obt/simplextt.obt, with the files that it uses, by obt/site/type_theory_pages.ML. SimplexTT has no pedestal.
   Run through simplextt/site/export_SimplexTT.ML: bash tools/export_site.sh --only SimplexTT *)

use "shared/libs/000_use_all_libs.ML";
use "shared/html/html_common.ML";
use "shared/html/minimal_system_pages.ML";
use "obt/obt_type_checker.ML";
use "obt/site/type_theory_pages.ML";

local
  fun title block =
    case block of
        "Pi" => "Functions"
      | "Bool" => "Truth values"
      | "Id" => "Equality"
      | "Nat" => "Natural numbers"
      | "Unit" => "The type with one element"
      | "Empty" => "The empty type"
      | "Mono" => "Monotone maps"
      | "Inhabited" => "Monotone maps"
      | "Collapsed" => "Monotone maps"
      | "y" => "The simplexes"
      | "act" => "The simplexes"
      | "point" => "The point"
      | "point_rec" => "The point"
      | _ => raise Fail ("SimplexTT generator: no title of the block " ^ block)
in
  val _ = TypeTheoryPages.publish_theory
    {system = nameSIMPLEXTT, file = "simplextt.obt", generator = "set_theory_prover/program/simplextt/site/SimplexTT_html_generator.ML",
     subtitle = "the type theory of the simplexes, a directed type theory", articles = ["rules"], title = title,
     axioms = [], operations = ["act", "point", "point_rec"],
     about = htP (nameSIMPLEXTT ^ " is a directed type theory with a type for the simplex of every dimension. An arrow of a type is a function from the interval, the simplex with two corners, and a triangle is a function from the simplex with three. A program of this project, the theory factory, wrote its rules from the category of simplexes, whose laws are proved in the file. There is no axiom. Theorems with names that begin with " ^
                  htCode "holds_" ^ " say that the rules of the simplexes hold in the model, the simplicial sets.") ^
             htP ("It is not " ^ nameDIHOTT ^ ": types are read as simplicial sets, not spaces, and there is no univalence. That the rules of functions, equality and numbers hold in this model is argued on paper; the article on the rules says what is proved and what is not. It has no pedestal here: it is given by its rules.")}
end;
