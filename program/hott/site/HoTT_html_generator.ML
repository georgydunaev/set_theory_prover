(* program/hott/site/HoTT_html_generator.ML: the pages and data files of HoTT, read from the theory file
   program/obt/hott.obt by obt/site/type_theory_pages.ML. HoTT has no kernel.
   Run through hott/site/export_HoTT.ML: bash tools/export_site.sh --only HoTT *)

use "shared/libs/000_use_all_libs.ML";
use "shared/html/html_common.ML";
use "shared/html/minimal_system_pages.ML";
use "obt/obt_type_checker.ML";
use "obt/site/type_theory_pages.ML";

local
  fun title block =
    case block of
        "Level" => "Universe levels"
      | "U" => "Universes"
      | "Lift" => "Cumulativity"
      | "Pi" => "Functions"
      | "Sigma" => "Pairs"
      | "Sum" => "Sums"
      | "Empty" => "The empty type"
      | "Unit" => "The type with one element"
      | "Nat" => "Natural numbers"
      | "Id" => "Paths"
      | "univalence" => "The univalence axiom"
      | _ => raise Fail ("HoTT generator: no title of the block " ^ block)
in
  val _ = TypeTheoryPages.publish_theory
    {system = nameHOTT, file = "hott.obt", generator = "set_theory_prover/program/hott/site/HoTT_html_generator.ML",
     subtitle = "homotopy type theory", articles = ["rules"], title = title, axioms = ["univalence"], operations = [],
     about = htP (nameHOTT ^ " is the type theory of the book Homotopy Type Theory: Univalent Foundations of Mathematics (2013), with the rules of its appendix and the univalence axiom: equivalent types are equal. The appendix also has function extensionality as an axiom; here it is the theorem funext, proved from univalence. Higher inductive types are not included. It has no kernel here: it is given by its rules.")}
end;
