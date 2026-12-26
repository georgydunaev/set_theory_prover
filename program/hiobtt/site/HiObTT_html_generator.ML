(* program/hiobtt/site/HiObTT_html_generator.ML: the pages and data files of HiObTT, read from the theory file
   program/obt/hiobtt.obt by obt/site/type_theory_pages.ML. HiObTT has no pedestal here.
   Run through hiobtt/site/export_HiObTT.ML: bash tools/export_site.sh --only HiObTT *)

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
      | "Id" => "Equality"
      | "Rel" => "Equality of types"
      | "trr" => "Equality of types"
      | "liftr" => "Equality of types"
      | "trl" => "Equality of types"
      | "liftl" => "Equality of types"
      | "Cube" => "Cubes"
      | "ap_type" => "Functions preserve equality"
      | "ap" => "Functions preserve equality"
      | "ap_Id" => "Squares"
      | "Square" => "Squares"
      | "sym" => "Squares"
      | "Sigma" => "Pairs"
      | "ap_type2" => "Families in two variables"
      | "Family" => "Families in two variables"
      | "Sigma_eq" => "Families of pairs"
      | "Pi" => "Functions"
      | "Pi_eq" => "Families of functions"
      | "isContr" => "One-to-one correspondences"
      | "OneToOne" => "One-to-one correspondences"
      | "glue" => "One-to-one correspondences"
      | "Nat" => "Natural numbers"
      | _ => raise Fail ("HiObTT generator: no title of the block " ^ block)
in
  val _ = TypeTheoryPages.publish_theory
    {system = nameHIOBTT, file = "hiobtt.obt", generator = "set_theory_prover/program/hiobtt/site/HiObTT_html_generator.ML",
     subtitle = "higher observational type theory", articles = ["rules"], title = title, axioms = [],
     operations = ["Rel", "trr", "liftr", "trl", "liftl", "ap_type", "ap", "ap_Id", "sym", "ap_type2", "Sigma_eq", "Pi_eq", "glue"],
     about = htP (nameHIOBTT ^ " is higher observational type theory, by T. Altenkirch, A. Kaposi and M. Shulman: the type of the equalities of a and b computes by the form of their type, without an interval. The theory is work in progress; the rules are written after the " ^
                  htAA [htAttr "href" "https://narya.readthedocs.io/en/latest/hott.html"] "documentation of Narya" ^ " and " ^
                  htAA [htAttr "href" "https://math.nmsu.edu/asl-2025/slides/asl-mike-2025.pdf"] "slides of Shulman" ^
                  ". An equality of types is a one-to-one correspondence, so univalence is no axiom; path induction is a theorem. This is a part of the theory, and its authors did not check it; the article on the rules says what is left out. It has no pedestal here: it is given by its rules.")}
end;
