(* program/antt/site/AnTT_html_generator.ML: the pages and data files of AnTT, read from the theory file
   program/obt/antt.obt by obt/site/type_theory_pages.ML. AnTT has no pedestal here.
   Run through antt/site/export_AnTT.ML: bash tools/export_site.sh --only AnTT *)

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
      | "I" => "The interval"
      | "Cof" => "Cofibrations"
      | "Holds" => "Proofs of cofibrations"
      | "Sub" => "Extents"
      | "Sub_map" => "Extents"
      | "split" => "Systems"
      | "ends" => "Systems"
      | "in_ends" => "Systems"
      | "coe" => "Coercion"
      | "hcom" => "Composition"
      | "Pi" => "Functions"
      | "Sigma" => "Pairs"
      | "Path" => "Paths"
      | "V" => "V types"
      | "Nat" => "Natural numbers"
      | "Circle" => "The circle"
      | "ind_Circle" => "The circle"
      | _ => raise Fail ("AnTT generator: no title of the block " ^ block)
in
  val _ = TypeTheoryPages.publish_theory
    {system = nameANTT, file = "antt.obt", generator = "set_theory_prover/program/antt/site/AnTT_html_generator.ML",
     subtitle = "cubical type theory", articles = ["rules"], title = title, axioms = [],
     operations = ["Sub_map", "split", "ends", "in_ends", "coe", "hcom", "ind_Circle"],
     about = htP (nameANTT ^ " is the type theory of the proof assistant AnTT by Anthropic, a predicative Cartesian cubical type theory. The rules are written after its description in the " ^
                  htAA [htAttr "href" "https://github.com/anthropics/rattle/blob/main/antt/docs/kernel/theory.md"] "repository of AnTT" ^
                  ". A path is a function on an interval. Function extensionality is a theorem, and a path between equivalent types comes from the type V, so there is no axiom. This is a part of the theory, not the program AnTT, and Anthropic did not check it; the article on the rules says what is left out. It has no pedestal here: it is given by its rules.")}
end;
