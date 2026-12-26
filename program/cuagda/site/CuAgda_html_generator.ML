(* program/cuagda/site/CuAgda_html_generator.ML: the pages and data files of CuAgda, read from the theory file
   program/obt/cuagda.obt by obt/site/type_theory_pages.ML. CuAgda has no pedestal here.
   Run through cuagda/site/export_CuAgda.ML: bash tools/export_site.sh --only CuAgda *)

use "shared/libs/000_use_all_libs.ML";
use "shared/html/html_common.ML";
use "shared/html/minimal_system_pages.ML";
use "obt/obt_type_checker.ML";
use "obt/site/type_theory_pages.ML";

local
  fun title block =
    case block of
        "Level" => "Universe levels"
      | "Set" => "Universes"
      | "I" => "The interval"
      | "IsOne" => "Partial elements"
      | "Sub" => "Partial elements"
      | "Sub_map" => "Partial elements"
      | "split" => "Systems"
      | "ends" => "Systems"
      | "sides" => "Systems"
      | "end_types" => "Systems"
      | "ConstOn" => "Transport"
      | "transport_line" => "Transport"
      | "transp" => "Transport"
      | "hcomp" => "Composition"
      | "Pi" => "Functions"
      | "Sigma" => "Pairs"
      | "PathP" => "Paths"
      | "in_ends" => "Paths"
      | "Path" => "Paths"
      | "Glue" => "Glue types"
      | "ua_line" => "Glue types"
      | "Nat" => "Natural numbers"
      | "Sum" => "Sums"
      | "S1" => "The circle"
      | "ind_S1" => "The circle"
      | _ => raise Fail ("CuAgda generator: no title of the block " ^ block)
in
  val _ = TypeTheoryPages.publish_theory
    {system = nameCUAGDA, file = "cuagda.obt", generator = "set_theory_prover/program/cuagda/site/CuAgda_html_generator.ML",
     subtitle = "cubical type theory of Cubical Agda", articles = ["rules"], title = title, axioms = [],
     operations = ["Sub_map", "split", "ends", "sides", "end_types", "in_ends", "transport_line", "transp", "hcomp", "ua_line", "ind_S1"],
     about = htP (nameCUAGDA ^ " is the cubical type theory of Cubical Agda, the cubical mode of the proof assistant Agda. The rules are written after the paper " ^
                  htAA [htAttr "href" "https://staff.math.su.se/anders.mortberg/papers/cubicalagda2.pdf"] "Cubical Agda: A Dependently Typed Programming Language with Univalence and Higher Inductive Types" ^
                  " by A. Vezzosi, A. M&ouml;rtberg and A. Abel. A path is a function on an interval with minimum, maximum and reversal. Function extensionality is a theorem, and a path between equivalent types comes from Glue types, so there is no axiom. This is a part of the theory, not the program Agda, and its authors did not check it; the article on the rules says what is left out. It has no pedestal here: it is given by its rules.")}
end;
