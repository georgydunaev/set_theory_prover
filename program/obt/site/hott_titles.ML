(* program/obt/site/hott_titles.ML: the headings of the sections of program/obt/hott.obt, on the pages of HoTT and of DIHoTT, whose
   file uses it. NONE: no block of that file. *)

fun hott_title block =
  case block of
      "Level" => SOME "Universe levels"
    | "U" => SOME "Universes"
    | "Pi" => SOME "Functions"
    | "Sigma" => SOME "Pairs"
    | "Sum" => SOME "Sums"
    | "Empty" => SOME "The empty type"
    | "Unit" => SOME "The type with one element"
    | "Nat" => SOME "Natural numbers"
    | "Id" => SOME "Paths"
    | "univalence" => SOME "The univalence axiom"
    | _ => NONE;
