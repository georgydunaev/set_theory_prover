(* program/base/base_files.ML: the theorems of BASE by the file that proves them, in the order of the pages.
   Load after base_pairs.ML and base_inference.ML, in the folder program/. *)
structure BaseFiles =
struct
  val written : (string * (string * BasePedestal.thm) list) list =
    [("theories/basic.base", BasePairs.basic), ("theories/pairs.base", BasePairs.pairs)] @
    List.map (fn f => (f, BaseReader.added_by ("base/" ^ f))) ["theories/sets.base", "theories/relations.base"]
  (* the theorems of base_inference.ML have abbreviations of their own, so they are a list of their own *)
  val computed = ("base_inference.ML", BaseInference.theorems)
  val theorems = List.concat (List.map #2 (written @ [computed]))
end;
