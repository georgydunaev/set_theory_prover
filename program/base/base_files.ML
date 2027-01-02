(* program/base/base_files.ML: the theorems of BASE by the file that proves them, in the order of the pages, each file with the
   title of its section in the outline and the names that it defines. Load after base_pairs.ML and base_inference.ML, in the folder program/. *)
structure BaseFiles =
struct
  type part = {file : string, title : string, defined : string list, theorems : (string * BasePedestal.thm) list}
  local
    fun part theorems_of (title, file) : part =
      let
        fun defined () = List.map #name (!BaseLibrary.new_preds) @ List.map #name (!BaseLibrary.new_terms)
        val before_ = defined ()
        val theorems = theorems_of file
      in {file = file, title = title, theorems = theorems,
          defined = List.filter (fn g => not (List.exists (fn h => h = g) before_)) (defined ())} end
  in
    val first : part list =
      [part (fn _ => BasePairs.basic) ("The empty class, the universal class and the class of Russell", "theories/basic.base"),
       part (fn _ => BasePairs.pairs) ("Equality, sets and pairs", "theories/pairs.base")]
    val library : part list = List.map (part (fn f => BaseReader.added_by ("base/" ^ f)))
      [("The algebra of classes", "theories/sets.base"), ("Which classes are sets", "theories/existence.base"),
       ("Products", "theories/products.base"), ("Relations", "theories/relations.base"),
       ("Functions", "theories/functions.base"), ("Natural numbers", "theories/numbers.base")]
  end
  val written = first @ library
  (* the theorems of base_inference.ML have abbreviations of their own, so they are a list of their own *)
  val computed = ("base_inference.ML", BaseInference.theorems)
  val theorems = List.concat (List.map #theorems written @ [#2 computed])
end;
