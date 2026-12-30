(* The labels "discouraged" of BASE (decision systems/discouraged-usage). The pedestal keeps no proofs, so a citation is a lemma
   given to the proof of a theorem of the library (BaseLibrary.citations). Run by tests/test_base_pedestal.py. *)
val _ = PolyML.use "shared/libs/entry_names.ML";
local
  open DiscouragedUsage
  val labels = BaseTheorems.discouraged
  val () = List.app (checkLabel []) labels
  val names = List.map #1 (BaseTheorems.theorems @ BasePairs.theorems @ BaseLibrary.theorems () @ BaseInference.theorems) @ List.map #1 BaseLanguage.axioms
  val found = faults { labels = labels, known = member names, citations = !BaseLibrary.citations }
  (* decision systems/rule-and-symbol-names *)
  val symbols = List.map #name BaseLanguage.term_abbreviations @ List.map #name BaseLanguage.abbreviations
  val () = EntryNames.check "BASE" {statements = names @ List.map #1 BaseLanguage.logic_axioms, symbols = symbols}
  (* the citations are seen *)
  val seen = List.exists (fn (_, cs) => not (null cs)) (!BaseLibrary.citations)
in
val () = List.app (fn f => print ("@@FAIL " ^ f ^ "\n")) found
val () = print (if null found andalso seen then "@@ok base_labels\n" else "@@FAIL base_labels\n")
end;
