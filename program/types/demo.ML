val asdfg = 0;

val demo_show_types = ref (asdfg = 1);

val _ = PolyML.use "types/foundations.ML";
(* [WHY] useIfNeeded: a selected check of library theorems stops before the catalogue
   (libs/check_selection.ML, OBELISK_CHECK_UPTO); without a selection both files load. *)
val _ = CheckSelection.useIfNeeded "types/entries.ML";
(* the typed proof term of every entry; checks all of them when loaded *)
val _ = CheckSelection.useIfNeeded "types/entry_proofs.ML";
val _ = CheckSelection.useIfNeeded "types/demo_examples.ML";
