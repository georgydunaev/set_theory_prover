(* The labels "usage discouraged" of the MKTD3 library (decision systems/discouraged-usage; program/shared/libs/discouraged_usage.ML).

   After mktd3/library/verified_theorems.ML: every label names definitions, constants or theorems that exist, no entry to use
   instead is discouraged itself, and a discouraged entry is used only by the theorems that its label allows. A use is one in a
   theorem's own proof (VerifiedTheorems.citations). tests/discouraged_usage.ML tests the function faults. *)
local
  open DiscouragedUsage
  val names = List.map DependentEval.definitionName (DependentEval.definitionTable ()) @
              List.map #1 VerifiedTheorems.globalTheoremContext @ List.map #name VerifiedTheorems.allTheorems
  val citations = List.map (fn th => (#name th, VerifiedTheorems.citations th)) VerifiedTheorems.allTheorems
  fun faultsOf labels = faults { labels = labels, known = member names, citations = citations }
  val found = faultsOf VerifiedTheorems.discouraged

  (* the uses are seen: a theorem that names another one, and one whose check unfolds the definition of the pair *)
  fun forbidden name user =
    List.exists (String.isPrefix (user ^ " cites " ^ name ^ ","))
      (faultsOf [(name, { reason = Unchecked, use = [], allowed = [] })])
  val trials =
    [("a theorem that is named", forbidden "thm_dunaev_pr1_derived" "thm_dunaev_tagged_pair_proj"),
     ("a definition that is unfolded", forbidden "DOPair" "thm_universe_pair_closed"),
     ("a definition that is only named", not (forbidden "DOPair" "thm_dunaev_tagged_pair_proj")),
     ("the library has labels", not (null VerifiedTheorems.discouraged))]
  val wrong = List.mapPartial (fn (what, ok) => if ok then NONE else SOME ("trial: " ^ what)) trials
in
val () = List.app (fn f => print ("discouraged_usage_mktd3 FAILED: " ^ f ^ "\n")) (found @ wrong)
val () = if null (found @ wrong) then print "discouraged_usage_mktd3: OK\n" else ()
end;
