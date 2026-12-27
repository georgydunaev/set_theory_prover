(* program/mktd1/site/mktd1_used_by.ML: which lemmas and theorems of the library cite an entry in their own proof (UsedBy,
   shared/html/used_by.ML): the row "Used by" and the page of the most used entries.
   Rules of the pedestal have no row: nearly every proof uses them.
   Loaded by MKTD1A_html_generator.ML, after the files it loads before this one. *)

fun entry_proof_page name = "proofs/" ^ name ^ ".html";
fun lemma_statement_page name = "theorems/" ^ name ^ ".html";

structure Mktd1UsedBy =
struct
  datatype kind = Axiom | Definition | Theorem | Lemma | Other

  fun kind_of_status status =
    if String.isPrefix "Axiom" status then Axiom else if String.isPrefix "Definition" status then Definition
    else if String.isPrefix "Theorem" status then Theorem else Other

  val entries = List.map (fn ((num, _, status, _, _, _), _) =>
    (lookup_entry_name (clean_plain_text num), kind_of_status (clean_plain_text status))) all_pedestal_entries
  val witnesses = List.mapPartial (fn (name, _) => Option.map (fn th => (name, th)) (EntryProofs.witness name)) entries
  (* a lemma that is the proof of an entry is this entry (outline_rows) *)
  val (same_as_entry, lemmas) =
    List.foldr (fn ((name, th), (same, own)) =>
      let val shown = EntryProofs.own_proof th
          val statement = Thm.Stmt_Expression shown
      in case List.find (fn (_, w) => Thm.Stmt_Expression w = statement) witnesses of
             SOME (entry, _) => ((name, entry) :: same, own)
           | NONE => (same, (name, shown) :: own) end) ([], []) (DefGen.lemmas ())

  val kinds = HashArray.hash 2048 : kind HashArray.hash
  val () = List.app (fn (name, _) => HashArray.update (kinds, name, Lemma)) lemmas
  val () = List.app (fn (name, k) => HashArray.update (kinds, name, k)) entries
  fun kind_of name = HashArray.sub (kinds, name)

  val shown_name = HashArray.hash 256 : string HashArray.hash
  val () = List.app (fn (name, entry) => HashArray.update (shown_name, name, entry)) same_as_entry
  fun cited th = List.map (fn name => Option.getOpt (HashArray.sub (shown_name, name), name)) (EntryProofs.cited th)

  val proved = List.filter (fn (name, _) => kind_of name = SOME Theorem) witnesses @ lemmas
  val uses = UsedBy.table (List.map (fn (name, th) => (name, cited th)) proved)

  (* root leads from the page to the folder of the system *)
  fun link root name =
    let val shown = htCode (html_escape name)
    in case kind_of name of
           NONE => shown
         | SOME Lemma => htAA [htAttr "href" (root ^ lemma_statement_page name)] shown
         | SOME _ => htAA [htAttr "href" (root ^ entry_proof_page name)] shown end

  fun row root name =
    case kind_of name of
        NONE => ""
      | SOME Other => ""
      | SOME _ => "            " ^ htTr (htThA [htAttr "class" "field-name"] UsedBy.label ^
                                         htTdA [htAttr "class" "field-value"] (UsedBy.cell uses (link root) name)) ^ "\n"

  fun names k = List.mapPartial (fn (name, k') => if k' = k then SOME name else NONE) entries
  fun ranking () = UsedBy.ranking uses (link "")
    [("Lemmas and theorems", names Theorem @ List.map #1 lemmas), ("Axioms", names Axiom), ("Definitions", names Definition)]
end;
