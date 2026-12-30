(* tools/unused_names.ML: what each definition, lemma and axiom of MKTD1A is used by, for tools/unused_names.py, which loads it after the saved
   library and declares the output file before it: val unused_names_output = "...";
   A line has fields between tabs:
     entry NAME KIND            a definition, lemma, theorem or axiom; KIND is Def, Lem, Thm or Axm
     symbol NAME KEY            the symbol that a definition defines
     cites NAME NAME            the proof of the first cites the second
     shows NAME KEY             the symbol stands in the statement of NAME
     rule NAME                  some proof of a lemma or theorem has a step by this constructor
     same NAME NAME             the first, a theorem, has the second, a lemma with the same statement, as its proof *)
local
  val out = TextIO.openOut unused_names_output
  fun line fields = TextIO.output (out, String.concatWith "\t" fields ^ "\n")
  fun key ((kind, s, _) : PrintOccurrence.symbol) =
    (case kind of PrintOccurrence.Predicate => "p" | PrintOccurrence.Operator => "o" | PrintOccurrence.FormulaBinder => "f" | PrintOccurrence.ClassBinder => "c") ^ " " ^ s
  (* [WHY] The printer of the pages tells of each symbol that it prints (PrintOccurrence), so that no second walk through the syntax is needed. *)
  fun symbols print =
    let
      val found = ref ([] : string list)
      fun see (PrintOccurrence.Named s) text = (if List.exists (fn k => k = key s) (!found) then () else found := key s :: !found; text)
        | see _ text = text
      val () = PrintOccurrence.writer := SOME see
      val _ = print () handle e => (PrintOccurrence.writer := NONE; raise e)
    in PrintOccurrence.writer := NONE; !found end
  fun shows name print = List.app (fn k => line ["shows", name, k]) (symbols print)
  open PedestalDefinitions
  fun formula f = fn () => Truth.Expression.dStr dStr_init f

  val lemmas = DefGen.lemmas ()
  val entries = List.map #1 entry_registry
  val () = List.app (fn name =>
    if is_alias name then () else
      (line ["entry", name, "Def"];
       case def_named_head (lookup_cert name) of SOME s => line ["symbol", name, key s] | NONE => ();
       shows name (formula (lookup_formula name)))) (list_registered_names ())
  val () = List.app (fn name =>
    (line ["entry", name, "Def"];
     line ["symbol", name, key (if binder_is_class name then PrintOccurrence.ClassBinder else PrintOccurrence.FormulaBinder, binder_symbol name, 1)];
     shows name (formula (binder_canonical_formula name)))) (list_binder_names ())
  (* a citation is a leaf, so each proof is walked once, in its own lemma *)
  val seen = NodeMemo.new Thm.node_hash : (Prf, unit) NodeMemo.table
  val rules = ref ([] : string list)
  fun steps (q as Prf_id p) = NodeMemo.lookup seen q (fn () =>
    let val rule = ProofPasses.ctor_name p
    in if List.exists (fn r => r = rule) (!rules) then () else rules := rule :: !rules; List.app steps (Thm.prev_proofs q) end)
  fun proved (name, th) =
    (steps (Thm.prf th);
     List.app (fn c => line ["cites", name, c]) (EntryProofs.cited th);
     shows name (fn () => Stmt.Expression.dStr dStr_init (Thm.Stmt_Expression th)))
  val () = List.app (fn (name, th) =>
    (line ["entry", name, if String.isPrefix "thm_" name then "Thm" else "Lem"]; proved (name, EntryProofs.own_proof th))) lemmas
  val () = List.app (fn name =>
    if String.isPrefix "axm_" name then line ["entry", name, "Axm"] else
    if String.isPrefix "thm_" name then
      (line ["entry", name, "Thm"]; case EntryProofs.witness name of
         SOME th =>
           (proved (name, th);
            List.app (fn (lemma, own) => if lemma <> name andalso Thm.Stmt_Expression own = Thm.Stmt_Expression th then line ["same", name, lemma] else ()) lemmas)
       | NONE => ()) else ()) entries
  val () = List.app (fn r => line ["rule", r]) (!rules)
in
  val () = TextIO.closeOut out
end;
