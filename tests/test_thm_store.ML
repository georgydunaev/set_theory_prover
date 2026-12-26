(* ThmStore: a theory file written from named theorems loads back by re-checking every proof,
   and a changed proof is rejected.  Run after the library up to mktd1/library/class_injections.ML. *)
val path = OS.FileSys.tmpName ();
val bad = OS.FileSys.tmpName ();
val names = ["lem_injective_values", "lem_injective_from_values"];
fun stmtText nm = Sexp.toString (Codec.enc_Stmt_Expre_sion
                    (ThmWithPrf.Stmt_Expression (ThmWithPrf.named_theorem nm)));
val orig = List.map stmtText names;
val _ = ThmStore.saveTheory path names;
val loaded = ThmStore.loadTheory path;
val ok_load = List.all (fn nm => List.exists (fn m => m = nm) loaded) names
              andalso List.map stmtText names = orig;
(* replace the second "isInjective" symbol name by "isSurjective": the pedestal must refuse it.
   [WHY] A name that does not occur is an error: the unchanged file would load, and nothing would be tested. *)
val text = let val i = TextIO.openIn path in let val t = TextIO.inputAll i in TextIO.closeIn i; t end end;
fun replaceSecond (s, old, new) =
  let
    fun find (k, seen) =
      if k + String.size old > String.size s then NONE
      else if String.substring (s, k, String.size old) = old then
        (if seen then SOME k else find (k + 1, true))
      else find (k + 1, seen)
  in case find (0, false) of
       NONE => raise Fail ("test_thm_store: no second " ^ old ^ " in the theory file")
     | SOME k => String.substring (s, 0, k) ^ new ^ String.extract (s, k + String.size old, NONE)
  end;
val _ = let val o' = TextIO.openOut bad
        in TextIO.output (o', replaceSecond (text, "\"isInjective\"", "\"isSurjective\"")); TextIO.closeOut o' end;
val ok_reject = (ignore (ThmStore.loadTheory bad); false) handle _ => true;
val _ = (OS.FileSys.remove path; OS.FileSys.remove bad);
val _ = print (if ok_load andalso ok_reject then "THMSTORE_OK\n" else "THMSTORE_FAIL\n");
