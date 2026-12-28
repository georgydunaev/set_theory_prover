(* Names of variables that are written like LaTeX (#8606) in the .mktd1 reader and in the printer of the pages, in the saved
   state of the library (tools/heap_debug.sh gen). Run by tests/test_display_names.py. *)
use "shared/html/html_common.ML";
use "mktd1/site/mktd1_symbol_words.ML";
use "mktd1/site/mktd1_linked_text.ML";
use "mktd1/site/derivation_names.ML";
use "mktd1/site/mktd1_tree_printer.ML";
local
  val failures = ref 0
  fun check name good = if good then () else (failures := !failures + 1; print ("display_names_pages FAILED: " ^ name ^ "\n"))
  fun has part s = check (part ^ " is in " ^ s) (String.isSubstring part s)
  fun has_no part s = check (part ^ " is not in " ^ s) (not (String.isSubstring part s))

  fun read lines =
    let val file = OS.FileSys.tmpName ()
        val out = TextIO.openOut file
        val _ = (TextIO.output (out, String.concatWith "\n" ("theory MKTD1A;" :: lines)); TextIO.closeOut out)
    in (ignore (Mktd1Reader.readEntries file) before OS.FileSys.remove file) handle e => (OS.FileSys.remove file; raise e) end

  (* [WHY] the abbreviations ij and Gamma_1 must not be found inside the names A_{ij} and \Gamma_1 *)
  val _ = read ["abbrevFm ij := Bot;", "abbrevFm Gamma_1 := Bot;", "abbrevFm Member (\\beta_1 y) := /\\[\\beta_1 in y];",
                "lemma lem_test_display_names : forall \\Gamma_1 A_{ij} u_0. Member(\\Gamma_1, A_{ij}) /\\ u_0 = u_0 --> \\Gamma_1 in A_{ij}",
                "proof", "  take \\Gamma_1 A_{ij} u_0; assume h : Member(\\Gamma_1, A_{ij}) /\\ u_0 = u_0;",
                "  show \\Gamma_1 in A_{ij} by andE1 (andE1 h);", "qed;"]
  val proved = SeqKitBase.concl (Mktd1Reader.theorem "lem_test_display_names")
  val (g, a, u) = (zero_name "\\Gamma_1", zero_name "A_{ij}", zero_name "u_0")
  fun all v f = Fora (TyVariable_id (v, TClass)) f
  val _ = check ("the lemma has the names of its source: " ^ AnsiiParser.printAnsiiTruth proved)
    (proved = all g (all a (all u (Impl (Conj [Conj [In (EVar g) (EVar a)], Eq (EVar u) (EVar u)]) (In (EVar g) (EVar a))))))
  val _ = check "printed and read" (AnsiiParser.parseTruthExpression (AnsiiParser.printAnsiiTruth proved) = proved)

  fun refused (lines, why) =
    (read lines; check ("refused: " ^ String.concatWith " " lines) false) handle Mktd1Reader.Mktd1Error m => has why m
  val _ = List.app refused
    [(["lemma lem_test_bad_letter : forall \\gama. \\gama = \\gama", "proof take \\gama; show \\gama = \\gama by refl [\\gama]; qed;"], "Greek letter"),
     (["lemma lem_test_bad_subscript : forall A_{i. A_{i = A_{i", "proof qed;"], "not closed"),
     (["lemma lem_test_bad_take : forall x. x = x", "proof take \\Gamma_12; show x = x by refl [x]; qed;"], "in braces"),
     (["definition def_test_bad_symbol (X) : \\Delta(X) <--> X = X;"], "not of a symbol")]

  (* ---- the pages ---- *)
  fun show () = let val old = !show_types in show_types := false; Truth.Expression.dStr dStr_init proved before show_types := old end
  val shown = TreePrinter.capture show
  fun page view = TreePrinter.html view "" (fn _ => fn _ => fn label => label) shown
  val gamma = g_greek_cap_gamma
  val _ = (has (gamma ^ htSub "1") (page TreePrinter.Unicode); has ("A" ^ htSub "ij") (page TreePrinter.Unicode);
           has "u_0" (page TreePrinter.Unicode); has_no "\\" (page TreePrinter.Unicode); has_no "_{" (page TreePrinter.Unicode))
  val _ = (has "\\Gamma_1" (page TreePrinter.Ascii); has "A_{ij}" (page TreePrinter.Ascii); has_no htSubOpen (page TreePrinter.Ascii))
  val tex = TreePrinter.latex shown
  val _ = (has "\\Gamma_1 " tex; has "A_{ij} " tex; has "u\\_0" tex)
  (* plain text: the search data and the derivations *)
  val plain = strip_ansi (TreePrinter.plain shown)
  val _ = (has (gamma ^ "_1") plain; has "A_{ij}" plain; has "u_0" plain; has_no "\\" plain)
  val _ = check "names_shown" (strip_ansi (TreePrinter.names_shown show) = plain)
  val _ = check "grouped" (strip_ansi (TreePrinter.grouped (fn (_, _, text) => text) show) = plain)
in
val () = if !failures = 0 then print "display_names_pages: OK\n" else ()
end;
