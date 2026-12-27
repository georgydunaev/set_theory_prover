(* tools/mktd1_statements.ML -- every theorem named in MKTD1A and every definition, with its statement as
   AnsiiParser prints it: what a .mktd1 file may cite (PLAN 12), and what a translated file must prove.

     bash tools/heap_debug.sh gen "$PWD/tools/mktd1_statements.ML"     writes build/heap/gen/MKTD1A_STATEMENTS.txt

   Run it before an SML file is translated; tests/test_mktd1_reader.py records its statements (RECORDED). *)
val _ =
  let
    val dir = getOpt (OS.Process.getEnv "OBELISK_GEN_DIR", "build/heap/gen")
    val out = TextIO.openOut (OS.Path.concat (dir, "MKTD1A_STATEMENTS.txt"))
    fun line name statement = TextIO.output (out, name ^ "  " ^ statement () ^ "\n")
      handle e => TextIO.output (out, name ^ "  not printed: " ^ exnMessage e ^ "\n")
  in
    List.app (fn n => line n (fn () => AnsiiParser.printAnsiiTruth (SeqKitBase.concl (Thm.named_theorem n)))) (Thm.named_theorems ());
    List.app (fn n => line ("DEFINITION " ^ n) (fn () =>
        AnsiiParser.printAnsiiTruth (PedestalDefinitions.def_formula (PedestalDefinitions.lookup_cert n))))
      (PedestalDefinitions.list_registered_names ());
    TextIO.closeOut out
  end;
