(* Run from the repository root, through run_odl.sh. No untyped result is executed. *)
fun bootstrapMain () =
  let
    val _ = use "program/libs/unicodedefs.ML"
    val _ = use "program/dependent_syntax.ML"
    val _ = use "program/dependent_eval.ML"
    val _ = use "program/dependent_typechecker.ML"
    val _ = use "program/dependent_lexer.ML"
    val _ = use "program/dependent_parser.ML"
    val _ = use "program/odl_module.ML"
  in () end;
val _ = bootstrapMain ();
val _ =
  ((let
      fun env n = case OS.Process.getEnv n of SOME s => s | NONE => raise Fail ("Missing " ^ n)
      val stream = TextIO.openIn (env "OBELISK_ODL_SOURCE")
      val source = TextIO.inputAll stream before TextIO.closeIn stream
      val m = ODLModule.loadSource source
      val entry = env "OBELISK_ODL_ENTRY"
      val value = ODLModule.run m entry
    in
      print (entry ^ " : " ^ DependentSyntax.termToString (DependentEval.eval [] (ODLModule.entryType m entry)) ^ "\n");
      print (DependentSyntax.termToString value ^ "\n")
    end;
    OS.Process.exit OS.Process.success)
   handle ex => (TextIO.output (TextIO.stdErr, "ODL: " ^ General.exnMessage ex ^ "\n");
                 OS.Process.exit OS.Process.failure));
