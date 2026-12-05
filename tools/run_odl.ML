(* Run from the repository root, through run_odl.sh. No untyped result is executed. *)
fun bootstrapMain () =
  let
    val _ = use "program/libs/unicodedefs.ML"
    val _ = use "program/dependent_syntax.ML"
    val _ = use "program/dependent_eval.ML"
    val _ = use "program/dependent_typechecker.ML"
    val _ = use "program/dependent_lexer.ML"
    val _ = use "program/dependent_parser.ML"
    val _ = use "program/dependent_computation.ML";
    val _ = use "program/odl_module.ML";
    val _ = use "program/obelisk_compiler.ML"
  in () end;
val _ = bootstrapMain ();
val _ =
  ((let
      fun env n = case OS.Process.getEnv n of SOME s => s | NONE => raise Fail ("Missing " ^ n)
      val stream = TextIO.openIn (env "OBELISK_ODL_SOURCE")
      val source = TextIO.inputAll stream before TextIO.closeIn stream
      val m = ODLModule.loadSource source
      val entry = env "OBELISK_ODL_ENTRY"
      val mode = case OS.Process.getEnv "OBELISK_ODL_MODE" of SOME s => s | NONE => "run"
      fun fuel () = case OS.Process.getEnv "OBELISK_ODL_FUEL" of
          NONE => 20000
        | SOME s => (case Int.fromString s of SOME n => if n > 0 then n else raise Fail "Fuel must be positive"
                     | NONE => raise Fail "Invalid fuel")
    in
      if mode = "extract-sml" then print (ObeliskCompiler.extractSML (fuel ()) m entry)
      else if mode = "interpret" then
        let fun natural s = case Int.fromString s of SOME n => n | NONE => raise Fail "Invalid Nat argument"
            val args = List.map natural (String.tokens Char.isSpace (env "OBELISK_ODL_ARGS"))
        in print (IntInf.toString (ObeliskCompiler.interpretNats (fuel ()) m entry args) ^ "\n") end
      else if mode = "inspect" orelse mode = "emit-nats" then
        let
          val report = ODLModule.inspect (fuel ()) m entry
          fun numbers (DependentSyntax.Nil DependentSyntax.TNat) = []
            | numbers (DependentSyntax.Cons (DependentSyntax.TNat, DependentSyntax.NatLit n, rest)) =
                if n >= 0 then Int.toString n :: numbers rest else raise Fail "Negative list member"
            | numbers _ = raise Fail "emit-nats requires a fully computed List Nat with representable literals"
        in
          if mode = "emit-nats" then
            (if #ty report = DependentSyntax.TList DependentSyntax.TNat then
               print ("[" ^ String.concatWith ", " (numbers (#normal report)) ^ "]\n")
             else raise Fail "emit-nats expects List Nat")
          else (
          print (entry ^ " : " ^ DependentSyntax.termToString (#ty report) ^ "\n");
          print (DependentComputation.kindName (#kind report) ^ "\n");
          print (DependentSyntax.termToString (#normal report) ^ "\n");
          print ("Remaining free variables: " ^ String.concatWith ", " (#freeVariables report) ^ "\n");
          print ("Remaining constants: " ^ String.concatWith ", " (#constants report) ^ "\n"))
        end
      else
        let val value = ODLModule.run m entry in
          print (entry ^ " : " ^ DependentSyntax.termToString (DependentEval.eval [] (ODLModule.entryType m entry)) ^ "\n");
          print (DependentSyntax.termToString value ^ "\n")
        end
    end;

    OS.Process.exit OS.Process.success)
   handle ex => (TextIO.output (TextIO.stdErr, "ODL: " ^ General.exnMessage ex ^ "\n");
                 OS.Process.exit OS.Process.failure));
