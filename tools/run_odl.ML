(* All ODL CLI operations load and check the same source module. *)
use "program/shared/libs/unicodedefs.ML"; use "program/shared/libs/system_names.ML";
use "program/mktd3/pedestal/dependent_syntax.ML";
use "program/mktd3/pedestal/dependent_substitution.ML";
use "program/mktd3/pedestal/dependent_reduction.ML";
use "program/mktd3/pedestal/dependent_definitions.ML";
use "program/mktd3/pedestal/dependent_eval.ML";
use "program/mktd3/pedestal/dependent_typechecker.ML";
use "program/mktd3/odl/dependent_lexer.ML";
use "program/mktd3/odl/dependent_parser.ML";
use "program/mktd3/odl/dependent_computation.ML";
use "program/mktd3/odl/odl_module.ML";
use "program/mktd3/odl/obelisk_compiler.ML";
use "program/mktd3/compiler/compiler_ir.ML";
use "program/mktd3/compiler/compiler_erasure.ML";
use "program/mktd3/compiler/compiler_lifting.ML";
use "program/mktd3/compiler/compiler_printer.ML";
use "program/mktd3/compiler/compiler_driver.ML";

local
  open DependentSyntax

  fun decimal label s =
    if s <> "" andalso CharVector.all Char.isDigit s then
      (case IntInf.fromString s of SOME n => n | NONE => raise Fail ("Invalid " ^ label))
    else raise Fail ("Expected decimal digits for " ^ label)

  fun fuel () =
    case OS.Process.getEnv "OBELISK_ODL_FUEL" of
        NONE => 20000
      | SOME s => let val n = IntInf.toInt (decimal "fuel" s) handle Overflow => raise Fail "Fuel is too large"
                  in if n > 0 then n else raise Fail "Fuel must be positive" end

  fun printReport entry (report : DependentComputation.Report) =
    print (entry ^ " : " ^ termToString (#ty report) ^ "\n" ^
           DependentComputation.kindName (#kind report) ^ "\n" ^
           termToString (#normal report) ^ "\nRemaining free variables: " ^
           String.concatWith ", " (#freeVariables report) ^ "\nRemaining constants: " ^
           String.concatWith ", " (#constants report) ^ "\n")

  fun emitNats (report : DependentComputation.Report) =
    let fun numbers (Nil TNat) = []
          | numbers (Cons (TNat, NatLit n, rest)) =
              if n >= 0 then IntInf.toString n :: numbers rest else raise Fail "Negative list member"
          | numbers _ = raise Fail "emit-nats requires a fully computed List Nat with representable literals"
    in if #ty report = TList TNat then
         print ("[" ^ String.concatWith ", " (numbers (#normal report)) ^ "]\n")
       else raise Fail "emit-nats expects List Nat"
    end

  (* Without an entry the whole module is compiled. *)
  fun compile m (target, withMain) entry =
    let val entry = case entry of [] => NONE | [name] => SOME name
                                | _ => raise Fail "Expected at most one entry name"
    in print (OdlCompiler.compile {fuel = fuel (), target = target, withMain = withMain} m entry)
       handle ex => raise Fail (OdlCompiler.message ex) end

  fun dispatch m ("check", []) =
        (List.app (fn (name, ty) => print ("ODL_DECL=" ^ name ^ "|" ^ termToString ty ^ "\n"))
           (ODLModule.declarations m);
         print "ODL_COMPILE_PASS\n")
    | dispatch m ("inspect", [entry]) = printReport entry (ODLModule.inspect (fuel ()) m entry)
    | dispatch m ("emit-nats", [entry]) = emitNats (ODLModule.inspect (fuel ()) m entry)
    | dispatch m ("extract-sml", [entry]) = print (ObeliskCompiler.extractSML (fuel ()) m entry)
    | dispatch m ("compile-sml", entry) = compile m (CompilerPrinter.StandardML, false) entry
    | dispatch m ("compile-cakeml", entry) = compile m (CompilerPrinter.CakeML, false) entry
    | dispatch m ("compile-program", [entry]) = compile m (CompilerPrinter.StandardML, true) [entry]
    | dispatch m ("interpret", entry :: args) =
        print (IntInf.toString (ODLModule.interpretNats (fuel ()) m entry (List.map (decimal "Nat argument") args)) ^ "\n")
    | dispatch m ("run", [entry]) =
        let val value = ODLModule.run m entry
            val ty = DependentEval.eval [] (ODLModule.entryType m entry)
        in print (entry ^ " : " ^ termToString ty ^ "\n" ^ termToString value ^ "\n") end
    | dispatch _ (mode, _) = raise Fail ("Invalid arguments for ODL operation " ^ mode)

  (* Poly/ML includes its own options and script filename in CommandLine.arguments. *)
  fun scriptArgs ("--script" :: _ :: args) = args
    | scriptArgs (_ :: rest) = scriptArgs rest
    | scriptArgs [] = raise Fail "Missing --script arguments"

  fun run (mode :: path :: args) =
        let val stream = TextIO.openIn path
            val source = TextIO.inputAll stream handle ex => (TextIO.closeIn stream; raise ex)
            val _ = TextIO.closeIn stream
        in dispatch (ODLModule.loadSource source) (mode, args) end
    | run _ = raise Fail "Expected an ODL operation and source path"
in
  val _ = run (scriptArgs (CommandLine.arguments ()))
          handle ex => (TextIO.output (TextIO.stdErr, "ODL: " ^ (case ex of Fail s => s | _ => General.exnMessage ex) ^ "\n");
                        OS.Process.exit OS.Process.failure)
end;
