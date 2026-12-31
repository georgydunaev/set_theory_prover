(* program/mktds/site/library_rows.ML: the rows of the outline of the library Selector proofs, which is built on MKTDS: the definitions and
   theorems of the files that mktds_all.ML loads after the system itself. Run by tools/library_outlines.py from program/, after a declaration
   of the name of the output file: val library_rows_output = "...";
   Nothing is checked twice: a definition and a theorem here are values of the pedestal, made while the files are loaded.
   [WHY] A definition does not say which file made it, so the number of definitions is recorded after each file. *)

use "shared/libs/000_use_all_libs.ML";
val use = Libraries.load;
use "mktds/mktds_pedestal.ML";
val definitions_after : (string * int) list ref = ref [];
val () = Libraries.after := (fn file => definitions_after := (file, length (MKTDSPedestal.definitions ())) :: !definitions_after);
use "mktds/mktds_all.ML";

(* a row is a line of fields: Def, file, name, statement; or Thm, name, meaning, statement *)
local
  structure P = MKTDSPrint
  val out = TextIO.openOut library_rows_output
  fun row fields = TextIO.output (out, String.concatWith "\t" fields ^ "\n")
  val made = List.rev (!definitions_after)
  fun file_of i = #1 (valOf (List.find (fn (_, n) => i < n) made))
  fun definition (i, {name, ...} : MKTDSLanguage.definition) =
    let val d = valOf (List.find (fn d => #name d = name) (MKTDSPedestal.definitions ()))
    in row ["Def", file_of i, name, P.scope (MKTDSPedestal.concl (MKTDSPedestal.definition name (P.bound_names d)))] end
  fun of_system ({name, ...} : MKTDSLanguage.definition) =
    List.exists (fn d : MKTDSLanguage.definition => #name d = name) MKTDSProofCodes.system_definitions
  val all = MKTDSPedestal.definitions ()
  (* [WHY] The proofs inside a complete extension and the programs of mktds_decision_programs.ML.dev.md define hundreds of abbreviations, many by a program. The outline shows those that a theorem of the
     library leads to. *)
  val reached : string list ref = ref []
  fun reach (MKTDSLanguage.Var _) = ()
    | reach (MKTDSLanguage.Node (name, _, parts)) =
        (List.app reach parts;
         if List.exists (fn s => s = name) (!reached) then ()
         else case List.find (fn {name = s, ...} : MKTDSLanguage.definition => s = name) all of
             SOME d => (reached := name :: !reached; reach (MKTDSPedestal.concl (MKTDSPedestal.definition name (P.bound_names d))))
           | NONE => ())
  val () = List.app (fn {theorem, ...} : MKTDSTheorems.entry => reach (MKTDSPedestal.concl theorem)) MKTDSTheorems.library_entries
  val hidden = ["extension_", "program_steps", "proof_contexts", "decision_programs", "numeral_programs", "comparison_programs", "quantifier_programs",
        "layer_programs", "truth_tables", "recursive_selector"]
  (* [WHY] MKTDSOwnConsistency has a symbol for the code of each definition that it needs. The outline shows those for the symbols of the axioms; the others are codes of codes, up to
     24000 characters long. *)
  fun code_of_code name = String.isPrefix "definition_of_" name andalso
    not (List.exists (fn {name = s, ...} : MKTDSLanguage.definition => "definition_of_" ^ s = name) MKTDSProofCodes.system_definitions)
  fun shown (i, {name, ...} : MKTDSLanguage.definition) =
    not (code_of_code name) andalso
    (not (List.exists (fn s => String.isPrefix ("mktds/mktds_" ^ s) (file_of i)) hidden) orelse List.exists (fn s => s = name) (!reached))
in
  val () = List.app definition (List.filter shown (List.filter (not o of_system o #2) (ListPair.zip (List.tabulate (length all, fn i => i), all))))
  val () = List.app (fn {name, meaning, theorem, ...} : MKTDSTheorems.entry => row ["Thm", name, meaning, P.theorem theorem]) MKTDSTheorems.library_entries
  val () = TextIO.closeOut out
end;
