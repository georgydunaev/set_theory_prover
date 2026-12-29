(* program/mktds/site/library_rows.ML: the rows of the outline of the library Selector proofs, which is built on MKTDS: the definitions and
   theorems of the files that mktds_all.ML loads after the system itself. Run by tools/library_outlines.py from program/, after a declaration
   of the name of the output file: val library_rows_output = "...";
   Nothing is checked twice: a definition and a theorem here are values of the pedestal, made while the files are loaded.
   [WHY] A definition does not say which file made it, so the number of definitions is recorded after each file. *)

use "shared/libs/000_use_all_libs.ML";
use "mktds/mktds_pedestal.ML";
val definitions_after : (string * int) list ref = ref [];
fun use file =
  if file = "mktds/mktds_pedestal.ML" then ()
  else (PolyML.use file; definitions_after := (file, length (MKTDSPedestal.definitions ())) :: !definitions_after);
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
  val first = length MKTDSProofCodes.system_definitions
  val all = MKTDSPedestal.definitions ()
in
  val () = List.app definition (List.drop (ListPair.zip (List.tabulate (length all, fn i => i), all), first))
  val () = List.app (fn {name, meaning, theorem, ...} : MKTDSTheorems.entry => row ["Thm", name, meaning, P.theorem theorem]) MKTDSTheorems.library_entries
  val () = TextIO.closeOut out
end;
