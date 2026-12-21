(* set_theory_prover/program/site/record_reads.ML: loaded before a program, it writes the name of every file that the
   program opens to $OBELISK_READS (tools/render_inputs.py). Nothing else changes. *)
(* [WHY] The file is opened for each line: a saved heap (tools/heap_debug.sh) keeps these functions for later runs. *)
fun recordLine line =
  case OS.Process.getEnv "OBELISK_READS" of
    NONE => ()
  | SOME file => let val out = TextIO.openAppend file in TextIO.output (out, line ^ "\n"); TextIO.closeOut out end;
fun recordRead f = recordLine (OS.Path.mkAbsolute {path = f, relativeTo = OS.FileSys.getDir ()});
structure TextIO = struct open TextIO fun openIn f = (recordRead f; TextIO.openIn f) end;
structure BinIO = struct open BinIO fun openIn f = (recordRead f; BinIO.openIn f) end;
structure OS =
struct
  open OS
  structure Process = struct open OS.Process fun system c = (recordLine ("SYSTEM " ^ c); OS.Process.system c) end
end;
structure PolyML = struct open PolyML fun use f = (recordRead f; PolyML.use f) end;
val use = PolyML.use;
