(**
  program/shared/libs/check_selection.ML

  Selected checking: OBELISK_CHECK_ONLY="name1,name2,..." restricts the
  load-time checks to the listed theorems / records / definitions and what they use; nothing
  else is checked. Unset (the gate, the detached site run, every export): everything is
  checked, exactly as before. Driver: tools/check_selected.sh.

  OBELISK_CHECK_UPTO="mktd1/library/<file>.ML" (set by the driver for MKTD1A) stops the library chain of
  mktd1/library/foundations.ML after that file: the chain is linear, each file may use only earlier ones.
  OBELISK_CHECK_UPTO=nothing (tools/libraries.py) loads no file of the chain.

  [WHY] OS.Process.getEnv is read here only, so the rest of the program sees plain values
  (precedent: OBELISK_SKIP_PEDESTAL_GATE, OBELISK_GEN_DIR).
**)
structure CheckSelection =
struct
  fun splitNames (s : string) : string list =
    List.filter (fn x => x <> "") (String.tokens (fn c => c = #"," orelse c = #" ") s)

  val selected : string list option =
    case OS.Process.getEnv "OBELISK_CHECK_ONLY" of
      NONE => NONE
    | SOME "" => NONE
    | SOME s => SOME (splitNames s)

  val active : bool = Option.isSome selected

  fun wants (name : string) : bool =
    case selected of
      NONE => true
    | SOME l => List.exists (fn n => n = name) l

  val upto : string option =
    case OS.Process.getEnv "OBELISK_CHECK_UPTO" of
      NONE => NONE
    | SOME "" => NONE
    | SOME f => SOME f

  (* set once the file named by OBELISK_CHECK_UPTO has been loaded *)
  val passedUpto : bool ref = ref (upto = SOME "nothing")

  (* Load a library file of the linear chain unless the selected check stops before it. *)
  (* How a file is loaded; foundations.ML sets it to Libraries.load. [WHY] Other systems load this file alone. *)
  val load : (string -> unit) ref = ref PolyML.use
  fun useIfNeeded (file : string) : unit =
    if !passedUpto then print ("[check-selection] skipped " ^ file ^ "\n")
    else (!load file;
          case upto of SOME f => if f = file then passedUpto := true else () | NONE => ())

  (* [WHY] A theory file of the chain (.mktd1) is read by Mktd1Reader, which is itself a file of the
     chain: foundations.ML names the reader only through this reference, so a chain that stops
     before the reader (OBELISK_CHECK_UPTO) still compiles. mktd1_reader.ML sets it. *)
  val theoryReader : (string -> unit) ref =
    ref (fn file => if !passedUpto then print ("[check-selection] skipped " ^ file ^ "\n")
                    else raise Fail ("no reader loaded for the theory file " ^ file))
  fun readTheoryIfNeeded (file : string) : unit = !theoryReader file

  (* Every selected name that some check reported; tools/check_selected.sh accounts for the
     rest (library theorems pass by loading their file). *)
  val seen : string list ref = ref []
  fun note (name : string) : unit =
    if List.exists (fn n => n = name) (!seen) then () else seen := name :: !seen

  fun report (kind : string) (name : string) (ok : bool) (msg : string) : unit =
    (note name;
     print ((if ok then "[check-selection] PASS " else "[check-selection] FAIL ") ^ kind ^ " " ^
            name ^ (if ok then "" else ": " ^ msg) ^ "\n"))

  (* Refuse to produce reports from a partial check. *)
  fun refuseIfActive (what : string) : unit =
    if active then
      (print ("[check-selection] " ^ what ^ " refuses to run with OBELISK_CHECK_ONLY set\n");
       OS.Process.exit OS.Process.failure)
    else ()

end;
