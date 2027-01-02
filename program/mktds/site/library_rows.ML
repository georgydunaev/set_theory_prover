(* program/mktds/site/library_rows.ML: the rows of the outline of the library Selector proofs, which is built on MKTDS: the definitions and
   theorems of the files that mktds_all.ML loads after the system itself. Run by tools/library_outlines.py from program/, when all libraries
   of mktds_all.ML are loaded and after a declaration of the name of the output file: val library_rows_output = "...";
   Nothing is checked twice: a definition and a theorem here are values of the pedestal, made while the files are loaded.
   [WHY] A definition does not say which file made it. Libraries.home does, also after a saved state of the libraries was loaded. *)

PolyML.use "shared/html/html_common.ML";
PolyML.use "shared/html/minimal_system_pages.ML";
PolyML.use "mktds/site/mktds_signs.ML";
PolyML.use "mktds/site/mktds_source_page.ML";

(* A row is a line of fields: Def, file, name, statement; or Thm, name, meaning, statement. A statement is HTML in which each sign is a link
   to "@" and the name of its entry; tools/library_outlines.py knows in which outline that is.
   A row File, file, "", text is a .mktds library in the colours of mktds_source_page.ML, with a form feed for the end of a line. *)
local
  structure P = MKTDSPrint
  val out = TextIO.openOut library_rows_output
  fun row fields = TextIO.output (out, String.concatWith "\t" fields ^ "\n")
  fun file_of name = valOf (Libraries.home "symbol" name)
  val () = MarkedSigns.binders := 0
  (* [WHY] The printer writes a variable that a program has made as @pair, and it is shown as pair with a prime. The table of the signs knows
     names of letters only, so the variable is called pair_made_here while its links are made. MKTDSDeduction calls its variables @1, @2 and so on: a number tells a
     reader nothing, so each gets a letter that the statement does not use. *)
  val made_here = "_made_here"
  fun renamed s =
    let
      fun name (c :: cs, w) = if SignLinks.is_letter c then name (cs, c :: w) else (String.implode (List.rev w), c :: cs)
        | name ([], w) = (String.implode (List.rev w), [])
      val used = String.tokens (not o SignLinks.is_letter) s
      val letters = ref (List.filter (fn l => not (List.exists (fn w => w = l) used)) ["w", "u", "v", "r", "s", "z", "y", "q", "k", "h"])
      val chosen : (string * string) list ref = ref []
      fun letter_for number = case List.find (fn (n, _) => n = number) (!chosen) of
          SOME (_, l) => l
        | NONE => (case !letters of
              [] => number
            | l :: rest => (letters := rest; chosen := (number, l) :: !chosen; l))
      fun go [] = []
        | go (#"@" :: cs) =
            let val (w, rest) = name (cs, [])
            in (if CharVector.all Char.isDigit w then letter_for w else w) :: made_here :: go rest end
        | go (c :: cs) = String.str c :: go cs
    in String.concat (go (String.explode s)) end
  fun primed html =
    let val (before_, rest) = Substring.position made_here (Substring.full html)
    in if Substring.isEmpty rest then html
       else Substring.string before_ ^ g_prime ^ primed (Substring.string (Substring.triml (size made_here) rest)) end
  val constants = List.mapPartial (fn {name, args = [], ...} => SOME name | _ => NONE) (MKTDSPedestal.definitions () : MKTDSLanguage.definition list)
  val signs = MKTDSSigns.link {names = SOME, constants = constants}
  fun linked statement = primed (MarkedSigns.html (fn e => SOME ("@" ^ e)) (signs (renamed statement)))
  fun definition ({name, ...} : MKTDSLanguage.definition) =
    let val d = valOf (List.find (fn d => #name d = name) (MKTDSPedestal.definitions ()))
    in row ["Def", file_of name, name, linked (P.scope (MKTDSPedestal.concl (MKTDSPedestal.definition name (P.bound_names d))))] end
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
        "layer_programs", "truth_tables", "recursive_selector", "inner_", "invariant_", "letter_", "uniform_"]
  (* [WHY] MKTDSOwnConsistency has a symbol for the code of each definition that it needs. The outline shows those for the symbols of the axioms; the others are codes of codes, up to
     24000 characters long. *)
  fun code_of_code name = String.isPrefix "definition_of_" name andalso
    not (List.exists (fn {name = s, ...} : MKTDSLanguage.definition => "definition_of_" ^ s = name) MKTDSProofCodes.system_definitions)
  (* [WHY] mktds_symbol_programs.ML names the program for each symbol that it opens. The name stands for a long term that no theorem of the outline mentions. *)
  fun program_of_symbol name = String.isPrefix "program_of_" name andalso not (List.exists (fn s => s = name) (!reached))
  fun shown ({name, ...} : MKTDSLanguage.definition) =
    not (code_of_code name) andalso not (program_of_symbol name) andalso
    (not (List.exists (fn s => String.isPrefix ("mktds/mktds_" ^ s) (file_of name)) hidden) orelse List.exists (fn s => s = name) (!reached))
in
  val () = List.app definition (List.filter shown (List.filter (not o of_system) all))
  val () = List.app (fn {name, meaning, theorem, ...} : MKTDSTheorems.entry => row ["Thm", name, meaning, linked (P.theorem theorem)]) MKTDSTheorems.library_entries
  fun source file =
    let
      val from = TextIO.openIn file
      val text = TextIO.inputAll from before TextIO.closeIn from
      val shown = String.map (fn #"\t" => #" " | c => c) (MKTDSSourcePage.html [] text)
    in row ["File", file, "", String.concatWith "\f" (String.fields (fn c => c = #"\n") shown)] end
  (* the files of the system are not shown here: its own pages have their proofs *)
  val () = List.app source (List.filter (fn file => String.isSuffix ".mktds" file andalso not (List.exists (fn f => f = file) MKTDSTheorems.system_files)) (List.rev (!Libraries.loaded)))
  val () = TextIO.closeOut out
end;
