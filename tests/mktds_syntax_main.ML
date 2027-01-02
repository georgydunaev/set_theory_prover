(* tests/mktds_syntax_main.ML: mktds/mktds_syntax.ML and mktds/mktds_print.ML as a program from text to text, for tests/test_sml_to_obt.py. The input
   holds texts like mktds/library.mktds with a $ between two of them. For each the definitions are entered, and the statements with their side
   conditions are printed, as the pages show them and as codes, or the message of the refusal. Proofs are passed over, and so are `use` lines;
   the definitions of all texts are kept. *)
structure MKTDSSyntaxMain =
struct
  local open MKTDSLanguage MKTDSSyntax in
    fun code_var (V x) = x | code_var (MV x) = "?" ^ x
    fun code e =
      case e of
        Var x => code_var x
      | Meta (m, s) => m ^ (if s = Term then ":t" else ":f")
      | Sub (e, t, x) => "[" ^ code e ^ " " ^ code t ^ " " ^ code_var x ^ "]"
      | Node (s, xs, es) => "(" ^ String.concatWith " " (s :: List.map code_var xs @ List.map code es) ^ ")"
    fun passed depth =
      if at End then fail "qed expected"
      else if taken (Name "proof") then passed (depth + 1)
      (* [WHY] The translated program has natural numbers only: 0 - 1 is 0 there and ~1 here. *)
      else if taken (Name "qed") then (if depth = 0 then fail "proof expected" else if depth = 1 then passed_to_end () else passed (depth - 1))
      else (ignore (next ()); passed depth)
    and passed_to_end () = if taken (Mark ";") then () else if at End then fail "; expected" else (ignore (next ()); passed_to_end ())
    fun stated kind =
      let
        val _ = in_scheme := (kind = "scheme")
        val (s, m, p) = statement ()
        val known = if kind = "scheme" then conditions (metas p) else []
        val _ = MKTDSPedestal.sort_of p
        val q = evaluate known p
        val _ = passed 0
      in declared := s :: !declared;
         kind ^ " " ^ s ^ " \"" ^ m ^ "\" " ^ MKTDSPrint.scope q ^ String.concat (List.map (fn c => "; " ^ MKTDSPrint.condition c) known) ^ "\n  " ^ code q ^ "\n"
      end
    fun declaration () =
      let val from = here () val kind = name () in
        case kind of
          "definition" => let val (m, d) = a_definition from in "definition " ^ #name d ^ " \"" ^ m ^ "\" " ^ code (#body d) ^ "\n" end
        | "scheme" => stated kind
        | "theorem" => stated kind
        | "discouraged" => (passed_to_end (); "discouraged\n")
        | s => refuse (!source) from ("no declaration: " ^ s)
      end
    fun declarations out = if at End then String.concat (List.rev out) else declarations (declaration () :: out)
    fun outcome text =
      (begin text; List.app take [Name "theory", Name "MKTDS", Mark ";"]; uses (fn _ => NONE); declarations [])
      handle MKTDS m => "refused: " ^ m ^ "\n" | _ => "another exception\n"
  end
  fun main input = String.concatWith "----\n" (List.map outcome (String.fields (fn c => c = #"$") input))
end;
