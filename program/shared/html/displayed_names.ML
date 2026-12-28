(* program/shared/html/displayed_names.ML: names of variables like \Gamma_{12} (shared/libs/display_name.ML) in a formula
   that a printer returns as one string.

   [WHY] What is shown is computed from the name in the syntax tree and never guessed from printed text (decision
   systems/display-names). But a printer returns text, and HTML, plain text and JSON show a subscript differently. So the printer
   marks each new name with two control characters, which no source file can write in a name, and html or plain replaces it.
   Text without a mark comes back as before.
   Loaded by shared/html/minimal_system_pages.ML and mktd3/site/dependent_html_common.ML, after html_common.ML. *)

use "shared/libs/display_name.ML";

structure DisplayedNames =
struct
  val (first, last) = (#"\001", #"\002")
  (* for a printer: the name of a variable *)
  fun mark x = if DisplayName.is_new x then String.str first ^ x ^ String.str last else x

  fun replaced outside name s =
    let
      fun piece p =
        let val (x, rest) = Substring.splitl (fn c => c <> last) (Substring.full p)
        in name (Substring.string x) ^ outside (Substring.string (Substring.triml 1 rest)) end
    in case String.fields (fn c => c = first) s of
           before_ :: pieces => outside before_ ^ String.concat (List.map piece pieces)
         | [] => ""
    end
  val html = replaced html_escape (DisplayName.html {old = html_escape, subscript = htSub})
  val plain = replaced (fn s => s) DisplayName.plain
end;
