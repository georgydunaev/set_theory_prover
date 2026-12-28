(**
  program/shared/libs/marked_names.ML
  Names of variables like \Gamma_{12} (display_name.ML) in a formula that a printer returns as one string.

  [WHY] What is shown is computed from the name in the syntax tree and never guessed from printed text (decision
  systems/display-names). But a printer returns text, and HTML, plain text and JSON show a subscript differently. So the
  printer marks each new name with two control characters, which no source file can write in a name, and the page replaces
  it: plain here, html in shared/html/displayed_names.ML. Text without a mark comes back as before.
  Load after display_name.ML.
**)

structure MarkedNames =
struct
  val (first, last) = (Char.chr 1, Char.chr 2)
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
  val plain = replaced (fn s => s) DisplayName.plain
end;
