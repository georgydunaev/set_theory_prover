(* tests/mktd3_term_reader_main.ML: mktd3/theories/theory_reader.ML and the printer of terms as a program from text to text, for
   tests/test_sml_to_obt.py. The input holds texts of blocks `Thm NAME : TERM := TERM;` with a | between two of them; the blocks of each are printed
   again, or the message of the reader. *)
structure TermReaderMain =
struct
  fun shown (n, st, pr) = "Thm " ^ n ^ " : " ^ DependentSyntax.termToString st ^ "\n  := " ^ DependentSyntax.termToString pr ^ ";\n"
  fun outcome text =
    String.concat (List.map shown (TheoryReader.readTheory text)) handle TheoryReader.TheoryReadError m => "refused: " ^ m ^ "\n" | _ => "another exception\n"
  fun main input = String.concat (List.map (fn t => "----\n" ^ outcome t) (String.fields (fn c => c = #"|") input))
end;
