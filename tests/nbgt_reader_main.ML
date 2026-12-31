(* tests/nbgt_reader_main.ML: nbgt/nbgt_reader.ML and nbgt/nbgt_print.ML as a program from text to text, for tests/test_sml_to_obt.py: it
   reads a file like nbgt/theorems.nbgt, proves its theorems with the pedestal and prints them, or the message of the reader. *)
structure NBGTReaderMain =
struct
  open NBGTLanguage
  fun main text =
    String.concat (List.map (fn (n, p) => n ^ " : " ^ NBGTPrint.ascii_formula (NBGTProof.concl p) ^ "\n") (NBGTReader.theorems_of_text text))
    handle NBGT m => "refused: " ^ m ^ "\n" | _ => "another exception\n"
end;
