(* tests/nbgt_reader_main.ML: nbgt/nbgt_reader.ML and nbgt/nbgt_print.ML as a program from text to text, for tests/test_sml_to_obt.py.
   The input holds texts like nbgt/theorems.nbgt with a form feed between two of them. The first is printed as source_file prints it; for
   each of the others the theorems and their Hilbert steps are printed, or the message of the reader. *)
structure NBGTReaderMain =
struct
  fun refusal f text = f (NBGTReader.theorems_of_text text) handle NBGTLanguage.NBGT m => "refused: " ^ m ^ "\n" | _ => "another exception\n"
  fun shown (n, p) = n ^ " : " ^ NBGTPrint.ascii_formula (NBGTProof.concl p) ^ "\n" ^ String.concatWith "\n" (NBGTPrint.proof_lines p) ^ "\n"
  fun outcome theorems = String.concat (List.map shown theorems)
  fun main input =
    case String.fields (fn c => c = #"\012") input of
      first :: rest => String.concat (refusal NBGTPrint.source_file first :: List.map (fn t => "----\n" ^ refusal outcome t) rest)
    | [] => ""
end;
