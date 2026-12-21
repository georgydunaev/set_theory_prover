(**
  set_theory_prover/program/obt/obt_console.ML
  Runs the program of a theory file in a terminal: `main` is a function from the text that is typed to
  the text that is printed, both strings: (implode l) with l the list of the bytes, each
  (uchar8 a b c d e f g h) of 8 bits b0 and b1, the highest first (program/obt/types.obt; ./obelisk run).
  The runtime holds a byte as B and a string that is known to its end as S (obt_runtime.ML).

  [WHY] The theory file needs no input and output: the runtime computes a value when it is looked at,
  so the text is printed as far as it goes without the input, and a line is read when the program
  looks at its first character.
**)
structure ObtConsole =
struct
  open ObtRuntime

  (* [WHY] The reference keeps the character: ObtRuntime.forceTail may compute a shared argument
     twice, and a character can be read only once. *)
  fun typed () : Th =
    let
      val kept = ref NONE : V option ref
      fun get () =
        case !kept of
            SOME v => v
          | NONE =>
              let
                val _ = TextIO.flushOut TextIO.stdOut
                val v = case TextIO.input1 TextIO.stdIn of
                            NONE => C ("nil", [byteType])
                          | SOME c => C ("cons", [byteType, now (B (Char.ord c)), typed ()])
              in kept := SOME v; v end
    in delay get end

  fun printedBytes (l : Th) : unit =
    case force l of
        C ("nil", _) => ()
      | C ("cons", [_, u, rest]) =>
          (case byteCode u of
               SOME k => TextIO.output1 (TextIO.stdOut, Char.chr k)
             | NONE => raise Stuck ("a byte is not (uchar8 ...) of bits: " ^ show (force u));
           printedBytes rest)
      | v => raise Stuck ("a string holds no list of bytes: " ^ show v)

  fun printed (v : V) : unit =
    (case v of
         S s => TextIO.output (TextIO.stdOut, s)
       | C ("implode", [l]) => printedBytes l
       | _ => raise Stuck ("main gives no string: " ^ show v);
     TextIO.flushOut TextIO.stdOut)

  fun run (main : Th list -> V) : unit = printed (main [now (C ("implode", [typed ()]))])
end
