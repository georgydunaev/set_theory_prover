(**
  set_theory_prover/program/obt/obt_console.ML
  Runs the program of a theory file in a terminal: `main` is a function from the text that is typed to
  the text that is printed, both strings: (implode l) with l the list of the bytes, each
  (uchar8 a b c d e f g h) of 8 bits b0 and b1, the highest first (program/obt/types.obt; ./obelisk run).

  [WHY] The theory file needs no input and output: the runtime computes a value when it is looked at,
  so the text is printed as far as it goes without the input, and a line is read when the program
  looks at its first character.
**)
structure ObtConsole =
struct
  open ObtRuntime

  val byteType : Th = now (C ("UChar8", []))
  val weights = [128, 64, 32, 16, 8, 4, 2, 1]

  fun byte (c : char) : V =
    C ("uchar8", List.map (fn w => now (C (if (Char.ord c div w) mod 2 = 1 then "b1" else "b0", []))) weights)

  fun code (v : V) : int =
    case v of
        C ("uchar8", bits) =>
          ListPair.foldl (fn (b, w, k) => case force b of
                                              C ("b1", []) => k + w
                                            | C ("b0", []) => k
                                            | other => raise Stuck ("a bit is not b0 or b1: " ^ show other))
                         0 (bits, weights)
      | _ => raise Stuck ("a byte is not (uchar8 ...): " ^ show v)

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
                          | SOME c => C ("cons", [byteType, now (byte c), typed ()])
              in kept := SOME v; v end
    in delay get end

  fun printedBytes (v : V) : unit =
    case v of
        C ("nil", _) => TextIO.flushOut TextIO.stdOut
      | C ("cons", [_, c, rest]) =>
          (TextIO.output1 (TextIO.stdOut, Char.chr (code (force c))); printedBytes (force rest))
      | _ => raise Stuck ("a string holds no list of bytes: " ^ show v)

  fun printed (v : V) : unit =
    case v of
        C ("implode", [l]) => printedBytes (force l)
      | _ => raise Stuck ("main gives no string: " ^ show v)

  fun run (main : Th list -> V) : unit = printed (main [now (C ("implode", [typed ()]))])
end
