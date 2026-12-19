(**
  set_theory_prover/program/obt/obt_console.ML
  Runs the program of a theory file in a terminal: `main` is a function from the text that is typed to
  the text that is printed, both as lists of the codes of their characters (./obelisk run).

  [WHY] The theory file needs no input and output: the runtime computes a value when it is looked at,
  so the text is printed as far as it goes without the input, and a line is read when the program
  looks at its first character.
**)
structure ObtConsole =
struct
  open ObtRuntime

  val natType : Th = now (C ("Nat", []))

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
                            NONE => C ("nil", [natType])
                          | SOME c => C ("cons", [natType, now (N (IntInf.fromInt (Char.ord c))), typed ()])
              in kept := SOME v; v end
    in delay get end

  fun printed (v : V) : unit =
    case v of
        C ("nil", _) => TextIO.flushOut TextIO.stdOut
      | C ("cons", [_, c, rest]) =>
          (case number c of
               SOME k => (TextIO.output1 (TextIO.stdOut, Char.chr (IntInf.toInt k)); printed (force rest))
             | NONE => raise Stuck "a character is not a number")
      | _ => raise Stuck ("main gives no text: " ^ show v)

  fun run (main : Th list -> V) : unit = printed (main [typed ()])
end
