(**
  set_theory_prover/program/obt/obt_runtime.ML
  The values of the programs that obt_extract.ML writes from a theory file.

  [WHY] A value is a symbol with its arguments, or a function of some arguments: the runtime knows
  no type, as the checker knows none. An argument is computed when a rule looks at its form, not
  before: a computation rule of a theory file rewrites the outermost symbol first, and an argument it
  never looks at may not end (bool_rec chooses one of two branches).
  Language and method: obt_extract.ML.dev.md.
**)
structure ObtRuntime =
struct
  exception Stuck of string

  (* C (s, args): the symbol s with its arguments. L (k, f): an argument that binds k names. *)
  datatype V = C of string * Th list | L of int * (Th list -> V)
  and Cell = Done of V | Todo of unit -> V
  withtype Th = Cell ref

  fun delay (f : unit -> V) : Th = ref (Todo f)
  fun now (v : V) : Th = ref (Done v)
  fun force (r : Th) : V =
    case !r of
        Done v => v
      | Todo f => let val v = f () in r := Done v; v end

  (* put the arguments for the names that an argument binds *)
  fun ap (L (k, f)) (args : Th list) =
        if length args = k then f args
        else raise Stuck ("a function of " ^ Int.toString k ^ " arguments applied to " ^ Int.toString (length args))
    | ap (C (s, _)) _ = raise Stuck ("the symbol " ^ s ^ " applied as a function")

  (* two values are equal: the same symbol with equal arguments. Functions are not compared. *)
  fun same (a : Th, b : Th) : bool =
    a = b orelse
    (case (force a, force b) of
         (C (s, xs), C (t, ys)) => s = t andalso length xs = length ys andalso ListPair.all same (xs, ys)
       | _ => raise Stuck "two functions compared")

  (* the value in the notation of theory files; a number for succ ... 0 *)
  fun show (v : V) : string =
    let
      fun number (C ("0", [])) n = SOME n
        | number (C ("succ", [r])) n = number (force r) (n + 1)
        | number _ _ = NONE
    in
      case (number v 0, v) of
          (SOME n, _) => Int.toString n
        | (NONE, C (s, [])) => s
        | (NONE, C (s, args)) => "(" ^ String.concatWith " " (s :: List.map (show o force) args) ^ ")"
        | (NONE, L (k, _)) => "(fun/" ^ Int.toString k ^ ")"
    end
end
