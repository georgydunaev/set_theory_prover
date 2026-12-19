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

  (* C (s, args): the symbol s with its arguments. L (k, f): an argument that binds k names.
     N k: the number k, that is (succ ... (succ 0)) with k times succ.
     [WHY] The notation of theory files gives 0 and succ a fixed meaning (a numeral is
     (succ ... 0)), and names are lists of character codes: as k nested symbols a number would
     make every comparison of names take as many steps as its codes are large. *)
  datatype V = C of string * Th list | L of int * (Th list -> V) | N of IntInf.int
  and Cell = Done of V | Todo of unit -> V
  withtype Th = Cell ref

  fun delay (f : unit -> V) : Th = ref (Todo f)
  fun now (v : V) : Th = ref (Done v)
  fun force (r : Th) : V =
    case !r of
        Done v => v
      | Todo f => let val v = f () in r := Done v; v end

  (* [WHY] The value of a rule whose right side is one of its arguments, such as
     (ite A true a b) = a: a tail call, which force is not (it keeps the value). A program in passing
     style computes all that follows inside such an argument, so force would keep a frame for every
     one until the end. An argument not yet computed is then computed again where it is shared. *)
  fun forceTail (r : Th) : V =
    case !r of
        Done v => v
      | Todo f => f ()

  (* (succ t): computes t, which a number does not leave for later *)
  fun succ (t : Th) : V =
    case force t of N k => N (k + 1) | v => C ("succ", [now v])

  (* the forms of a number: 0, and (succ t) with t *)
  fun isZero (v : V) = (case v of N k => k = 0 | C ("0", []) => true | _ => false)
  fun predecessor (v : V) : Th option =
    case v of
        N k => if k > 0 then SOME (now (N (k - 1))) else NONE
      | C ("succ", [t]) => SOME t
      | _ => NONE

  (* the number of a value, computing its succ ... 0; NONE for another form *)
  fun number (t : Th) : IntInf.int option =
    case force t of
        N k => SOME k
      | C ("0", []) => SOME 0
      | C ("succ", [u]) => Option.map (fn k => k + 1) (number u)
      | _ => NONE

  (* [WHY] The functions whose rules are those of equality, order, subtraction (0 below 0) and
     addition of numbers (obt_extract.ML recognizes them) compute here on integers; their rules
     would take a step for every succ. NONE: an argument is not a number, and the rules apply. *)
  fun native (kind : string) (args : Th list) : V option =
    let
      fun truth b = C (if b then "true" else "false", [])
      fun compute (m, n) =
        case kind of
            "eq" => SOME (truth (m = n))
          | "lt" => SOME (truth (m < n))
          | "minus" => SOME (N (if m > n then m - n else 0))
          | "plus" => SOME (N (m + n))
          | _ => NONE
    in
      case args of
          [a, b] =>
            (case force a of
                 N m => (case force b of
                             N n => compute (m, n)
                           | _ => (case number b of SOME n => compute (m, n) | NONE => NONE))
               | _ =>
                   (case number a of
                        NONE => NONE
                      | SOME m => (case number b of SOME n => compute (m, n) | NONE => NONE)))
        | _ => NONE
    end

  (* put the arguments for the names that an argument binds *)
  fun ap (L (k, f)) (args : Th list) =
        if length args = k then f args
        else raise Stuck ("a function of " ^ Int.toString k ^ " arguments applied to " ^ Int.toString (length args))
    | ap (C (s, _)) _ = raise Stuck ("the symbol " ^ s ^ " applied as a function")
    | ap (N _) _ = raise Stuck "a number applied as a function"

  (* two values are equal: the same symbol with equal arguments. Functions are not compared. *)
  fun same (a : Th, b : Th) : bool =
    a = b orelse
    (case (force a, force b) of
         (C (s, xs), C (t, ys)) => s = t andalso length xs = length ys andalso ListPair.all same (xs, ys)
       | (N k, N l) => k = l
       | (N _, C _) => false
       | (C _, N _) => false
       | _ => raise Stuck "two functions compared")

  (* the value in the notation of theory files; a number for succ ... 0 *)
  fun show (v : V) : string =
    let
      fun number (N k) n = SOME (IntInf.toString (k + IntInf.fromInt n))
        | number (C ("0", [])) n = SOME (Int.toString n)
        | number (C ("succ", [r])) n = number (force r) (n + 1)
        | number _ _ = NONE
    in
      case (number v 0, v) of
          (SOME n, _) => n
        | (NONE, C (s, [])) => s
        | (NONE, C (s, args)) => "(" ^ String.concatWith " " (s :: List.map (show o force) args) ^ ")"
        | (NONE, L (k, _)) => "(fun/" ^ Int.toString k ^ ")"
        | (NONE, N _) => raise Stuck "show"
    end
end
