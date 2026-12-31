(**
  set_theory_prover/program/obt/obt_runtime.ML
  The values of the programs that obt_extract.ML writes from a theory file.

  [WHY] A value is a symbol with its arguments, or a function of some arguments: the runtime knows
  no type, as the type checker knows none. An argument is computed when a rule looks at its form, not
  before: a computation rule of a theory file rewrites the outermost symbol first, and an argument it
  never looks at may not end (bool_rec chooses one of two branches).
  Language and method: obt_extract.ML.dev.md.
**)
structure ObtRuntime =
struct
  exception Stuck of string

  (* C (s, args): the symbol s with its arguments. L (k, f): an argument that binds k names.
     N k: the number k of any size (a Nat is no machine value, decision mktd3/number-types), that is (succ ... (succ 0)) with k times succ.
     B k: the byte k, 0 to 255, that is (uchar8 a b c d e f g h) with the bits of k, the highest first.
     S s: the string s, that is (implode l) with l the list of its bytes.
     [WHY] The notation of theory files gives 0, succ and a string literal a fixed meaning (a numeral
     is (succ ... 0)). As nested symbols, a number would make a comparison take as many steps as it is
     large, and a string eight steps for every byte. *)
  datatype V = C of string * Th list | L of int * (Th list -> V) | N of IntInf.int | B of int | S of string
  (* Todo f, Once f: the value is f (), not computed yet. Once f: the program looks at it one time. *)
  and Cell = Done of V | Todo of unit -> V | Once of unit -> V
  withtype Th = Cell ref

  fun delay (f : unit -> V) : Th = ref (Todo f)
  fun once (f : unit -> V) : Th = ref (Once f)
  fun now (v : V) : Th = ref (Done v)

  (* [WHY] While its value is computed, a Th no longer holds the function that computes it: that function holds
     all that its text names, which the program may not need any more. No Th needs itself: it is made after
     every Th that its function names. *)
  val busy = Todo (fn () => raise Stuck "a value that needs itself")
  fun force (r : Th) : V =
    case !r of
        Done v => v
      | Todo f => compute (r, f)
      | Once f => compute (r, f)
  and compute (r, f) = (r := busy; let val v = f () in r := Done v; v end)

  (* [WHY] The value of a rule whose right side is one of its arguments, such as
     (ite A true a b) = a. An argument Once f is computed by a tail call, which force is not (it keeps the
     value). A program in passing style computes all that follows inside such an argument, so force would keep
     a frame for every one until the end. The value of another argument is kept: it may be shared, and
     computing it again at every use can take exponentially many steps. *)
  fun forceTail (r : Th) : V =
    case !r of
        Once f => f ()
      | _ => force r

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

  val weights = [128, 64, 32, 16, 8, 4, 2, 1]
  val byteType : Th = now (C ("UChar8", []))

  (* the list of the bytes of s from number i on; a cell is made when it is looked at *)
  fun bytesFrom (s : string, i : int) : Th =
    delay (fn () =>
      if i >= size s then C ("nil", [byteType])
      else C ("cons", [byteType, now (B (Char.ord (String.sub (s, i)))), bytesFrom (s, i + 1)]))

  (* a byte or a string by its introduction form, for a rule that looks at it; another value as it is *)
  fun apart (v : V) : V =
    case v of
        S s => C ("implode", [bytesFrom (s, 0)])
      | B k => C ("uchar8", List.map (fn w => now (C (if (k div w) mod 2 = 1 then "b1" else "b0", []))) weights)
      | _ => v

  (* the code of a byte, computing its bits; NONE for another form *)
  fun byteCode (t : Th) : int option =
    case force t of
        B k => SOME k
      | C ("uchar8", bits) =>
          let
            fun add ([], []) k = SOME k
              | add (b :: bs, w :: ws) k =
                  (case force b of
                       C ("b1", []) => add (bs, ws) (k + w)
                     | C ("b0", []) => add (bs, ws) k
                     | _ => NONE)
              | add _ _ = NONE
          in case add (bits, weights) 0 of
                 SOME k => (t := Done (B k); SOME k)
               | NONE => NONE end
      | _ => NONE

  (* [WHY] The string of a list of codes that is computed already, to its end: as a list of bytes a name takes
     many cells for every character, and a program may keep it as long as it runs. Nothing is computed here,
     since the list may be typed, or not end: NONE, and the rules leave it for later. *)
  fun knownString (codes : Th) : string option =
    let
      fun go (l : Th, seen) =
        case !l of
            Done (C ("nil", [_])) => SOME (String.implode (List.rev seen))
          | Done (C ("cons", [_, n, rest])) =>
              (case !n of
                   Done (N k) => if k < 256 then go (rest, Char.chr (IntInf.toInt k) :: seen) else NONE
                 | _ => NONE)
          | _ => NONE
    in go (codes, []) end

  (* what is left of a string: from a number on, or the list of its bytes *)
  datatype Rest = At of string * int | Cells of Th
  exception Other

  (* [WHY] Two strings are compared as the rules do it, byte by byte and no further than the first
     difference: a string may be typed, or not end. Two equal strings are known to the end, and are
     kept as S. NONE: an argument is no string, and the rules apply. *)
  fun rest (S s) = At (s, 0) | rest (C ("implode", [l])) = Cells l | rest _ = raise Other
  fun next (At (s, i)) =
        if i >= size s then NONE else SOME (now (B (Char.ord (String.sub (s, i)))), At (s, i + 1))
    | next (Cells l) =
        (case force l of
             C ("nil", [_]) => NONE
           | C ("cons", [_, u, m]) => SOME (u, Cells m)
           | _ => raise Other)
  fun known (u : Th) : int = case byteCode u of SOME k => k | NONE => raise Other
  fun eqString (a : Th, b : Th) : bool option =
    let
      fun go (x, y, seen) =
        case (next x, next y) of
            (NONE, NONE) =>
              let val v = Done (S (String.implode (List.rev seen))) in a := v; b := v; true end
          | (SOME (u, x'), SOME (v, y')) =>
              let val j = known u val k = known v in j = k andalso go (x', y', Char.chr j :: seen) end
          | _ => false
    in
      case (force a, force b) of
          (S s, S t) => SOME (s = t)
        | (v, w) => (SOME (go (rest v, rest w, [])) handle Other => NONE)
    end

  (* the first string is before the second: the first different byte decides, as in the rules *)
  fun ltString (a : Th, b : Th) : bool option =
    let
      fun go (x, y) =
        case (next x, next y) of
            (_, NONE) => false
          | (NONE, SOME _) => true
          | (SOME (u, x'), SOME (v, y')) =>
              let val j = known u val k = known v in j < k orelse (j = k andalso go (x', y')) end
    in
      case (force a, force b) of
          (S s, S t) => SOME (String.compare (s, t) = LESS)
        | (v, w) => (SOME (go (rest v, rest w)) handle Other => NONE)
    end

  (* the string of the codes below 256 in a list, all computed now, as its rules do; NONE: something is no list or no number *)
  fun pack (l : Th, seen) =
    case force l of
        C ("nil", [_]) => SOME (S (String.implode (List.rev seen)))
      | C ("cons", [_, n, rest]) => (case number n of SOME k => pack (rest, if k < 256 then Char.chr (IntInf.toInt k) :: seen else seen) | NONE => NONE)
      | _ => NONE

  (* [WHY] The functions whose rules are those of equality, order, subtraction (0 below 0),
     addition and multiplication of numbers, of the code of a byte, the byte of a code, the equality and order of strings
     the string of given codes, and two strings joined
     (obt_extract.ML recognizes them) compute here on unbounded integers, bytes and SML strings; their rules would take a step
     for every succ and every bit. NONE: an argument has another form, and the rules apply. *)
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
      case (kind, args) of
          ("eqString", [a, b]) => Option.map truth (eqString (a, b))
        | ("join", [a, b]) => let val v = force a val w = force b in case (v, w) of (S s, S t) => SOME (S (s ^ t)) | _ => NONE end
        | ("pack", [l]) => pack (l, [])
        | ("ltString", [a, b]) => Option.map truth (ltString (a, b))
        | ("ord8", [a]) => Option.map (N o IntInf.fromInt) (byteCode a)
        | ("chr8", [a]) =>
            (case number a of
                 SOME k => if k < 256 then SOME (B (IntInf.toInt k)) else NONE
               | NONE => NONE)
        | ("fromCodes", [l]) => Option.map S (knownString l)
        | ("charString", [n]) =>
            (case !n of
                 Done (N k) => if k < 256 then SOME (S (String.str (Char.chr (IntInf.toInt k)))) else NONE
               | _ => NONE)
        | ("times", [a, b]) =>
            (* [WHY] 0 times b is 0 by a rule that does not look at b, which may not end or may be typed. *)
            (case number a of
                 NONE => NONE
               | SOME m => if m = 0 then SOME (N 0) else Option.map (fn n => N (m * n)) (number b))
        | (_, [a, b]) =>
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
    | ap (B _) _ = raise Stuck "a byte applied as a function"
    | ap (S _) _ = raise Stuck "a string applied as a function"

  (* two values are equal: the same symbol with equal arguments. Functions are not compared. *)
  fun same (a : Th, b : Th) : bool =
    a = b orelse
    (case (force a, force b) of
         (S s, S t) => s = t
       | (B k, B l) => k = l
       | (S s, w) => same (now (apart (S s)), now w)
       | (v, S t) => same (now v, now (apart (S t)))
       | (B k, w) => same (now (apart (B k)), now w)
       | (v, B l) => same (now v, now (apart (B l)))
       | (C (s, xs), C (t, ys)) => s = t andalso length xs = length ys andalso ListPair.all same (xs, ys)
       | (N k, N l) => k = l
       | (N _, C _) => false
       | (C _, N _) => false
       | _ => raise Stuck "two functions compared")

  (* the value in the notation of theory files; a number for succ ... 0 *)
  fun show (value : V) : string =
    let
      val v = apart value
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
        | (NONE, _) => raise Stuck "show"
    end
end
