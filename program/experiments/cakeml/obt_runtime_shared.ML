(**
  set_theory_prover/program/experiments/cakeml/obt_runtime_shared.ML
  obt/obt_runtime.ML and obt/obt_console.ML in the words that Poly/ML and CakeML both accept, on
  obt_platform_sml.ML or obt_platform_cakeml.cml. What a function does and why is said in obt/obt_runtime.ML; here
  stand only the reasons for writing it in this way.

  The common words: no function or fn with several clauses, no withtype, a comparison with a constructor's name only
  if it is capitalized, no name of a type variable in an annotation, library functions that both have.
  [WHY] CakeML computes the parts of a tuple and of an application from right to left, SML from left to right. Where two
  parts are computed that may not end, stop or read input, a let gives the order.
**)
structure ObtRuntime =
struct
  open ObtPlatform

  fun delay (f : unit -> V) : Th = newRef (Todo f)
  fun once (f : unit -> V) : Th = newRef (Once f)
  fun now (v : V) : Th = newRef (Done v)

  val busy = Todo (fn () => raise Stuck "a value that needs itself")
  fun force (r : Th) : V =
    case !r of
        Done v => v
      | Todo f => compute (r, f)
      | Once f => compute (r, f)
  and compute (r, f) = (r := busy; let val v = f () in r := Done v; v end)

  fun forceTail (r : Th) : V =
    case !r of
        Once f => f ()
      | _ => force r

  fun succ (t : Th) : V =
    case force t of N k => N (k + 1) | v => C ("succ", [now v])

  fun isZero (v : V) = (case v of N k => k = 0 | C ("0", []) => 0 = 0 | _ => 0 = 1)
  fun predecessor (v : V) =
    case v of
        N k => if k > 0 then SOME (now (N (k - 1))) else NONE
      | C ("succ", [t]) => SOME t
      | _ => NONE

  fun number (t : Th) =
    case force t of
        N k => SOME k
      | C ("0", []) => SOME 0
      | C ("succ", [u]) => Option.map (fn k => k + 1) (number u)
      | _ => NONE

  val weights = [128, 64, 32, 16, 8, 4, 2, 1]
  val byteType = now (C ("UChar8", []))

  fun bytesFrom (s, i) : Th =
    delay (fn () =>
      if i >= String.size s then C ("nil", [byteType])
      else C ("cons", [byteType, now (B (byteAt s i)), bytesFrom (s, i + 1)]))

  fun apart (v : V) : V =
    case v of
        S s => C ("implode", [bytesFrom (s, 0)])
      | B k => C ("uchar8", List.map (fn w => now (C (if (k div w) mod 2 = 1 then "b1" else "b0", []))) weights)
      | _ => v

  fun byteCode (t : Th) =
    case force t of
        B k => SOME k
      | C ("uchar8", bits) =>
          let
            fun add (bs, ws) k =
              case (bs, ws) of
                  ([], []) => SOME k
                | (b :: bs', w :: ws') =>
                    (case force b of
                         C ("b1", []) => add (bs', ws') (k + w)
                       | C ("b0", []) => add (bs', ws') k
                       | _ => NONE)
                | _ => NONE
          in case add (bits, weights) 0 of
                 SOME k => (t := Done (B k); SOME k)
               | NONE => NONE end
      | _ => NONE

  fun knownString (codes : Th) =
    let
      fun go (l, seen) =
        case !l of
            Done (C ("nil", [_])) => SOME (stringOfBytes (List.rev seen))
          | Done (C ("cons", [_, n, rest])) =>
              (case !n of
                   Done (N k) => if k < 256 then go (rest, IntInf.toInt k :: seen) else NONE
                 | _ => NONE)
          | _ => NONE
    in go (codes, []) end

  fun rest v = case v of S s => At (s, 0) | C ("implode", [l]) => Cells l | _ => raise Other
  fun next r =
    case r of
        At (s, i) => if i >= String.size s then NONE else SOME (now (B (byteAt s i)), At (s, i + 1))
      | Cells l =>
          (case force l of
               C ("nil", [_]) => NONE
             | C ("cons", [_, u, m]) => SOME (u, Cells m)
             | _ => raise Other)
  fun known u = case byteCode u of SOME k => k | NONE => raise Other
  fun eqString (a : Th, b : Th) =
    let
      fun go (x, y, seen) =
        let val nx = next x val ny = next y in
          case (nx, ny) of
              (NONE, NONE) =>
                let val v = Done (S (stringOfBytes (List.rev seen))) in a := v; b := v; 0 = 0 end
            | (SOME (u, x'), SOME (v, y')) =>
                let val j = known u val k = known v in j = k andalso go (x', y', j :: seen) end
            | _ => 0 = 1
        end
      val v = force a
      val w = force b
      fun other () = let val rv = rest v val rw = rest w in SOME (go (rv, rw, [])) end handle Other => NONE
    in
      case (v, w) of
          (S s, S t) => SOME (s = t)
        | _ => other ()
    end

  fun ltString (a : Th, b : Th) =
    let
      fun codes (s, t, i) =
        if i >= String.size t then 0 = 1 else if i >= String.size s then 0 = 0
        else let val j = byteAt s i val k = byteAt t i in j < k orelse (j = k andalso codes (s, t, i + 1)) end
      fun go (x, y) =
        let val nx = next x val ny = next y in
          case (nx, ny) of
              (_, NONE) => 0 = 1
            | (NONE, SOME _) => 0 = 0
            | (SOME (u, x'), SOME (v, y')) =>
                let val j = known u val k = known v in j < k orelse (j = k andalso go (x', y')) end
        end
      val v = force a
      val w = force b
      fun other () = let val rv = rest v val rw = rest w in SOME (go (rv, rw)) end handle Other => NONE
    in
      case (v, w) of
          (S s, S t) => SOME (codes (s, t, 0))
        | _ => other ()
    end

  (* the string of the codes below 256 in a list, all computed now, as its rules do; NONE: something is no list or no number *)
  fun pack (l : Th, seen) =
    case force l of
        C ("nil", [_]) => SOME (S (stringOfBytes (List.rev seen)))
      | C ("cons", [_, n, rest]) => (case number n of SOME k => pack (rest, if k < 256 then IntInf.toInt k :: seen else seen) | NONE => NONE)
      | _ => NONE

  fun native kind (args : Th list) =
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
        | ("ord8", [a]) => Option.map (fn k => N (IntInf.fromInt k)) (byteCode a)
        | ("chr8", [a]) =>
            (case number a of
                 SOME k => if k < 256 then SOME (B (IntInf.toInt k)) else NONE
               | NONE => NONE)
        | ("fromCodes", [l]) => Option.map (fn s => S s) (knownString l)
        | ("charString", [n]) =>
            (case !n of
                 Done (N k) => if k < 256 then SOME (S (stringOfBytes [IntInf.toInt k])) else NONE
               | _ => NONE)
        | ("times", [a, b]) =>
            (case number a of
                 NONE => NONE
               | SOME m => if m = 0 then SOME (N 0) else Option.map (fn n => N (m * n)) (number b))
        | (_, [a, b]) =>
            (case number a of
                 NONE => NONE
               | SOME m => (case number b of SOME n => compute (m, n) | NONE => NONE))
        | _ => NONE
    end

  fun ap (f : V) (args : Th list) =
    case f of
        L (k, g) =>
          if List.length args = k then g args
          else raise Stuck ("a function of " ^ Int.toString k ^ " arguments applied to " ^ Int.toString (List.length args))
      | C (s, _) => raise Stuck ("the symbol " ^ s ^ " applied as a function")
      | N _ => raise Stuck "a number applied as a function"
      | B _ => raise Stuck "a byte applied as a function"
      | S _ => raise Stuck "a string applied as a function"

  fun same (a : Th, b : Th) =
    a = b orelse
    let
      val v = force a
      val w = force b
      fun all (xs, ys) = case (xs, ys) of (x :: xs', y :: ys') => same (x, y) andalso all (xs', ys') | _ => 0 = 0
    in
      case (v, w) of
          (S s, S t) => s = t
        | (B k, B l) => k = l
        | (S s, _) => same (now (apart v), now w)
        | (_, S t) => same (now v, now (apart w))
        | (B k, _) => same (now (apart v), now w)
        | (_, B l) => same (now v, now (apart w))
        | (C (s, xs), C (t, ys)) => s = t andalso List.length xs = List.length ys andalso all (xs, ys)
        | (N k, N l) => k = l
        | (N _, C _) => 0 = 1
        | (C _, N _) => 0 = 1
        | _ => raise Stuck "two functions compared"
    end

  fun show (value : V) =
    let
      val v = apart value
      fun number u n =
        case u of
            N k => SOME (IntInf.toString (k + IntInf.fromInt n))
          | C ("0", []) => SOME (Int.toString n)
          | C ("succ", [r]) => number (force r) (n + 1)
          | _ => NONE
    in
      case number v 0 of
          SOME n => n
        | NONE =>
            (case v of
                 C (s, []) => s
               | C (s, args) => "(" ^ String.concatWith " " (s :: List.map (fn t => show (force t)) args) ^ ")"
               | L (k, _) => "(fun/" ^ Int.toString k ^ ")"
               | _ => raise Stuck "show")
    end
end;

structure ObtConsole =
struct
  open ObtRuntime

  fun typed () : Th =
    delay (fn () =>
      (flush ();
       case readByte () of
           NONE => C ("nil", [byteType])
         | SOME k => C ("cons", [byteType, now (B k), typed ()])))

  fun printedBytes (l : Th) : unit =
    case force l of
        C ("nil", _) => ()
      | C ("cons", [_, u, rest]) =>
          (case byteCode u of
               SOME k => write (stringOfBytes [k])
             | NONE => raise Stuck ("a byte is not (uchar8 ...) of bits: " ^ show (force u));
           printedBytes rest)
      | v => raise Stuck ("a string holds no list of bytes: " ^ show v)

  fun printed (v : V) : unit =
    (case v of
         S s => write s
       | C ("implode", [l]) => printedBytes l
       | _ => raise Stuck ("main gives no string: " ^ show v);
     flush ())

  fun run (main : Th list -> V) : unit = printed (main [now (C ("implode", [typed ()]))])
end;
