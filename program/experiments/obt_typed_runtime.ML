(**
  set_theory_prover/program/experiments/obt_typed_runtime.ML
  The values of the programs that obt_extract_typed.ML writes: SML types instead of the one type V of
  obt/obt_runtime.ML, and still an argument is computed when it is looked at.
  It needs obt/obt_runtime.ML for the values without an SML type. Method and measurements: obt_extract_typed.ML.dev.md.
**)
structure ObtTypedRuntime =
struct
  exception Stuck of string

  (* An argument of type 'a: a value, or computed when it is looked at (Todo and Once as in ObtRuntime).
     [WHY] Now is a constructor and no reference: most arguments are values already, and a value that never changes
     costs the garbage collector less than a reference. *)
  datatype 'a Th = Now of 'a | Later of 'a Cell ref
  and 'a Cell = Done of 'a | Todo of unit -> 'a | Once of unit -> 'a
  (* an argument that came from ObtRuntime.V by a conversion, before and after it is computed, with what it came from
     [WHY] When it goes back, that is what is given. A list that a loop hands to a function without an SML type and
     gets back would otherwise carry one more conversion for every step, and the loop take quadratic time. *)
    | Foreign of ObtRuntime.Th * (ObtRuntime.V -> 'a) | Converted of ObtRuntime.Th * 'a

  fun delay f = Later (ref (Todo f))
  fun once f = Later (ref (Once f))

  (* [WHY] as in ObtRuntime.force: while it is computed, the cell does not hold what computes it *)
  fun busy () = raise Stuck "a value that needs itself"
  fun compute (r, f) = (r := Todo busy; let val v = f () in r := Done v; v end)
  fun convert (r, th, f) = let val v = f (ObtRuntime.force th) in r := Converted (th, v); v end
  fun force (Now v) = v
    | force (Later r) =
        (case !r of Done v => v | Todo f => compute (r, f) | Once f => compute (r, f) | Converted (_, v) => v | Foreign (th, f) => convert (r, th, f))
  (* [WHY] as in ObtRuntime.forceTail: the value of an argument that is looked at once, by a tail call *)
  fun forceTail (Now v) = v
    | forceTail (Later r) =
        (case !r of Done v => v | Once f => f () | Todo f => compute (r, f) | Converted (_, v) => v | Foreign (th, f) => convert (r, th, f))

  (* The types that the notation of theory files gives a meaning, used if the file declares them in this form
     (ObtExtractTyped.standard). A Nat is an unbounded integer, no machine value (decision mktd3/number-types).
     B k: the byte with the code k. S s: the string s. *)
  type Nat = IntInf.int
  datatype Bit = B0 | B1
  datatype UChar8 = B of int | Bits of Bit Th * Bit Th * Bit Th * Bit Th * Bit Th * Bit Th * Bit Th * Bit Th
  datatype 'a List = Nil | Cons of 'a Th * 'a List Th
  datatype String = S of string | Implode of UChar8 List Th

  fun bits (Bits bs) = bs
    | bits (B k) =
        let fun bit w = Now (if (k div w) mod 2 = 1 then B1 else B0)
        in (bit 128, bit 64, bit 32, bit 16, bit 8, bit 4, bit 2, bit 1) end

  fun bytesFrom (s, i) : UChar8 List Th =
    delay (fn () => if i >= size s then Nil else Cons (Now (B (Char.ord (String.sub (s, i)))), bytesFrom (s, i + 1)))
  fun bytes (S s) = bytesFrom (s, 0)
    | bytes (Implode l) = l

  fun code (B k) = k
    | code (Bits (a, b, c, d, e, f, g, h)) =
        let fun add (x, n) = case force x of B1 => 2 * n + 1 | B0 => 2 * n
        in add (h, add (g, add (f, add (e, add (d, add (c, add (b, add (a, 0)))))))) end

  (* put a value in the place of an argument that is computed *)
  fun keep (Later r, v) = r := Done v
    | keep (Now _, _) = ()

  fun codeOf (u : UChar8 Th) = case force u of B k => k | v => let val k = code v in keep (u, B k); k end

  (* the functions that ObtExtract.recognized finds; the reasons are at ObtRuntime.native *)
  fun minusNat (m : Nat, n : Nat) : Nat = if m > n then m - n else 0
  fun timesNat (a, b) : Nat = let val m = force a : Nat in if m = 0 then 0 else m * force b end
  fun ord8 u : Nat = IntInf.fromInt (codeOf u)
  fun chr8 n = let val k = force n : Nat in if k < 256 then SOME (B (IntInf.toInt k)) else NONE end

  datatype Rest = At of string * int | Cells of UChar8 List Th
  fun rest (S s) = At (s, 0) | rest (Implode l) = Cells l
  fun next (At (s, i)) = if i >= size s then NONE else SOME (Now (B (Char.ord (String.sub (s, i)))), At (s, i + 1))
    | next (Cells l) = (case force l of Nil => NONE | Cons (u, m) => SOME (u, Cells m))
  fun ltString (a, b) =
    case (force a, force b) of
        (S s, S t) => String.compare (s, t) = LESS
      | (v, w) =>
          let
            fun go (x, y) =
              case (next x, next y) of
                  (_, NONE) => false
                | (NONE, SOME _) => true
                | (SOME (u, x'), SOME (v, y')) => let val j = codeOf u val k = codeOf v in j < k orelse (j = k andalso go (x', y')) end
          in go (rest v, rest w) end
  fun eqString (a, b) =
    case (force a, force b) of
        (S s, S t) => s = t
      | (v, w) =>
          let
            fun go (x, y, seen) =
              case (next x, next y) of
                  (NONE, NONE) => let val u = S (String.implode (List.rev seen)) in keep (a, u); keep (b, u); true end
                | (SOME (u, x'), SOME (v, y')) =>
                    let val j = codeOf u val k = codeOf v in j = k andalso go (x', y', Char.chr j :: seen) end
                | _ => false
          in go (rest v, rest w, []) end

  fun known (Now v) = SOME v
    | known (Later (ref (Done v))) = SOME v
    | known (Later (ref (Converted (_, v)))) = SOME v
    | known _ = NONE

  fun fromCodes (codes : Nat List Th) : String option =
    let
      fun go (l, seen) =
        case known l of
            SOME Nil => SOME (S (String.implode (List.rev seen)))
          | SOME (Cons (n, rest)) =>
              (case known n of SOME k => if k < 256 then go (rest, Char.chr (IntInf.toInt k) :: seen) else NONE | NONE => NONE)
          | NONE => NONE
    in go (codes, []) end
  fun charString (n : Nat Th) : String option =
    case known n of SOME k => if k < 256 then SOME (S (String.str (Char.chr (IntInf.toInt k)))) else NONE | NONE => NONE

  (* ---- to ObtRuntime.V and back, when they are looked at: ObtExtractTyped calls what has no SML type by these.
     (t0, to0, from0): the type A of a List A as a value, and the functions for its elements.
     [WHY] A value that is known already is converted later too, unless it has no arguments: converting it at once would go
     through a whole list for a function that looks at its first element. *)
  fun argumentTo _ (Later (ref (Foreign (th, _)))) = th
    | argumentTo _ (Later (ref (Converted (th, _)))) = th
    | argumentTo f th = ObtRuntime.delay (fn () => f (force th))
  fun argumentFrom f th =
    case !th of
        ObtRuntime.Done (v as ObtRuntime.N _) => Now (f v)
      | ObtRuntime.Done (v as ObtRuntime.B _) => Now (f v)
      | ObtRuntime.Done (v as ObtRuntime.C (_, [])) => Now (f v)
      | _ => Later (ref (Foreign (th, f)))
  fun no name = raise Stuck ("no value of the type " ^ name)

  fun to_Bool () b = ObtRuntime.C (if b then "true" else "false", [])
  fun from_Bool () (ObtRuntime.C ("true", [])) = true
    | from_Bool () (ObtRuntime.C ("false", [])) = false
    | from_Bool () _ = no "Bool"
  fun to_Nat () (n : Nat) = ObtRuntime.N n
  fun from_Nat () v : Nat = case ObtRuntime.number (ObtRuntime.now v) of SOME n => n | NONE => no "Nat"
  fun to_Bit () b = ObtRuntime.C (case b of B1 => "b1" | B0 => "b0", [])
  fun from_Bit () (ObtRuntime.C ("b1", [])) = B1
    | from_Bit () (ObtRuntime.C ("b0", [])) = B0
    | from_Bit () _ = no "Bit"
  fun to_UChar8 () (B k) = ObtRuntime.B k
    | to_UChar8 () (Bits (a, b, c, d, e, f, g, h)) = ObtRuntime.C ("uchar8", List.map (argumentTo (to_Bit ())) [a, b, c, d, e, f, g, h])
  fun from_UChar8 () (ObtRuntime.B k) = B k
    | from_UChar8 () (ObtRuntime.C ("uchar8", bs)) =
        (case List.map (argumentFrom (from_Bit ())) bs of [a, b, c, d, e, f, g, h] => Bits (a, b, c, d, e, f, g, h) | _ => no "UChar8")
    | from_UChar8 () _ = no "UChar8"
  fun to_List (t0, to0, from0) l =
    case l of
        Nil => ObtRuntime.C ("nil", [t0])
      | Cons (h, t) => ObtRuntime.C ("cons", [t0, argumentTo to0 h, argumentTo (to_List (t0, to0, from0)) t])
  fun from_List (t0, to0, from0) v =
    case v of
        ObtRuntime.C ("nil", [_]) => Nil
      | ObtRuntime.C ("cons", [_, h, t]) => Cons (argumentFrom from0 h, argumentFrom (from_List (t0, to0, from0)) t)
      | _ => no "List"
  val byte = (ObtRuntime.byteType, to_UChar8 (), from_UChar8 ())
  fun to_String () (S s) = ObtRuntime.S s
    | to_String () (Implode l) = ObtRuntime.C ("implode", [argumentTo (to_List byte) l])
  fun from_String () (ObtRuntime.S s) = S s
    | from_String () (ObtRuntime.C ("implode", [l])) = Implode (argumentFrom (from_List byte) l)
    | from_String () _ = no "String"

  (* the terminal, as obt/obt_console.ML *)
  fun typed () : UChar8 List Th =
    delay (fn () => (TextIO.flushOut TextIO.stdOut;
                     case TextIO.input1 TextIO.stdIn of NONE => Nil | SOME c => Cons (Now (B (Char.ord c)), typed ())))
  fun printed (S s) = TextIO.print s
    | printed (Implode l) =
        (case force l of
             Nil => TextIO.flushOut TextIO.stdOut
           | Cons (u, rest) => (TextIO.output1 (TextIO.stdOut, Char.chr (codeOf u)); printed (Implode rest)))
  fun run (main : String Th -> String) : unit = printed (main (Now (Implode (typed ()))))
end
