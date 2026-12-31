(**
  set_theory_prover/program/experiments/cakeml/obt_typed_runtime_shared.ML
  experiments/obt_typed_runtime.ML in the words that Poly/ML and CakeML both accept (obt_runtime_shared.ML says which).
  What a function does and why is said in obt_typed_runtime.ML.
**)
structure ObtTypedRuntime =
struct
  open ObtStuck
  open ObtTypedPlatform
  val stringOfBytes = ObtPlatform.stringOfBytes
  val byteAt = ObtPlatform.byteAt

  fun delay f = Later (ObtPlatform.newRef (Todo f))
  fun once f = Later (ObtPlatform.newRef (Once f))

  fun busy () = raise Stuck "a value that needs itself"
  fun compute (r, f) = (r := Todo busy; let val v = f () in r := Done v; v end)
  fun convert (r, th, f) = let val v = f (ObtRuntime.force th) in r := Converted (th, v); v end
  fun force th =
    case th of
        Now v => v
      | Later r =>
          (case !r of Done v => v | Todo f => compute (r, f) | Once f => compute (r, f) | Converted (_, v) => v | Foreign (t, f) => convert (r, t, f))
  fun forceTail th =
    case th of
        Now v => v
      | Later r =>
          (case !r of Done v => v | Once f => f () | Todo f => compute (r, f) | Converted (_, v) => v | Foreign (t, f) => convert (r, t, f))

  fun bits u =
    case u of
        Bits bs => bs
      | B k =>
          let fun bit w = Now (if (k div w) mod 2 = 1 then B1 else B0)
          in (bit 128, bit 64, bit 32, bit 16, bit 8, bit 4, bit 2, bit 1) end

  fun bytesFrom (s, i) =
    delay (fn () => if i >= String.size s then Nil else Cons (Now (B (byteAt s i)), bytesFrom (s, i + 1)))
  fun bytes t = case t of S s => bytesFrom (s, 0) | Implode l => l

  fun code u =
    case u of
        B k => k
      | Bits (a, b, c, d, e, f, g, h) =>
          let fun add (x, n) = case force x of B1 => 2 * n + 1 | B0 => 2 * n
          in add (h, add (g, add (f, add (e, add (d, add (c, add (b, add (a, 0)))))))) end

  fun keep (th, v) = case th of Later r => r := Done v | Now _ => ()

  fun codeOf (u : UChar8 Th) = case force u of B k => k | v => let val k = code v in keep (u, B k); k end

  fun minusNat (m : Nat, n : Nat) : Nat = if m > n then m - n else 0
  fun timesNat (a : Nat Th, b : Nat Th) : Nat = let val m = force a in if m = 0 then 0 else m * force b end
  fun ord8 u : Nat = IntInf.fromInt (codeOf u)
  fun chr8 (n : Nat Th) = let val k = force n in if k < 256 then SOME (B (IntInf.toInt k)) else NONE end

  fun rest t = case t of S s => At (s, 0) | Implode l => Cells l
  fun next r =
    case r of
        At (s, i) => if i >= String.size s then NONE else SOME (Now (B (byteAt s i)), At (s, i + 1))
      | Cells l => (case force l of Nil => NONE | Cons (u, m) => SOME (u, Cells m))
  fun ltString (a, b) =
    let
      fun go (x, y) =
        let val nx = next x val ny = next y in
          case (nx, ny) of
              (_, NONE) => 0 = 1
            | (NONE, SOME _) => 0 = 0
            | (SOME (u, x'), SOME (v, y')) => let val j = codeOf u val k = codeOf v in j < k orelse (j = k andalso go (x', y')) end
        end
      val v = force a
      val w = force b
    in go (rest v, rest w) end
  fun eqString (a, b) =
    let
      fun go (x, y, seen) =
        let val nx = next x val ny = next y in
          case (nx, ny) of
              (NONE, NONE) => let val u = S (stringOfBytes (List.rev seen)) in keep (a, u); keep (b, u); 0 = 0 end
            | (SOME (u, x'), SOME (v, y')) =>
                let val j = codeOf u val k = codeOf v in j = k andalso go (x', y', j :: seen) end
            | _ => 0 = 1
        end
      val v = force a
      val w = force b
    in
      case (v, w) of
          (S s, S t) => s = t
        | _ => go (rest v, rest w, [])
    end

  fun known th =
    case th of
        Now v => SOME v
      | Later r => (case !r of Done v => SOME v | Converted (_, v) => SOME v | _ => NONE)

  fun fromCodes (codes : Nat List Th) =
    let
      fun go (l, seen) =
        case known l of
            SOME Nil => SOME (S (stringOfBytes (List.rev seen)))
          | SOME (Cons (n, rest)) =>
              (case known n of SOME k => if k < 256 then go (rest, IntInf.toInt k :: seen) else NONE | NONE => NONE)
          | NONE => NONE
    in go (codes, []) end
  fun charString (n : Nat Th) =
    case known n of SOME k => if k < 256 then SOME (S (stringOfBytes [IntInf.toInt k])) else NONE | NONE => NONE

  fun argumentTo f th =
    case th of
        Now _ => ObtRuntime.delay (fn () => f (force th))
      | Later r => (case !r of Foreign (t, _) => t | Converted (t, _) => t | _ => ObtRuntime.delay (fn () => f (force th)))
  fun argumentFrom f th =
    case !th of
        ObtRuntime.Done (ObtRuntime.N k) => Now (f (ObtRuntime.N k))
      | ObtRuntime.Done (ObtRuntime.B k) => Now (f (ObtRuntime.B k))
      | ObtRuntime.Done (ObtRuntime.C (c, [])) => Now (f (ObtRuntime.C (c, [])))
      | _ => Later (ObtPlatform.newRef (Foreign (th, f)))
  fun no name = raise Stuck ("no value of the type " ^ name)

  fun to_Bool () b = ObtRuntime.C (if b then "true" else "false", [])
  fun from_Bool () v = case v of ObtRuntime.C ("true", []) => 0 = 0 | ObtRuntime.C ("false", []) => 0 = 1 | _ => no "Bool"
  fun to_Nat () (n : Nat) = ObtRuntime.N n
  fun from_Nat () v : Nat = case ObtRuntime.number (ObtRuntime.now v) of SOME n => n | NONE => no "Nat"
  fun to_Bit () b = ObtRuntime.C (case b of B1 => "b1" | B0 => "b0", [])
  fun from_Bit () v = case v of ObtRuntime.C ("b1", []) => B1 | ObtRuntime.C ("b0", []) => B0 | _ => no "Bit"
  fun to_UChar8 () u =
    case u of
        B k => ObtRuntime.B k
      | Bits (a, b, c, d, e, f, g, h) => ObtRuntime.C ("uchar8", List.map (argumentTo (to_Bit ())) [a, b, c, d, e, f, g, h])
  fun from_UChar8 () v =
    case v of
        ObtRuntime.B k => B k
      | ObtRuntime.C ("uchar8", bs) =>
          (case List.map (argumentFrom (from_Bit ())) bs of [a, b, c, d, e, f, g, h] => Bits (a, b, c, d, e, f, g, h) | _ => no "UChar8")
      | _ => no "UChar8"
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
  fun to_String () t =
    case t of S s => ObtRuntime.S s | Implode l => ObtRuntime.C ("implode", [argumentTo (to_List byte) l])
  fun from_String () v =
    case v of
        ObtRuntime.S s => S s
      | ObtRuntime.C ("implode", [l]) => Implode (argumentFrom (from_List byte) l)
      | _ => no "String"

  fun typed () =
    delay (fn () => (ObtPlatform.flush ();
                     case ObtPlatform.readByte () of NONE => Nil | SOME k => Cons (Now (B k), typed ())))
  fun printed t =
    case t of
        S s => ObtPlatform.write s
      | Implode l =>
          (case force l of
               Nil => ObtPlatform.flush ()
             | Cons (u, rest) => (ObtPlatform.write (stringOfBytes [codeOf u]); printed (Implode rest)))
  fun run (main : String Th -> String) : unit = printed (main (Now (Implode (typed ()))))
end;
