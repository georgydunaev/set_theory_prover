(**
  set_theory_prover/program/obt/obt_typed_runtime.ML
  The values of the programs that obt_extract_typed.ML writes, and the terminal. The types are declared in
  experiments/cakeml/obt_platform_sml.ML for Poly/ML and in obt_platform_cakeml.cml for CakeML; this file is one source
  for both compilers, in the words that obt_runtime_shared.ML lists.
**)
structure ObtTypedRuntime =
struct
  open ObtStuck
  open ObtTypedPlatform
  val stringOfBytes = ObtPlatform.stringOfBytes
  val byteAt = ObtPlatform.byteAt

  (* the truth values. [WHY] CakeML has no expression `true`. *)
  val yes = 0 = 0
  val no = 0 = 1

  (* An argument of type 'a Th is a value (Now), or computed when it is looked at (Later): Todo, and Once if it is looked at
     once, by a tail call (ObtRuntime.forceTail says why). [WHY] Now is no reference: most arguments are values already, and
     a value that never changes costs the garbage collector less than a reference. *)
  fun delay f = Later (ObtPlatform.newRef (Todo f))
  fun once f = Later (ObtPlatform.newRef (Once f))

  (* [WHY] as in ObtRuntime.force: while it is computed, the cell does not hold what computes it *)
  fun busy () = raise Stuck "a value that needs itself"
  fun compute (r, f) = (r := Todo busy; let val v = f () in r := Done v; v end)
  fun force th =
    case th of
        Now v => v
      | Later r => (case !r of Done v => v | Todo f => compute (r, f) | Once f => compute (r, f))
  fun forceTail th =
    case th of
        Now v => v
      | Later r => (case !r of Done v => v | Once f => f () | Todo f => compute (r, f))

  (* ---- bytes and strings. B k: the byte with the code k. S s: the string s. ---- *)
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

  (* put a value in the place of an argument that is computed *)
  fun keep (th, v) = case th of Later r => r := Done v | Now _ => ()

  fun codeOf (u : UChar8 Th) = case force u of B k => k | v => let val k = code v in keep (u, B k); k end

  (* ---- the functions that ObtExtract.recognized finds; the reasons are at ObtRuntime.native ---- *)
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
              (_, NONE) => no
            | (NONE, SOME _) => yes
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
              (NONE, NONE) => let val u = S (stringOfBytes (List.rev seen)) in keep (a, u); keep (b, u); yes end
            | (SOME (u, x'), SOME (v, y')) =>
                let val j = codeOf u val k = codeOf v in j = k andalso go (x', y', j :: seen) end
            | _ => no
        end
      val v = force a
      val w = force b
    in
      case (v, w) of
          (S s, S t) => s = t
        | _ => go (rest v, rest w, [])
    end

  (* a and b after one another. NONE: one of them is a list of bytes, and the rules apply. [WHY] As lists, a text made from many parts is
     copied cell by cell for each part, and every comparison walks through the cells again. *)
  fun join (a, b) = let val v = force a val w = force b in case (v, w) of (S s, S t) => SOME (S (s ^ t)) | _ => NONE end

  (* the string of the codes below 256 in a list, all computed now, as its rules do *)
  fun pack l =
    let
      fun go (l, seen) =
        case force l of
            Nil => S (stringOfBytes (List.rev seen))
          | Cons (n, rest) => let val k = force n in go (rest, if k < 256 then IntInf.toInt k :: seen else seen) end
    in go (l, []) end

  fun known th =
    case th of
        Now v => SOME v
      | Later r => (case !r of Done v => SOME v | _ => NONE)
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

  (* ---- equality, for a rule with one premise twice. f compares two values of the type; ObtExtractTyped.sameFunction
     writes such a function for each type of the file. [WHY] Two parts that are one cell are equal without a look at them:
     terms share parts, and a comparison of every part would take exponentially many steps. ---- *)
  fun sameTh f (a, b) =
    let
      fun values () = let val v = force a val w = force b in f (v, w) end
    in
      case (a, b) of
          (Later r, Later q) => r = q orelse values ()
        | _ => values ()
    end
  fun noFunctions (_, _) = raise Stuck "functions are not compared"
  fun same_Bool () (x : bool, y : bool) = x = y
  fun same_Nat () (x : Nat, y : Nat) = x = y
  fun same_Bit () (x, y) = case (x, y) of (B0, B0) => yes | (B1, B1) => yes | _ => no
  fun same_UChar8 () (x, y) = code x = code y
  fun same_List e (x, y) =
    case (x, y) of
        (Nil, Nil) => yes
      | (Cons (h, t), Cons (k, u)) => sameTh e (h, k) andalso sameTh (same_List e) (t, u)
      | _ => no
  fun same_String () (x, y) = eqString (Now x, Now y)

  (* ---- the terminal, as obt_console.ML ---- *)
  fun typed () =
    delay (fn () => (ObtPlatform.flush ();
                     case ObtPlatform.readByte () of NONE => Nil | SOME k => Cons (Now (B k), typed ())))
  fun printed t =
    case t of
        S s => (ObtPlatform.write s; ObtPlatform.flush ())
      | Implode l =>
          (case force l of
               Nil => ObtPlatform.flush ()
             | Cons (u, rest) => (ObtPlatform.write (stringOfBytes [codeOf u]); printed (Implode rest)))
  fun run (main : String Th -> String) : unit = printed (main (Now (Implode (typed ()))))
end;
