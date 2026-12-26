(** UnorderedConj: the conjunction of an UnorderedList of formulas.

The conjuncts are given as a collection, in any order: conj (ofList [B, A, C]) and
conj (ofList [C, A, B]) are the same formula, because an UnorderedList is sorted by the
global syntactic order (mktd1/pedestal/codec.ML.dev.md). The formula itself is the right-nested
binary conjunction of the sorted conjuncts, so the pedestal needs no new connective.

  ofList fs        the unordered list of the formulas fs (duplicates kept)
  conj u           A1 /\ (A2 /\ (... /\ An)) for u = {A1, ..., An}, n >= 1
  conjI ths        from theorems of A1 ... An (one context, any order): conj (ofList [A1..An])
  conjE u th f     from a theorem th of conj u and a conjunct f of u: the theorem of f
  conjuncts u th   every conjunct of u, from a theorem th of conj u, in u's order

[WHY no empty conjunction] It would be Top, and the pedestal has no rule introducing Top.
**)
local
  open GlobVar ThmWithPrf SeqKitBase
in
structure UnorderedConj =
struct
  val order = Sexp.compareBy Codec.enc_Truth_Expre_sion

  fun ofList (fs : Fm list) : Fm UnorderedList_t = UnorderedList.fromList order fs

  fun conjOf [] = err "UnorderedConj: empty conjunction"
    | conjOf [a] = a
    | conjOf (a :: rest) = And a (conjOf rest)

  fun conj (u : Fm UnorderedList_t) : Fm = conjOf (UnorderedList.toList u)

  fun conjI (ths : Thm list) : Thm =
    let
      fun build [] = err "UnorderedConj: empty conjunction"
        | build [th] = th
        | build (th :: rest) = andI th (build rest)
    in build (UnorderedList.sort (fn (a, b) => order (concl a, concl b)) ths) end

  (* [WHY u is an argument] conj {A, B /\ C} and conj {A, B, C} are the same formula, so the
     conjuncts cannot be read off the formula; u says how many there are. *)
  fun conjuncts (u : Fm UnorderedList_t) th =
    let fun walk th n = if n = 1 then [th] else andE1 th :: walk (andE2 th) (n - 1)
    in walk th (List.length (UnorderedList.toList u)) end

  fun conjE u th f =
    case List.find (fn t => order (concl t, f) = EQUAL) (conjuncts u th) of
        SOME t => t
      | NONE => err "UnorderedConj.conjE: not a conjunct"
end
end;
