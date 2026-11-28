(**
  set_theory_prover/program/dunaev_pairs.ML
  Dunaev Tagged Ordered Pairs Formalization in Standard ML.

  Target: Poly/ML and CakeML.
  Standard Kuratowski pairs (x, y) = {{x}, {x, y}} increase set-theoretic rank by 2:
    rank((x, y)) = max(rank(x), rank(y)) + 2.
  Dunaev tagged pairs formalize k-tuples using explicit distinguishing tags that
  preserve well-foundedness, rank hierarchy, and algebraic projections without
  spurious universe elevation.
**)

structure DunaevPairs =
struct

  datatype Tag =
      TagPair
    | TagTriple
    | TagKTuple of int
    | TagCustom of string

  datatype SetTerm =
      EmptySet
    | SVar of string
    | SConst of string
    | TaggedPair of Tag * SetTerm * SetTerm
    | TaggedTuple of Tag * SetTerm list

  exception PairError of string

  fun tagToString t =
    case t of
      TagPair => "<2>"
    | TagTriple => "<3>"
    | TagKTuple k => "<" ^ Int.toString k ^ ">"
    | TagCustom s => "<" ^ s ^ ">"

  fun termToString st =
    case st of
      EmptySet => "{}"
    | SVar x => x
    | SConst c => c
    | TaggedPair (t, a, b) =>
        tagToString t ^ "(" ^ termToString a ^ ", " ^ termToString b ^ ")"
    | TaggedTuple (t, elts) =>
        tagToString t ^ "(" ^ String.concatWith ", " (List.map termToString elts) ^ ")"

  (* First and second projections *)
  fun fst (p: SetTerm) : SetTerm =
    case p of
      TaggedPair (_, a, _) => a
    | TaggedTuple (_, a :: _) => a
    | _ => raise PairError "fst called on non-pair term"

  fun snd (p: SetTerm) : SetTerm =
    case p of
      TaggedPair (_, _, b) => b
    | TaggedTuple (_, _ :: b :: _) => b
    | _ => raise PairError "snd called on non-pair term"

  (* Projection at index i (0-indexed) *)
  fun proj (p: SetTerm) (i: int) : SetTerm =
    case p of
      TaggedPair (_, a, b) =>
        if i = 0 then a
        else if i = 1 then b
        else raise PairError ("proj index out of range: " ^ Int.toString i)
    | TaggedTuple (_, elts) =>
        (List.nth (elts, i)
         handle Subscript => raise PairError ("proj index out of range: " ^ Int.toString i))
    | _ => raise PairError "proj called on non-tuple term"

  (* Rank computation preserving well-foundedness: rank(p) = max(ranks) + 1 *)
  fun rank (t: SetTerm) : int =
    case t of
      EmptySet => 0
    | SVar _ => 1
    | SConst _ => 1
    | TaggedPair (_, a, b) =>
        1 + Int.max (rank a, rank b)
    | TaggedTuple (_, elts) =>
        1 + List.foldl (fn (e, acc) => Int.max (rank e, acc)) 0 elts

  (* Pair injectivity verification: <tag, a1, b1> = <tag, a2, b2> <-> a1 = a2 /\ b1 = b2 *)
  fun pairEq (p1: SetTerm, p2: SetTerm) : bool =
    case (p1, p2) of
      (TaggedPair (t1, a1, b1), TaggedPair (t2, a2, b2)) =>
        t1 = t2 andalso a1 = a2 andalso b1 = b2
    | (TaggedTuple (t1, elts1), TaggedTuple (t2, elts2)) =>
        t1 = t2 andalso elts1 = elts2
    | (EmptySet, EmptySet) => true
    | (SVar x, SVar y) => x = y
    | (SConst c1, SConst c2) => c1 = c2
    | _ => false

end;
