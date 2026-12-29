(**
  set_theory_prover/program/mktd3/pedestal/dependent_eval.ML
  Definitional equality of MKTD3 pedestal terms (conv), and the structure DependentEval, through which the
  type checker and the library use the evaluator: it contains the structures of
    dependent_substitution.ML, dependent_reduction.ML, dependent_definitions.ML,
  which are loaded before this file in this order.
**)

structure DependentEval =
struct

  open DependentSyntax
  open DependentSubstitution
  open DependentReduction
  open DependentDefinitions

  (* Full computational conversion plus bounded definition exposure. Shared
     fuel covers both operands and every repeated beta/delta phase. A closed
     formula may expose itself through comprehension: exhaustion is observable,
     not a negative result and not evidence for a normalization theorem. *)
  fun convFuel fuel env t1 t2 =
    let
      val tick = fuelCounter fuel
      val normal = makeNormalizer tick env
      fun same a b = a = b orelse alphaEq a b
      (* Expose definitions in a neutral elimination spine, without saturating
         binder bodies. E.g. In z V becomes In z (Kappa ...), then its registered
         membership rule becomes visible. Rigid constructor mismatches stop. *)
      fun expose t =
        let val _ = tick () in
          case lookupDefinition t of SOME u => u | NONE =>
          case t of
            App (f, x) => App (expose f, expose x)
          | SumRec (a, b, p, l, r, v) => SumRec (a, b, p, l, r, expose v)
          | WRec (a, b, p, e, t) => WRec (a, b, p, e, expose t)
          | TreeRec (a, p, l, b, t) => TreeRec (a, p, l, b, expose t)
          | ListRec (a, p, b, s, t) => ListRec (a, p, b, s, expose t)
          | Fst x => Fst (expose x)
          | Snd x => Snd (expose x)
          | NatRec (p, z, st, n) => NatRec (p, z, st, expose n)
          | Transport (t, p, x, y, e, px) => Transport (t, p, x, y, expose e, px)
          | _ => t
        end
      fun loop a b =
        let
          val _ = tick ()
          fun both xs ys = ListPair.allEq (fn (x, y) => loop x y) (xs, ys)
          fun binders x a1 b1 y a2 b2 =
            let val z = fresh "%conv" (x :: y :: freeVars b1 @ freeVars b2)
            in loop a1 a2 andalso loop (subst x (Var z) b1) (subst y (Var z) b2) end
          (* Uniqueness of pairs: p and (fst p, snd p) are the same element of a Sigma.
             [WHY] Only for a p that computes no further, so that no comparison goes back to itself: each step
             takes one Pair away. In the model an element of a Sigma is a pair, and all proofs of an And are one. *)
          fun neutral t = case t of
              Var _ => true | App _ => true | Fst _ => true | Snd _ => true | SumRec _ => true | TreeRec _ => true
            | WRec _ => true | ListRec _ => true | NatRec _ => true | Transport _ => true
            (* an opaque constant; a defined one is unfolded below (GitHub #209) *)
            | Const _ => not (Option.isSome (lookupDefinition t))
            | _ => false
          fun parts x y p = loop x (normal (Fst p)) andalso loop y (normal (Snd p))
          fun structural () = case (a, b) of
              (Pi (x, a1, b1), Pi (y, a2, b2)) => binders x a1 b1 y a2 b2
            | (Sigma (x, a1, b1), Sigma (y, a2, b2)) => binders x a1 b1 y a2 b2
            | (Lam (x, a1, b1), Lam (y, a2, b2)) => binders x a1 b1 y a2 b2
            | (App (f, x), App (g, y)) => both [f, x] [g, y]
            | (Pair (x, y), Pair (u, v)) => both [x, y] [u, v]
            | (Pair (x, y), p) => neutral p andalso parts x y p
            | (p, Pair (x, y)) => neutral p andalso parts x y p
            | (Id (t, x, y), Id (u, v, w)) => both [t, x, y] [u, v, w]
            | (TSum (a, b), TSum (a2, b2)) => both [a, b] [a2, b2]
            | (InL (a, b, x), InL (a2, b2, x2)) => both [a, b, x] [a2, b2, x2]
            | (InR (a, b, x), InR (a2, b2, x2)) => both [a, b, x] [a2, b2, x2]
            | (SumRec (a, b, p, l, r, v), SumRec (a2, b2, p2, l2, r2, v2)) => both [a, b, p, l, r, v] [a2, b2, p2, l2, r2, v2]
            | (TTree a, TTree a2) => both [a] [a2]
            | (TW (a, b), TW (a2, b2)) => both [a, b] [a2, b2]
            | (Sup (a, b, x, s), Sup (a2, b2, x2, s2)) => both [a, b, x, s] [a2, b2, x2, s2]
            | (WRec (a, b, p, e, t), WRec (a2, b2, p2, e2, t2)) => both [a, b, p, e, t] [a2, b2, p2, e2, t2]
            | (Leaf (a, x), Leaf (a2, x2)) => both [a, x] [a2, x2]
            | (Branch (a, l, r), Branch (a2, l2, r2)) => both [a, l, r] [a2, l2, r2]
            | (TreeRec (a, p, l, b, t), TreeRec (a2, p2, l2, b2, t2)) => both [a, p, l, b, t] [a2, p2, l2, b2, t2]
            | (TList x, TList y) => loop x y
            | (Nil x, Nil y) => loop x y
            | (Cons (a, h, t), Cons (b, j, u)) => both [a, h, t] [b, j, u]
            | (ListRec (a, p, z, st, t), ListRec (b, q, w, step, u)) => both [a, p, z, st, t] [b, q, w, step, u]
            | (Succ x, Succ y) => loop x y
            | (Fst x, Fst y) => loop x y
            | (Snd x, Snd y) => loop x y
            | (Refl x, Refl y) => loop x y
            | (NatRec (p, z, st, n), NatRec (q, w, step, m)) => both [p, z, st, n] [q, w, step, m]
            | (Transport (t, p, x, y, e, px), Transport (u, q, v, w, f, qv)) =>
                both [t, p, x, y, e, px] [u, q, v, w, f, qv]
            | _ => false
        in
          same a b orelse structural () orelse
          (* Compare common subterms before exposing definitions. In particular,
             R = isSet(K) /\ R can be compared after one unfolding without
             expanding the shared R forever. *)
          (case (lookupDefinition a, lookupDefinition b) of
             (SOME u, SOME v) => loop (normal u) (normal v)
           | (SOME u, NONE) => loop (normal u) b
           | (NONE, SOME v) => loop a (normal v)
           | (NONE, NONE) =>
               let val a' = normal (expose a)
                   val b' = normal (expose b)
               in if same a a' andalso same b b' then false else loop a' b' end)
        end

    in loop (normal t1) (normal t2) end

  fun conv env t1 t2 = convFuel 20000 env t1 t2

end;
