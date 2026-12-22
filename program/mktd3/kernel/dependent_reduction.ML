(**
  set_theory_prover/program/mktd3/kernel/dependent_reduction.ML
  Computation of MKTD3 kernel terms: one step of a recursor or projection, evaluation, normalization.
  Loaded after dependent_substitution.ML. Definitions are not unfolded here (dependent_definitions.ML).

  Every evaluation has a bound on its steps and stops with the exception EvalFuelExhausted (M5), so it
  terminates and never returns a partly evaluated term.
**)

structure DependentReduction =
struct

  open DependentSyntax
  open DependentSubstitution

  (* [WHY] M5 (ticket #8136): running out of steps is an error.  Until then
     evaluation returned the term reached, so a conversion check could compare a partly
     evaluated term without saying so.  Raising keeps conv sound and makes the limit visible. *)
  exception EvalFuelExhausted of int

  (* [WHY] Constructor computation is shared; callers own traversal order and
     fuel. This function performs no recursive evaluation or type checking. *)
  fun iotaStep term =
    case term of
      Fst (Pair (a, _)) => SOME a
    | Snd (Pair (_, b)) => SOME b
    | Transport (_, _, _, _, Refl _, px) => SOME px
    | NatRec (_, b, _, NatLit 0) => SOME b
    | NatRec (p, b, s, NatLit k) =>
        if k > 0 then SOME (App (App (s, NatLit (k - 1)),
          NatRec (p, b, s, NatLit (k - 1)))) else NONE
    | NatRec (p, b, s, Succ k) =>
        SOME (App (App (s, k), NatRec (p, b, s, k)))
    | ListRec (_, _, b, _, Nil _) => SOME b
    | ListRec (a, p, b, s, Cons (_, x, xs)) =>
        SOME (App (App (App (s, x), xs), ListRec (a, p, b, s, xs)))
    | SumRec (_, _, _, l, _, InL (_, _, x)) => SOME (App (l, x))
    | SumRec (_, _, _, _, r, InR (_, _, x)) => SOME (App (r, x))
    (* W-comp: wrec(sup(x, s)) = e x s (fn y => wrec(s y)) (foundations, rules of W-types) *)
    | WRec (a, b, p, e, Sup (_, _, x, s)) =>
        let val y = fresh "child" (List.concat (List.map freeVars [a, b, p, e, x, s]))
        in SOME (App (App (App (e, x), s), Lam (y, App (b, x), WRec (a, b, p, e, App (s, Var y))))) end
    | TreeRec (_, _, l, _, Leaf (_, x)) => SOME (App (l, x))
    | TreeRec (a, p, l, b, Branch (_, x, y)) =>
        SOME (App (App (App (App (b, x), y),
          TreeRec (a, p, l, b, x)), TreeRec (a, p, l, b, y)))
    (* [WHY] False is a type of its own, not a name for (Pi (P : Prop) -> P): one constructor,
       false_intro : (Pi (P : Prop) -> P) -> False, and the eliminator false_elim : Pi (P : Prop) -> False -> P.
       Their types are DependentTypeChecker.falseRules; this is the computation rule. *)
    | App (App (Const "false_elim", goal), App (Const "false_intro", f)) => SOME (App (f, goal))
    | _ => NONE

  (* Bounded eager evaluation; full normal-order normalization is separate. *)
  fun evalFuel (fuel: int) (env: Env) (t: Term) : Term =
    let
      val budget = ref fuel
      fun step (cur: Term) : Term =
        if !budget <= 0 then raise EvalFuelExhausted fuel
        else
          let
            val _ = budget := !budget - 1
          in
            case cur of
              Var x =>
                (case List.find (fn (v, _) => v = x) env of
                  SOME (_, value) => step value
                | NONE => Var x)

            | Const c =>
                (case List.find (fn (v, _) => v = c) env of
                  SOME (_, value) => step value
                | NONE => Const c)

            | App (e1, e2) =>
                let
                  val e1' = step e1
                  val e2' = step e2
                in
                  case e1' of
                    Lam (x, _, body) =>
                      step (subst x e2' body)
                  | Const "fst" =>
                      step (Fst e2')
                  | Const "snd" =>
                      step (Snd e2')
                  (* [WHY] M1 (2026-12-03): the pair (a, b) is no longer rewritten here to
                     DOPair a b; it is the registered operator definition Pair below, so
                     it is listed in the definition footprint like every other definition. *)
                  (* [WHY] Membership in EmptySet and V is no longer built in here: it is the
                     registered definitions In_EmptySet and In_V (definitionTable, #8096 step 2),
                     unfolded by conv like every other definition. *)
                  | _ =>
                      let val reduced = App (e1', e2')
                      in case iotaStep reduced of SOME result => step result | NONE => reduced end
                end

            | Fst e =>
                let val reduced = Fst (step e)
                in case iotaStep reduced of SOME result => step result | NONE => reduced end

            | Snd e =>
                let val reduced = Snd (step e)
                in case iotaStep reduced of SOME result => step result | NONE => reduced end

            | Transport (a, p, x, y, e, px) =>
                let val reduced = Transport (a, p, x, y, step e, px)
                in case iotaStep reduced of SOME result => step result | NONE => reduced end

            | NatRec (p, base, stepFn, target) =>
                let val target' = step target
                    val reduced = NatRec (p, base, stepFn, target')
                in case iotaStep reduced of
                     SOME result => step result
                   | NONE => (case target' of NatLit _ => reduced
                       | _ => NatRec (step p, step base, step stepFn, target'))
                end

            | TSum (a, b) => TSum ((step a), (step b))
            | InL (a, b, x) => InL ((step a), (step b), (step x))
            | InR (a, b, x) => InR ((step a), (step b), (step x))
            | TW (a, b) => TW (step a, step b)
            | Sup (a, b, x, s) => Sup (step a, step b, step x, step s)
            | WRec (a, b, p, e, t) =>
                let val target' = step t
                    val reduced = WRec (a, b, p, e, target')
                in case iotaStep reduced of
                     SOME result => step result
                   | NONE => WRec (step a, step b, step p, step e, target')
                end
            | TTree a => TTree (step a)
            | Leaf (a, x) => Leaf ((step a), (step x))
            | Branch (a, l, r) => Branch ((step a), (step l), (step r))
            | SumRec (a, b, p, l, r, v) =>
                let val target' = step v
                    val reduced = SumRec (a, b, p, l, r, target')
                in case iotaStep reduced of
                     SOME result => step result
                   | NONE => SumRec (step a, step b, step p, step l, step r, target')
                end
            | TreeRec (a, p, l, b, t) =>
                let val target' = step t
                    val reduced = TreeRec (a, p, l, b, target')
                in case iotaStep reduced of
                     SOME result => step result
                   | NONE => TreeRec (step a, step p, step l, step b, target')
                end
            | TList a => TList (step a)
            | Nil a => Nil (step a)
            | Cons (a, h, t) => Cons (step a, step h, step t)
            | ListRec (a, p, b, s, target) =>
                let val target' = step target
                    val reduced = ListRec (a, p, b, s, target')
                in case iotaStep reduced of
                     SOME result => step result
                   | NONE => ListRec (step a, step p, step b, step s, target')
                end
            | Let (x, _, e1, e2) =>
                let val v1 = step e1 in
                  step (subst x v1 e2)
                end

            | Succ n =>
                (case step n of
                   NatLit k =>
                     if k < 0 then Succ (NatLit k)
                     else (NatLit (k + 1) handle Overflow => Succ (NatLit k))
                 | n' => Succ n')
            | Pair (a, b) => Pair (step a, step b)
            | Pi (x, a, b) => Pi (x, step a, step b)
            | Sigma (x, a, b) => Sigma (x, step a, step b)
            | Id (a, u, v) => Id (step a, step u, step v)
            | other => other
          end
    in
      step t
    end

  (* Default evaluation with generous 20,000-step fuel guard *)
  fun eval (env: Env) (t: Term) : Term =
    evalFuel 20000 env t

  (* Full computational normalization. The caller supplies one shared budget;
     no recursive subterm or conversion phase can silently reset it. Definitions
     are unfolded separately: opaque set-theory constants are not algorithms. *)
  fun makeNormalizer tick (env: Env) =
    let
      val envNames = List.map #1 env
      val envFree = List.concat (List.map (freeVars o #2) env)
      fun member x xs = List.exists (fn y => y = x) xs
      (* Reduce the elimination spine before normalizing binder bodies. This
         is normal-order reduction: discarded arguments need not normalize. *)
      fun head bound cur =
        let val _ = tick ()
            fun h t = head bound t
        in case cur of
          Var x => if member x bound then cur else
            (case List.find (fn (name, _) => name = x) env of
               SOME (_, value) => head [] value | NONE => cur)
        | Const c =>
            (case List.find (fn (name, _) => name = c) env of
               SOME (_, value) => head [] value | NONE => cur)
        | App (f, arg) =>
            (case h f of Lam (x, _, body) => h (subst x arg body)
             | Const "fst" => h (Fst arg)
             | Const "snd" => h (Snd arg)
             | f' =>
                 let val reduced = App (f', case f' of App (Const "false_elim", _) => h arg | _ => arg)
                 in case iotaStep reduced of SOME result => h result | NONE => reduced end)
        | Let (x, _, value, body) => h (subst x value body)
        | Fst p =>
            let val reduced = Fst (h p)
            in case iotaStep reduced of SOME result => h result | NONE => reduced end
        | Snd p =>
            let val reduced = Snd (h p)
            in case iotaStep reduced of SOME result => h result | NONE => reduced end
        | NatRec (p, b, s, t) =>
            let val reduced = NatRec (p, b, s, h t)
            in case iotaStep reduced of SOME result => h result | NONE => reduced end
        | SumRec (a, b, p, l, r, v) =>
            let val reduced = SumRec (a, b, p, l, r, h v)
            in case iotaStep reduced of SOME result => h result | NONE => reduced end
        | WRec (a, b, p, e, t) =>
            let val reduced = WRec (a, b, p, e, h t)
            in case iotaStep reduced of SOME result => h result | NONE => reduced end
        | TreeRec (a, p, l, b, t) =>
            let val reduced = TreeRec (a, p, l, b, h t)
            in case iotaStep reduced of SOME result => h result | NONE => reduced end
        | ListRec (a, p, b, s, t) =>
            let val reduced = ListRec (a, p, b, s, h t)
            in case iotaStep reduced of SOME result => h result | NONE => reduced end
        | Transport (a, p, x, y, e, px) =>
            let val reduced = Transport (a, p, x, y, h e, px)
            in case iotaStep reduced of SOME result => h result | NONE => reduced end
        | _ => cur end
      fun norm bound cur =
        let
          val _ = tick ()
          val cur = head bound cur
          fun n t = norm bound t
          fun binder ctor x a b =
            let
              val a' = n a
              (* A free variable inserted from the environment must stay free.
                 Constants keep their separate namespace even below a binder. *)
              val x' = if member x envFree orelse member x envNames
                       then fresh x (envNames @ envFree @ bound @ freeVars b @ freeVars a)
                       else x
              val b' = norm (x' :: bound) (if x = x' then b else subst x (Var x') b)
            in ctor (x', a', b') end
        in
          case cur of
            Var x => if member x bound then cur else
              (case List.find (fn (name, _) => name = x) env of
                 SOME (_, value) => norm [] value | NONE => cur)
          | Const c =>
              (case List.find (fn (name, _) => name = c) env of
                 SOME (_, value) => norm [] value | NONE => cur)
          | Pi (x, a, b) => binder Pi x a b
          | Sigma (x, a, b) => binder Sigma x a b
          | Lam (x, a, b) =>
              (case binder Lam x a b of
                 Lam (y, a', App (f, Var z)) =>
                   if y = z andalso not (member y (freeVars f)) then f
                   else Lam (y, a', App (f, Var z))
               | result => result)
          | App (f, arg) =>
              (case n f of
                 Lam (x, _, body) => n (subst x arg body)
               | Const "fst" => n (Fst arg)
               | Const "snd" => n (Snd arg)
               | f' =>
                   let val reduced = App (f', n arg)
                   in case iotaStep reduced of SOME result => n result | NONE => reduced end)
          | Let (x, _, value, body) => n (subst x value body)
          | Pair (a, b) => Pair (n a, n b)
          | Fst p =>
              let val reduced = Fst (n p)
              in case iotaStep reduced of SOME result => result | NONE => reduced end
          | Snd p =>
              let val reduced = Snd (n p)
              in case iotaStep reduced of SOME result => result | NONE => reduced end
          | TSum (a, b) => TSum ((n a), (n b))
          | InL (a, b, x) => InL ((n a), (n b), (n x))
          | InR (a, b, x) => InR ((n a), (n b), (n x))
          | TW (a, b) => TW (n a, n b)
          | Sup (a, b, x, s) => Sup (n a, n b, n x, n s)
          | WRec (a, b, p, e, t) =>
              let val target' = n t
                  val reduced = WRec (a, b, p, e, target')
              in case iotaStep reduced of
                   SOME result => n result
                 | NONE => WRec (n a, n b, n p, n e, target')
              end
          | TTree a => TTree (n a)
          | Leaf (a, x) => Leaf ((n a), (n x))
          | Branch (a, l, r) => Branch ((n a), (n l), (n r))
          | SumRec (a, b, p, l, r, v) =>
              let val target' = n v
                  val reduced = SumRec (a, b, p, l, r, target')
              in case iotaStep reduced of
                   SOME result => n result
                 | NONE => SumRec (n a, n b, n p, n l, n r, target')
              end
          | TreeRec (a, p, l, b, t) =>
              let val target' = n t
                  val reduced = TreeRec (a, p, l, b, target')
              in case iotaStep reduced of
                   SOME result => n result
                 | NONE => TreeRec (n a, n p, n l, n b, target')
              end
          | TList a => TList (n a)
          | Nil a => Nil (n a)
          | Cons (a, h, t) => Cons (n a, n h, n t)
          | ListRec (a, p, b, s, target) =>
              let val target' = n target
                  val reduced = ListRec (a, p, b, s, target')
              in case iotaStep reduced of
                   SOME result => n result
                 | NONE => ListRec (n a, n p, n b, n s, target')
              end
          | Id (a, x, y) => Id (n a, n x, n y)
          | Refl x => Refl (n x)
          | Succ x =>
              (case n x of
                 NatLit k => if k < 0 then Succ (NatLit k)
                             else (NatLit (k + 1) handle Overflow => Succ (NatLit k))
               | x' => Succ x')
          | NatRec (p, b, s, target) =>
              let val target' = n target
                  val reduced = NatRec (p, b, s, target')
              in case iotaStep reduced of
                   SOME result => n result
                 | NONE => NatRec (n p, n b, n s, target')
              end
          | Transport (a, p, x, y, e, px) =>
              let val e' = n e
                  val reduced = Transport (a, p, x, y, e', px)
              in case iotaStep reduced of
                   SOME result => n result
                 | NONE => Transport (n a, n p, n x, n y, e', n px)
              end
          | other => other
        end
    in norm [] end

  fun fuelCounter fuel =
    let val remaining = ref fuel in
      fn () => if !remaining <= 0 then raise EvalFuelExhausted fuel
               else remaining := !remaining - 1
    end

  fun normalizeFuel fuel env t = makeNormalizer (fuelCounter fuel) env t
  fun normalize env t = normalizeFuel 20000 env t

end;
