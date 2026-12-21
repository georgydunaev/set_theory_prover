(**
  set_theory_prover/program/mktd3/kernel/dependent_eval.ML
  Substitution, Normalization, and Definitional Equality for Dependent Terms.

  FEATURES & GUARANTEES:
  1. Capture-Avoiding Substitution: Detects variable capture and performs
     alpha-renaming of binders to guaranteed fresh names.
  2. Fuel-Bounded Evaluation: WHNF reduction stops with the exception EvalFuelExhausted
     after 20,000 steps (M5, 2026-12-03), so evaluation terminates and never returns a
     partly evaluated term.
  3. Sound Alpha-Equivalence: Compares bound scopes via de Bruijn variable
     correspondence environments without variable conflation.
**)

structure DependentEval =
struct

  open DependentSyntax

  type Env = (string * Term) list

  (* Free variable analysis *)
  fun freeVars (t: Term) : string list =
    case t of
      Var x => [x]
    | Const _ => []
    | Universe _ => []
    | SmallUniverse _ => []
    | TProp => []
    | TSet => []
    | TClass => []
    | TNat => []
    | TSum (a, b) => List.concat (List.map freeVars [a, b])
    | InL (a, b, x) => List.concat (List.map freeVars [a, b, x])
    | InR (a, b, x) => List.concat (List.map freeVars [a, b, x])
    | SumRec (a, b, p, l, r, v) => List.concat (List.map freeVars [a, b, p, l, r, v])
    | TW (a, b) => List.concat (List.map freeVars [a, b])
    | Sup (a, b, x, s) => List.concat (List.map freeVars [a, b, x, s])
    | WRec (a, b, p, e, t) => List.concat (List.map freeVars [a, b, p, e, t])
    | TTree a => List.concat (List.map freeVars [a])
    | Leaf (a, x) => List.concat (List.map freeVars [a, x])
    | Branch (a, l, r) => List.concat (List.map freeVars [a, l, r])
    | TreeRec (a, p, l, b, t) => List.concat (List.map freeVars [a, p, l, b, t])
    | TList a => freeVars a
    | Nil a => freeVars a
    | Cons (a, h, t) => List.concat (List.map freeVars [a, h, t])
    | ListRec (a, p, b, st, t) => List.concat (List.map freeVars [a, p, b, st, t])
    | NatLit _ => []
    | Succ n => freeVars n
    | Pi (x, a, b) =>
        freeVars a @ List.filter (fn y => y <> x) (freeVars b)
    | Sigma (x, a, b) =>
        freeVars a @ List.filter (fn y => y <> x) (freeVars b)
    | Id (a, u, v) => freeVars a @ freeVars u @ freeVars v
    | Lam (x, a, b) =>
        freeVars a @ List.filter (fn y => y <> x) (freeVars b)
    | App (e1, e2) => freeVars e1 @ freeVars e2
    | Pair (e1, e2) => freeVars e1 @ freeVars e2
    | Fst e => freeVars e
    | Snd e => freeVars e
    | Transport (a, p, x, y, e, px) => List.concat (List.map freeVars [a, p, x, y, e, px])
    | Refl e => freeVars e
    | NatRec (p, b, s, target) =>
        freeVars p @ freeVars b @ freeVars s @ freeVars target
    | Let (x, ty, e1, e2) =>
        freeVars ty @ freeVars e1 @ List.filter (fn y => y <> x) (freeVars e2)

  (* Fresh variable generator avoiding all used names *)
  fun fresh (base: string) (used: string list) : string =
    let
      fun loop (i: int) =
        let val candidate = base ^ Int.toString i in
          if List.exists (fn u => u = candidate) used then loop (i + 1)
          else candidate
        end
    in
      if List.exists (fn u => u = base) used then loop 1 else base
    end

  (* Capture-avoiding substitution: t [x := replacement] *)
  fun subst (x: string) (replacement: Term) (t: Term) : Term =
    case t of
      Var y => if x = y then replacement else Var y
    | Const c => Const c
    | Universe i => Universe i
    | SmallUniverse i => SmallUniverse i
    | TProp => TProp
    | TSet => TSet
    | TClass => TClass
    | TNat => TNat
    | NatLit n => NatLit n
    | Succ n => Succ (subst x replacement n)
    | Pi (y, a, b) =>
        if x = y then Pi (y, subst x replacement a, b)
        else
          let
            val replFVs = freeVars replacement
          in
            if List.exists (fn fv => fv = y) replFVs andalso List.exists (fn fv => fv = x) (freeVars b) then
              let
                val y' = fresh y (replFVs @ freeVars b)
                val b' = subst y (Var y') b
              in
                Pi (y', subst x replacement a, subst x replacement b')
              end
            else
              Pi (y, subst x replacement a, subst x replacement b)
          end
    | Sigma (y, a, b) =>
        if x = y then Sigma (y, subst x replacement a, b)
        else
          let
            val replFVs = freeVars replacement
          in
            if List.exists (fn fv => fv = y) replFVs andalso List.exists (fn fv => fv = x) (freeVars b) then
              let
                val y' = fresh y (replFVs @ freeVars b)
                val b' = subst y (Var y') b
              in
                Sigma (y', subst x replacement a, subst x replacement b')
              end
            else
              Sigma (y, subst x replacement a, subst x replacement b)
          end
    | Id (a, u, v) =>
        Id (subst x replacement a, subst x replacement u, subst x replacement v)
    | Lam (y, a, body) =>
        if x = y then Lam (y, subst x replacement a, body)
        else
          let
            val replFVs = freeVars replacement
          in
            if List.exists (fn fv => fv = y) replFVs andalso List.exists (fn fv => fv = x) (freeVars body) then
              let
                val y' = fresh y (replFVs @ freeVars body)
                val body' = subst y (Var y') body
              in
                Lam (y', subst x replacement a, subst x replacement body')
              end
            else
              Lam (y, subst x replacement a, subst x replacement body)
          end
    | App (e1, e2) =>
        App (subst x replacement e1, subst x replacement e2)
    | Pair (e1, e2) =>
        Pair (subst x replacement e1, subst x replacement e2)
    | Fst e => Fst (subst x replacement e)
    | Snd e => Snd (subst x replacement e)
    | Transport (a, p, u, v, e, pu) =>
        Transport (subst x replacement a, subst x replacement p, subst x replacement u,
          subst x replacement v, subst x replacement e, subst x replacement pu)
    | TSum (a, b) => TSum ((subst x replacement a), (subst x replacement b))
    | InL (a, b, u) => InL ((subst x replacement a), (subst x replacement b), (subst x replacement u))
    | InR (a, b, u) => InR ((subst x replacement a), (subst x replacement b), (subst x replacement u))
    | SumRec (a, b, p, l, r, v) => SumRec ((subst x replacement a), (subst x replacement b), (subst x replacement p), (subst x replacement l), (subst x replacement r), (subst x replacement v))
    | TW (a, b) => TW (subst x replacement a, subst x replacement b)
    | Sup (a, b, u, s) => Sup (subst x replacement a, subst x replacement b, subst x replacement u, subst x replacement s)
    | WRec (a, b, p, e, t) => WRec (subst x replacement a, subst x replacement b, subst x replacement p, subst x replacement e, subst x replacement t)
    | TTree a => TTree (subst x replacement a)
    | Leaf (a, u) => Leaf ((subst x replacement a), (subst x replacement u))
    | Branch (a, l, r) => Branch ((subst x replacement a), (subst x replacement l), (subst x replacement r))
    | TreeRec (a, p, l, b, t) => TreeRec ((subst x replacement a), (subst x replacement p), (subst x replacement l), (subst x replacement b), (subst x replacement t))
    | TList a => TList (subst x replacement a)
    | Nil a => Nil (subst x replacement a)
    | Cons (a, h, t) => Cons (subst x replacement a, subst x replacement h, subst x replacement t)
    | ListRec (a, p, b, st, t) => ListRec (subst x replacement a, subst x replacement p,
        subst x replacement b, subst x replacement st, subst x replacement t)
    | Refl v => Refl (subst x replacement v)
    | NatRec (p, b, s, target) =>
        NatRec (subst x replacement p, subst x replacement b,
                subst x replacement s, subst x replacement target)
    | Let (y, ty, e1, e2) =>
        if x = y then
          Let (y, subst x replacement ty, subst x replacement e1, e2)
        else
          let
            val replFVs = freeVars replacement
          in
            if List.exists (fn fv => fv = y) replFVs andalso List.exists (fn fv => fv = x) (freeVars e2) then
              let
                val y' = fresh y (replFVs @ freeVars e2)
                val e2' = subst y (Var y') e2
              in
                Let (y', subst x replacement ty, subst x replacement e1, subst x replacement e2')
              end
            else
              Let (y, subst x replacement ty, subst x replacement e1, subst x replacement e2)
          end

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

  (* Sound Alpha Equivalence via Bound Variable Renaming Environment *)
  fun alphaEqEnv (renaming: (string * string) list) (t1: Term) (t2: Term) : bool =
    case (t1, t2) of
      (Universe i, Universe j) => i = j
    | (SmallUniverse i, SmallUniverse j) => i = j
    | (TProp, TProp) => true
    | (TSet, TSet) => true
    | (TClass, TClass) => true
    | (TNat, TNat) => true
    | (TSum (a, b), TSum (a2, b2)) => ListPair.allEq (fn (u, v) => alphaEqEnv renaming u v) ([a, b], [a2, b2])
    | (InL (a, b, x), InL (a2, b2, x2)) => ListPair.allEq (fn (u, v) => alphaEqEnv renaming u v) ([a, b, x], [a2, b2, x2])
    | (InR (a, b, x), InR (a2, b2, x2)) => ListPair.allEq (fn (u, v) => alphaEqEnv renaming u v) ([a, b, x], [a2, b2, x2])
    | (SumRec (a, b, p, l, r, v), SumRec (a2, b2, p2, l2, r2, v2)) => ListPair.allEq (fn (u, v) => alphaEqEnv renaming u v) ([a, b, p, l, r, v], [a2, b2, p2, l2, r2, v2])
    | (TTree a, TTree a2) => ListPair.allEq (fn (u, v) => alphaEqEnv renaming u v) ([a], [a2])
    | (TW (a, b), TW (a2, b2)) => ListPair.allEq (fn (u, v) => alphaEqEnv renaming u v) ([a, b], [a2, b2])
    | (Sup (a, b, x, s), Sup (a2, b2, x2, s2)) => ListPair.allEq (fn (u, v) => alphaEqEnv renaming u v) ([a, b, x, s], [a2, b2, x2, s2])
    | (WRec (a, b, p, e, t), WRec (a2, b2, p2, e2, t2)) => ListPair.allEq (fn (u, v) => alphaEqEnv renaming u v) ([a, b, p, e, t], [a2, b2, p2, e2, t2])
    | (Leaf (a, x), Leaf (a2, x2)) => ListPair.allEq (fn (u, v) => alphaEqEnv renaming u v) ([a, x], [a2, x2])
    | (Branch (a, l, r), Branch (a2, l2, r2)) => ListPair.allEq (fn (u, v) => alphaEqEnv renaming u v) ([a, l, r], [a2, l2, r2])
    | (TreeRec (a, p, l, b, t), TreeRec (a2, p2, l2, b2, t2)) => ListPair.allEq (fn (u, v) => alphaEqEnv renaming u v) ([a, p, l, b, t], [a2, p2, l2, b2, t2])
    | (TList a, TList b) => alphaEqEnv renaming a b
    | (Nil a, Nil b) => alphaEqEnv renaming a b
    | (Cons (a, h, t), Cons (b, j, u)) => ListPair.allEq (fn (x, y) => alphaEqEnv renaming x y) ([a, h, t], [b, j, u])
    | (ListRec (a, p, z, s, t), ListRec (b, q, w, st, u)) =>
        ListPair.allEq (fn (x, y) => alphaEqEnv renaming x y) ([a, p, z, s, t], [b, q, w, st, u])
    | (NatLit n1, NatLit n2) => n1 = n2
    | (Succ n1, Succ n2) => alphaEqEnv renaming n1 n2
    | (Var x, Var y) =>
        (* [WHY] SOUNDNESS (#8110, external report 2026-11-28): the innermost binder that binds
           x or y must bind both. Taking the first pair for x alone ignored that y may be bound
           again further in: with renaming [(B, P), (A, P)] both Var A and Var B matched Var P,
           so Pi A B (A -> B) was alpha-equal to Pi P P (P -> P) and a closed term of type
           False type-checked. *)
        let
          fun look [] = x = y
            | look ((x', y') :: rest) =
                if x' = x orelse y' = y then x' = x andalso y' = y else look rest
        in
          look renaming
        end
    | (Const c1, Const c2) => c1 = c2
    | (Pi (x, a1, b1), Pi (y, a2, b2)) =>
        alphaEqEnv renaming a1 a2 andalso
        alphaEqEnv ((x, y) :: renaming) b1 b2
    | (Sigma (x, a1, b1), Sigma (y, a2, b2)) =>
        alphaEqEnv renaming a1 a2 andalso
        alphaEqEnv ((x, y) :: renaming) b1 b2
    | (Id (a1, u1, v1), Id (a2, u2, v2)) =>
        alphaEqEnv renaming a1 a2 andalso
        alphaEqEnv renaming u1 u2 andalso
        alphaEqEnv renaming v1 v2
    | (Lam (x, a1, b1), Lam (y, a2, b2)) =>
        alphaEqEnv renaming a1 a2 andalso
        alphaEqEnv ((x, y) :: renaming) b1 b2
    | (Lam (x, _, Fst (Var x')), Const "fst") => x = x'
    | (Const "fst", Lam (y, _, Fst (Var y'))) => y = y'
    | (Lam (x, _, Snd (Var x')), Const "snd") => x = x'
    | (Const "snd", Lam (y, _, Snd (Var y'))) => y = y'
    | (Lam (x, _, App (f, Var x')), t2) =>
        x = x' andalso
        not (List.exists (fn v => v = x) (freeVars f)) andalso
        alphaEqEnv renaming f t2
    | (t1, Lam (y, _, App (g, Var y'))) =>
        y = y' andalso
        not (List.exists (fn v => v = y) (freeVars g)) andalso
        alphaEqEnv renaming t1 g
    | (App (f1, a1), App (f2, a2)) =>
        alphaEqEnv renaming f1 f2 andalso alphaEqEnv renaming a1 a2
    | (Pair (a1, b1), Pair (a2, b2)) =>
        alphaEqEnv renaming a1 a2 andalso alphaEqEnv renaming b1 b2
    | (Fst e1, Fst e2) => alphaEqEnv renaming e1 e2
    | (Snd e1, Snd e2) => alphaEqEnv renaming e1 e2
    | (Transport (a, p, x, y, e, px), Transport (b, q, u, v, f, qu)) =>
        ListPair.allEq (fn (l, r) => alphaEqEnv renaming l r)
          ([a, p, x, y, e, px], [b, q, u, v, f, qu])
    | (Refl v1, Refl v2) => alphaEqEnv renaming v1 v2
    | (NatRec (p1, b1, s1, t1), NatRec (p2, b2, s2, t2)) =>
        alphaEqEnv renaming p1 p2 andalso
        alphaEqEnv renaming b1 b2 andalso
        alphaEqEnv renaming s1 s2 andalso
        alphaEqEnv renaming t1 t2
    | (Let (x, ty1, e1a, e1b), Let (y, ty2, e2a, e2b)) =>
        alphaEqEnv renaming ty1 ty2 andalso
        alphaEqEnv renaming e1a e2a andalso
        alphaEqEnv ((x, y) :: renaming) e1b e2b
    | _ => false

  fun alphaEq (t1: Term) (t2: Term) : bool =
    alphaEqEnv [] t1 t2

  (* Structural conservative definition unfolding for MKTD3-system conversion *)
  (* [WHY] #8096 step 3: the existential of a formula is the impredicative
       exists x:A, B  :=  Pi (C : Prop), (Pi (x : A), B -> C) -> C,
     the same encoding as disjunction. It lives in TProp. A strong Sigma over a large carrier
     (Class) cannot live in TProp (large elimination from an impredicative sort is
     inconsistent), so formulas that used Sigma (x : Class) were not propositions. Sigma stays
     for data and for the conjunction of two propositions. *)
  fun existsP (x: string, a: Term, b: Term) : Term =
    let val c = fresh "C" (x :: freeVars a @ freeVars b) in
      Pi (c, TProp, Pi ("_", Pi (x, a, Pi ("_", b, Var c)), Var c))
    end

  (* ---------------------------------------------------------------------------
     Registered definitions (#8096 step 2). Conversion unfolds a constant only through
     this table; nothing else is built into conv. Parameters are written %1, %2, ...
     and the member of a membership definition %0. These are template names, not
     reserved user identifiers; instantiation is simultaneous capture-avoiding substitution.
       DefPred (c, n, body)       c %1 ... %n            ==  body
       DefMember (c, n, body)     %0 in (c %1 ... %n)    ==  body
       DefPairMember (c, n, body) (DOPair %x %y) in (c %1 ... %n) == body
       DefType (c, tys, body)     c %1 ... %n            ==  body, with %i : tys_i (a defined
                                                              type former, e.g. Iff on Prop)
     --------------------------------------------------------------------------- *)
  datatype Definition =
      DefPred of string * int * Term
    | DefMember of string * int * Term
    | DefPairMember of string * int * Term
    | DefMemberTyped of string * Term list * Term   (* membership definition whose parameters
                                                       are not all classes (types listed) *)
    | DefClass of string * Term                     (* a class constant defined as a class term *)
    | DefOperator of string * int * Term            (* c %1 ... %n == body, a class term (M1) *)
    | DefType of string * Term list * Term          (* c %1 ... %n == body, a proposition;
                                                       parameters of the listed types *)
    | DefTerm of string * Term * Term               (* c == body, a closed term of the given
                                                       type (data types built from W, #8226) *)


  (* [WHY] #8226: List A := W (Unit + A) arity, inl is nil (no child), inr a is cons a (one
     child, the tail). Parameterised by A : Type 0 as closed functions on Type 0. *)
  local
    val unitT = Const "Unit"
    val emptyT = Const "Empty"
    val A = Var "w_A"
    val labT = TSum (unitT, A)
    fun ar a = App (Const "ListArity", a)
    fun listT a = App (Const "ListW", a)
    fun kTy lab cod = Pi ("w_y", App (ar A, lab), cod)
    fun lamA body = Lam ("w_A", Universe 0, body)
  in
    val listDefinitions = [
      DefTerm ("ListArity", Pi ("w_A", Universe 0, Pi ("w_b", TSum (unitT, Var "w_A"), Universe 0)),
               lamA (Lam ("w_b", labT, SumRec (unitT, A, Lam ("w_b2", labT, Universe 0),
                                               Lam ("w_l", unitT, emptyT), Lam ("w_r", A, unitT), Var "w_b")))),
      DefTerm ("ListW", Pi ("w_A", Universe 0, Universe 0), lamA (TW (labT, ar A))),
      DefTerm ("NilW", Pi ("w_A", Universe 0, listT (Var "w_A")),
               lamA (Sup (labT, ar A, InL (unitT, A, Const "Tt"),
                          Lam ("w_e", emptyT, App (App (Const "EmptyElim", listT A), Var "w_e"))))),
      DefTerm ("ConsW", Pi ("w_A", Universe 0, Pi ("w_h", Var "w_A", Pi ("w_t", listT (Var "w_A"), listT (Var "w_A")))),
               lamA (Lam ("w_h", A, Lam ("w_t", listT A,
                 Sup (labT, ar A, InR (unitT, A, Var "w_h"), Lam ("w_u", unitT, Var "w_t")))))),
      (* IsNilW A l, HeadOrW A d l (d for nil), TailW A l (nil for nil) compute by wrec *)
      DefTerm ("IsNilW", Pi ("w_A", Universe 0, Pi ("w_l", listT (Var "w_A"), TProp)),
               lamA (Lam ("w_l", listT A, WRec (labT, ar A, Lam ("w_m", listT A, TProp),
                 Lam ("w_x", labT, Lam ("w_s", kTy (Var "w_x") (listT A), Lam ("w_k", kTy (Var "w_x") TProp,
                   SumRec (unitT, A, Lam ("w_x2", labT, TProp), Lam ("w_l2", unitT, Const "True"),
                           Lam ("w_r", A, Const "False"), Var "w_x")))), Var "w_l")))),
      DefTerm ("HeadOrW", Pi ("w_A", Universe 0, Pi ("w_d", Var "w_A", Pi ("w_l", listT (Var "w_A"), Var "w_A"))),
               lamA (Lam ("w_d", A, Lam ("w_l", listT A, WRec (labT, ar A, Lam ("w_m", listT A, A),
                 Lam ("w_x", labT, Lam ("w_s", kTy (Var "w_x") (listT A), Lam ("w_k", kTy (Var "w_x") A,
                   SumRec (unitT, A, Lam ("w_x2", labT, A), Lam ("w_l2", unitT, Var "w_d"),
                           Lam ("w_r", A, Var "w_r"), Var "w_x")))), Var "w_l"))))),
      DefTerm ("TailW", Pi ("w_A", Universe 0, Pi ("w_l", listT (Var "w_A"), listT (Var "w_A"))),
               lamA (Lam ("w_l", listT A, WRec (labT, ar A, Lam ("w_m", listT A, listT A),
                 Lam ("w_x", labT, Lam ("w_s", kTy (Var "w_x") (listT A), Lam ("w_k", kTy (Var "w_x") (listT A),
                   App (SumRec (unitT, A, Lam ("w_x2", labT, Pi ("w_s2", kTy (Var "w_x2") (listT A), listT A)),
                                Lam ("w_l2", unitT, Lam ("w_s3", kTy (InL (unitT, A, Var "w_l2")) (listT A), App (Const "NilW", A))),
                                Lam ("w_r", A, Lam ("w_s4", kTy (InR (unitT, A, Var "w_r")) (listT A), App (Var "w_s4", Const "Tt"))),
                                Var "w_x"), Var "w_s")))), Var "w_l"))))
    ]
  end

  (* [WHY] #8226: Tree A := W (A + Unit) arity, inl a is leaf a (no child), inr is branch (two
     children, indexed by Bool = Unit + Unit: inl the left, inr the right subtree). *)
  local
    val unitT = Const "Unit"
    val emptyT = Const "Empty"
    val boolT = Const "Bool"
    val A = Var "w_A"
    val labT = TSum (A, unitT)
    fun ar a = App (Const "TreeArity", a)
    fun treeT a = App (Const "TreeW", a)
    fun kTy lab cod = Pi ("w_y", App (ar A, lab), cod)
    fun lamA body = Lam ("w_A", Universe 0, body)
    fun onLabel motive leafCase branchCase x = SumRec (A, unitT, Lam ("w_x2", labT, motive), leafCase, branchCase, x)
    (* a function on trees by wrec whose result does not use the recursive values *)
    fun byCasesBody cod leafCase branchCase =
      Lam ("w_t", treeT A, WRec (labT, ar A, Lam ("w_m", treeT A, cod),
        Lam ("w_x", labT, Lam ("w_s", kTy (Var "w_x") (treeT A), Lam ("w_k", kTy (Var "w_x") cod,
          App (SumRec (A, unitT, Lam ("w_x2", labT, Pi ("w_s2", kTy (Var "w_x2") (treeT A), cod)),
                       Lam ("w_a", A, Lam ("w_s3", kTy (InL (A, unitT, Var "w_a")) (treeT A), leafCase (Var "w_a"))),
                       Lam ("w_r", unitT, Lam ("w_s4", kTy (InR (A, unitT, Var "w_r")) (treeT A), branchCase (Var "w_s4"))),
                       Var "w_x"), Var "w_s")))), Var "w_t"))
    fun byCases cod leafCase branchCase = lamA (byCasesBody cod leafCase branchCase)
    val lft = InL (unitT, unitT, Const "Tt")
    val rgt = InR (unitT, unitT, Const "Tt")
  in
    val treeDefinitions = [
      DefTerm ("TreeArity", Pi ("w_A", Universe 0, Pi ("w_b", TSum (Var "w_A", unitT), Universe 0)),
               lamA (Lam ("w_b", labT, onLabel (Universe 0) (Lam ("w_l", A, emptyT)) (Lam ("w_r", unitT, boolT)) (Var "w_b")))),
      DefTerm ("TreeW", Pi ("w_A", Universe 0, Universe 0), lamA (TW (labT, ar A))),
      DefTerm ("LeafW", Pi ("w_A", Universe 0, Pi ("w_a", Var "w_A", treeT (Var "w_A"))),
               lamA (Lam ("w_a", A, Sup (labT, ar A, InL (A, unitT, Var "w_a"),
                          Lam ("w_e", emptyT, App (App (Const "EmptyElim", treeT A), Var "w_e")))))),
      DefTerm ("BranchW", Pi ("w_A", Universe 0, Pi ("w_l", treeT (Var "w_A"), Pi ("w_r", treeT (Var "w_A"), treeT (Var "w_A")))),
               lamA (Lam ("w_l", treeT A, Lam ("w_r", treeT A,
                 Sup (labT, ar A, InR (A, unitT, Const "Tt"),
                      Lam ("w_b", boolT, SumRec (unitT, unitT, Lam ("w_b2", boolT, treeT A),
                                                 Lam ("w_u", unitT, Var "w_l"), Lam ("w_u", unitT, Var "w_r"), Var "w_b"))))))),
      DefTerm ("IsLeafW", Pi ("w_A", Universe 0, Pi ("w_t", treeT (Var "w_A"), TProp)),
               byCases TProp (fn _ => Const "True") (fn _ => Const "False")),
      DefTerm ("LabelOrW", Pi ("w_A", Universe 0, Pi ("w_d", Var "w_A", Pi ("w_t", treeT (Var "w_A"), Var "w_A"))),
               lamA (Lam ("w_d", A, byCasesBody A (fn a => a) (fn _ => Var "w_d")))),
      DefTerm ("LeftW", Pi ("w_A", Universe 0, Pi ("w_t", treeT (Var "w_A"), treeT (Var "w_A"))),
               byCases (treeT A) (fn _ => Var "w_t") (fn sv => App (sv, lft))),
      DefTerm ("RightW", Pi ("w_A", Universe 0, Pi ("w_t", treeT (Var "w_A"), treeT (Var "w_A"))),
               byCases (treeT A) (fn _ => Var "w_t") (fn sv => App (sv, rgt)))
    ]
  end

  (* [WHY] #8227: the primitive List and Tree are kept as
     fast representations and justified by isomorphisms with ListW and TreeW (thm_list_*_round_trip,
     thm_tree_*_round_trip), as Nat is with NatW. Each conversion is a structural recursion. *)
  local
    val unitT = Const "Unit"
    val boolT = Const "Bool"
    val A = Var "w_A"
    fun lamA body = Lam ("w_A", Universe 0, body)
    fun forallA body = Pi ("w_A", Universe 0, body)
    fun listW a = App (Const "ListW", a)
    fun treeW a = App (Const "TreeW", a)
    val lLab = TSum (unitT, A)
    val tLab = TSum (A, unitT)
    fun lAr lab = App (App (Const "ListArity", A), lab)
    fun tAr lab = App (App (Const "TreeArity", A), lab)
    fun appA c = App (Const c, A)
  in
    val dataBridge = [
      DefTerm ("ListToW", forallA (Pi ("w_l", TList (Var "w_A"), listW (Var "w_A"))),
               lamA (Lam ("w_l", TList A,
                 ListRec (A, Lam ("w_m", TList A, listW A), appA "NilW",
                          Lam ("w_h", A, Lam ("w_t", TList A, Lam ("w_ih", listW A, App (App (appA "ConsW", Var "w_h"), Var "w_ih")))),
                          Var "w_l")))),
      DefTerm ("ListFromW", forallA (Pi ("w_l", listW (Var "w_A"), TList (Var "w_A"))),
               lamA (Lam ("w_l", listW A,
                 WRec (lLab, App (Const "ListArity", A), Lam ("w_m", listW A, TList A),
                   Lam ("w_x", lLab, Lam ("w_s", Pi ("w_y", lAr (Var "w_x"), listW A),
                     Lam ("w_k", Pi ("w_y", lAr (Var "w_x"), TList A),
                       App (SumRec (unitT, A, Lam ("w_b", lLab, Pi ("w_k2", Pi ("w_y", lAr (Var "w_b"), TList A), TList A)),
                                    Lam ("w_u", unitT, Lam ("w_k3", Pi ("w_y", lAr (InL (unitT, A, Var "w_u")), TList A), Nil A)),
                                    Lam ("w_a", A, Lam ("w_k4", Pi ("w_y", lAr (InR (unitT, A, Var "w_a")), TList A),
                                      Cons (A, Var "w_a", App (Var "w_k4", Const "Tt")))),
                                    Var "w_x"), Var "w_k")))),
                   Var "w_l")))),
      DefTerm ("TreeToW", forallA (Pi ("w_t", TTree (Var "w_A"), treeW (Var "w_A"))),
               lamA (Lam ("w_t", TTree A,
                 TreeRec (A, Lam ("w_m", TTree A, treeW A), Lam ("w_a", A, App (appA "LeafW", Var "w_a")),
                          Lam ("w_l", TTree A, Lam ("w_r", TTree A, Lam ("w_il", treeW A, Lam ("w_ir", treeW A,
                            App (App (appA "BranchW", Var "w_il"), Var "w_ir"))))),
                          Var "w_t")))),
      DefTerm ("TreeFromW", forallA (Pi ("w_t", treeW (Var "w_A"), TTree (Var "w_A"))),
               lamA (Lam ("w_t", treeW A,
                 WRec (tLab, App (Const "TreeArity", A), Lam ("w_m", treeW A, TTree A),
                   Lam ("w_x", tLab, Lam ("w_s", Pi ("w_y", tAr (Var "w_x"), treeW A),
                     Lam ("w_k", Pi ("w_y", tAr (Var "w_x"), TTree A),
                       App (SumRec (A, unitT, Lam ("w_b", tLab, Pi ("w_k2", Pi ("w_y", tAr (Var "w_b"), TTree A), TTree A)),
                                    Lam ("w_a", A, Lam ("w_k3", Pi ("w_y", tAr (InL (A, unitT, Var "w_a")), TTree A), Leaf (A, Var "w_a"))),
                                    Lam ("w_u", unitT, Lam ("w_k4", Pi ("w_y", tAr (InR (A, unitT, Var "w_u")), TTree A),
                                      Branch (A, App (Var "w_k4", InL (unitT, unitT, Const "Tt")),
                                                 App (Var "w_k4", InR (unitT, unitT, Const "Tt"))))),
                                    Var "w_x"), Var "w_k")))),
                   Var "w_t"))))
    ]
  end

  (* [WHY] #8226: the primitive Nat and NatW are isomorphic (thm_nat_to_natw_round_trip,
     thm_natw_to_nat_round_trip), the first step before the primitive former is retired. *)
  val natBridge = [
    DefTerm ("NatToW", Pi ("w_n", TNat, Const "NatW"),
             Lam ("w_n", TNat, NatRec (Lam ("w_m", TNat, Const "NatW"), Const "ZeroW",
                                       Lam ("w_k", TNat, Lam ("w_ih", Const "NatW", App (Const "SuccW", Var "w_ih"))),
                                       Var "w_n"))),
    DefTerm ("NatFromW", Pi ("w_n", Const "NatW", TNat),
             Lam ("w_n", Const "NatW",
               WRec (Const "Bool", Const "NatArity", Lam ("w_m", Const "NatW", TNat),
                 Lam ("w_x", Const "Bool", Lam ("w_s", Pi ("w_y", App (Const "NatArity", Var "w_x"), Const "NatW"),
                   Lam ("w_k", Pi ("w_y", App (Const "NatArity", Var "w_x"), TNat),
                     App (SumRec (Const "Unit", Const "Unit",
                                  Lam ("w_b", Const "Bool", Pi ("w_k2", Pi ("w_y", App (Const "NatArity", Var "w_b"), TNat), TNat)),
                                  Lam ("w_l", Const "Unit", Lam ("w_k3", Pi ("w_y", App (Const "NatArity", InL (Const "Unit", Const "Unit", Var "w_l")), TNat), NatLit 0)),
                                  Lam ("w_r", Const "Unit", Lam ("w_k4", Pi ("w_y", App (Const "NatArity", InR (Const "Unit", Const "Unit", Var "w_r")), TNat),
                                    Succ (App (Var "w_k4", Const "Tt")))),
                                  Var "w_x"), Var "w_k")))),
                 Var "w_n")))
  ] @ dataBridge

  (* [WHY] #8226: data types defined from W, Sum and the propositions True and False. Unit lives in
     Type 0 (Sum of two propositions); its only element is tt up to pst_proof_irrelevance. Empty
     is W over Unit with one child per node, so it has no well-founded element, and wrec gives
     ex falso into every type. Nat has the labels Bool = Unit + Unit: inl is zero (children
     indexed by Empty), inr is succ (one child). Binder names are prefixed so that a term put
     into a body (absurd's target) cannot be captured. *)
  local
    val unitT = Const "Unit"
    val emptyT = Const "Empty"
    val boolT = Const "Bool"
    val natT = Const "NatW"
    val arity = Const "NatArity"
    val trueI = Lam ("w_P", TProp, Lam ("w_h", Var "w_P", Var "w_h"))
    fun kTy lab cod = Pi ("w_y", App (arity, lab), cod)
    fun absurd target e =
      WRec (unitT, Lam ("w_u", unitT, unitT), Lam ("w_e", emptyT, target),
            Lam ("w_ax", unitT, Lam ("w_as", Pi ("w_ay", unitT, emptyT),
              Lam ("w_ak", Pi ("w_ay", unitT, target), App (Var "w_ak", Const "Tt")))), e)
    fun natCase motive zeroBranch succBranch x =
      SumRec (unitT, unitT, Lam ("w_b", boolT, motive), zeroBranch, succBranch, x)
  in
    val wDefinitions = [
      DefTerm ("Unit", Universe 0, TSum (Const "True", Const "False")),
      DefTerm ("Tt", unitT, InL (Const "True", Const "False", trueI)),
      DefTerm ("Empty", Universe 0, TW (unitT, Lam ("w_u", unitT, unitT))),
      DefTerm ("EmptyElim", Pi ("w_A", Universe 0, Pi ("w_e", emptyT, Var "w_A")),
               Lam ("w_A", Universe 0, Lam ("w_e", emptyT, absurd (Var "w_A") (Var "w_e")))),
      DefTerm ("Bool", Universe 0, TSum (unitT, unitT)),
      DefTerm ("NatArity", Pi ("w_b", boolT, Universe 0),
               Lam ("w_b", boolT, natCase (Universe 0) (Lam ("w_l", unitT, emptyT)) (Lam ("w_r", unitT, unitT)) (Var "w_b"))),
      DefTerm ("NatW", Universe 0, TW (boolT, arity)),
      DefTerm ("ZeroW", natT, Sup (boolT, arity, InL (unitT, unitT, Const "Tt"),
                                   Lam ("w_e", emptyT, absurd natT (Var "w_e")))),
      DefTerm ("SuccW", Pi ("w_n", natT, natT),
               Lam ("w_n", natT, Sup (boolT, arity, InR (unitT, unitT, Const "Tt"), Lam ("w_u", unitT, Var "w_n")))),
      DefTerm ("IsZeroW", Pi ("w_n", natT, TProp),
               Lam ("w_n", natT, WRec (boolT, arity, Lam ("w_m", natT, TProp),
                 Lam ("w_x", boolT, Lam ("w_s", kTy (Var "w_x") natT, Lam ("w_k", kTy (Var "w_x") TProp,
                   natCase TProp (Lam ("w_l", unitT, Const "True")) (Lam ("w_r", unitT, Const "False")) (Var "w_x")))),
                 Var "w_n"))),
      DefTerm ("PredW", Pi ("w_n", natT, natT),
               Lam ("w_n", natT, WRec (boolT, arity, Lam ("w_m", natT, natT),
                 Lam ("w_x", boolT, Lam ("w_s", kTy (Var "w_x") natT, Lam ("w_k", kTy (Var "w_x") natT,
                   App (SumRec (unitT, unitT, Lam ("w_x2", boolT, Pi ("w_s2", kTy (Var "w_x2") natT, natT)),
                                Lam ("w_l", unitT, Lam ("w_s3", kTy (InL (unitT, unitT, Var "w_l")) natT, Const "ZeroW")),
                                Lam ("w_r", unitT, Lam ("w_s4", kTy (InR (unitT, unitT, Var "w_r")) natT, App (Var "w_s4", Const "Tt"))),
                                Var "w_x"), Var "w_s")))),
                 Var "w_n")))
    ] @ listDefinitions @ treeDefinitions @ natBridge
  end

  (* [WHY] #8231: the W data of MKTD3 computes its
     arities by large elimination (motives into LargeType 0), which breaks R4 of the strict MKTD2
     (docs/reference/rules/mktd2_rules.tex). The strict variants are derived from the same definitions:
     every W constant c becomes c ^ strictWSuffix, the arity motives go into SmallType 0 (a type
     parameter w_A stays large), and NatWS is a small type. Unit, Tt, Empty, EmptyElim and Bool are
     shared; the bridges to the primitive formers are not derived. *)
  val strictWSuffix = "S"
  local
    fun mem x xs = List.exists (fn y => y = x) xs
    val shared = ["Unit", "Tt", "Empty", "EmptyElim", "Bool"]
    fun nameOf (DefTerm (n, _, _)) = SOME n
      | nameOf _ = NONE
    val bridges = List.mapPartial nameOf natBridge
    val sources = List.filter (fn d => case nameOf d of
                                         SOME n => not (mem n shared) andalso not (mem n bridges)
                                       | NONE => false) wDefinitions
    val names = List.mapPartial nameOf sources
    fun small t =
      mapTerm (fn Pi ("w_A", d, b) => SOME (Pi ("w_A", d, small b))
                | Lam ("w_A", d, b) => SOME (Lam ("w_A", d, small b))
                | Universe 0 => SOME (SmallUniverse 0)
                | _ => NONE) t
  in
    (* the strict name of a W constant, applied to a whole term *)
    fun strictWRename t =
      mapTerm (fn Const c => if mem c names then SOME (Const (c ^ strictWSuffix)) else NONE | _ => NONE) t
    val strictWDefinitions =
      List.map (fn DefTerm (n, ty, body) =>
                     if mem n ["NatArity", "ListArity", "TreeArity"]
                     then DefTerm (n ^ strictWSuffix, small (strictWRename ty), small (strictWRename body))
                     else if n = "NatW" then DefTerm (n ^ strictWSuffix, SmallUniverse 0, strictWRename body)
                     else DefTerm (n ^ strictWSuffix, strictWRename ty, strictWRename body)
                 | d => d) sources
  end

  local
    fun v i = Var ("%" ^ Int.toString i)
    val m = Var "%0"
    fun inT a b = App (App (Const "In", a), b)
    fun orP (a, b) =
      let val c = fresh "C" (freeVars a @ freeVars b) in
        Pi (c, TProp, Pi ("_", Pi ("_", a, Var c), Pi ("_", Pi ("_", b, Var c), Var c)))
      end
    fun andP (a, b) = Sigma ("_", a, b)
    fun impl (a, b) = Pi ("_", a, b)
    fun dp a b = App (App (Const "DOPair", a), b)
    fun classMap f a b = App (App (App (Const "ClassMap", f), a), b)
    fun edge x y f = inT (dp x y) f
  in
    (* Every member is a pair from a to b, every x in a occurs and no x has two outputs. *)
    fun classMapBody f a b =
      let val x = Var "x" and y = Var "y" and p = Var "p"
          val pairs = Pi ("p", TClass, impl (inT p f, existsP ("x", TClass,
              andP (inT x a, existsP ("y", TClass, andP (inT y b, Id (TClass, p, dp x y)))))))
          val total = Pi ("x", TClass, impl (inT x a, existsP ("y", TClass,
              andP (inT y b, edge x y f))))
      in andP (App (Const "Func", f), andP (pairs, total)) end

    fun classFunctionBody f = classMap f (App (Const "Dom", f)) (Const "V")
    val identityClassBody =
      let val p = Var "p" and x = Var "x"
      in App (Const "Kappa", Lam ("p", TClass, existsP ("x", TClass,
           andP (inT x (Const "V"), Id (TClass, p, dp x x))))) end
    fun indexedUnionPremises u d f =
      let val image = App (App (Const "Image",f),d)
          fun sub a b = App (App (Const "Subset",a),b)
      in andP (inT d u, andP (App (Const "ClassFunction",f),
           andP (sub d (App (Const "Dom",f)), sub image u))) end
    fun indexedUnionBody u =
      let val d = fresh "D" (freeVars u) and f = fresh "F" (freeVars u)
          val image = App (App (Const "Image",Var f),Var d)
      in Pi (d,TClass,Pi (f,TClass,impl (indexedUnionPremises u (Var d) (Var f),
                                        inT (App (Const "Union",image)) u))) end

    (* [WHY] "at most one" is a defined quantifier, AtMostOne P, on a
       predicate P : Class -> Prop; Injective says that every y has at most one preimage, and
       a class-injection is a class-function that is injective. *)
    fun atMostOneBody p =
      let val avoid = freeVars p
          val x = fresh "x" avoid
          val u = fresh "u" (x :: avoid)
      in Pi (x, TClass, Pi (u, TClass, impl (App (p, Var x), impl (App (p, Var u), Id (TClass, Var x, Var u))))) end
    fun atMostOne (x, body) = App (Const "AtMostOne", Lam (x, TClass, body))

    fun injectiveBody f =
      let val avoid = freeVars f
          val y = fresh "y" avoid and x = fresh "x" avoid
      in Pi (y, TClass, atMostOne (x, edge (Var x) (Var y) f)) end

    fun classInjectionBody f = andP (App (Const "ClassFunction", f), App (Const "Injective", f))

    fun cardLessEqBody a b =
      let val g = fresh "G" (freeVars a @ freeVars b)
      in existsP (g, TClass, andP (classMap (Var g) a b, App (Const "Injective", Var g))) end

    (* [WHY] #8475: recursion on all ordinals without replacement. A pair (b, G f) is derived when f
       is a set, a function on the ordinal b, whose pairs are derived; RecOn G is the least class closed
       under this rule. OrdIter is the recursion whose step is A u Union{S c y | (c, y) in f}. *)
    fun recursionClosedBody g x =
      let val avoid = freeVars g @ freeVars x
          val b = fresh "b" avoid
          val f = fresh "f" (b :: avoid)
          val value = App (g, Var f)
      in Pi (b, TClass, Pi (f, TClass,
           impl (inT (Var b) (Const "On"),
           impl (App (App (Const "Subset", Var f), x),
           impl (classMap (Var f) (Var b) (Const "V"),
           impl (App (Const "Set", Var f),
           impl (App (Const "Set", value), inT (dp (Var b) value) x))))))) end
    fun iterationStep a s f =
      let val avoid = freeVars a @ freeVars s @ freeVars f
          val z = fresh "z" avoid
          val c = fresh "c" (z :: avoid)
          val y = fresh "y" (z :: c :: avoid)
      in App (App (Const "BinUnion", a), App (Const "Union", App (Const "Kappa", Lam (z, TClass,
           existsP (c, TClass, existsP (y, TClass,
             andP (inT (dp (Var c) (Var y)) f, Id (TClass, Var z, App (App (s, Var c), Var y))))))))) end

    fun familyOver name f g domain = App (App (App (Const name, f), g), domain)
    fun familyComparisonOver relation f g domain =
      let val x = fresh "x" (freeVars f @ freeVars g @ freeVars domain)
          fun value graph = App (App (Const "ValOf", graph), Var x)
      in Pi (x, TClass, impl (inT (Var x) domain, relation (value f, value g))) end
    fun familyEqualityOver f g domain = familyComparisonOver (fn (a,b) => Id (TClass,a,b)) f g domain
    fun familyMembershipOver f g domain = familyComparisonOver (fn (a,b) => inT a b) f g domain

    fun relationalImageBody f domain =
      let val avoid = freeVars f @ freeVars domain
          val y = fresh "y" avoid and x = fresh "x" avoid
          val value = App (App (Const "ValOf", f), Var x)
      in App (Const "Kappa", Lam (y, TClass, existsP (x, TClass,
           andP (inT (Var x) domain, Id (TClass, value, Var y))))) end

    fun successorClosure a =
      let val n = fresh "b" (freeVars a)
      in Pi (n, TClass, impl (inT (Var n) a, inT (App (Const "SuccOrd", Var n)) a)) end

    fun preuniverseBody u =
      let fun closure name = App (Const name, u)
      in andP (closure "Trans", andP (closure "Hereditary",
           andP (closure "Powerful", andP (closure "Pairful", closure "Tight")))) end

    val set1Body = App (Const "Singleton", Const "EmptySet")
    val set2Body = App (App (Const "UPair", Const "EmptySet"), Const "set1")
    fun taggedProjection tag graph = App (App (Const "pr", tag), graph)
    fun taggedElement a n = App (App (Const "TaggedElement", a), n)
    fun taggedProjectionBody tag graph =
      let val a = fresh "a" (freeVars tag @ freeVars graph)
      in App (Const "Kappa", Lam (a, TClass, inT (taggedElement (Var a) tag) graph)) end

    fun taggedElementBody a n =
      let fun sng t = App (Const "Singleton", t)
      in App (App (Const "UPair", sng (sng (sng a))), n) end

    fun markBody a n =
      let fun sng t = App (Const "Singleton", t)
          fun up x y = App (App (Const "UPair", x), y)
          val header = sng (up (Const "EmptySet") n)
          val z = Var "z" and x = Var "a"
          val payload = App (Const "Kappa", Lam ("z", TClass, existsP ("a", TClass,
                andP (inT x a, Id (TClass, z, taggedElement x n)))))
      in App (App (Const "BinUnion", header), payload) end
    val kernelDefinitions : Definition list = [
      (* [WHY] M1: the class pair is the Dunaev pair, as in MKTD1 (def_dunaev_ordered_pair); before 2026-12-03 eval
         rewrote it silently. *)
      DefOperator ("Pair", 2, dp (v 1) (v 2)),
      DefOperator ("set1", 0, set1Body),
      DefOperator ("set2", 0, set2Body),
      DefOperator ("TaggedElement", 2, taggedElementBody (v 1) (v 2)),
      DefOperator ("Mark", 2, markBody (v 1) (v 2)),
      DefOperator ("DOPair", 2,
        let fun mark a n = App (App (Const "Mark", a), n)
        in App (App (Const "BinUnion", mark (v 1) (Const "set1")), mark (v 2) (Const "set2")) end),
      DefOperator ("pr", 2, taggedProjectionBody (v 1) (v 2)),
      DefOperator ("DunaevPr1", 1, taggedProjection (Const "set1") (v 1)),
      DefOperator ("DunaevPr2", 1, taggedProjection (Const "set2") (v 1)),
      (* [WHY] A <--> B is a type of its own, with the single constructor
         (A -> B) x (B -> A); a statement names A and B once instead of twice. *)
      DefType ("Iff", [TProp, TProp], andP (impl (v 1, v 2), impl (v 2, v 1))),
      (* the weakest proposition that follows from A and from B *)
      DefType ("Or", [TProp, TProp], orP (v 1, v 2)),
      DefPred ("Set", 1, existsP ("Y", TClass, inT (v 1) (Var "Y"))),
      DefPred ("ClassPreuniverse", 1, preuniverseBody (v 1)),
      DefPred ("LimitOrd", 1, andP (App (Const "Ord", v 1), successorClosure (v 1))),
      DefPred ("NonemptyLimitOrd", 1, andP (App (Const "LimitOrd", v 1),
          impl (Id (TClass, v 1, Const "EmptySet"), Const "False"))),
      DefOperator ("Image", 2, relationalImageBody (v 1) (v 2)),
      DefPred ("Universe", 1, andP (App (Const "ClassUniverse", v 1), App (Const "Set", v 1))),
      DefPred ("ClassUniverse", 1, andP (inT (Const "omega") (v 1), App (Const "ClassPreuniverse", v 1))),
      DefPred ("Hereditary", 1, Pi ("B", TClass, Pi ("X", TClass,
        impl (andP (App (App (Const "Subset", Var "B"), Var "X"), inT (Var "X") (v 1)),
              inT (Var "B") (v 1))))),
      DefPred ("Powerful", 1, Pi ("B", TClass,
        impl (inT (Var "B") (v 1), inT (App (Const "Power", Var "B")) (v 1)))),
      DefPred ("Pairful", 1, Pi ("A", TClass, Pi ("B", TClass,
        impl (andP (inT (Var "A") (v 1), inT (Var "B") (v 1)),
              inT (App (App (Const "UPair", Var "A"), Var "B")) (v 1))))),
      DefPred ("Tight", 1,
        let val outside = impl (inT (Var "B") (v 1), Const "False")
            val noLess = impl (App (App (Const "CardLess", Var "B"), v 1), Const "False")
        in Pi ("B", TClass, impl (App (App (Const "Subset", Var "B"), v 1),
             andP (impl (outside, noLess), impl (noLess, outside)))) end),
      DefPred ("CardLess", 2, impl (App (App (Const "CardLessEq", v 2), v 1), Const "False")),
      DefPred ("Proper", 1, impl (App (Const "Set", v 1), Const "False")),
      DefPred ("Subset", 2, Pi ("z", TClass, impl (inT (Var "z") (v 1), inT (Var "z") (v 2)))),
      DefPred ("Ord", 1, andP (App (Const "Trans", v 1),
                               Pi ("B", TClass, impl (inT (Var "B") (v 1), App (Const "Trans", Var "B"))))),
      (* [WHY] #8114: Trans, Ind and On as in MKTD1 def_transitive_class, def_inductive_class and def_class_of_ordinals (On = {w | Ord(w)}, so its
         members are the sets that are ordinals); the successor stays the constant SuccOrd. *)
      DefPred ("Trans", 1, Pi ("B", TClass, impl (inT (Var "B") (v 1), App (App (Const "Subset", Var "B"), v 1)))),
      DefPred ("Ind", 1, andP (inT (Const "EmptySet") (v 1),
                               Pi ("y", TClass, impl (inT (Var "y") (v 1), inT (App (Const "SuccOrd", Var "y")) (v 1))))),
      DefMember ("On", 0, andP (App (Const "Set", m), App (Const "Ord", m))),
      (* [WHY] #8114: the successor a u {a}, as in MKTD1 def_inductive_class. *)
      DefOperator ("SuccOrd", 1, App (App (Const "BinUnion", v 1), App (Const "Singleton", v 1))),
      (* [WHY] #8114: |K| = On n Inter{a | a in On and K <= a}, as MKTD1 def_cardinality; the
         order CardLessEq is MKTD1 def_card_less_eq, defined below. *)
      DefOperator ("CardOf", 1, App (App (Const "BinInter", Const "On"),
        App (Const "Inter", App (Const "Kappa", Lam ("a", TClass,
          andP (inT (Var "a") (Const "On"), App (App (Const "CardLessEq", v 1), Var "a"))))))),
      DefPred ("ClassMap", 3, classMapBody (v 1) (v 2) (v 3)),
      DefPred ("ClassFunction", 1, classFunctionBody (v 1)),
      DefClass ("IdentityClassFunction", identityClassBody),
      DefPred ("IndexedUnionClosed", 1, indexedUnionBody (v 1)),
      DefType ("AtMostOne", [Pi ("_", TClass, TProp)], atMostOneBody (v 1)),
      DefPred ("Injective", 1, injectiveBody (v 1)),
      DefPred ("ClassInjection", 1, classInjectionBody (v 1)),
      DefPred ("CardLessEq", 2, cardLessEqBody (v 1) (v 2)),
      DefPred ("Func", 1, Pi ("x", TClass, Pi ("y", TClass, Pi ("z", TClass,
                 impl (andP (inT (dp (Var "x") (Var "y")) (v 1), inT (dp (Var "x") (Var "z")) (v 1)),
                       Id (TClass, Var "y", Var "z")))))),
      DefMemberTyped ("RecOn", [Pi ("_", TClass, TClass)], andP (App (Const "Set", m),
        Pi ("X", TClass, impl (recursionClosedBody (v 1) (Var "X"), inT m (Var "X"))))),
      DefMemberTyped ("OrdIter", [TClass, Pi ("_", TClass, Pi ("_", TClass, TClass)), TClass], andP (App (Const "Set", m),
        inT m (App (App (Const "ValOf", App (Const "RecOn", Lam ("f", TClass, iterationStep (v 1) (v 2) (Var "f")))), v 3)))),
      (* [WHY] #8475: a + b, a . b and a ^ b by recursion on b: the steps are the successor, + a and . a;
         at a limit the value is the union of the values below it. *)
      DefOperator ("OrdSum", 2, App (App (App (Const "OrdIter", v 1),
        Lam ("c", TClass, Lam ("x", TClass, App (Const "SuccOrd", Var "x")))), v 2)),
      DefOperator ("OrdProduct", 2, App (App (App (Const "OrdIter", Const "EmptySet"),
        Lam ("c", TClass, Lam ("x", TClass, App (App (Const "OrdSum", Var "x"), v 1)))), v 2)),
      DefOperator ("OrdPower", 2, App (App (App (Const "OrdIter", Const "set1"),
        Lam ("c", TClass, Lam ("x", TClass, App (App (Const "OrdProduct", Var "x"), v 1)))), v 2)),
      DefPred ("Card", 1, existsP ("K", TClass, Id (TClass, App (Const "CardOf", Var "K"), v 1))),
      (* [WHY] #8475: cardinal arithmetic by classes: pairs, tagged pairs and functions; the results are
         cardinalities, so the laws hold up to equality. CardSucc A is Hartogs' class {b in On | b <= A}. *)
      DefMember ("Times", 2, andP (App (Const "Set", m), existsP ("x", TClass, andP (inT (Var "x") (v 1),
        existsP ("y", TClass, andP (inT (Var "y") (v 2), Id (TClass, m, dp (Var "x") (Var "y")))))))),
      DefOperator ("DisjointUnion", 2, App (App (Const "BinUnion", App (App (Const "Times", Const "set1"), v 1)),
        App (App (Const "Times", App (Const "Singleton", Const "set1")), v 2))),
      DefMember ("Maps", 2, andP (App (Const "Set", m), App (App (App (Const "ClassMap", m), v 1), v 2))),
      DefOperator ("CardSum", 2, App (Const "CardOf", App (App (Const "DisjointUnion", v 1), v 2))),
      DefOperator ("CardProduct", 2, App (Const "CardOf", App (App (Const "Times", v 1), v 2))),
      DefOperator ("CardPower", 2, App (Const "CardOf", App (App (Const "Maps", v 2), v 1))),
      DefMember ("CardSucc", 1, andP (inT m (Const "On"), App (App (Const "CardLessEq", m), v 1))),
      DefOperator ("Aleph", 1, App (App (App (Const "OrdIter", Const "omega"),
        Lam ("c", TClass, Lam ("x", TClass, App (Const "CardSucc", Var "x")))), v 1)),
      DefPred ("True", 0, Pi ("P", TProp, Pi ("_", Var "P", Var "P"))),
      (* [WHY] The empty class and the universal class are the comprehensions {x | False} and
         {x | True} (as in NBGCompiler), so membership in them is the Kappa definition. *)
      DefClass ("EmptySet", App (Const "Kappa", Lam ("x", TClass, Const "False"))),
      DefClass ("V", App (Const "Kappa", Lam ("x", TClass, Const "True"))),
      (* [WHY] Power(X) = {y | y subset X}; comprehension admits only sets.
         This is the guarded def_power_class definition of the class theory. *)
      DefMember ("Power", 1, andP (App (Const "Set", m),
                                  App (App (Const "Subset", m), v 1))),
      DefMember ("omega", 0, Pi ("Q", TClass, impl (App (Const "Ind", Var "Q"), inT m (Var "Q")))),
      DefMember ("BinUnion", 2, orP (inT m (v 1), inT m (v 2))),
      DefMember ("BinInter", 2, andP (inT m (v 1), inT m (v 2))),
      DefMember ("Union", 1, existsP ("y", TClass, andP (inT (Var "y") (v 1), inT m (Var "y")))),
      DefOperator ("Complement", 1, App (Const "Kappa", Lam ("c", TClass,
        impl (inT (Var "c") (v 1), Const "False")))),
      DefOperator ("Difference", 2, App (Const "Kappa", Lam ("d", TClass,
        andP (inT (Var "d") (v 1), impl (inT (Var "d") (v 2), Const "False"))))),
      DefOperator ("RelConverse", 1, App (Const "Kappa", Lam ("p", TClass,
        existsP ("x", TClass, existsP ("y", TClass, andP (
          Id (TClass, Var "p", App (App (Const "DOPair", Var "x"), Var "y")),
          inT (App (App (Const "DOPair", Var "y"), Var "x")) (v 1))))))),
      (* [WHY] A class member must be a set, even when the defining condition
         is vacuous (Inter of the empty class) or is just equality (UPair). *)
      DefMember ("Inter", 1, andP (App (Const "Set", m),
                                  Pi ("y", TClass, impl (inT (Var "y") (v 1), inT m (Var "y"))))),
      DefMember ("Singleton", 1, andP (App (Const "Set", v 1), Id (TClass, m, v 1))),
      DefMember ("UPair", 2, andP (App (Const "Set", m),
                                  orP (Id (TClass, m, v 1), Id (TClass, m, v 2)))),
      DefMember ("Restrict", 2, andP (inT m (v 1), inT (App (Const "DunaevPr1", m)) (v 2))),
      (* [WHY] Match MKTD1 def_big_domain and the guarded def_value_at_arg.
         Off-domain evaluation is V, so every set is a member of that value;
         a represented empty value instead has no members. *)
      DefMember ("Dom", 1, andP (App (Const "Set", m),
        existsP ("y", TClass, inT (dp m (Var "y")) (v 1)))),
      DefMember ("ValOf", 2, andP (App (Const "Set", m),
        orP (
          existsP ("s", TClass,
            andP (inT (dp (v 2) (Var "s")) (v 1), inT m (Var "s"))),
          impl (existsP ("s", TClass, inT (dp (v 2) (Var "s")) (v 1)),
                Const "False")))),
      DefPairMember ("SigmaModel", 1, andP (inT (Var "%x") (App (Const "Dom", v 1)),
                                            inT (Var "%y") (App (App (Const "ValOf", v 1), Var "%x")))),
      DefPred ("FamEqOver", 3, familyEqualityOver (v 1) (v 2) (v 3)),
      DefPred ("FamInOver", 3, familyMembershipOver (v 1) (v 2) (v 3)),
      DefPred ("FamEq", 2, familyOver "FamEqOver" (v 1) (v 2) (App (Const "Dom", v 2))),
      DefPred ("FamIn", 2, familyOver "FamInOver" (v 1) (v 2) (App (Const "Dom", v 2))),
      DefMember ("PiModel", 1, andP (App (Const "Set", m), App (App (Const "FamIn", m), v 1))),
      (* [WHY] #8157: PiModel above is the historical POINTWISE predicate (kept: record 232 uses
         it); on an empty domain it admits every set. PiGraph is the function-graph product of
         MKTD1 def_dependent_product: a set graph whose members are all Dunaev pairs (x, y) with
         x in Dom(B) and y in B(x), total on Dom(B) and single-valued. On an empty domain only
         the empty graph is a member. *)
      DefMember ("PiGraph", 1, andP (App (Const "Set", m),
        andP (Pi ("p", TClass, impl (inT (Var "p") m,
                existsP ("x", TClass, existsP ("y", TClass,
                  andP (Id (TClass, Var "p", dp (Var "x") (Var "y")),
                    andP (inT (Var "x") (App (Const "Dom", v 1)),
                          inT (Var "y") (App (App (Const "ValOf", v 1), Var "x")))))))),
          andP (Pi ("x", TClass, impl (inT (Var "x") (App (Const "Dom", v 1)),
                  existsP ("y", TClass, inT (dp (Var "x") (Var "y")) m))),
                App (Const "Func", m))))),
      (* class comprehension {x | phi} = Kappa (fn x => phi): members are the sets satisfying phi *)
      DefMemberTyped ("Kappa", [Pi ("_", TClass, TProp)], andP (App (Const "Set", m), App (v 1, m))),
      DefMember ("SubstVar", 3, orP (andP (Id (TClass, v 3, v 2), inT m (v 1)),
                                     andP (impl (Id (TClass, v 3, v 2), Const "False"), inT m (v 3))))
    ] @ wDefinitions @ strictWDefinitions
  end

  (* The definitions conversion unfolds: those above, then the ones added while theory files are read.
     [WHY] (#8485, decision mktd3/definitions) appendDefinition checks nothing, because the type checker is loaded after
     this file: only DependentTypeChecker.define calls it (step 4ab6 of tools/verify_kernels.sh). A definition is never
     changed or removed, so a conversion that held keeps holding. *)
  local
    val table : Definition list ref = ref kernelDefinitions
  in
    fun definitionTable () : Definition list = !table
    fun appendDefinition (d: Definition) : unit = table := !table @ [d]
  end

  fun definitionName (DefPred (c, _, _)) = c
    | definitionName (DefMember (c, _, _)) = "In_" ^ c
    | definitionName (DefPairMember (c, _, _)) = "InPair_" ^ c
    | definitionName (DefMemberTyped (c, _, _)) = "In_" ^ c
    | definitionName (DefClass (c, _)) = c
    | definitionName (DefTerm (c, _, _)) = c
    | definitionName (DefOperator (c, _, _)) = c
    | definitionName (DefType (c, _, _)) = c

  (* the head constant a definition defines, and its body (for the load-time checks of M1) *)
  fun definitionHead (DefPred (c, _, _)) = c
    | definitionHead (DefMember (c, _, _)) = c
    | definitionHead (DefPairMember (c, _, _)) = c
    | definitionHead (DefMemberTyped (c, _, _)) = c
    | definitionHead (DefClass (c, _)) = c
    | definitionHead (DefTerm (c, _, _)) = c
    | definitionHead (DefOperator (c, _, _)) = c
    | definitionHead (DefType (c, _, _)) = c
  fun definitionBody (DefPred (_, _, b)) = b
    | definitionBody (DefMember (_, _, b)) = b
    | definitionBody (DefPairMember (_, _, b)) = b
    | definitionBody (DefMemberTyped (_, _, b)) = b
    | definitionBody (DefClass (_, b)) = b
    | definitionBody (DefTerm (_, _, b)) = b
    | definitionBody (DefOperator (_, _, b)) = b
    | definitionBody (DefType (_, _, b)) = b
  (* template parameter names a body may use free *)
  fun definitionParams (DefPred (_, n, _)) = List.tabulate (n, fn i => "%" ^ Int.toString (i + 1))
    | definitionParams (DefMember (_, n, _)) = "%0" :: List.tabulate (n, fn i => "%" ^ Int.toString (i + 1))
    | definitionParams (DefPairMember (_, n, _)) = ["%x", "%y"] @ List.tabulate (n, fn i => "%" ^ Int.toString (i + 1))
    | definitionParams (DefMemberTyped (_, tys, _)) = "%0" :: List.tabulate (List.length tys, fn i => "%" ^ Int.toString (i + 1))
    | definitionParams (DefClass _) = []
    | definitionParams (DefTerm _) = []
    | definitionParams (DefOperator (_, n, _)) = List.tabulate (n, fn i => "%" ^ Int.toString (i + 1))
    | definitionParams (DefType (_, tys, _)) = List.tabulate (List.length tys, fn i => "%" ^ Int.toString (i + 1))

  (* [WHY] #8193 (from #8155, docs/reference/models/mktd3_model.tex, "Constants and registered
     definitions"): a membership rewrite  z in c(args) == body  is sound in the class model only
     if body is false whenever z is a proper class, because a proper class belongs to no class.
     properClassFalse m body is a syntactic sufficient condition: body is (a conjunction with)
     Set(m) or m in X, a conjunction Set(a) and m = a, a disjunction of two such bodies, or an
     existential over such a body (the impredicative encodings of andP, orP and existsP above).
     omega is the one exception, false for proper m because V is inductive (Q := V); it is
     listed in membershipGuardExceptions with that reason. *)
  val membershipGuardExceptions : (string * string) list = [
    ("omega", "forall Q (Ind Q -> m in Q) fails at Q = V, which is inductive")
  ]

  fun properClassFalse (m: string) (body: Term) : bool =
    let
      fun isM (Var x) = x = m
        | isM _ = false
      fun go t =
        case t of
          App (Const "Set", x) => isM x
        | App (App (Const "In", x), _) => isM x
        | Sigma (_, App (Const "Set", a), Id (TClass, x, a')) => isM x andalso a = a'
        | Sigma (_, a, b) => go a orelse go b
        (* orP: Pi C:Prop. (a -> C) -> (b -> C) -> C *)
        | Pi (c, TProp, Pi (_, Pi (_, a, Var c1), Pi (_, Pi (_, b, Var c2), Var c3))) =>
            c = c1 andalso c = c2 andalso c = c3 andalso go a andalso go b
        (* existsP: Pi C:Prop. (Pi x:A. b -> C) -> C, with x not the member variable *)
        | Pi (c, TProp, Pi (_, Pi (x, _, Pi (_, b, Var c1)), Var c2)) =>
            c = c1 andalso c = c2 andalso x <> m andalso go b
        | _ => false
    in
      go body
    end

  (* NONE when the definition passes the membership guard condition, SOME reason otherwise *)
  fun membershipGuardViolation (d: Definition) : string option =
    let
      fun need ms body =
        if List.all (fn m => properClassFalse m body) ms then NONE
        else SOME ("membership definition " ^ definitionName d ^
                   " is not false for a proper-class member (#8193)")
    in
      case d of
        DefMember (c, _, body) =>
          if List.exists (fn (e, _) => e = c) membershipGuardExceptions then NONE
          else need ["%0"] body
      | DefMemberTyped (_, _, body) => need ["%0"] body
      | DefPairMember (_, _, body) => need ["%x", "%y"] body
      | _ => NONE
    end

  (* constants occurring in a term *)
  fun constsOf (t: Term) : string list =
    case t of
      Const c => [c]
    | Succ n => constsOf n
    | Pi (_, a, b) => constsOf a @ constsOf b
    | Sigma (_, a, b) => constsOf a @ constsOf b
    | Id (a, u, w) => constsOf a @ constsOf u @ constsOf w
    | Lam (_, a, b) => constsOf a @ constsOf b
    | App (e1, e2) => constsOf e1 @ constsOf e2
    | Pair (e1, e2) => constsOf e1 @ constsOf e2
    | Fst e => constsOf e
    | Snd e => constsOf e
    | Transport (a, p, x, y, e, px) => List.concat (List.map constsOf [a, p, x, y, e, px])
    | TSum (a, b) => List.concat (List.map constsOf [a, b])
    | InL (a, b, x) => List.concat (List.map constsOf [a, b, x])
    | InR (a, b, x) => List.concat (List.map constsOf [a, b, x])
    | SumRec (a, b, p, l, r, v) => List.concat (List.map constsOf [a, b, p, l, r, v])
    | TW (a, b) => List.concat (List.map constsOf [a, b])
    | Sup (a, b, x, s) => List.concat (List.map constsOf [a, b, x, s])
    | WRec (a, b, p, e, t) => List.concat (List.map constsOf [a, b, p, e, t])
    | TTree a => List.concat (List.map constsOf [a])
    | Leaf (a, x) => List.concat (List.map constsOf [a, x])
    | Branch (a, l, r) => List.concat (List.map constsOf [a, l, r])
    | TreeRec (a, p, l, b, t) => List.concat (List.map constsOf [a, p, l, b, t])
    | TList a => constsOf a
    | Nil a => constsOf a
    | Cons (a, h, t) => List.concat (List.map constsOf [a, h, t])
    | ListRec (a, p, b, s, t) => List.concat (List.map constsOf [a, p, b, s, t])
    | Refl e => constsOf e
    | NatRec (p, b, s, target) => constsOf p @ constsOf b @ constsOf s @ constsOf target
    | Let (_, ty, e1, e2) => constsOf ty @ constsOf e1 @ constsOf e2
    | _ => []

  (* head constant and arguments of an application spine *)
  fun spine (App (f, a)) = (case spine f of SOME (c, args) => SOME (c, args @ [a]) | NONE => NONE)
    | spine (Const c) = SOME (c, [])
    | spine _ = NONE

  fun instantiate (body: Term) (binds: (string * Term) list) : Term =
    let
      (* [WHY] Sequential substitution rewrote earlier arguments containing a
         later placeholder: Subset (Var "%2") B became Subset B B. Kernel terms
         may use any string as a variable name. Rename template parameters to
         fresh temporary variables first, then insert the untouched arguments. *)
      val used = freeVars body @ List.map #1 binds @
                 List.concat (List.map (freeVars o #2) binds)
      fun prepare [] _ acc = List.rev acc
        | prepare ((x, replacement) :: rest) names acc =
            let val temporary = fresh "%inst" names
            in prepare rest (temporary :: names) ((x, temporary, replacement) :: acc) end
      val prepared = prepare binds used []
      val template = List.foldl
        (fn ((x, temporary, _), acc) => subst x (Var temporary) acc) body prepared
    in
      List.foldl (fn ((_, temporary, replacement), acc) => subst temporary replacement acc)
        template prepared
    end

  fun paramBinds (args: Term list) : (string * Term) list =
    #2 (List.foldl (fn (a, (i, acc)) => (i + 1, acc @ [("%" ^ Int.toString i, a)])) (1, []) args)

  (* Names of the definitions unfolded since the last reset; read by the axiom footprint
     report (tools/mktd3_axiom_footprint.ML). Bookkeeping only, it never changes a result. *)
  val definitionsUsed : string list ref = ref []
  fun noteDefinition (d: Definition) : unit =
    let val n = definitionName d in
      if List.exists (fn x => x = n) (!definitionsUsed) then ()
      else definitionsUsed := !definitionsUsed @ [n]
    end

  fun lookupDefinition (t: Term) : Term option =
    let
      fun tryDef d =
        case (d, t) of
          (DefPred (c, n, body), _) =>
            (case spine t of
               SOME (c', args) => if c' = c andalso List.length args = n then SOME (instantiate body (paramBinds args)) else NONE
             | NONE => NONE)
        | (DefMember (c, n, body), App (App (Const "In", z), opT)) =>
            (case spine opT of
               SOME (c', args) => if c' = c andalso List.length args = n
                                  then SOME (instantiate body (("%0", z) :: paramBinds args)) else NONE
             | NONE => NONE)
        | (DefClass (c, body), Const c') => if c = c' then SOME body else NONE
        | (DefTerm (c, _, body), Const c') => if c = c' then SOME body else NONE
        | (DefOperator (c, n, body), _) =>
            (case spine t of
               SOME (c', args) => if c' = c andalso List.length args = n then SOME (instantiate body (paramBinds args)) else NONE
             | NONE => NONE)
        | (DefType (c, tys, body), _) =>
            (case spine t of
               SOME (c', args) => if c' = c andalso List.length args = List.length tys
                                  then SOME (instantiate body (paramBinds args)) else NONE
             | NONE => NONE)
        | (DefMemberTyped (c, tys, body), App (App (Const "In", z), opT)) =>
            (case spine opT of
               SOME (c', args) => if c' = c andalso List.length args = List.length tys
                                  then SOME (instantiate body (("%0", z) :: paramBinds args)) else NONE
             | NONE => NONE)
        | (DefPairMember (c, n, body), App (App (Const "In", App (App (Const "DOPair", x), y)), opT)) =>
            (case spine opT of
               SOME (c', args) => if c' = c andalso List.length args = n
                                  then SOME (instantiate body (("%x", x) :: ("%y", y) :: paramBinds args)) else NONE
             | NONE => NONE)
        | _ => NONE
      fun first [] = NONE
        | first (d :: r) = (case tryDef d of SOME u => (noteDefinition d; SOME u) | NONE => first r)
    in
      first (definitionTable ())
    end

  fun unfoldDefsWith tick (t: Term) : Term =
    let
      val _ = tick ()
      fun unfoldDefs t = unfoldDefsWith tick t
    in
    case lookupDefinition t of
      SOME u => unfoldDefs u
    | NONE =>
    case t of
      Succ n => Succ (unfoldDefs n)
    | Pi (x, a, b) => Pi (x, unfoldDefs a, unfoldDefs b)
    | Sigma (x, a, b) => Sigma (x, unfoldDefs a, unfoldDefs b)
    | Id (a, u, v) => Id (unfoldDefs a, unfoldDefs u, unfoldDefs v)
    | Lam (x, a, b) => Lam (x, unfoldDefs a, unfoldDefs b)
    | App (e1, e2) =>
        (* an argument may unfold into a definitional redex (z in V, V := Kappa ...) *)
        let val t' = App (unfoldDefs e1, unfoldDefs e2) in
          case lookupDefinition t' of
            SOME u => unfoldDefs u
          | NONE => t'
        end
    | Pair (e1, e2) => Pair (unfoldDefs e1, unfoldDefs e2)
    | Fst e => Fst (unfoldDefs e)
    | Snd e => Snd (unfoldDefs e)
    | Transport (a, p, x, y, e, px) =>
        Transport (unfoldDefs a, unfoldDefs p, unfoldDefs x, unfoldDefs y,
          unfoldDefs e, unfoldDefs px)
    | TSum (a, b) => TSum ((unfoldDefs a), (unfoldDefs b))
    | InL (a, b, x) => InL ((unfoldDefs a), (unfoldDefs b), (unfoldDefs x))
    | InR (a, b, x) => InR ((unfoldDefs a), (unfoldDefs b), (unfoldDefs x))
    | SumRec (a, b, p, l, r, v) => SumRec ((unfoldDefs a), (unfoldDefs b), (unfoldDefs p), (unfoldDefs l), (unfoldDefs r), (unfoldDefs v))
    | TW (a, b) => TW (unfoldDefs a, unfoldDefs b)
    | Sup (a, b, x, s) => Sup (unfoldDefs a, unfoldDefs b, unfoldDefs x, unfoldDefs s)
    | WRec (a, b, p, e, t) => WRec (unfoldDefs a, unfoldDefs b, unfoldDefs p, unfoldDefs e, unfoldDefs t)
    | TTree a => TTree (unfoldDefs a)
    | Leaf (a, x) => Leaf ((unfoldDefs a), (unfoldDefs x))
    | Branch (a, l, r) => Branch ((unfoldDefs a), (unfoldDefs l), (unfoldDefs r))
    | TreeRec (a, p, l, b, t) => TreeRec ((unfoldDefs a), (unfoldDefs p), (unfoldDefs l), (unfoldDefs b), (unfoldDefs t))
    | TList a => TList (unfoldDefs a)
    | Nil a => Nil (unfoldDefs a)
    | Cons (a, h, t) => Cons (unfoldDefs a, unfoldDefs h, unfoldDefs t)
    | ListRec (a, p, b, s, t) => ListRec (unfoldDefs a, unfoldDefs p, unfoldDefs b, unfoldDefs s, unfoldDefs t)
    | Refl v => Refl (unfoldDefs v)
    | NatRec (p, b, s, target) =>
        NatRec (unfoldDefs p, unfoldDefs b, unfoldDefs s, unfoldDefs target)
    | Let (x, ty, e1, e2) =>
        Let (x, unfoldDefs ty, unfoldDefs e1, unfoldDefs e2)
    | other => other
    end

  fun unfoldDefs t = unfoldDefsWith (fuelCounter 20000) t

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
            | WRec _ => true | ListRec _ => true | NatRec _ => true | Transport _ => true | _ => false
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
             R = Set(K) /\ R can be compared after one unfolding without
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
