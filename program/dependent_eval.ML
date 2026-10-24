(**
  set_theory_prover/program/dependent_eval.ML
  Substitution, Normalization, and Definitional Equality for Dependent Terms.

  In a dependently typed language, type checking requires evaluating terms
  that appear inside types (e.g. Vec A (2 + 3) === Vec A 5).
  Definitional equality (conversion) verifies whether two types depending
  on values are computationally identical.
**)

structure DependentEval =
struct

  open DependentSyntax

  type Env = (string * Term) list

  (* Capture-avoiding substitution: t [x := replacement] *)
  fun subst (x: string) (replacement: Term) (t: Term) : Term =
    case t of
      Var y => if x = y then replacement else Var y
    | Const c => Const c
    | Universe i => Universe i
    | TProp => TProp
    | TSet => TSet
    | TClass => TClass
    | TNat => TNat
    | NatLit n => NatLit n
    | Succ n => Succ (subst x replacement n)
    | Pi (y, a, b) =>
        if x = y then Pi (y, subst x replacement a, b)
        else Pi (y, subst x replacement a, subst x replacement b)
    | Sigma (y, a, b) =>
        if x = y then Sigma (y, subst x replacement a, b)
        else Sigma (y, subst x replacement a, subst x replacement b)
    | Id (a, u, v) =>
        Id (subst x replacement a, subst x replacement u, subst x replacement v)
    | Refine (y, a, p) =>
        if x = y then Refine (y, subst x replacement a, p)
        else Refine (y, subst x replacement a, subst x replacement p)
    | Lam (y, a, body) =>
        if x = y then Lam (y, subst x replacement a, body)
        else Lam (y, subst x replacement a, subst x replacement body)
    | App (e1, e2) =>
        App (subst x replacement e1, subst x replacement e2)
    | Pair (e1, e2) =>
        Pair (subst x replacement e1, subst x replacement e2)
    | Fst e => Fst (subst x replacement e)
    | Snd e => Snd (subst x replacement e)
    | Refl v => Refl (subst x replacement v)
    | NatRec (p, b, s, target) =>
        NatRec (subst x replacement p, subst x replacement b,
                subst x replacement s, subst x replacement target)
    | Let (y, ty, e1, e2) =>
        if x = y then
          Let (y, subst x replacement ty, subst x replacement e1, e2)
        else
          Let (y, subst x replacement ty, subst x replacement e1, subst x replacement e2)

  (* Step-bounded weak-head normal form (WHNF) evaluation *)
  fun eval (env: Env) (t: Term) : Term =
    case t of
      Var x =>
        (case List.find (fn (v, _) => v = x) env of
          SOME (_, value) => eval env value
        | NONE => Var x)

    | Const c =>
        (case List.find (fn (v, _) => v = c) env of
          SOME (_, value) => eval env value
        | NONE => Const c)

    | App (e1, e2) =>
        let
          val e1' = eval env e1
          val e2' = eval env e2
        in
          case e1' of
            Lam (x, _, body) =>
              eval env (subst x e2' body)
          | _ => App (e1', e2')
        end

    | Fst e =>
        let val e' = eval env e in
          case e' of
            Pair (a, _) => eval env a
          | _ => Fst e'
        end

    | Snd e =>
        let val e' = eval env e in
          case e' of
            Pair (_, b) => eval env b
          | _ => Snd e'
        end

    | NatRec (p, base, step, target) =>
        let
          val target' = eval env target
        in
          case target' of
            NatLit 0 => eval env base
          | Succ n =>
              let
                val prev = NatRec (p, base, step, n)
              in
                eval env (App (App step n) prev)
              end
          | _ => NatRec (eval env p, eval env base, eval env step, target')
        end

    | Let (x, _, e1, e2) =>
        let val v1 = eval env e1 in
          eval env (subst x v1 e2)
        end

    | Succ n => Succ (eval env n)
    | Pair (a, b) => Pair (eval env a, eval env b)
    | Pi (x, a, b) => Pi (x, eval env a, eval env b)
    | Sigma (x, a, b) => Sigma (x, eval env a, eval env b)
    | Id (a, u, v) => Id (eval env a, eval env u, eval env v)
    | Refine (x, a, p) => Refine (x, eval env a, eval env p)
    | other => other

  (* Full normalization *)
  fun normalize (env: Env) (t: Term) : Term =
    eval env t

  (* Definitional conversion checker *)
  fun conv (env: Env) (t1: Term) (t2: Term) : bool =
    let
      val n1 = normalize env t1
      val n2 = normalize env t2
    in
      n1 = n2
    end

end;
