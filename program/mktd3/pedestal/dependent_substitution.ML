(**
  set_theory_prover/program/mktd3/pedestal/dependent_substitution.ML
  Variables of MKTD3 pedestal terms: free variables, fresh names, substitution, alpha-equivalence.

  1. Capture-avoiding substitution: detects variable capture and renames the binder to a fresh name.
  2. Alpha-equivalence compares bound variables through the list of pairs of binders above them.
**)

structure DependentSubstitution =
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

end;
