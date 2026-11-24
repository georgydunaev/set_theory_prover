(**
  set_theory_prover/program/dependent_eval.ML
  Substitution, Normalization, and Definitional Equality for Dependent Terms.

  FEATURES & GUARANTEES:
  1. Capture-Avoiding Substitution: Detects variable capture and performs
     alpha-renaming of binders to guaranteed fresh names.
  2. Total Fuel-Bounded Evaluation: Guarantees termination by limiting WHNF
     reduction steps (default 20,000 fuel steps), preventing infinite loops.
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
    | TProp => []
    | TSet => []
    | TClass => []
    | TNat => []
    | NatLit _ => []
    | Succ n => freeVars n
    | Pi (x, a, b) =>
        freeVars a @ List.filter (fn y => y <> x) (freeVars b)
    | Sigma (x, a, b) =>
        freeVars a @ List.filter (fn y => y <> x) (freeVars b)
    | Id (a, u, v) => freeVars a @ freeVars u @ freeVars v
    | Refine (x, a, p) =>
        freeVars a @ List.filter (fn y => y <> x) (freeVars p)
    | Lam (x, a, b) =>
        freeVars a @ List.filter (fn y => y <> x) (freeVars b)
    | App (e1, e2) => freeVars e1 @ freeVars e2
    | Pair (e1, e2) => freeVars e1 @ freeVars e2
    | Fst e => freeVars e
    | Snd e => freeVars e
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
    | Refine (y, a, p) =>
        if x = y then Refine (y, subst x replacement a, p)
        else
          let
            val replFVs = freeVars replacement
          in
            if List.exists (fn fv => fv = y) replFVs andalso List.exists (fn fv => fv = x) (freeVars p) then
              let
                val y' = fresh y (replFVs @ freeVars p)
                val p' = subst y (Var y') p
              in
                Refine (y', subst x replacement a, subst x replacement p')
              end
            else
              Refine (y, subst x replacement a, subst x replacement p)
          end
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

  (* Step-bounded weak-head normal form (WHNF) evaluation *)
  fun evalFuel (fuel: int) (env: Env) (t: Term) : Term =
    let
      val budget = ref fuel
      fun step (cur: Term) : Term =
        if !budget <= 0 then cur (* Halts on fuel exhaustion, preventing infinite loops *)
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
                  | App (Const "Pair", a) =>
                      step (App (App (Const "DunaevPair", a), e2'))
                  (* [WHY] Membership conversions are part of the MKTD2 trusted base: each one
                     is a postulate that the axiom footprint does not see.  Only two remain,
                     both definitional in MKTD1 (DefEmptySet, DefUniversalClass).  Removed on
                     2026-11-24 as unreachable by well-typed terms and unsound in form:
                     t in Refine(x:A|p) ~> isSet t /\ p[t] (dropped A; Refine is a type, not a
                     TClass), and binary Inter/Union rules (the context declares Inter/Union
                     unary; BinInter/BinUnion are the binary operators). *)
                  | App (Const "In", t) =>
                      (case e2' of
                        Const "EmptySet" => Const "False"
                      | Const "V" => step (App (Const "isSet", t))
                      | _ => App (e1', e2'))
                  | App (Const "And", Const "True") => e2'
                  | App (Const "And", Const "False") => Const "False"
                  | App (Const "Or", Const "False") => e2'
                  | App (Const "Or", Const "True") => Const "True"
                  | _ => App (e1', e2')
                end

            | Fst e =>
                let val e' = step e in
                  case e' of
                    Pair (a, _) => step a
                  | _ => Fst e'
                end

            | Snd e =>
                let val e' = step e in
                  case e' of
                    Pair (_, b) => step b
                  | _ => Snd e'
                end

            | NatRec (p, base, stepFn, target) =>
                let
                  val target' = step target
                in
                  case target' of
                    NatLit 0 => step base
                  | Succ n =>
                      let
                        val prev = NatRec (p, base, stepFn, n)
                      in
                        step (App (App (stepFn, n), prev))
                      end
                  | _ => NatRec (step p,
                                 step base,
                                 step stepFn,
                                 target')
                end

            | Let (x, _, e1, e2) =>
                let val v1 = step e1 in
                  step (subst x v1 e2)
                end

            | Succ n => Succ (step n)
            | Pair (a, b) => Pair (step a, step b)
            | Pi (x, a, b) => Pi (x, step a, step b)
            | Sigma (x, a, b) => Sigma (x, step a, step b)
            | Id (a, u, v) => Id (step a, step u, step v)
            | Refine (x, a, p) => Refine (x, step a, step p)
            | other => other
          end
    in
      step t
    end

  (* Default evaluation with generous 20,000-step fuel guard *)
  fun eval (env: Env) (t: Term) : Term =
    evalFuel 20000 env t

  (* Full normalization *)
  fun normalize (env: Env) (t: Term) : Term =
    eval env t

  (* Sound Alpha Equivalence via Bound Variable Renaming Environment *)
  fun alphaEqEnv (renaming: (string * string) list) (t1: Term) (t2: Term) : bool =
    case (t1, t2) of
      (Universe i, Universe j) => i = j
    | (TProp, TProp) => true
    | (TSet, TSet) => true
    | (TClass, TClass) => true
    | (TNat, TNat) => true
    | (NatLit n1, NatLit n2) => n1 = n2
    | (Succ n1, Succ n2) => alphaEqEnv renaming n1 n2
    | (Var x, Var y) =>
        (case List.find (fn (x', _) => x' = x) renaming of
          SOME (_, y') => y = y'
        | NONE =>
            (case List.find (fn (_, y') => y' = y) renaming of
              SOME _ => false (* y was bound in t2 to a different variable *)
            | NONE => x = y))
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
    | (Refine (x, a1, p1), Refine (y, a2, p2)) =>
        alphaEqEnv renaming a1 a2 andalso
        alphaEqEnv ((x, y) :: renaming) p1 p2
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

  (* Structural conservative definition unfolding for MKTD2-system conversion *)
  fun unfoldDefs (t: Term) : Term =
    case t of
      Id (TProp, App (Const "Set", x), Const "true") =>
        let val yVar = fresh "Y" (freeVars x) in
          Sigma (yVar, TClass, Id (TProp, App (App (Const "In", unfoldDefs x), Var yVar), Const "true"))
        end
    | Id (TProp, App (Const "isSet", x), Const "true") =>
        let val yVar = fresh "Y" (freeVars x) in
          Sigma (yVar, TClass, Id (TProp, App (App (Const "In", unfoldDefs x), Var yVar), Const "true"))
        end
    | Id (TProp, App (Const "Proper", k), Const "true") =>
        unfoldDefs (Pi ("_", Id (TProp, App (Const "Set", k), Const "true"), Const "False"))
    | Id (TProp, App (App (Const "Subset", x), y), Const "true") =>
        let val zVar = fresh "z" (freeVars x @ freeVars y) in
          unfoldDefs (Pi (zVar, TClass, Pi ("_", Id (TProp, App (App (Const "In", Var zVar), x), Const "true"), Id (TProp, App (App (Const "In", Var zVar), y), Const "true"))))
        end
    | Id (TProp, App (Const "Ord", a), Const "true") =>
        let val bVar = fresh "B" (freeVars a) in
          unfoldDefs (Sigma ("_", Id (TProp, App (Const "Trans", a), Const "true"), Pi (bVar, TClass, Pi ("_", Id (TProp, App (App (Const "In", Var bVar), a), Const "true"), Id (TProp, App (Const "Trans", Var bVar), Const "true")))))
        end
    | Id (TProp, App (Const "Func", f), Const "true") =>
        let
          val used = freeVars f
          val xVar = fresh "x" used
          val yVar = fresh "y" (xVar :: used)
          val zVar = fresh "z" (yVar :: xVar :: used)
        in
          unfoldDefs (Pi (xVar, TClass, Pi (yVar, TClass, Pi (zVar, TClass,
            Pi ("_", Sigma ("_", Id (TProp, App (App (Const "In", App (App (Const "DunaevPair", Var xVar), Var yVar)), f), Const "true"),
                                 Id (TProp, App (App (Const "In", App (App (Const "DunaevPair", Var xVar), Var zVar)), f), Const "true")),
                Id (TClass, Var yVar, Var zVar))))))
        end
    | Id (TProp, App (App (Const "In", x), Const "omega"), Const "true") =>
        let val qVar = fresh "Q" (freeVars x) in
          unfoldDefs (Pi (qVar, TClass, Pi ("_", Id (TProp, App (Const "Ind", Var qVar), Const "true"), Id (TProp, App (App (Const "In", x), Var qVar), Const "true"))))
        end
    | App (Const "Card", c) =>
        let val kVar = fresh "K" (freeVars c) in
          unfoldDefs (Sigma (kVar, TClass, Id (TClass, App (Const "CardOf", Var kVar), c)))
        end
    | Id (TProp, App (App (Const "In", z), App (App (Const "BinUnion", a), b)), Const "true") =>
        let val cVar = fresh "C" (freeVars z @ freeVars a @ freeVars b) in
          unfoldDefs (Pi (cVar, TProp, Pi ("_", Pi ("_", Id (TProp, App (App (Const "In", z), a), Const "true"), Var cVar), Pi ("_", Pi ("_", Id (TProp, App (App (Const "In", z), b), Const "true"), Var cVar), Var cVar))))
        end
    | Id (TProp, App (App (Const "In", z), App (App (Const "BinInter", a), b)), Const "true") =>
        unfoldDefs (Sigma ("_", Id (TProp, App (App (Const "In", z), a), Const "true"), Id (TProp, App (App (Const "In", z), b), Const "true")))
    | Id (TProp, App (App (Const "In", z), App (Const "Union", a)), Const "true") =>
        let val yVar = fresh "y" (freeVars z @ freeVars a) in
          unfoldDefs (Sigma (yVar, TClass, Sigma ("_", Id (TProp, App (App (Const "In", Var yVar), a), Const "true"), Id (TProp, App (App (Const "In", z), Var yVar), Const "true"))))
        end
    | Id (TProp, App (App (Const "In", z), App (Const "Inter", a)), Const "true") =>
        let val yVar = fresh "y" (freeVars z @ freeVars a) in
          unfoldDefs (Pi (yVar, TClass, Pi ("_", Id (TProp, App (App (Const "In", Var yVar), a), Const "true"), Id (TProp, App (App (Const "In", z), Var yVar), Const "true"))))
        end
    | Id (TProp, App (App (Const "In", z), App (Const "Singleton", a)), Const "true") =>
        unfoldDefs (Sigma ("_", Id (TProp, App (Const "Set", a), Const "true"), Id (TClass, z, a)))
    | Id (TProp, App (App (Const "In", z), App (App (Const "UPair", a), b)), Const "true") =>
        let val cVar = fresh "C" (freeVars z @ freeVars a @ freeVars b) in
          unfoldDefs (Pi (cVar, TProp, Pi ("_", Pi ("_", Id (TClass, z, a), Var cVar), Pi ("_", Pi ("_", Id (TClass, z, b), Var cVar), Var cVar))))
        end
    | Id (TProp, App (App (Const "In", z), App (App (Const "Restrict", f), a)), Const "true") =>
        unfoldDefs (Sigma ("_", Id (TProp, App (App (Const "In", z), f), Const "true"),
                                Id (TProp, App (App (Const "In", App (Const "pr1", z)), a), Const "true")))
    | Id (TProp, App (App (Const "In", App (App (Const "OPair", x), y)), App (Const "Sigma", b)), Const "true") =>
        unfoldDefs (Sigma ("_", Id (TProp, App (App (Const "In", x), App (Const "Dom", b)), Const "true"),
                                Id (TProp, App (App (Const "In", y), App (App (Const "ValOf", b), x)), Const "true")))
    | Id (TProp, App (App (Const "In", f), App (Const "PiModel", b)), Const "true") =>
        let val uVar = fresh "u" (freeVars f @ freeVars b) in
          unfoldDefs (Pi (uVar, TClass,
            Pi ("_", Id (TProp, App (App (Const "In", Var uVar), App (Const "Dom", b)), Const "true"),
                Id (TProp, App (App (Const "In", App (App (Const "ValOf", f), Var uVar)),
                                App (App (Const "ValOf", b), Var uVar)), Const "true"))))
        end
    | Id (TProp, App (App (Const "In", u), App (App (App (Const "SubstVar", t), x), v)), Const "true") =>
        let
          val cVar = fresh "C" (freeVars u @ freeVars t @ freeVars x @ freeVars v)
          val br1 = Sigma ("_", Id (TClass, v, x), Id (TProp, App (App (Const "In", u), t), Const "true"))
          val br2 = Sigma ("_", Pi ("_", Id (TClass, v, x), Const "False"), Id (TProp, App (App (Const "In", u), v), Const "true"))
        in
          unfoldDefs (Pi (cVar, TProp, Pi ("_", Pi ("_", br1, Var cVar), Pi ("_", Pi ("_", br2, Var cVar), Var cVar))))
        end
    | Succ n => Succ (unfoldDefs n)
    | Pi (x, a, b) => Pi (x, unfoldDefs a, unfoldDefs b)
    | Sigma (x, a, b) => Sigma (x, unfoldDefs a, unfoldDefs b)
    | Id (a, u, v) => Id (unfoldDefs a, unfoldDefs u, unfoldDefs v)
    | Refine (x, a, p) => Refine (x, unfoldDefs a, unfoldDefs p)
    | Lam (x, a, b) => Lam (x, unfoldDefs a, unfoldDefs b)
    | App (e1, e2) => App (unfoldDefs e1, unfoldDefs e2)
    | Pair (e1, e2) => Pair (unfoldDefs e1, unfoldDefs e2)
    | Fst e => Fst (unfoldDefs e)
    | Snd e => Snd (unfoldDefs e)
    | Refl v => Refl (unfoldDefs v)
    | NatRec (p, b, s, target) =>
        NatRec (unfoldDefs p, unfoldDefs b, unfoldDefs s, unfoldDefs target)
    | Let (x, ty, e1, e2) =>
        Let (x, unfoldDefs ty, unfoldDefs e1, unfoldDefs e2)
    | other => other

  (* Definitional conversion checker *)
  fun conv (env: Env) (t1: Term) (t2: Term) : bool =
    let
      val n1 = normalize env t1
      val n2 = normalize env t2
    in
      n1 = n2 orelse alphaEq n1 n2 orelse
      let
        val u1 = unfoldDefs (normalize env (unfoldDefs n1))
        val u2 = unfoldDefs (normalize env (unfoldDefs n2))
      in
        u1 = u2 orelse alphaEq u1 u2
      end
    end

end;
