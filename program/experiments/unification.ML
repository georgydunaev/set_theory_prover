(**
  set_theory_prover/program/experiments/unification.ML
  Robinson's First-Order Unification Algorithm with Occurs Check in Standard ML.

  Target: Poly/ML and CakeML.
  Provides sound syntactic unification for first-order terms and formulas
  without reliance on external Python scripts.
**)

structure Unification =
struct

  datatype Term =
      Var of string
    | Const of string
    | Fn of string * Term list

  type Subst = (string * Term) list

  exception UnificationFailure of string

  (* Pretty-printing terms *)
  fun termToString (t: Term) : string =
    case t of
      Var x => "?" ^ x
    | Const c => c
    | Fn (f, args) => f ^ "(" ^ String.concatWith ", " (List.map termToString args) ^ ")"

  (* Apply substitution to a term *)
  fun applySubst (s: Subst) (t: Term) : Term =
    case t of
      Var x =>
        (case List.find (fn (v, _) => v = x) s of
          SOME (_, replacement) => applySubst s replacement
        | NONE => Var x)
    | Const c => Const c
    | Fn (f, args) => Fn (f, List.map (applySubst s) args)

  (* Occurs check: returns true if variable x occurs in term t under subst *)
  fun occursCheck (x: string) (t: Term) (s: Subst) : bool =
    case t of
      Var y =>
        if x = y then true
        else
          (case List.find (fn (v, _) => v = y) s of
            SOME (_, replacement) => occursCheck x replacement s
          | NONE => false)
    | Const _ => false
    | Fn (_, args) => List.exists (fn arg => occursCheck x arg s) args

  (* Compute Most General Unifier (MGU) *)
  fun unifyStep (t1: Term) (t2: Term) (s: Subst) : Subst =
    let
      val t1' = applySubst s t1
      val t2' = applySubst s t2
    in
      if t1' = t2' then s
      else
        case (t1', t2') of
          (Var x, _) =>
            if occursCheck x t2' s then
              raise UnificationFailure ("Occurs check failed: variable ?" ^ x ^ " occurs in " ^ termToString t2')
            else
              (x, t2') :: s

        | (_, Var y) =>
            if occursCheck y t1' s then
              raise UnificationFailure ("Occurs check failed: variable ?" ^ y ^ " occurs in " ^ termToString t1')
            else
              (y, t1') :: s

        | (Const c1, Const c2) =>
            if c1 = c2 then s
            else raise UnificationFailure ("Constant clash: " ^ c1 ^ " vs " ^ c2)

        | (Fn (f1, args1), Fn (f2, args2)) =>
            if f1 <> f2 orelse List.length args1 <> List.length args2 then
              raise UnificationFailure ("Function symbol or arity clash: " ^ f1 ^ " vs " ^ f2)
            else
              ListPair.foldl (fn (a1, a2, acc) => unifyStep a1 a2 acc) s (args1, args2)

        | _ => raise UnificationFailure ("Clash between distinct term kinds: " ^ termToString t1' ^ " and " ^ termToString t2')
    end

  fun unify (t1: Term) (t2: Term) : Subst option =
    SOME (unifyStep t1 t2 [])
    handle UnificationFailure _ => NONE

end;
