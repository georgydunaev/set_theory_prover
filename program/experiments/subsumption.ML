(**
  set_theory_prover/program/experiments/subsumption.ML
  First-Order Clause Subsumption Algorithm in Standard ML.

  Target: Poly/ML and CakeML.
  A clause C subsumes a clause D (C <= D) if there exists a substitution theta
  such that C theta is a subset of D. Used in resolution saturation loops to prune
  redundant clauses and prevent search space explosion.
**)

structure Subsumption =
struct

  open Unification

  datatype Literal =
      Pos of string * Term list
    | Neg of string * Term list

  type Clause = Literal list

  (* One-way matching: pattern theta = target, where target variables are rigid *)
  fun matchTerm (pat: Term) (tgt: Term) (s: Subst) : Subst option =
    case pat of
      Var x =>
        (case List.find (fn (v, _) => v = x) s of
          SOME (_, existing) => if existing = tgt then SOME s else NONE
        | NONE => SOME ((x, tgt) :: s))
    | Const c1 =>
        (case tgt of
          Const c2 => if c1 = c2 then SOME s else NONE
        | _ => NONE)
    | Fn (f1, args1) =>
        (case tgt of
          Fn (f2, args2) =>
            if f1 = f2 andalso List.length args1 = List.length args2 then
              ListPair.foldlEq
                (fn (p, t, opt) =>
                  case opt of
                    SOME s' => matchTerm p t s'
                  | NONE => NONE)
                (SOME s)
                (args1, args2)
            else NONE
        | _ => NONE)

  fun matchLiteral (litC: Literal) (litD: Literal) (s: Subst) : Subst option =
    case (litC, litD) of
      (Pos (p1, args1), Pos (p2, args2)) =>
        if p1 = p2 andalso List.length args1 = List.length args2 then
          ListPair.foldlEq
            (fn (a1, a2, opt) =>
              case opt of
                SOME s' => matchTerm a1 a2 s'
              | NONE => NONE)
            (SOME s)
            (args1, args2)
        else NONE
    | (Neg (p1, args1), Neg (p2, args2)) =>
        if p1 = p2 andalso List.length args1 = List.length args2 then
          ListPair.foldlEq
            (fn (a1, a2, opt) =>
              case opt of
                SOME s' => matchTerm a1 a2 s'
              | NONE => NONE)
            (SOME s)
            (args1, args2)
        else NONE
    | _ => NONE

  (* Backtracking search for substitution theta such that C theta subset D *)
  fun subsumes (c: Clause) (d: Clause) : bool =
    if List.length c > List.length d then false
    else if List.null c then true
    else
      let
        fun backtrack (remainingC: Clause) (currentSubst: Subst) : bool =
          case remainingC of
            [] => true
          | litC :: restC =>
              List.exists
                (fn litD =>
                  case matchLiteral litC litD currentSubst of
                    SOME nextSubst => backtrack restC nextSubst
                  | NONE => false)
                d
      in
        backtrack c []
      end

  (* Pure SML sort helper compatible across PolyML, MLton, SML/NJ, and CakeML *)
  fun sort cmp [] = []
    | sort cmp (x :: xs) =
        let
          val (left, right) = List.partition (fn y => cmp (x, y)) xs
        in
          sort cmp left @ (x :: sort cmp right)
        end

  (* Forward and backward filtering of clause sets *)
  fun filterSubsumed (clauses: Clause list) : Clause list =
    let
      val sorted = sort (fn (c1, c2) => List.length c1 > List.length c2) clauses
      fun insertClause (cl: Clause, acc: Clause list) : Clause list =
        if List.exists (fn r => subsumes r cl) acc then acc
        else
          cl :: List.filter (fn r => not (subsumes cl r)) acc
    in
      List.foldl insertClause [] sorted
    end

end;
