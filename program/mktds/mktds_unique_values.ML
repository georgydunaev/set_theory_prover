(* program/mktds/mktds_unique_values.ML: in a complete extension a term or formula has at a list, without moves, at most one value. Untrusted: every theorem is
   a value of MKTDSPedestal.thm. Choices: mktds_truth_program_statements.ML.dev.md.

   By induction on the number x: a rule makes an entry from entries for parts of x, which are smaller, so two rules that make values for x have equal
   values for the parts, and give equal values or exclude each other. For a variable the list gets smaller. *)
use "mktds/mktds_truth_clauses.ML";
structure MKTDSUniqueValues =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure F = MKTDSArithmeticFormulas
    structure O = MKTDSExtensionOrder
    structure R = MKTDSExtensionTruth
    structure S = MKTDSTruthProgramStatements
    structure V' = MKTDSExtensionInversion
    open MKTDSExtensionArithmetic MKTDSExtensionRules MKTDSExtensionProofs MKTDSExtensionNumerals MKTDSExtensionSets
         MKTDSExtensionAssignments MKTDSEvaluationSteps MKTDSEvaluationValues MKTDSEvaluationConditions MKTDSTruthClauses
    val [x, e, v, w, q] = List.map V ["x'", "e'", "v'", "w'", "q'"]
    val [vx, ve, vv, vw, vq] = List.map Var [x, e, v, w, q]
    fun wrong s = raise MKTDS ("unique_values: " ^ s)
    fun occurs x u = case u of Var y => x = y | Node (_, _, us) => List.exists (occurs x) us | _ => false
    fun rewritten x h th = if occurs x (concl th) then move (fn u => put [] u x (concl th)) h th else th             (* h: |- x = u *)
    fun is_var u = case u of Var _ => true | _ => false
    fun first f [] = NONE | first f (y :: ys) = (case f y of NONE => first f ys | r => r)
    fun taken f [] = NONE                                                                    (* the first member with f, and the others *)
      | taken f (y :: ys) = if f y then SOME (y, ys) else Option.map (fn (z, zs) => (z, y :: zs)) (taken f ys)
  in
    (* |- Bot from facts: entries, equations and inequalities, and "all_evaluated". Equations are used to rewrite all others. Two entries for the same x and e
       have the same value, if law facts (x, e) gives |- for all v, w, if both are values, v = w. *)
    fun refuted hs law facts =
      let
        fun value_of h = case concl h of Node ("evaluatedIn", _, [_, x, e, s, v]) => if s = zero_ then SOME (x, e, v) else NONE | _ => NONE
        fun contradiction th = case concl th of
            Node ("Not", _, [Node ("Eq", _, [s, t])]) => if s = t then SOME (notE th (refl s)) else NONE
          | Node ("Bot", _, _) => SOME th | _ => NONE
        fun is_equation th = case concl th of Node ("Eq", _, _) => true | _ => false
        fun equal_values facts h k = case (value_of h, value_of k) of
            (SOME (x, e, v), SOME (x', e', v')) => if x = x' andalso e = e' andalso v <> v' then
                 Option.map (fn law => impEs (at_points law [point hs v, point hs v']) [h, k]) (law facts (x, e)) else NONE
          | _ => NONE
        fun pairs facts = let fun go [] = NONE | go (h :: more) = (case first (equal_values facts h) more of NONE => go more | r => r) in go facts end
        (* what all splittings of a sum k + w have, k and w have *)
        fun splitting_at facts h = case concl h of
            Node ("areAllEvaluatedIn", _, [_, _, _, _, _, Node ("point_sum", _, [_, k, w])]) =>
              let val th = impE (at_points (opened_fresh h) [point hs k, point hs w]) (refl (sum k w))
              in if List.exists (fn th' => concl th' = concl th) facts then NONE else SOME th end
          | _ => NONE
        fun go facts = case first contradiction facts of SOME no => no | NONE => (case taken is_equation facts of
            SOME (e, rest) => (case concl e of
                Node (_, _, [Var y, _]) => go (List.map (rewritten y e) rest)
              | Node (_, _, [_, Var y]) => go (List.map (rewritten y (sym e)) rest)
              | _ => (go (V'.solve hs e @ rest) handle V'.Clash no => no))
          | NONE => (case first (splitting_at facts) facts of
                SOME th => go (th :: facts)
              | NONE => (case pairs facts of SOME same => go (same :: facts) | NONE => wrong "nothing follows")))
      in go facts end
    (* from two entries with values for the same x and e, by the rules that make them *)
    fun same_values hs law others (h, k) =
      let val (v, w) = (case (concl h, concl k) of (Node (_, _, [_, _, _, _, v]), Node (_, _, [_, _, _, _, w])) => (v, w) | _ => wrong "same_values")
          val goal = eq v w
          val no = assume (neg goal)
      in inverted hs goal h (fn hs1 => fn facts1 => inverted (hs1 @ hs) goal k (fn hs2 => fn facts2 =>
           raa_not goal (refuted (hs2 @ hs1 @ hs) law (no :: facts1 @ facts2 @ others)))) end
    (* |- goal, "for all points ..., if p and q, then ...": as for_points *)
    val [n1, n2, n3, n4] = List.take (MKTDSProgramInstances.plain_places, 4)
    val [x1, x2, x3, x4] = List.map A.variable [n1, n2, n3, n4]
    fun one_value x e = List.foldr (fn (y, c) => A.forall y c) (oimp (S.value_of (x, e, x3)) (oimp (S.value_of (x, e, x4)) (A.equal x3 x4))) [n3, n4]
    fun smaller hs facts u = first (fn h => case concl h of       (* the law of an induction at u, if u is smaller *)
        Node ("AllIn", _, [_, Node ("Imp", _, [Node (_, _, [_, _, whole]), _])]) =>
          (SOME (impE (allInE (law_ h) (point hs u)) (O.less_by [] (u, whole))) handle MKTDS _ => NONE) | _ => NONE) facts
    and law_ h = MKTDSArithmeticLaws.renamed h
    val variables_have_one_value =                     (* all q e v w: variables of the list e *)
      let val hq = point_of vq
          fun q_ u = symbol "code_var" [u]
          val env = in_env [(n1, hq)]
          val th = strong_induction env (n2, one_value (MKTDSExtensionProofs.number "code_var" [x1]) x2) (fn (he, ih) =>
            for_points (fn (hs, ps) => fn _ => same_values (he :: hq :: hs)
                (fn facts => fn (x, e) => if x = q_ vq then smaller (he :: hq :: hs) facts e else NONE) [ih] (hd ps, List.last ps))
              (R.says env n2 (one_value (MKTDSExtensionProofs.number "code_var" [x1]) x2) he))
      in allInI q points th end
    val values_are_unique =                            (* all x e v w. v and w are values of x at e --> v = w *)
      let
        val c = A.forall n2 (one_value x1 x2)
        val env = in_env []
        fun law hs facts (x, e) = case x of
            Node ("point_code_var", _, [_, q]) => SOME (at_points variables_have_one_value [point hs q, point hs e])
          | _ => Option.map (fn th => allInE (law_ th) (point hs e)) (smaller hs facts x)
      in strong_induction env (n1, c) (fn (hx, ih) =>
           for_points (fn (hs, ps) => fn _ => same_values (hx :: hs) (law (hx :: hs)) [ih] (hd ps, List.last ps)) (R.says env n1 c hx)) end
    fun value_is_unique (h, k) (hx, he, hv, hw) = impEs (at_points values_are_unique [hx, he, hv, hw]) [h, k]
  end
end;
