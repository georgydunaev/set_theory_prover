(* program/mktds/mktds_truth_connectives.ML: programs that prove in PA how the evaluations treat equations, implication and the variables in a list, and that
   the truth formulas without quantifiers say "the value is 1". Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices:
   mktds_truth_program_statements.ML.dev.md. *)
use "mktds/mktds_unique_values.ML";
use "mktds/mktds_truth_prefix_facts.ML";
structure MKTDSTruthConnectives =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure F = MKTDSArithmeticFormulas
    structure Q = MKTDSQuantifierPrefix
    structure S = MKTDSTruthProgramStatements
    structure ST = MKTDSSigmaTruth
    open MKTDSExtensionArithmetic MKTDSExtensionRules MKTDSExtensionProofs MKTDSExtensionNumerals MKTDSExtensionSets
         MKTDSExtensionAssignments MKTDSEvaluationSteps MKTDSEvaluationValues MKTDSEvaluationConditions MKTDSProgramInstances MKTDSTruthClauses
         MKTDSUniqueValues
    val [e, m, p, q, u, v, x, y] = List.map (V o str) (String.explode "empquvxy")
    fun wrong s = raise MKTDS ("truth_connectives: " ^ s)
    fun code f us = MKTDSExtensionProofs.number f us
    fun value0 (x, v) e = S.value_of (x, e, v)
  in
    (* |- goal, a formula or its negation, from |- the entry h: by the rules for h, the facts and the uniqueness of values *)
    fun by_values hs facts goal h =
      let fun law hs _ (x, e) = SOME (at_points values_are_unique [point hs x, point hs e])
          val no = case goal of Node ("Not", _, [p]) => assume p | _ => assume (neg goal)
      in inverted hs goal h (fn hs' => fn found =>
           let val bot_ = refuted (hs' @ hs) (law (hs' @ hs)) (no :: found @ facts)
           in case goal of Node ("Not", _, [p]) => notI p bot_ | _ => raa_not goal bot_ end) end
    fun both_ways p q out back = iffI (impI p (out (assume p))) (impI q (back (assume q)))
    val decided_equation = exactly S.decided_equation (clause [x, y, e, m, p]
      (fn [x, y, e, m, p] => oimp (value0 (x, m) e) (oimp (value0 (y, p) e) (S.decides (code "pa_eq" [x, y], e) (A.equal m p))) | _ => wrong "=")
      (fn (hs as [hx, hy, he, hm, hp], hs' as [_, h2]) => (fn q => (case q of
          Node (_, _, [Node (_, _, [p1, same]), Node (_, _, [p0, no])]) =>
            let fun condition_ v = at_points value_of_equation [hx, hy, he, point [] v]
            in andI2 (both_ways p1 same (by_values hs hs' same) (fn e => shown_by (condition_ one_) [hm]
                        (move (fn w => evaluated (element hy, element he, zero_, w)) (sym e) h2 :: hs')))
                     (both_ways p0 no (by_values hs hs' no) (fn no => shown_by (condition_ zero_) [hm, hp] (no :: hs'))) end
        | _ => wrong "=")) | _ => wrong "="))
    val entries_of_implication = exactly S.entries_of_implication (clause [x, y, e]
      (fn [x, y, e] => S.and_ (S.iff_ (value0 (code "code_imp" [x, y], S.one_) e, S.or_ (value0 (x, S.zero_) e, value0 (y, S.one_) e)),
                               S.iff_ (value0 (code "code_imp" [x, y], S.zero_) e, S.and_ (value0 (x, S.one_) e, value0 (y, S.zero_) e))) | _ => wrong "-->")
      (fn (hs, _) => fn q => by (one_is_not_zero :: notI (eq zero_ one_) (notE one_is_not_zero (sym (assume (eq zero_ one_)))) :: refl zero_ :: refl one_ ::
             List.map (at_code value_of_implication hs) [one_, zero_]) q))

    (* ---- the variables in a list ---- *)
    val entry_of_first = exactly S.entry_of_first (clause [q, e, m]
      (fn [q, e, m] => S.value_of (S.variable_number q, S.longer (q, m, e), m) | _ => wrong "first")
      (fn ([hq, he, hm], _) => (fn _ => shown_by (at_points value_of_listed_variable [hq, hq, hm, he, hm]) [] []) | _ => wrong "first"))
    val entry_of_other = exactly S.entry_of_other (clause [q, p, e, m, v]
      (fn [q, p, e, m, v] => oimp (oneg (A.equal q p)) (oimp (value0 (S.variable_number q, m) e)
        (value0 (S.variable_number q, m) (S.longer (p, v, e)))) | _ => wrong "other")
      (fn ([hq, hp, he, hm, hv], hs) => (fn _ => shown_by (at_points value_of_listed_variable [hq, hp, hv, he, hm]) [] hs) | _ => wrong "other"))

    (* ---- no quantifiers for moves ----
       The truth formulas for the level 0 are code_true_after(0); this holds exactly if the value without moves is 1. *)
    val [cx] = [S.in_ x S.closed_terms]
    fun no_level_ f = S.iff_ (S.truth_at f (Var x, S.list_), S.value_of (Var x, S.list_, S.one_))
    val nothing_moved = MKTDSEvaluationFormulas.code_true_after S.zero_
    val value_after_nothing =
      let val th = parameter_theorem 2 (fn [x, e] => S.iff_ (S.truth_at nothing_moved (x, e), S.value_of (x, e, S.one_)) | _ => wrong "no moves")
            (for_points (fn (hs as [hx, he], _) => (fn q => (case q of
                Node (_, _, [p, _]) => MKTDSTruthPrefixFacts.all_entries hs ((element hx, element he), zero_) p | _ => wrong "no moves"))
                | _ => wrong "no moves"))
      in instances [cx] [] [] th [closed_argument cx, list_argument] (no_level_ nothing_moved) end
    fun at_level_zero goal (truth_, prefix_, moves, moves_begin, prefix_begins) =
      let val f = MKTDSEvaluationFormulas.code_true_after
          val e1 = unfold [] (truth_ zero)
          val e2 = cong (fn t => prefix_ (f t) zero) moves_begin
          val e = trans (trans e1 e2) (prefix_begins (is_set [] nothing_moved))
      in exactly goal (move (fn f => S.some_program [cx] [] (Var x) (S.proves_ (no_level_ f))) (sym e) value_after_nothing) end
    val no_level = at_level_zero S.no_level (ST.sigma_truth, Q.some_prefix, Q.some_moves, #some_begins Q.moves, #some_begins o Q.prefixes)
    val no_level_of_pi = at_level_zero S.no_level_of_pi (ST.pi_truth, Q.all_prefix, Q.all_moves, #all_begins Q.moves, #all_begins o Q.prefixes)
  end
end;
