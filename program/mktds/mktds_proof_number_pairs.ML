(* program/mktds/mktds_proof_number_pairs.ML: PA decides its proof predicate at the number of each pair of numerals, also of those that are no numbers of
   trees. Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_added_axiom.ML.dev.md. *)
use "mktds/mktds_proof_predicate.ML";
(* the numeral i of the pair of the numerals f and g for x_ *)
structure MKTDSProofNumberPairs =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSJudgements
    open MKTDSPredicateWords
    open MKTDSCertificateLaws
    structure P = MKTDSCertificates
    val [f, g] = List.map V ["f1", "g1"]
    val [vf, vg] = List.map Var [f, g]
  in
    val (hi, hf, hg) = (number i, number f, number g)
    val pair_is = assume (is (code_pair vf vg) vi)
    fun proof_parts (f, g) (u, a) = conjs [C.is_number f u, C.is_number g a, proof u a A.pa]
    fun some_proof (f, g) = ex_in u trees (ex_in a trees (proof_parts (f, g) (vu, va)))
    val fact = some_proof (vf, vg)
    fun is_fact (hu, ha) hs = exInI u (ex_in a trees (proof_parts (vf, vg) (vu, va))) hu (exInI a (proof_parts (vf, vg) (element hu, va)) ha (andIs hs))
    val judgement_number = sy "number_says_proof" [vf, vg]
    fun judged (u, a) = says ("says_proof", [u, a])
    val parts_closed = List.map number_closed [hf, hg]
    (* |- c in true_numbers <-> fact, from |- PA proves c = judgement_number *)
    fun judgement_is_true (hc_, no) =
      let
        val c = element hc_
        fun judged_number (n1, n2) (u, a) = C.number_of [n1, n2] (judged (u, a))
        val closed_judgement = F.closed_of parts_closed judgement_number
        val hs = number_closed hc_ :: closed_judgement :: parts_closed
        val back_ = L.symmetric hs no                       (* judgement_number = c *)
        fun moved h e hw = C.with_value h (fn (hk, k, e') => C.number_by (#1 (C.number_parts h), hw, hk, k, L.chain (hw :: number_closed hk :: hs) [e, e']))
        val out = impI (true_number c) (D.out_numbers (assume (true_number c)) (fn (hj, no') =>
          let
            val whole = moved no' back_ closed_judgement
            val def = unfold (body_variables judgement_number) judgement_number
            val opened = move (fn w => C.is_number w (element hj)) def whole
            fun pair_of t = case t of Node (_, _, [c, d]) => (c, d) | _ => raise MKTDS "pair_of"
            fun split h use =
              let val (c, d) = pair_of (case concl h of Node (_, _, [c, _]) => c | _ => raise MKTDS "split")
              in D.with_parts_of (F.closed_of parts_closed c, F.closed_of parts_closed d) h use end
          in split opened (fn (_, _, _, _, n) => split n (fn (_, _, _, n, _) => split n (fn (hu, ha, _, n1, n2) =>
               let
                 val (u, a) = (element hu, element ha)
                 val same = impEs (at_with [] [judgement_number, judgement_number, element hj, judged (u, a)] D.equal_trees)
                              [whole, judged_number (n1, n2) (u, a), L.reflexive [closed_judgement] judgement_number]
                 val proof_ = List.last (true_facts (List.map A.member_set [hu, ha]) (move (fn w => mem w truths) same hj))
               in is_fact (hu, ha) [n1, n2, proof_] end))) end))
        val back = impI fact (members (assume fact, fn (hu, th) => members (th, fn (ha, th) =>
              let val [n1, n2, p] = parts 3 th
                  val number_ = moved (judged_number (n1, n2) (element hu, element ha)) no (number_closed hc_)
              in D.into_numbers hc_ (state ("says_proof", [element hu, element ha]) [hu, ha, p]) number_ end)))
      in iffI out back end
    type parts = unit
    fun with_parts use = use ()
    val numbers = [(P.x_, hi)]
    fun with_judgement _ use = members (allInE E.closed_terms_have_values (F.closed_of parts_closed judgement_number), fn (hc_, e) =>
          use (hc_, L.symmetric (F.closed_of parts_closed judgement_number :: [number_closed hc_]) e))
    fun named_out _ hs (named, hc_) =
      members (named, fn (hf', th) => members (andE2 th, fn (hg', th) =>
            let
              val (f', g') = (element hf', element hg')
              val hs = closed_all [hf', hg'] @ parts_closed @ hs
              val (e1, e2) = (andE1 (andE2 th), andE2 (andE2 th))
              val e1 = opened_pairs (is vi (code_pair f' g')) e1
              val (ef, eg) = same_parts hs (f', g', vf, vg) (L.chain hs [L.symmetric hs e1, L.symmetric hs pair_is])
              fun at (f, g) = is (element hc_) (sy "number_says_proof" [f, g])
            in move (fn w => at (vf, w)) (M.same_numeral (hg', hg) eg) (move (fn w => at (w, g')) (M.same_numeral (hf', hf) ef) e2) end))
    fun named_in _ hs (named, _, no) =
      let
        val hs = parts_closed @ hs
        val f_small = at_most hs (hf, vi) (first_part hs (hf, hg, pair_is))
        val e1 = opened_pairs (is vi (pa_pair vf vg)) (L.symmetric hs pair_is)
        val g_ = some_body named hf
      in some named hf (andI2 f_small (second_part hs (hf, hg, pair_is) (fn (hs, w, e) => some g_ hg (andI2 (at_most hs (hg, vi) (w, e)) (andI2 e1 no))))) end
  end
end;
structure MKTDSProofPairPredicate =
struct
  structure Instances = MKTDSJudgementPredicate (structure P0 = MKTDSProofFormula structure K = MKTDSProofNumberPairs)
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    open MKTDSPredicateWords
    open MKTDSProofNumberPairs
    structure P = MKTDSProofFormula
    val x_ = MKTDSCertificates.x_
  in
    (* numerals i f1 g1, i the number of the pair (f1, g1): the instance e' of the proof predicate at i is provable if f1 and g1 are the numbers of a
       proof and its formula; else it is refuted *)
    val pairs_are_decided =
      let
        val e_ = V "e'"
        val h_sub = assume (A.substitution (Var e_) P.predicate x_ vi)
        val se = hd (parts 3 (open_def h_sub))
        val sets = se :: List.map A.member_set [hi, hf, hg]
        val closed_ = W.closes_more (is_set [] P.predicate :: sets) (W.closes_nothing (is_set [] P.predicate), F.name_of x_, hi, h_sub)
        val th = E.given sets (impE (impI (concl closed_) Instances.instance_is_decided) closed_)
        val [V_f, V_g] = List.map (fn h => case element h of Var x => x | _ => i) [hf, hg]
      in allInI i numerals (allInI V_f numerals (allInI V_g numerals (allI e_ (impIs [concl pair_is, concl h_sub] th)))) end
  end
end;
