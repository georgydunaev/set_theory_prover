(* program/mktds/mktds_least_proofs.ML: for a notion of proof (mktds_proof_notions.ML), PA proves that a formula that is provable at the numeral of n_ has exactly
   one least proof there. Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_complete_extensions.ML.dev.md. *)
use "mktds/mktds_proof_notions.ML";
functor MKTDSLeastProofs (Notion : MKTDS_PROOF_NOTION) =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure F = MKTDSArithmeticFormulas
    structure P = MKTDSExtensionPoints
    structure R = MKTDSExtensionTruth
    open MKTDSExtensionArithmetic MKTDSExtensionTruths MKTDSExtensionRules MKTDSExtensionProofs MKTDSExtensionProvability MKTDSExtensionReflection MKTDSExtensionNumerals
         MKTDSExtensionOpenFormulas MKTDSOpenProvability
    open MKTDSExtensionTuples.Words
    val shows = E.shows
    val hr = hd R.closed_variables
    val r = element hr
  in
    (* for some y: y is the least proof, and each w that is the least proof is y *)
    fun has_least_proof r = R.exists F.y_ (sy "code_and" [Notion.least_proof (r, v F.y_), A.forall F.w_ (oimp (Notion.least_proof (r, v F.w_)) (A.equal (v F.w_) (v F.y_)))])
    val provable_has_least_proof =       (* a in trees: PA proves "a is provable at the numeral of n_" --> there is exactly one least proof *)
      let
        val (j, k, m, w) = (V "j", V "k", V "m", V "w")          (* [WHY] different names: least n u is used with u = m and u = w *)
        val vk = Var k
        val pr = P.point r
        fun proves_at n u = ex_in k points (conj (numeral vk n) (is_true (Notion.says (u, symbol "code_for_term" [pr, vk]))))
        fun least n u = conj (proves_at n u) (all_in j points (imp (less (Var j) u) (neg (proves_at n (Var j)))))
        val (_, th) = open_theorem (oimp (Notion.provable_formula r) (has_least_proof r)) (fn hn => fn q =>
          let
            val (p1, p2) = (case q of Node ("Imp", _, [p, q]) => (p, q) | _ => raise MKTDS "least_proofs")
            val n = element hn
            val env = R.environment_of [(bound_name, hn)]
            fun goal u = conj (least n u) (all_in w points (imp (least n (Var w)) (eq (Var w) u)))
            val th = Notion.with_provable (assume p1) (fn (hq, kq) => (fn (hf, pf) =>
              let val first = exInI k (conj (numeral vk n) (is_true (Notion.says (element hf, symbol "code_for_term" [pr, vk])))) hq (andI2 kq pf)
                  val c = Notion.proof_at (r, v F.y_)
              in with_least env (F.y_, c) (ex_in m points (goal (Var m))) (hf, renamed_to (R.says env F.y_ c hf) first) (fn (hm, cm, minimal) =>
                   let
                     val u = element hm
                     val own_ = renamed_to (least n u) (andI2 cm minimal)
                     val hw = point_of (Var w)
                     val hl = assume (least n (Var w))
                     val e = by_three (hw, hm)
                           (fn h => raa (eq (Var w) u) (notE (impE (allInE (andE2 own_) hw) h) (andE1 hl)))
                           (fn e => e)
                           (fn h => raa (eq (Var w) u) (notE (impE (allInE (andE2 hl) hm) h) (andE1 own_)))
                   in exInI m (goal (Var m)) hm (andI2 own_ (allInI w points (impI (concl hl) e))) end) end))
          in impI p1 (renamed_to p2 th) end)
      in for_closed (hr :: Notion.closed_variables) th end
    val everywhere_exactly_one =         (* the same for all n_, if PA proves that a is provable at each numeral *)
      let val h = assume (shows (Notion.provable_formula r))
          val c = has_least_proof r
          val sets = List.map (A.member_set o R.over []) [Notion.provable_formula r, c]
          val th = A.in_pa sets c (App (Known (List.foldl (fn (h, th) => allInE th h) provable_has_least_proof (hr :: Notion.closed_variables)), Known h))
      in for_closed (hr :: Notion.closed_variables) (impI (concl h) (A.generalised (F.name_of bound_name) th)) end
  end
end;
