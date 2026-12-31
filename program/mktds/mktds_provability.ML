(* program/mktds/mktds_provability.ML: the formula "the formula with this quotation is provable in PA", and the first condition of Hilbert, Bernays
   and Loeb for it: if PA proves a, it proves "a is provable".
   The argument. If PA proves a, there is a tree u that is a proof of a. Let i be the number of the pair (u, a), k the number of u and t that of a. "To be a
   proof" is decided in PA (mktds_proof_predicate.ML), so PA proves "i is the number of a proof", and by calculation i = (k, t). So PA proves
   "some x is the number of a proof with the last formula t".
   Untrusted: every theorem is a value of MKTDSPedestal.thm.
   Choices: mktds_selector_proofs.ML.dev.md. *)
use "mktds/mktds_tree_proofs.ML";
use "mktds/mktds_diagonal_lemma.ML";
structure MKTDSProvability =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSJudgements
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure K = MKTDSArithmeticBounds
    structure M = MKTDSArithmeticNumbers
    structure O = MKTDSTreeOrder
    structure S = MKTDSArithmeticSearch
    structure SP = MKTDSSelectorProofs
    structure V' = MKTDSMetalemmaVerifier
    structure F = MKTDSArithmeticFormulas
    structure C = MKTDSTreeCodes
    structure D = MKTDSTrueNumbers
    structure P = MKTDSCertificates
    structure G = MKTDSDiagonalLemma
    structure J = MKTDSJudgementRules
    structure TP = MKTDSTreeProofs
    val (numerals, shows, trees, has, codes, pa) = (A.numerals, E.shows, M.trees, M.has, V'.codes, A.pa)
    val (element, closed) = (A.element, E.closed_numeral)
    val sub_ = A.substitution
    fun result_set h = hd (A.substitution_sets h)         (* |- isSet r, from |- isSubstitution(r, c, y, t) *)
    val [q, i, t] = List.map V ["q", "i", "t"]
    val [vq, vi, vt] = List.map Var [q, i, t]
    val predicate = MKTDSProofFormula.predicate
  in
    (* ---- the quotation of a tree ---- *)
    val quotation_is_unique =
      let
        val r = V "r'" val vr = Var r            (* [WHY] quotation_forms binds r *)
        val h = assume (quotes vq vc)
        fun p (q, c) = all_set r (imp (quotes vr c) (eq vr q))
        fun trees_differ sets (c, d) goal e = raa goal (notE (different_tags sets (c, d)) e)       (* from |- c = d for trees of different forms *)
        (* the three ways to quote c, where c is the tree of the case i of the definition *)
        fun case_ sets case_no (q, c) same =
          let
            val k = assume (quotes vr c)
            val sr = set_ vr
            val goal = eq vr q
            fun leaf d h = trees_differ sets (c, d) goal (andE2 h)
          in allSetI r (impI (concl k) (J.alternatives goal (impE (at_with (sr :: is_set sets c :: sets) [vr, c] J.quotation_forms) k)
               (List.map (fn j => if case_no = j then same else if j < 3 then leaf (if j = 1 then zero else one zero) else
                  fn h => J.opened_form 8 h (fn ([_, a, _, b], _ :: e :: more) => trees_differ (sets @ List.take (more, 4)) (c, pair a b) goal e | _ => raise MKTDS "quotation_is_unique"))
                [1, 2, 3]))) end
        fun leaf i qc = fn _ => case_ [] i qc andE1
        fun pair_ ([p1, a1, q1, b1], sets, [(_, SOME i1), (_, SOME i2)]) =
              case_ sets 3 (quoted_pair p1 q1, pair a1 b1) (fn h => J.opened_form 8 h (fn ([p', a', r', b'], e1 :: e2 :: more) =>
                let
                  val [s1, s2, s3, s4, k1, k2] = more
                  val (f1, f2) = pair_parts (sets @ [s1, s2, s3, s4]) e2                             (* a1 = a', b1 = b' *)
                  val g1 = impE (at_with [s1] [p'] i1) (move (quotes p') (sym f1) k1)
                  val g2 = impE (at_with [s3] [r'] i2) (move (quotes r') (sym f2) k2)
                in move (fn w => eq vr (quoted_pair p1 w)) g2 (move (fn w => eq vr (quoted_pair w r')) g1 e1) end
                | _ => raise MKTDS "quotation_is_unique"))
          | pair_ _ = raise MKTDS "quotation_is_unique"
        val th = V'.pair_induction ("isTreeQuotationClosed", quotations) (q, c, p (vq, vc)) [leaf 1 (A.pa_zero, zero), leaf 2 (A.succ A.pa_zero, one zero), pair_] h
      in allSetIs [q, c] (impI (concl h) th) end
    (* the quotation as a function *)
    val [x', y'] = List.map V ["x'", "y'"]
    val quoted_by = quotes (Var y') (Var x')
    val () = define_term ("tree_quotation", ["c"], sy "value" [pairs_with x' y' quoted_by, vc])
    fun quotation c = sy "tree_quotation" [c]
    val quotation_of_tree =          (* for each tree c: |- tree_quotation(c) is a set and a quotation of c *)
      let val hc = assume (mem vc trees)
          val sc = A.member_set hc
          val th = members (allInE G.trees_have_quotations hc, fn (sr, hr) =>
            let val r = (case element hr of Node (_, _, [r, _]) => r | _ => raise MKTDS "quotation_of_tree")
                val e = SP.value_of_pairs [sc, sr] (x', y', quoted_by) (vc, r) hr (fn w => fn out => 
                          let val only = impE (at_with [sr, sc] [r, vc] quotation_is_unique) hr
                          in impE (at_with [set_ w] [w] only) out end)
                val e = move (fn w => eq w r) (sym (unfold (MKTDSArithmeticModel.own_names (quotation vc)) (quotation vc))) e
            in move (fn w => conj (set w) (quotes w vc)) (sym e) (andI2 sr hr) end)
      in allInI c trees th end

    (* ---- the formula ----
       "some x is the number of a proof, with a last formula that has the number t": for a term t *)
    val (x_, f_, w_) = (P.x_, P.f_, P.w_)
    fun no c = oimp c code_bot
    fun not_the_pair x t = A.forall f_ (no (A.equal x (F.pa_pair (A.variable f_) t)))
    fun not_the_formula t = not_the_pair (A.variable x_) t
    val () = define_term ("code_provable", ["t"], no (A.forall x_ (oimp predicate (not_the_formula vt))))
    fun provable t = sy "code_provable" [t]
    (* PA proves provable(t), if it proves some a and t is the number of a *)
    val opened_names = F.pa_pair_name :: A.language
    (* |- isSubstitution(e, c, y, t), where the names of formulas are opened; facts and subs as in substitution_theorem_with *)
    fun put_with facts subs sets (e, c, y, t) =
      let fun raw p = let val (q, _, _) = opened opened_names p in q end
          fun raw_term u = case raw (eq u u) of Node (_, _, [v, _]) => v | _ => raise MKTDS "put_with"
      in up_to opened_names (sub_ e c y t) (SP.substitution_theorem_with (facts, subs) sets y (raw_term t) (raw_term c)) end
    val instances_are_decided =        (* the theorem of MKTDSProofPredicate for a pair of trees with the number i, and e' with i put for x_ *)
      let
        val th = MKTDSProofPredicate.Instances.instance_is_decided
        val h_pair = assume (has (pair vu va) vi)
        val (_, hi) = M.numbered h_pair
        val e' = V "e'"
        val h = assume (sub_ (Var e') predicate x_ vi)
        val sets = [set_ vu, set_ va, set_ vi, result_set h]
        val closed_ = MKTDSArithmeticValues.closes_more (is_set [] predicate :: sets) (MKTDSArithmeticValues.closes_nothing (is_set [] predicate), F.name_of x_, hi, h)
        val th = E.given (is_set sets (pair vu va) :: sets) (impE (impI (concl hi) (impE (impI (concl closed_) th) closed_)) hi)
      in allSetIs [u, a, i] (allI e' (impIs [concl h_pair, concl h] th)) end
    val predicate_code = G.named_as (unfold [] predicate) (fn w => mem w codes)
      (S.code [MKTDSProofFormula.r_code, MKTDSProofFormula.s_code, MKTDSProofFormula.q_code] (definiens (unfold [] predicate)))
    val (hx, hf) = (F.name_of x_, F.name_of f_)
    fun number_of (hi, _, _) = (element hi, closed hi)                     (* the numeral of a number, and |- it is a closed term *)
    (* |- PA proves provable(t), from a pair: |- PA proves e, the formula predicate with i for x_, and |- PA proves i = (k, t).
       In PA: if no x is a proof with the last formula t, take i for x and k for the first part of the pair. *)
    fun shown_by_pair sets (he, (vi, ci), (k, ck), ct) (is_proof, is_pair) =
      let
        val vt = (case concl ct of Node (_, _, [t, _]) => t | _ => raise MKTDS "shown_by_pair")
        val e = (case concl he of Node (_, _, [e, _, _, _]) => e | _ => raise MKTDS "shown_by_pair")
        fun absent x h = E.not_free_in (is_set [] x) h
        val facts = [absent x_ ct, absent f_ ct, absent f_ ci, absent f_ ck, F.apart x_ f_, F.apart f_ x_]
        val none = A.forall x_ (oimp predicate (not_the_formula vt))
        val none_at_i = oimp e (not_the_pair vi vt)
        val i_put =
          let val p = fresh () val h = assume (sub_ e (Var p) x_ vi)
              val th = put_with facts [h] (set_ (Var p) :: sets) (none_at_i, oimp (Var p) (not_the_formula vt), x_, vi)
          in impE (at_with [is_set [] predicate] [predicate] (allSetI p (impI (concl h) th))) he end
        val k_put = put_with facts [] sets (no (A.equal vi (F.pa_pair k vt)), no (A.equal vi (F.pa_pair (A.variable f_) vt)), f_, k)
        val at_i = App (Known (K.instance_of hx (E.term_of ci) i_put), Hyp none)
        val at_k = App (Known (K.instance_of hf (E.term_of ck) k_put), App (at_i, Known is_proof))
      in G.named_as (unfold (body_variables (provable vt)) (provable vt)) shows (A.in_pa sets (no none) (Lam (none, App (at_k, Known is_pair)))) end
    val provable_from_theorem =          (* all a, t. if PA proves a and t is the number of a, PA proves provable(t) *)
      let
        val h = assume (proves pa va)
        val hn = assume (C.is_number vt va)
        val (ha, ct, _) = C.number_parts hn
      in allIs [a, t] (impIs [concl h, concl hn] (members (impE (allInE TP.trees_have_tree_proofs ha) h, fn (hu, proof_) =>
        O.with_number (M.tree [hu, ha] (pair (element hu) va)) (fn pi => O.with_number hu (fn pu =>
          G.put_closed x_ (closed (#1 pi)) predicate_code (fn he =>
            let
              val (vu, i, k) = (element hu, number_of pi, number_of pu)
              val sets = List.map A.member_set [hu, ha, #1 pi, #1 pu, ct] @ [result_set he]
              val e = (case concl he of Node (_, _, [e, _, _, _]) => e | _ => raise MKTDS "provable_from_theorem")
              val is_proof = impE (andE1 (impEs (allE e (at_with sets [vu, va, #1 i] instances_are_decided)) [#2 pi, he])) proof_
              val number_ = impEs (at_with [] [#1 k, vt, vu, va] C.number_pair) [C.numeral_number pu, hn]
              val is_pair = impEs (at_with [] [#1 i, F.pa_pair (#1 k) vt, pair vu va] D.equal_numbers) [C.numeral_number pi, number_]
            in shown_by_pair sets (he, i, k, ct) (is_proof, is_pair) end)))))) end

    (* ---- the operator, and the first condition ----
       [WHY] Of the tree part of a, not of a: so it has a value for each set a, and is a formula with a number. *)
    val () = define_term ("provability_of", ["a"], provable (quotation (TP.part va)))
    fun box a = sy "provability_of" [a]
    val number_of_quotation =          (* for a tree c: |- isNumberOf(tree_quotation(c), c) *)
      let val hc = assume (mem vc trees)
          val both = allInE quotation_of_tree hc
      in allInI c trees (impE (at_with [andE1 both, A.member_set hc] [quotation vc, vc] G.quotation_is_number) (andE2 both)) end
    val parts_are_proved =             (* if PA proves a, it proves the tree part of a *)
      let val h = assume (proves pa va)
          val smaller = close_def_with [x] (sub TP.tree_pa pa) (allInI x TP.tree_pa (andE1 (A.out_of (assume (mem vx TP.tree_pa)))))
      in allI a (impI (concl h) (obtain (open_def_with [fresh ()] (impE (allE va TP.tree_theory_proves_parts) h)) (fn (w, th) =>
           proves_intro (impEs (at [Var w, TP.part va, TP.tree_pa, pa] SP.more_axioms) [smaller, th])))) end
    val theorems_are_provable =        (* all sets a. if PA proves a, it proves provability_of(a) *)
      let val (sa, h) = (set_ va, assume (proves pa va))
          val tree_ = TP.part_tree sa
          val c = TP.part va
          val th = impEs (at_with [] [c, quotation c] provable_from_theorem) [impE (allE va parts_are_proved) h, allInE number_of_quotation tree_]
      in allSetI a (impI (concl h) (G.named_as (unfold (body_variables (box va)) (box va)) shows th)) end
  end
end;
