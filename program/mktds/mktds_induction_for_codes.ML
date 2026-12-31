(* program/mktds/mktds_induction_for_codes.ML: Example 1 of S. Artemov, arXiv:2403.12272, with the number of the formula as the only parameter: PA proves that
   for each number p of a code some instance of complete induction for p has a proof, namely the value of the term s. Untrusted: every theorem is a value of
   MKTDSPedestal.thm. Choices: mktds_complete_induction.ML.dev.md. *)
use "mktds/mktds_code_numbers.ML";
structure MKTDSInductionForCodes =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure CI = MKTDSCompleteInduction
    structure F = MKTDSArithmeticFormulas
    structure K = MKTDSArithmeticBounds
    structure M = MKTDSArithmeticNumbers
    structure O = MKTDSExtensionOrder
    structure R = MKTDSExtensionTruth
    structure V' = MKTDSMetalemmaVerifier
    open MKTDSExtensionArithmetic MKTDSExtensionTruths MKTDSExtensionRules MKTDSExtensionProofs MKTDSExtensionTrees MKTDSExtensionProvability
         MKTDSExtensionSubstitution MKTDSExtensionReflection MKTDSExtensionNumerals MKTDSExtensionNumeralSums MKTDSExtensionSets MKTDSExtensionAssignments
         MKTDSExtensionOpenFormulas MKTDSOpenProvability MKTDSInnerProofs MKTDSInnerInduction MKTDSCodeNumbers
    open MKTDSExtensionTuples.Words
    val v = A.variable
    val (x0, d0) = (point_term F.x_, point_term F.d_)
    val (y', e', p') = (V "y'", V "e'", V "n'")
    val hp = point_of (Var p')
    val [u', w] = [V "u'", V "w'"]
    val [vu, vw'] = List.map Var [u', w]
    fun wrong s = raise MKTDS ("induction for codes: " ^ s)
    fun code_number_ t = sy "code_is_code_number" [t]
    fun conditions_ (y, p, e) = sy "code_induction_conditions" [y, p, e]
  in
    (* ---- in a complete extension ---- *)
    fun some_name_and_result p = ex_in y' points (ex_in e' points (conjs (conditions_at (Var y', p, Var e'))))
    val code_numbers_have_conditions =      (* for each number p of a code there are y and e that meet the conditions of the induction for p *)
      let
        val p = Var p'
        val h = assume (code_number p)
        val hb = point [] (sum p (sum x0 d0))
        val th = cut_members (allInE names_have_no_bound hb, fn (hy, th) =>
          let
            val y = element hy
            val (is_y, above) = (andE1 th, andE2 th)
            fun not_ z rest =
              let val hs = [hy, hp]
                  val small = most_chain hs (most_intro (next z, next (element hb)) (point [] rest) (ring [] (sum (next z) rest) (next (element hb))), above)
              in notI (eq y z) (notE (at_points not_less_itself [point [] z]) (move (fn w => less z w) (assume (eq y z)) small)) end
            val fits_ = impEs (at_points greater_name_fits [hy, hp]) [is_y, above, h]
          in cut_members (andE2 fits_, fn (he, put_) =>
               intro_ (some_name_and_result p) [hy, he] (fn q => renamed_to q (andIs [is_y, not_ x0 (sum p d0), not_ d0 (sum p x0), andE1 fits_, put_]))) end)
      in all_points [p'] (impI (concl h) th) end

    (* ---- inside PA ---- *)
    (* PA proves: for each number p of a code there are y and e that meet the conditions *)
    val code_numbers_have_conditions_in_arithmetic =
      #2 (by_points (A.forall F.z_ (oimp (code_number_ (v F.z_)) (R.exists F.y_ (R.exists F.u_ (conditions_ (v F.y_, v F.z_, v F.u_))))))
        (fn q => case q of
          Node (_, [x], [_, q]) =>
            let val z = fresh () val hz = point_of (Var z) in case put [] (Var z) x q of
                Node (_, _, [a, b]) => allInI z points (impI a (renamed_to b
                  (impE (at_points code_numbers_have_conditions [hz]) (assume a)))) | _ => wrong "implication" end
        | _ => wrong "for all numbers"))
    (* for each number p of a code there are y and e that meet the conditions, and s(y, p, e) is a proof of complete induction for p.
       u and w: the numbers of the proofs of two theorems that s uses *)
    val () = define_term ("code_induction_has_proofs", ["u", "w"],
      let val (y, p, e) = (v F.y_, v F.z_, v F.u_)
      in A.forall F.z_ (oimp (code_number_ p) (R.exists F.y_ (R.exists F.u_ (sy "code_and" [conditions_ (y, p, e),
           code_is_proof_of (term_at [y, p, e, Var (V "u"), Var (V "w")] CI.written_proof,
           number "complete_induction" [y, p, e])])))) end)
    val () = constructors := !constructors @ ["code_induction_has_proofs"]
    fun induction_has_proofs (u, w) = sy "code_induction_has_proofs" [u, w]
    val induction_proved_for_code_numbers =          (* u and w: proofs of the two theorems *)
      let
        val [tu, tw] = List.map (fn x => assume (mem x M.trees)) [vu, vw']
        val proofs_ = [assume (proof vu CI.nothing_law A.pa), assume (proof vw' CI.last_law A.pa)]
        val [hr, hr'] = List.take (R.closed_variables, 2)
        val [r, r'] = List.map element [hr, hr']
        val (_, th) = by_points (induction_has_proofs (r, r')) (fn q =>
          let
            fun law (r, t, h, c) = move (fn w => proves_point (w, point_term c)) (sym (point_of_quotation (r, t)))
                  (move (fn w => proves_point (tree_point (element t), w)) (make_symbols [] c) (truth [t, M.tree [] c] ("says_proof", [element t, c]) [h]))
            val laws = [law (r, tu, hd proofs_, CI.nothing_law), law (r', tw, List.last proofs_, CI.last_law)]
          in case q of
              Node (_, [x], [_, q]) =>
                let val z = fresh () val hz = point_of (Var z) in case put [] (Var z) x q of
                    Node (_, _, [a, b]) => allInI z points (impI a (cut_members (impE (at_points code_numbers_have_conditions [hz]) (assume a), fn (hy, th) =>
                      cut_members (th, fn (he, given_) => intro_ b [hy, he] (fn q =>
                        let val th = at_points inner_induction_is_proved [hy, hz, he, point_theorem hr, point_theorem hr']
                        in renamed_to q (andI2 given_ (impEs th (parts 5 given_ @ laws))) end)))))
                  | _ => wrong "implication" end
            | _ => wrong "for all numbers" end)
        val th = at_quotations (for_closed [hr, hr'] (impIs [own (r, vu), own (r', vw')] th)) [tu, tw]
      in allInI u' M.trees (allInI w M.trees (impIs (List.map concl proofs_) th)) end
    (* so for some u and w: this theorem of PA, for their quotations *)
    val arithmetic_proves_induction_for_code_numbers =
      let
        val quoted = MKTDSProvability.quotation
        fun some_tree (th, c) use = members (impE (allInE MKTDSTreeProofs.trees_have_tree_proofs (M.tree [] c)) th, use)
        fun goal u w = conjs [proof u CI.nothing_law A.pa, proof w CI.last_law A.pa, proves A.pa (induction_has_proofs (quoted u, quoted w))]
        fun some_w u = ex_in w M.trees (goal u vw')
      in some_tree (CI.nothing_is_proved, CI.nothing_law) (fn (hu, p1) => some_tree (CI.last_is_proved, CI.last_law) (fn (hw, p2) =>
           let val (u, w1) = (element hu, element hw)
               val th = impEs (allInE (allInE induction_proved_for_code_numbers hu) hw) [p1, p2]
           in exInI u' (some_w vu) hu (exInI w (goal u vw') hw (andIs [p1, p2, th])) end)) end

    (* ---- the formula holds at the quotation of each code ---- *)
    val codes_have_code_numbers =
      let
        val [ha, hb, hn] = List.map (point_of o Var o V) ["a'", "b'", "n'"]
        val (a_, b_) = (V "v0", V "v1")
        val [a, b, n] = List.map element [ha, hb, hn]
        val h = assume (contains_codes (a, b, n))
        val rules_ = parts 4 (opened_fresh h)
        (* [WHY] for variables: the search in MKTDSExtensionOrder would open the point of a tree *)
        val sizes = List.map (fn (f, i) => all_points [a_, b_] (O.most_by [] (Var i, symbol f [Var a_, Var b_])))
              [("code_app", a_), ("code_app", b_), ("code_bind", b_)]
        fun claim c = imp (at_most (tree_point c) n) (entry (tree_point c) (a, b, n))
        (* rule number i for the code u, which has the names and the codes of ts as parts; ths: |- the claims for the codes *)
        fun case_ (i, u) (ts, ths) names_ =
          let
            val e = point_of_tree_term ts u
            val small = assume (at_most (tree_point u) n)
            val small' = move (fn w => at_most w n) e small
            val hs = List.map tree_point_in ts @ [hn]
            fun part_ m = valOf (List.find (fn th => concl th = at_most m (right_side e)) (List.map (fn th => at_points th (List.take (hs, 2))) sizes))
            fun smaller th = (case concl th of Node (_, _, [Node (_, _, [_, m, _]), _]) =>
                  impE th (most_chain hs (part_ m, small')) | _ => wrong "smaller")
            val facts = List.map (fn (t, h) => truth [t] ("says_name", [element t]) [h]) names_ @ List.map smaller ths
            val th = impEs (at_points (List.nth (rules_, i)) (List.map tree_point_in ts)) (facts @ [small'])
          in impI (concl small) (move (fn w => entry w (a, b, n)) (sym e) th) end
        fun leaf i f [(h, _)] = let val t = M.name_tree h in case_ (i, f (element h)) ([t], []) [(t, h)] end | leaf _ _ _ = wrong "leaf"
        val by_code = K.code_induction claim
          [leaf 0 A.variable, leaf 1 (fn y => sy "code_const" [y]),
           K.binary (fn (h1, p1) => fn (h2, p2) => case_ (2, code_app (element h1) (element h2)) ([M.code_tree h1, M.code_tree h2], [p1, p2]) []),
           K.binder (fn h => fn (hc, p) => let val t = M.name_tree h
                                           in case_ (3, code_bind (element h) (element hc)) ([t, M.code_tree hc], [p]) [(t, h)] end)]
        val hc = assume (mem vc V'.codes)
        val tc = M.code_tree hc
        val own_point = tree_point_in tc
        val whole = code_number (tree_point vc)
        val hr = hd R.closed_variables
        val r = element hr
        val in_h = folded_ whole (allInI (V "a'") points (allInI (V "b'") points (impE (allInE (allInI (V "n'") points
              (impI (at_most (tree_point vc) n) (impI (concl h) (impE (allInE by_code hc) (assume (at_most (tree_point vc) n)))))) own_point)
              (at_points O.most_itself [own_point]))))
        val (_, th) = by_points (code_number_ r) (fn q => renamed_to q (move code_number (sym (point_of_quotation (r, tc))) in_h))
      in allInI c V'.codes (at_quotations (for_closed [hr] (impI (own (r, vc)) th)) [tc]) end
  end
end;
