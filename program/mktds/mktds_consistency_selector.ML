(* program/mktds/mktds_consistency_selector.ML: PA proves of each number that it is no proof of falsity, or proves that this has a proof: the formula "n_ is
   a proof of a" satisfies isProofFormula for PA, and the least proof of "n_ is no proof of falsity" is a selector that PA verifies.
   Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_complete_extensions.ML.dev.md. *)
use "mktds/mktds_open_provability.ML";
structure MKTDSConsistencySelector =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure F = MKTDSArithmeticFormulas
    structure M = MKTDSArithmeticNumbers
    structure P = MKTDSExtensionPoints
    structure Pr = MKTDSProvability
    structure R = MKTDSExtensionTruth
    structure SP = MKTDSSelectorProofs
    structure TP = MKTDSTreeProofs
    open MKTDSExtensionArithmetic MKTDSExtensionTruths MKTDSExtensionRules MKTDSExtensionInversion MKTDSExtensionProofs MKTDSExtensionQuotations MKTDSExtensionTrees
         MKTDSExtensionProvability MKTDSExtensionSubstitution MKTDSExtensionReflection MKTDSExtensionRulesProvable MKTDSExtensionNumerals MKTDSExtensionNumeralSums
         MKTDSExtensionNamed MKTDSExtensionTuples MKTDSExtensionRefutation MKTDSExtensionInstances MKTDSExtensionOpenFormulas MKTDSOpenProvability
    val element = A.element
    val points = P.points
    val shows = E.shows
    val v = A.variable
    fun point_of u = assume (mem u points)
    fun move f e th = let val z = fresh () in impE (replace z (f (Var z)) e) th end
    fun members (th, k) = obtain th (fn (_, h) => cut (andE1 h) (k (andE1 h, andE2 h)))
    fun code_tree hc = allInE M.codes_are_trees (R.plain_is_code hc)
    val [xx, xy, xz, _, _, _] = List.map v rule_names
    val [n1, n2, n3, _, _, _] = rule_names
    fun number f us = sy ("number_" ^ f) us
    val truth_ = truth_predicate
    val [hr, hr', _] = R.closed_variables
    val [r, r'] = List.map element [hr, hr']
    val ha = assume (mem va M.trees)
    fun implication q = case q of Node ("Imp", _, [p, q]) => (p, q) | _ => raise MKTDS "implication"
  in
    (* ---- "n_ is a proof of a": both answers are provable at the numeral of n_ ----
       r is the quotation of the tree a, and r' that of the formula, or of its negation. *)
    val proof_ = code_proof_of r
    val no_proof_ = oneg proof_
    val statement = number "says_proof" [xx, r]
    fun proof_statement_of (h, hn) = symbol "says_proof" [element hn, P.point r]
    (* th: the theorem "for all x: if (not) T(x is a proof of r), then (not) c(x)"; lemma: PA proves such a true statement *)
    fun answer_at_numerals (c, premise) proved =
      let
        val at_c = opaque_code proof_formula_facts (R.over [] c)
        val said_ = theorem_about [at_c, number_r, truth_] ("aiai", code_all_ [n1] (oimp (premise (of_term truth_ statement)) (of_term at_c xx)))
              (fn ([hx, _], [h, e]) => (fn q =>
                 let val u = symbol "says_proof" [element hx, P.point r]
                     fun yes h = said h (point [hx, point_theorem hr] u)
                     fun back p th = let val z = fresh () val e' = assume (eq (Var z) u) in renamed_to p (allInI z points (impI (concl e') (move is_true (sym e') th))) end
                 in case q of
                      Node ("Not", _, [p]) => notI p (notE h (case concl h of Node (_, _, [b]) => back b (move (fn w => proves_point (w, P.point r)) e (assume p)) | _ => raise MKTDS "answer"))
                    | _ => move (fn w => proves_point (w, P.point r)) (sym e) (yes h) end) | _ => raise MKTDS "answer_at_numerals")
        val e' = point_of_quotation (r', code_tree (R.over [] c))
        val pr = tree_point_in (#tree number_r)
        val name_r = name_of_r ha
        val (_, th) = open_theorem (oimp c (provable_formula r')) (fn hn => fn q =>
          let val (p1, p2) = implication q
              val n = element hn val h = assume p1
              val u = symbol "says_proof" [n, P.point r]
          in impI p1 (members (at_points numerals_exist [hn], fn (hk, kk) =>
               let val hs = [hk, hn, pr, point_theorem hr, tree_point_in (#tree at_c)]
                   val name_n = name_of_numeral hs kk
                   val t = symbol "number_says_proof" [element hk, element pr]
                   val th = follow [at_c, number_r, truth_] hs said_ [name_n] [proved hs h (u, t) (name_by hs [name_n, name_r] (t, u))]
               in renamed_to p2 (move (fn w => provable_at w n) (sym e') (at_intro (#point at_c) n hk kk th)) end)) end)
      in allInI a M.trees (for_closed [hr, hr'] (impIs [own (r, va), own (r', c)] th)) end
    val proofs_are_recognised =
      answer_at_numerals (proof_, fn p => p) (fn hs => fn h => fn (u, t) => fn name =>
        let val [hn, hr_] = List.map (point hs) (arguments_of h)
            val (t1, t2) = trees_of_proof hn hr_ h
        in use_law true_is_proved hs [u, t] [h, true_tree hs [t1, t2] u, name] end)
    val other_numbers_are_recognised =
      answer_at_numerals (no_proof_, oneg) (fn hs => fn h => fn (u, t) => fn name => use_law untrue_is_refuted_at hs [u, t] [h, name])
    fun everywhere ht th hn =           (* |- a is provable at the numeral of n, from |- a is provable *)
      let val pa = tree_point_in ht
      in members (at_points numerals_exist [hn], fn (hq, kq) => at_intro (element pa) (element hn) hq kq
           (use_law provable_everywhere [hq, pa] [element pa, element hq] [is_tree ht, #is_tree (numeral_term [hq, hn] kq), th])) end
    val proofs_give_provability =       (* a in trees, r its quotation: PA proves "n_ is a proof of a" --> "a is provable at the numeral of n_" *)
      let val e = point_of_quotation (r, ha)
          val (_, th) = open_theorem (oimp proof_ (provable_formula r)) (fn hn => fn q =>
            let val (p1, p2) = implication q
                val th = move (fn w => provable_point w) e (provable_by hn (assume p1))
            in impI p1 (renamed_to p2 (move (fn w => provable_at w (element hn)) (sym e) (everywhere ha th hn))) end)
      in allInI a M.trees (for_closed [hr] (impI (own (r, va)) th)) end

    (* ---- formulas for which the numeral does not matter ----
       |- for each point n: if a is provable at the numeral of n, a is provable. For falsity, and for "falsity is provable at the numeral of n_". *)
    val n = V "n" val vn = Var n val hn = point_of vn
    val hbot = M.tree [] code_bot
    fun does_not_matter pa = all_in n points (imp (provable_at pa vn) (provable_point pa))
    fun instance_gives (ps, th) pa = all_points [n] (let val h = assume (provable_at pa vn) in impI (concl h) (with_at h (fn (hq, kq, p) =>
          follow ps [hq, hn] th [name_of_numeral [hq, hn] kq] [p])) end)
    val falsity_everywhere =
      let val e = point_of_tree_term [] code_bot
          val th = theorem_about [] ("ai", A.forall n1 (oimp (sy "code_for_term" [code_bot, xx]) code_bot)) (fn ([hx], [h]) => (fn _ => said h hx) | _ => raise MKTDS "falsity")
      in move does_not_matter (sym e) (instance_gives ([], th) (symbol "code_bot" [])) end
    val falsity_ = point_of_quotation (r, hbot)
    fun falsity_at p (hm, hn) =          (* |- falsity is provable at the numeral of n, from the same for m; r is the quotation of falsity *)
      let val th = impE (at_points falsity_everywhere [hm]) (move (fn w => provable_at w (element hm)) falsity_ p)
      in move (fn w => provable_at w (element hn)) (sym falsity_) (everywhere hbot th hn) end
    val provable_falsity_everywhere =    (* r: the quotation of falsity *)
      let val c = A.forall n1 (oimp (of_term at_r xx) (provable_formula r))
          val (hc, th) = open_theorem c (fn hn => fn q => case q of
                Node (_, [x], [_, Node (_, _, [p1, p2])]) => 
                  let val z = fresh () val hz = point_of (Var z) val [p1, p2] = List.map (put [] (Var z) x) [p1, p2]
                  in renamed_to q (allInI z points (impI p1 (renamed_to p2 (falsity_at (said (assume p1) hz) (hz, hn))))) end
              | _ => raise MKTDS "provable_falsity")
          val th = move provable_point (point_of_tree_term [#tree at_r] (element hc)) (impE (allInE theorem_is_provable (code_tree hc)) th)
      in instance_gives ([at_r], th) (#point at_r) end

    (* ---- isProofFormula ---- *)
    (* If PA proves "n_ is a proof of a" --> c, it proves "a is provable at the numeral of n_" --> c: for a and c where the numeral does not matter.
       r is the quotation of a; change gives c at n from c at m. *)
    fun quantified (r, ht, same) c change =
      let val h = assume (shows (oimp (code_proof_of r) c))
          val e = point_of_quotation (r, ht)
          val (_, th) = open_theorem (oimp (provable_formula r) c) (fn hn => fn q =>
            let val (p1, p2) = implication q
                val th = impE (at_points same [hn]) (move (fn w => provable_at w (element hn)) e (assume p1))
            in impI p1 (with_proof (move provable_point (sym e) th) (fn (hf, p) =>
                 renamed_to p2 (change (impE (says_of_point (oimp (code_proof_of r) c) h hf) p) (hf, hn)))) end)
      in impI (concl h) th end
    fun to_falsity (r, ht, same) = quantified (r, ht, same) code_bot (fn p => fn _ => p)
    val nothing_in = fn p => fn _ => p
    val falsity_to_falsity = quantified (r, hbot, falsity_everywhere) code_bot nothing_in
    val B = provable_formula r                                       (* with r for falsity: "falsity is provable at the numeral of n_" *)
    val hB = code_tree (R.over [] B)
    val provable_to_falsity = quantified (r', hB, provable_falsity_everywhere) code_bot nothing_in
    val provable_to_provable = quantified (r', hB, provable_falsity_everywhere) B falsity_at
    val quantified_provable = at_quotations (for_closed [hr, hr'] (impIs [own (r, code_bot), own (r', B)] (andI2 provable_to_falsity provable_to_provable)))
    val quantified_falsity = at_quotations (for_closed [hr] (impI (own (r, code_bot)) falsity_to_falsity)) [hbot]

    (* what open_provability gives a tree a *)
    val b = operator
    fun value_box a = sy "value" [b, a]
    fun box_of a = provable_formula (Pr.quotation a)
    fun value_of_tree ht =
      let val a = element ht val sa = A.member_set ht
          val e = trans (allSetE open_provability_value sa) (box_def a)
      in move (fn w => eq (value_box a) (provable_formula (Pr.quotation w))) (TP.is_part ht) e end
    fun formula_of ht = code_proof_of (Pr.quotation (element ht))             (* "n_ is a proof of a" *)
    val formula_plain = for_closed [hr] (R.over [] proof_)
    fun plain_formula ht = allInE formula_plain (closed_number (quotation_number ht))
    fun boxed_ ht p th = move p (sym (value_of_tree ht)) th
    fun is_proof_formula ht prove_quantifier =
      let
        val a = element ht
        val e = formula_of ht
        val pe = plain_formula ht
        val te = code_tree pe
        val tn = code_tree (R.over [pe] (oneg e))
        val two = boxed_ ht (fn w => shows (oimp e w)) (at_quotations (allInE proofs_give_provability ht) [ht])
        val three = boxed_ te (fn w => shows (oimp e w)) (at_quotations (allInE proofs_are_recognised ht) [ht, te])
        val four = boxed_ tn (fn w => shows (oimp (oneg e) w)) (at_quotations (allInE other_numbers_are_recognised ht) [ht, tn])
        val (c1, c2) = (eq vc code_bot, eq vc (value_box code_bot))
        val h = assume (shows (oimp e vc))
        fun goal w = shows (oimp (value_box a) w)
        fun at_case ec = move goal (sym ec) (prove_quantifier (move (fn w => shows (oimp e w)) ec h))
        val five = allI c (impIs [disj c1 c2, concl h] (orE2 (assume (disj c1 c2)) (at_case (assume c1)) (at_case (assume c2))))
      in close_def_with [c] (sy "isProofFormula" [e, a, b, A.pa]) (andIs [A.member_set pe, two, three, four, five]) end
    fun sides_of h = case concl h of Node (_, _, [_, Node (_, _, [e, c])]) => (e, c) | _ => raise MKTDS "sides_of"
    (* isProofFormula("n_ is a proof of falsity", falsity, open_provability, peano_arithmetic) *)
    val falsity_proof_formula =
      let val sb = box_set (is_set [] code_bot)
          val value_set = move set (sym (allSetE open_provability_value (is_set [] code_bot))) sb
      in is_proof_formula hbot (fn h => if #2 (sides_of h) = code_bot
           then boxed_ hbot (fn w => shows (oimp w code_bot)) (impE quantified_falsity h)
           else let val u = value_box code_bot in A.in_pa [value_set] (oimp u u) (Lam (u, Hyp u)) end) end
    (* the same for "falsity is provable at the numeral of n_" *)
    val provability_proof_formula =
      let val eb = value_of_tree hbot
          val hB = code_tree (allInE formula_is_plain (closed_number (quotation_number hbot)))
          val B = element hB
          val both = quantified_provable [hbot, hB]
          fun goal a = sy "isProofFormula" [code_proof_of (Pr.quotation a), a, b, A.pa]
          val th = is_proof_formula hB (fn h => boxed_ hB (fn w => shows (oimp w (#2 (sides_of h))))
                (if #2 (sides_of h) = code_bot then impE (andE1 both) h
                 else move (fn w => shows (oimp (box_of B) w)) (sym eb) (impE (andE2 both) (move (fn w => shows (oimp (formula_of hB) w)) eb h))))
      in move goal (sym eb) th end

    (* ---- the consistency scheme of PA ---- *)
    val e_bot = formula_of hbot
    val consistency_scheme_provable_in_arithmetic = (* PA proves: for each x, "x is no proof of falsity" is provable *)
      impEs (at_with [] [e_bot, b, A.pa] SP.consistency_scheme_provable) [A.arithmetic_is_theory, open_provability_is_operator, falsity_proof_formula]
    val consistency_scheme_not_strongly_provable_in_arithmetic =       (* but not that no x is a proof of falsity *)
      let
        val h = assume (shows (oneg e_bot))
        val e' = assume (own (r, code_bot))
        val given_ = move (fn w => shows (oneg (code_proof_of w))) (sym e') h
        val c = oneg (Pr.provable r)
        val (_, th) = by_points c (fn q => case q of
              Node (_, _, [p]) => notI p (with_proof (assume p) (fn (hf, pf) => notE (says_of_point (oneg proof_) given_ hf) pf)) | _ => raise MKTDS "not strongly")
        val th = at_quotations (for_closed [hr] (impI (concl e') th)) [hbot]
        val e = trans (unfold (body_variables (Pr.box code_bot)) (Pr.box code_bot)) (move (fn w => eq (Pr.provable (Pr.quotation (TP.part code_bot))) (Pr.provable (Pr.quotation w))) (TP.is_part hbot) (refl (Pr.provable (Pr.quotation (TP.part code_bot)))))
        val th = move (fn w => shows (oneg w)) (sym e) th
      in notI (concl h) (notE MKTDSProvabilityConditions.arithmetic_does_not_prove_consistency th) end

    (* ---- the selector ----
       code_least_proof(r, t): t is the least number of a proof of the formula with the number r, at the numeral of n_. [WHY] For the formula "n_ is no
       proof of falsity" this is a computable function of n_, written as a formula: the value is the least t for which a decidable formula holds. *)
    val () = define_term ("code_proof_at_numeral", ["r", "t"], R.exists F.u_ (sy "code_and" [code_numeral (v F.u_) (v bound_name),
          code_is_proof_of ((Var (V "t")), number "code_for_term" [(Var (V "r")), v F.u_])]))
    val () = define_term ("code_least_proof", ["r", "t"], sy "code_and" [sy "code_proof_at_numeral" [(Var (V "r")), (Var (V "t"))],
          A.forall F.z_ (oimp (code_less (v F.z_) (Var (V "t"))) (oneg (sy "code_proof_at_numeral" [(Var (V "r")), v F.z_])))])
    val () = constructors := !constructors @ ["code_proof_at_numeral", "code_least_proof"]
    fun code_proof_at (r, t) = sy "code_proof_at_numeral" [r, t]
    fun code_least_proof (r, t) = sy "code_least_proof" [r, t]
    (* for some y: y is the least proof, and each w that is the least proof is y *)
    fun has_least_proof r = R.exists F.y_ (sy "code_and" [code_least_proof (r, v F.y_), A.forall F.w_ (oimp (code_least_proof (r, v F.w_)) (A.equal (v F.w_) (v F.y_)))])
    val provable_has_least_proof =       (* a in trees: PA proves "a is provable at the numeral of n_" --> there is exactly one least proof *)
      let
        val (j, k, m, w) = (V "j", V "k", V "m", V "w")          (* [WHY] different names: least n u is used with u = m and u = w *)
        val vk = Var k
        val pr = P.point r
        fun proves_at n u = ex_in k points (conj (numeral vk n) (proves_point (u, symbol "code_for_term" [pr, vk])))
        fun least n u = conj (proves_at n u) (all_in j points (imp (less (Var j) u) (neg (proves_at n (Var j)))))
        val (_, th) = open_theorem (oimp B (has_least_proof r)) (fn hn => fn q =>
          let
            val (p1, p2) = implication q
            val n = element hn
            val env = R.environment_of [(bound_name, hn)]
            fun goal u = conj (least n u) (all_in w points (imp (least n (Var w)) (eq (Var w) u)))
            val th = with_at (assume p1) (fn (hq, kq, p) => with_proof p (fn (hf, pf) =>
              let val first = exInI k (conj (numeral vk n) (proves_point (element hf, symbol "code_for_term" [pr, vk]))) hq (andI2 kq pf)
                  val c = code_proof_at (r, v F.y_)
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
      in for_closed [hr] th end
    val everywhere_exactly_one =         (* the same for all n_, if PA proves that a is provable at each numeral *)
      let val h = assume (shows B)
          val c = has_least_proof r
          val sets = List.map (A.member_set o R.over []) [B, c]
          val th = A.in_pa sets c (App (Known (allInE provable_has_least_proof hr), Known h))
      in for_closed [hr] (impI (concl h) (A.generalised (F.name_of bound_name) th)) end
    val consistency_selector_is_total =  (* PA proves: each n_ has exactly one least proof of "n_ is no proof of falsity", at the numeral of n_ *)
      let val tn = code_tree (R.over [plain_formula hbot] (oneg e_bot))
          val scheme = move shows (value_of_tree tn) consistency_scheme_provable_in_arithmetic
      in impE (allInE everywhere_exactly_one (closed_number (quotation_number tn))) scheme end
  end
end;
