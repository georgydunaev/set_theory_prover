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
    val falsity_to_falsity = to_falsity (r, hbot, falsity_everywhere)
  end
end;
