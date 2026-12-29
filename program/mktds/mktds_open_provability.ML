(* program/mktds/mktds_open_provability.ML: a provability operator of PA that keeps the free variable n_ of a formula: it takes a to the formula "a is
   provable at the numeral of n_". Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_complete_extensions.ML.dev.md. *)
use "mktds/mktds_extension_open_formulas.ML";
use "mktds/mktds_provability_conditions.ML";
structure MKTDSOpenProvability =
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
         MKTDSExtensionNamed MKTDSExtensionTuples MKTDSExtensionRefutation MKTDSExtensionInstances MKTDSExtensionOpenFormulas
    val element = A.element
    val points = P.points
    val shows = E.shows
    val v = A.variable
    fun point_of u = assume (mem u points)
    fun move f e th = let val z = fresh () in impE (replace z (f (Var z)) e) th end
    fun members (th, k) = obtain th (fn (_, h) => cut (andE1 h) (k (andE1 h, andE2 h)))
    fun cong f e = case concl e of Node (_, _, [s, _]) => move (fn u => eq (f s) (f u)) e (refl (f s)) | _ => raise MKTDS "cong"
    fun code_tree hc = allInE M.codes_are_trees (R.plain_is_code hc)
    val [xx, xy, xz, _, _, _] = List.map v rule_names
    val [n1, n2, n3, _, _, _] = rule_names
    fun number f us = sy ("number_" ^ f) us
    val truth_ = truth_predicate
    val [hr, hr', hr''] = R.closed_variables
    val [r, r', r''] = List.map element R.closed_variables
    val hb = assume (mem vb M.trees)
    val ha = assume (mem va M.trees)
    val hc = assume (mem vc M.trees)
  in
    (* ---- closed terms for the numbers of trees ----
       The variables r stand for quotations; own (r, a) says that r is the quotation of a. The formulas stay small this way. *)
    fun own (r, a) = eq r (Pr.quotation a)
    fun point_of_quotation (r, ht) = trans (cong P.point (assume (own (r, element ht)))) (sym (is_tree_point (element ht)))     (* |- the point of r is that of a *)
    fun is_tree ht = truth [ht] ("says_tree", [element ht]) []
    (* |- p for each closed term r, from |- p *)
    fun for_closed hs th = List.foldr (fn (h, th) => case element h of
            Var x => allInI x E.closed_terms (E.given [A.member_set (R.over [] (Pr.provable (number "code_for_term" [element h, v F.u_]))), A.member_set h] th) | _ => raise MKTDS "for_closed") th hs
    (* the instance of such a theorem at the quotations of the trees ts *)
    fun at_quotations th ts = impEs (List.foldl (fn (t, th) => allInE th (closed_number (quotation_number t))) th ts) (List.map (fn t => refl (Pr.quotation (element t))) ts)
    fun provable_formula r = code_provable_at r

    (* ---- the three conditions, for trees ---- *)
    val necessitation_at_numerals =      (* a in trees, r its quotation. if PA proves a, it proves "a is provable at the numeral of n_" *)
      let val h = assume (shows va)
          val e = point_of_quotation (r, ha)
          val (_, th) = open_theorem (provable_formula r) (fn hn => fn q =>
            let val th = impE (allInE theorem_is_provable ha) h
                val n = element hn
            in members (at_points numerals_exist [hn], fn (hq, kq) =>
                 let val tq = #is_tree (numeral_term [hq, hn] kq)
                     val th = use_law provable_everywhere [hq, tree_point_in ha] [tree_point va, element hq] [is_tree ha, tq, th]
                 in renamed_to q (move (fn w => provable_at w n) (sym e) (at_intro (tree_point va) n hq kq th)) end) end)
      in allInI a M.trees (for_closed [hr] (impIs [own (r, va), concl h] th)) end
    val detachment_at_numerals =         (* a and c in trees; r, r', r'' the quotations of a --> c, a and c *)
      let val i = oimp va vc
          val ti = M.tree [ha, hc] i
          val e1 = trans (point_of_quotation (r, ti)) (point_of_tree_term [ha, hc] i)
          val (e2, e3) = (point_of_quotation (r', ha), point_of_quotation (r'', hc))
          val (_, th) = open_theorem (oimp (provable_formula r) (oimp (provable_formula r') (provable_formula r''))) (fn hn => fn q => case q of
              Node (_, _, [p1, Node (_, _, [p2, p3])]) =>
                let val n = element hn
                    val (h1, h2) = (assume p1, assume p2)
                    val h1' = move (fn w => provable_at w n) e1 h1 val h2' = move (fn w => provable_at w n) e2 h2
                    val th = with_at h1' (fn (hq, kq, th1) => with_at h2' (fn (hq', kq', th2) =>
                      let val hs = [hq, hq', hn, tree_point_in ha, tree_point_in hc]
                          val tq = #is_tree (numeral_term hs kq)
                          val th2 = move (fn w => provable_point (symbol "code_for_term" [tree_point va, w])) (same_numeral hs kq' kq) th2
                          val th = use_law detachment_at hs [tree_point va, tree_point vc, element hq] [is_tree ha, is_tree hc, tq, th1, th2]
                      in at_intro (tree_point vc) n hq kq th end))
                in impIs [p1, p2] (renamed_to p3 (move (fn w => provable_at w n) (sym e3) th)) end
            | _ => raise MKTDS "detachment_at_numerals")
      in allInI a M.trees (allInI c M.trees (for_closed [hr, hr', hr''] (impIs [own (r, i), own (r', va), own (r'', vc)] th))) end
    (* the closed term r as a predicate: what is known of it *)
    fun absent_from_r x = E.not_free_in (is_set [] x) hr
    val number_r = opaque_code (fn x => [absent_from_r x]) (R.over [] r)
    (* [WHY] a part of the proof predicate may have the name x free, below the quantifier for x: then there is nothing to know about this part *)
    fun proof_formula_facts x = absent_from_r x :: step_facts @
          List.mapPartial (fn part_ => SOME (MKTDSProofFormula.absent x part_) handle MKTDS _ => NONE | Option => NONE) MKTDSProofFormula.parts_of
    val at_r = opaque_code proof_formula_facts (R.over [] (provable_formula r))
    val proof_statement = of_term truth_ (number "says_proof" [xx, r])
    (* names: |- the quotation of r is a name of r *)
    fun name_of_r ht = (* ht: |- a in trees, r its quotation *)
      let val tr = #tree number_r
          val e = trans (cong P.point (assume (own (r, element ht)))) (sym (is_tree_point (element ht)))
          val hq = truth [tr, ht] ("says_quotation", [r, element ht]) [move (fn w => MKTDSJudgements.quotes w (element ht)) (sym (assume (own (r, element ht)))) (andE2 (allInE Pr.quotation_of_tree ht))]
          val (pr, pa) = (tree_point_in tr, tree_point_in ht)
          val th = use_law quotation_is_named [pr, pa] [element pr, element pa] [hq]
      in move (fn w => named (element pr) w) (sym e) th end
    val reflection_at_numerals =          (* a in trees; r the quotation of a, r' that of "a is provable at the numeral of n_" *)
      let val said_ = theorem_about [at_r, number_r, truth_, is_numeral_] ("aaaiia", code_all_ [n1, n2, n3] (oimp (of_term is_numeral_ (F.pa_pair xy xx))
                (oimp (of_term truth_ (number "says_proof" [xz, number "code_for_term" [r, xy]])) (of_term at_r xx))))
              (fn ([hx, hq, hf, hn], [h1, h2]) => (fn q => case q of Node (_, _, [e, p]) =>
                  let val x = element hx val pr = P.point r val hr_ = point_theorem hr
                      val u = symbol "says_proof" [element hf, symbol "code_for_term" [pr, element hq]]
                      val k = said h1 (point [hq, hx] (R.point_pair (element hq) x))
                      val th = provable_by hf (said h2 (point [hf, hr_, hq] u))
                  in impI e (move (fn w => provable_at pr w) (sym (assume e)) (at_intro pr x hq k th)) end | _ => raise MKTDS "reflection") | _ => raise MKTDS "reflection")
          val tb = code_tree (R.over [] (provable_formula r))
          val e' = point_of_quotation (r', tb)
          val pr = tree_point_in (#tree number_r)
          val name_r = name_of_r ha
          val (_, th) = open_theorem (oimp (provable_formula r) (provable_formula r')) (fn hn => fn q => case q of
              Node (_, _, [p1, p2]) =>
                let val n = element hn val h = assume p1
                in impI p1 (with_at h (fn (hq, kq, th) => with_proof th (fn (hf, pf) => members (at_points numerals_exist [hq], fn (hk, kk) => members (at_points numerals_exist [hf], fn (hj, kj) =>
                     let val hs = [hk, hj, hq, hf, hn, pr, point_theorem hr, tree_point_in (#tree at_r)]
                         val (name_n, name_q, name_f) = (name_of_numeral hs kq, name_of_numeral hs kk, name_of_numeral hs kj)
                         val first = impE (at_points (impE (at_points numeral_is_proved [hn, hq]) kq) [hk]) kk
                         val u = symbol "says_proof" [element hf, symbol "code_for_term" [P.point r, element hq]]
                         val t = symbol "number_says_proof" [element hj, symbol "number_code_for_term" [element pr, element hk]]
                         val name_u = name_by hs [name_f, name_q, name_r] (t, u)
                         val tu = true_tree hs [#1 (trees_of_proof hf (point hs (symbol "code_for_term" [P.point r, element hq])) pf), #2 (trees_of_proof hf (point hs (symbol "code_for_term" [P.point r, element hq])) pf)] u
                         val second = use_law true_is_proved hs [u, t] [pf, tu, name_u]
                         val th = follow [at_r, number_r, truth_, is_numeral_] hs said_ [name_n, name_q, name_f] [first, second]
                         val b = #point at_r
                     in renamed_to p2 (move (fn w => provable_at w n) (sym e') (at_intro b n hq kq th)) end))))) end
            | _ => raise MKTDS "reflection_at_numerals")
      in allInI a M.trees (for_closed [hr, hr'] (impIs [own (r, va), own (r', provable_formula r)] th)) end

    (* ---- the operator ---- *)
    val () = define_term ("provability_at_numeral", ["a"], code_provable_at (Pr.quotation (TP.part va)))
    fun box a = sy "provability_at_numeral" [a]
    fun box_def a = unfold (body_variables (box a)) (box a)
    val formula_is_plain = for_closed [hr] (R.over [] (provable_formula r))
    fun box_is_plain sa = let val a = (case concl sa of Node (_, _, [a]) => a | _ => raise MKTDS "box_is_plain")
      in move (fn w => mem w R.plain_codes) (sym (box_def a)) (allInE formula_is_plain (closed_number (quotation_number (TP.part_tree sa)))) end
    fun box_set sa = A.member_set (box_is_plain sa)
    fun boxed a p th = move p (sym (box_def a)) th                        (* |- p(box a), from |- p of its definition *)
    fun raw a = code_provable_at (Pr.quotation (TP.part a))
    val [sa, sc] = List.map (assume o set) [va, vc]
    val (tta, ttc) = (TP.part_tree sa, TP.part_tree sc)
    val first_condition =                (* all sets a. if PA proves a, it proves box(a) *)
      let val h = assume (shows va)
      in allSetI a (impI (concl h) (boxed va shows (impE (at_quotations (allInE necessitation_at_numerals tta) [tta]) (impE (allE va Pr.parts_are_proved) h)))) end
    val second_condition =               (* all sets a c. PA proves box(a --> c) --> box(a) --> box(c) *)
      let val i = oimp va vc
          val e = part_of_implication [sa, sc] (va, vc)
          val th = at_quotations (allInE (allInE detachment_at_numerals tta) ttc) [M.tree [tta, ttc] (oimp (TP.part va) (TP.part vc)), tta, ttc]
          val th = move (fn w => shows (oimp (code_provable_at (Pr.quotation w)) (oimp (raw va) (raw vc)))) (sym e) th
          val th = boxed i (fn w => shows (oimp w (oimp (raw va) (raw vc)))) th
          val th = boxed va (fn w => shows (oimp (box i) (oimp w (raw vc)))) th
      in allSetIs [a, c] (boxed vc (fn w => shows (oimp (box i) (oimp (box va) w))) th) end
    fun part_of_box sa = let val a = (case concl sa of Node (_, _, [a]) => a | _ => raise MKTDS "part_of_box")
      in trans (TP.is_part (code_tree (box_is_plain sa))) (box_def a) end       (* |- the tree part of box(a) is the definition of box(a) *)
    val third_condition =                (* all sets a. PA proves box(a) --> box(box(a)) *)
      let val tb = code_tree (allInE formula_is_plain (closed_number (quotation_number tta)))
          val th = at_quotations (allInE reflection_at_numerals tta) [tta, tb]
          val th = move (fn w => shows (oimp (raw va) (code_provable_at (Pr.quotation w)))) (sym (part_of_box sa)) th
          val th = boxed (box va) (fn w => shows (oimp (raw va) w)) th
      in allSetI a (boxed va (fn w => shows (oimp w (box (box va)))) th) end
    val pair_rule = (V "@x", V "@y", eq (Var (V "@y")) (box (Var (V "@x"))))
    val () = define_term ("open_provability", [], let val (x, y, p) = pair_rule in pairs_with x y p end)
    val operator = sy "open_provability" []
    fun value_box a = sy "value" [operator, a]
    val open_provability_value =               (* all sets a. open_provability gives a the formula box(a) *)
      let val th = SP.value_of_pairs [sa, box_set sa] pair_rule (va, box va) (refl (box va)) (fn _ => fn h => h)
      in allSetI a (move (fn w => eq (sy "value" [w, va]) (box va)) (sym (unfold (MKTDSArithmeticModel.own_names operator) operator)) th) end
    fun as_value su p th = let val u = (case concl su of Node (_, _, [u]) => u | _ => raise MKTDS "as_value") in move p (sym (allSetE open_provability_value su)) th end
    val open_provability_is_operator =
      let
        val sb = box_set sa
        val one = allSetI a (as_value sa set sb)
        val two = allSetI a (let val h = assume (shows va) in impI (concl h) (as_value sa shows (impE (allSetE first_condition sa) h)) end)
        val i = oimp va vc
        val three = allSetIs [a, c]
          (as_value (is_set [sa, sc] i) (fn w => shows (oimp w (oimp (value_box va) (value_box vc))))
            (as_value sa (fn w => shows (oimp (box i) (oimp w (value_box vc))))
              (as_value sc (fn w => shows (oimp (box i) (oimp (box va) w))) (at_with [sa, sc] [va, vc] second_condition))))
        val four = allSetI a (as_value sa (fn w => shows (oimp w (value_box w))) (as_value sb (fn w => shows (oimp (box va) w)) (allSetE third_condition sa)))
      in close_def_with [a, c] (sy "isProvabilityOperator" [operator, A.pa]) (andIs [one, two, three, four]) end  end
end;
