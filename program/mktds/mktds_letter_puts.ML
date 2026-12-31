(* program/mktds/mktds_letter_puts.ML: if e is c with the term t put for x, the image of e is the image of c with the image of t put for the new name
   of x. Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_invariant_statements.ML.dev.md. *)
use "mktds/mktds_truth_classes.ML";
use "mktds/mktds_arithmetic_equations.ML";
use "mktds/mktds_substitution_values.ML";
use "mktds/mktds_arithmetic_numbers.ML";
use "mktds/mktds_judgements.ML";
use "mktds/mktds_tree_proofs.ML";
use "mktds/mktds_extension_arithmetic.ML";
use "mktds/mktds_extension_truths.ML";
use "mktds/mktds_extension_rules.ML";
use "mktds/mktds_extension_proofs.ML";
use "mktds/mktds_extension_trees.ML";
use "mktds/mktds_extension_substitution.ML";
use "mktds/mktds_letter_substitution.ML";
use "mktds/mktds_letter_images.ML";
use "mktds/mktds_letter_symbols.ML";
use "mktds/mktds_letter_absence.ML";
structure MKTDSLetterPuts =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure J = MKTDSJudgements
    structure M = MKTDSArithmeticNumbers
    structure R = MKTDSExtensionTruth
    structure S = MKTDSExtensionSubstitution
    structure T = MKTDSTruthClasses
    structure TP = MKTDSTreeProofs
    structure U = MKTDSSubstitutionValues
    open MKTDSExtensionArithmetic MKTDSExtensionTruths MKTDSExtensionRules MKTDSExtensionProofs MKTDSExtensionTrees MKTDSLetterSubstitution MKTDSLetterImages
         MKTDSLetterSymbols MKTDSLetterAbsence
    val [p, q, m] = List.map element [hp, hq, hm]
    val (t, vt) = (V "t", Var (V "t"))
    val trees = M.trees
    val set_of = A.member_set
    val variable = A.variable
    val name_tree = M.name_tree
    val puts = S.puts
    val wrapped_symbol = "code_wrapped_at"
  in
    (* x is a name that is not q, and t a term *)
    val hx = assume (mem vx A.names)
    val x_not_q = assume (neg (eq vx q))
    val ht = assume (mem vt A.terms)
    val (tx, tt) = (name_tree hx, term_tree ht)
    val tn = new_tree tx
    val X = tree_point (new vx)
    val it = image vt
    val x_not_wrap = let val e = assume (eq (new vx) p) val no = new_apart tx (name_tree hq) x_not_q in notI (concl e) (notE no (trans e (sym new_second))) end
    val wrapped_put =          (* in what stands for the letter, the term is put into T only *)
      let
        val [T', T_] = List.map Var [V "t'", V "u'"]
        val hs = [point_of T', point_of T_, tree_point_in tn, image_point tt] @ fixed_points
        val h = assume (puts (T', T_, X, it))
        val no = assume (absent wrap it)
        val trees_ = [assume (tree T'), assume (tree T_)]
        val base = trees_ @ [tree_true tn, image_tree tt, tree_true wrap_tree, body_tree, m_tree, differ_true (tn, wrap_tree) x_not_wrap,
                   differ_true (wrap_tree, tn) (let val e = assume (eq p (new vx)) in notI (concl e) (notE x_not_wrap (sym e)) end), no, h]
        val v = symbol "code_var" [wrap]
        fun same u ab = use_rule "put_absent" hs (ab :: base) (puts (u, u, X, it))
        val body_same = same body (impE (allInE body_absent (allInE new_is_name hx)) x_not_wrap)
        val v_same = same v (absent_by hs base (X, v))
        val th = S.put_opened hs (body_same :: v_same :: base) (point_wrapped T', point_wrapped T_, X, it)
      in all_points [V "t'", V "u'"] (impIs (List.map concl (trees_ @ [h, no])) th) end
    fun is_sign u = eq u letter_sign
    val put_images =
      let
        fun both_sign e c = iff (is_sign e) (is_sign c)
        fun cases_ e c = disj (absent wrap it) (conj (eq e c) (not_free vx c))
        fun good e c = imps [mem e trees, mem c trees, below_q e] (conjs [both_sign e c, puts (image e, image c, X, it), cases_ e c])
        val base_points = [tree_point_in tn, image_point tt]
        val base = [tree_true tn, image_tree tt]
        fun given_trees e c f = let val (te, tc, h) = (assume (mem e trees), assume (mem c trees), assume (below_q e))
          in impIs (List.map concl [te, tc, h]) (f (te, tc, h)) end
        fun iff_of e = (* from |- e = c *)
          let val own = is_sign (right_side e) val same = impI own (assume own)
          in move (fn w => iff (is_sign w) own) (sym e) (iffI same same) end
        fun no_sign sets u = let val e = assume (is_sign u) in notI (concl e) (T.codes_differ sets (trans e (R.definition letter_sign))) end
        (* x is not free in c, and e is c *)
        fun unchanged tc no =
          let val c = element tc
          in use_rule "put_absent" (image_point tc :: base_points) (impE (allInE (allInE image_absent hx) tc) no :: image_tree tc :: base) (puts (image c, image c, X, it)) end
        fun same_result (e, tc, no) =               (* e: |- e = c *)
          let val c = element tc
          in andIs [iff_of e, move (fn w => puts (image w, image c, X, it)) (sym e) (unchanged tc no), orI2 (absent wrap it) (andI2 e no)] end
        fun parts_ sets ht' = J.tree_parts sets (impE (#2 (opened ["code_app", "code_bind"] (concl ht'))) ht')
        fun find v hs = valOf (List.find (fn h => element h = v) hs) handle Option => raise MKTDS "put_images"
        fun below_part hs h v = below_of (below_parts [] hs h) v
        fun on_variable sets = given_trees vt (variable vx) (fn (te, tc, h) =>
          let val (n1, n2) = (allInE terms_are_no_signs ht, no_sign [set_of hx] (variable vx))
              val e = allInE image_of_variable tx
              val th = move (fn w => puts (it, w, X, it)) (sym e) (use_rule "put_variable" base_points base (puts (it, symbol "code_var" [X], X, it)))
          in andIs [by [n1, n2] (both_sign vt (variable vx)), th, orI1 (conj (eq vt (variable vx)) (not_free vx (variable vx))) (impE (allInE wrap_not_in_term ht) h)] end)
        fun on_absent sets (u, no) = given_trees u u (fn (_, tc, _) => same_result (refl u, tc, no))
        fun on_app sets ((a, a', _, i1), (b, b', _, i2)) = given_trees (code_app a' b') (code_app a b) (fn (te, tc, h) =>
          let
            val (es, cs) = (parts_ sets te, parts_ sets tc)
            val (ta, tb, ta', tb') = (find a cs, find b cs, find a' es, find b' es)
            fun result i (te, tc) = parts 3 (impEs i [te, tc, below_part [ta', tb'] h (element te)])
            val ([s1, p1, d1], [_, p2, d2]) = (result i1 (ta', ta), result i2 (tb', tb))
            val (c, e) = (code_app a b, code_app a' b')
            val goal = conjs [both_sign e c, puts (image e, image c, X, it), cases_ e c]
            val signs = by [no_sign sets e, no_sign sets c] (both_sign e c)
            fun with_absent no_w =
              let
                val th = two_cases (is_sign a)
                  (fn ea =>
                    let val ea' = impE (iffE2 s1) ea
                        val th = impEs (at_points wrapped_put (List.map image_point [tb', tb])) [image_tree tb', image_tree tb, p2, no_w]
                        val th = move (fn w => puts (w, point_wrapped (image b), X, it)) (sym (allInE image_of_letter tb')) th
                        val th = move (fn w => puts (image (code_app letter_sign b'), w, X, it)) (sym (allInE image_of_letter tb)) th
                    in move (fn w => puts (image (code_app w b'), image c, X, it)) (sym ea') (move (fn w => puts (image (code_app letter_sign b'), image (code_app w b), X, it)) (sym ea) th) end)
                  (fn na =>
                    let val na' = notI (is_sign a') (notE na (impE (iffE1 s1) (assume (is_sign a'))))
                        val e1 = impE (allInE (allInE image_of_application ta) tb) na
                        val e2 = impE (allInE (allInE image_of_application ta') tb') na'
                        val hs = List.map image_point [ta, tb, ta', tb'] @ base_points
                        val th = use_rule "put_application" hs (p1 :: p2 :: List.map image_tree [ta, tb, ta', tb'] @ base)
                                   (puts (right_side e2, right_side e1, X, it))
                    in move (fn w => puts (w, image c, X, it)) (sym e2) (move (fn w => puts (right_side e2, w, X, it)) (sym e1) th) end)
              in andIs [signs, th, orI1 (conj (eq e c) (not_free vx c)) no_w] end
            fun pair_of d = case concl d of Node (_, _, [_, r]) => assume r | _ => raise MKTDS "put_images"
          in two_cases (absent wrap it) with_absent (fn none =>
               let val (k1, k2) = (by [none, d1] (concl (pair_of d1)), by [none, d2] (concl (pair_of d2)))
                   val e' = trans (cong (fn w => code_app w b') (andE1 k1)) (cong (code_app a) (andE1 k2))
                   val no = impEs (at_with (List.map set_of [hx, ta, tb]) [vx, a, b] TP.absent_application) [andE2 k1, andE2 k2]
               in same_result (e', tc, no) end) end)
        fun on_bind sets (y', differ, no_t) (a, a', _, i) = given_trees (code_bind y' a') (code_bind y' a) (fn (te, tc, h) =>
          let
            val (es, cs) = (parts_ sets te, parts_ sets tc)
            val (ty, ta, ta') = (find y' cs, find a cs, find a' es)
            val [_, p1, d1] = parts 3 (impEs i [ta', ta, below_part [ty, ta'] h a'])
            val (c, e) = (code_bind y' a, code_bind y' a')
            val signs = by [no_sign sets e, no_sign sets c] (both_sign e c)
            fun with_absent no_w =
              let
                val (e1, e2) = (allInE (allInE image_of_binder ty) ta, allInE (allInE image_of_binder ty) ta')
                val ty' = new_tree ty
                val hs = [tree_point_in ty', image_point ta, image_point ta'] @ base_points
                val th = use_rule "put_binder" hs ([p1, impE (allInE (allInE term_absent ty) ht) no_t, differ_true (ty', tn) (new_apart ty tx differ),
                             tree_true ty', image_tree ta, image_tree ta'] @ base) (puts (right_side e2, right_side e1, X, it))
                val th = move (fn w => puts (w, image c, X, it)) (sym e2) (move (fn w => puts (right_side e2, w, X, it)) (sym e1) th)
              in andIs [signs, th, orI1 (conj (eq e c) (not_free vx c)) no_w] end
          in two_cases (absent wrap it) with_absent (fn none =>
               let val k = by [none, d1] (case concl d1 of Node (_, _, [_, r]) => r | r => r)
                   val e' = cong (code_bind y') (andE1 k)
                   val differ' = notI (eq vx y') (notE differ (sym (assume (eq vx y'))))
                   val no = impEs (at_with (List.map set_of [hx, ty, ta]) [vx, y', a] TP.absent_binder) [differ', andE2 k]
               in same_result (e', tc, no) end) end)
        val [ve, vc] = List.map Var [V "e", c]
        val h = assume (A.substitution ve vc vx vt)
        val th = E.given [set_of hx, set_of ht] (U.substitution_induction good (on_variable, on_absent, on_app, on_bind) h)
        val (te, tc, hb) = (assume (mem ve trees), assume (mem vc trees), assume (below_q ve))
        val th = impIs (List.map concl [x_not_q, te, tc, hb, h]) (List.nth (parts 3 (impEs th [te, tc, hb]), 1))
      in allInI x A.names (allInI t A.terms (allIs [V "e", c] th)) end
  end
end;
