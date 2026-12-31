(* program/mktds/mktds_inner_schemes.ML: Proposition 2 (i) of S. Artemov, arXiv:2403.12272, inside Peano arithmetic: from a proof v of "for all n_, a" a selector s,
   and PA proves for all x that s(x) is a proof of a at the numeral of x. Untrusted: every theorem is a value of MKTDSPedestal.thm.
   Choices: mktds_invariant_statements.ML.dev.md. *)
use "mktds/mktds_inner_examples.ML";
use "mktds/mktds_consistency_selector.ML";
use "mktds/mktds_proof_notions.ML";
structure MKTDSInnerSchemes =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure F = MKTDSArithmeticFormulas
    structure M = MKTDSArithmeticNumbers
    structure P = MKTDSExtensionPoints
    structure Pr = MKTDSProvability
    structure R = MKTDSExtensionTruth
    structure T = MKTDSTreePrograms
    open MKTDSExtensionArithmetic MKTDSExtensionTruths MKTDSExtensionRules MKTDSExtensionProofs MKTDSExtensionTrees MKTDSExtensionProvability MKTDSExtensionReflection
         MKTDSExtensionRulesProvable MKTDSExtensionNumerals MKTDSExtensionNumeralSums MKTDSExtensionOpenFormulas MKTDSOpenProvability MKTDSConsistencySelector MKTDSInnerExamples
    open MKTDSExtensionTuples.Words
    val [k, m, n, q, u, w] = List.map V ["k", "m", "n", "q", "u", "w'"]
    val [vk, vm, vn, vq, vu, vw] = List.map Var [k, m, n, q, u, w]
    val [hn, hq, hu, hp] = List.map point_of [vn, vq, vu, va]
    val [tu, ta] = List.map (fn x => assume (mem x M.trees)) [vu, va]                (* the proof and the formula *)
    val [hr, hr'] = List.take (R.closed_variables, 2)
    val [r, r'] = List.map element [hr, hr']                                         (* their quotations: r' that of u, r that of a *)
    val (numerals, shows) = (A.numerals, E.shows)
    val name = A.variable bound_name
  in
    (* ---- the selector ----
       instance_proof(u, a, q), for a proof u of "for all n_, a": the axiom a --> (n_ = q --> a), for all n_; the distribution of "for all n_" over it;
       and u. It is a proof of "for all n_, if n_ = q, a", which is a at the term q (code_for_term). *)
    val () = define_term ("instance_proof", ["u", "a", "q"],
      let val e = A.equal name vq
      in by_mp (by_mp (by_axiom (oimp (A.forall bound_name (oimp va (oimp e va))) (oimp (A.forall bound_name va) (A.forall bound_name (oimp e va)))))
                      (by_axiom (A.forall bound_name (sy "axiom_k" [va, e])))) vu end)
    val () = constructors := !constructors @ ["instance_proof"]
    val _ = point_of_tree_term [tu, ta, assume (mem vq M.trees)] (sy "instance_proof" [vu, va, vq])            (* makes the symbols *)
    fun p_for a t = symbol "code_for_term" [a, t]
    fun p_forall a = symbol "code_forall" [name_point bound_name, a]
    val instance_is_proved =         (* in h, for trees u, a and q: if u is a proof of "for all n_, a", instance_proof(u, a, q) is one of a at q *)
      let
        val hs = [hu, hp, hq]
        val given_ = List.map (assume o tree) [vu, va, vq] @ [assume (proves_point (vu, p_forall va))]
        val ts = given_ @ name_facts
        val (e_at, _, e) = opened_for va vq
        val inner = symbol "axiom_k" [va, e]
        val general = axiom_proof hs ts (use_rule "axiom_general" hs (use_rule "axiom_first" hs ts (judgement ("says_axiom", [inner])) :: ts) (judgement ("says_axiom", [p_forall inner])))
        val general = as_formula (cong p_forall (R.definition inner)) general
        val distribution = p_imp (p_forall (p_imp va (p_imp e va))) (p_imp (p_forall va) (p_forall (p_imp e va)))
        val distribution = axiom_proof hs ts (use_rule "axiom_distribution" hs ts (judgement ("says_axiom", [distribution])))
        val mp = by_detachment hs ts
        val th = mp (mp (distribution, general), List.last given_)
      in all_points [u, a, q] (impIs (List.map concl given_) (as_formula (sym e_at) (as_proof (sym (R.definition (symbol "instance_proof" [vu, va, vq]))) th))) end

    (* ---- inside PA ----
       code_selects_instance(p, r, t): t = instance_proof(p, r, the numeral of n_), the graph of the selector. [WHY] PA has no term for the numeral of n_. *)
    val () = define_term ("code_selects_instance", ["p", "r", "t"], R.exists F.u_ (sy "code_and" [code_numeral (A.variable F.u_) name,
          A.equal (Var (V "t")) (number "instance_proof" [Var (V "p"), Var (V "r"), A.variable F.u_])]))
    val () = constructors := !constructors @ ["code_selects_instance"]
    fun selects_instance (p, r, t) = sy "code_selects_instance" [p, r, t]
    (* for some y: y is s(n_), y is a proof of the formula with the number r at the numeral of n_, and each w that is s(n_) is y *)
    fun has_selected_proof (p, r) =
      let val (y, w) = (A.variable F.y_, A.variable F.w_)
      in R.exists F.y_ (sy "code_and" [sy "code_and" [selects_instance (p, r, y), MKTDSArithmeticProofNotion.proof_at (r, y)], A.forall F.w_ (oimp (selects_instance (p, r, w)) (A.equal w y))]) end
    val strong_proof_gives_selector_in_arithmetic =      (* u and a trees, u a proof of "for all n_, a": PA proves this for all n_ *)
      let
        val all_ = A.forall bound_name va
        val h = assume (proof vu all_ A.pa)
        val tall = M.tree [ta] all_
        val (e, e') = (point_of_quotation (r, ta), point_of_quotation (r', tu))
        val (pr, pr') = (P.point r, P.point r')
        val (hpr, hpr') = (point_theorem hr, point_theorem hr')
        val th = for_all_numbers (has_selected_proof (r', r)) (fn hn => fn goal =>
          let
            val given_ = truth [tu, tall] ("says_proof", [vu, all_]) [h]
            val given_ = move (fn w => proves_point (tree_point vu, w)) (point_of_tree_term [ta] all_) given_
            val given_ = move (fn w => proves_point (w, p_forall pr)) (sym e') (move (fn w => proves_point (tree_point vu, p_forall w)) (sym e) given_)
            val trees_ = [move tree (sym e') (is_tree tu), move tree (sym e) (is_tree ta)]
          in cut_members (at_points numerals_exist [hn], fn (hq, kq) =>
               let
                 val (hs, vn') = ([hpr', hpr, hq, hn], element hn)
                 fun s q = symbol "instance_proof" [pr', pr, q]
                 fun graph t = ex_in k points (conj (numeral vk vn') (eq t (s vk)))
                 val y = s (element hq)
                 val hy = point hs y
                 val own = exInI k (conj (numeral vk vn') (eq y (s vk))) hq (andI2 kq (refl y))
                 val proved_ = impEs (at_points instance_is_proved [hpr', hpr, hq]) (trees_ @ [#is_tree (numeral_term hs kq), given_])
                 val proved_ = exInI k (conj (numeral vk vn') (proves_point (y, p_for pr vk))) hq (andI2 kq proved_)
                 val hw = point_of vw
                 val other = assume (graph vw)
                 val only = cut_members (other, fn (hk, th) => trans (andE2 th) (cong s (same_numeral (hk :: hs) (andE1 th) kq)))
                 val body = andI2 (andI2 own proved_) (allInI w points (impI (concl other) only))
                 val p = conj (conj (graph vm) (ex_in k points (conj (numeral vk vn') (proves_point (vm, p_for pr vk))))) (all_in w points (imp (graph vw) (eq vw vm)))
               in renamed_to goal (exInI m p hy body) end) end)
        val th = at_quotations (for_closed [hr, hr'] (impIs [own (r, va), own (r', vu)] th)) [ta, tu]
      in allInI u M.trees (allInI a M.trees (impI (concl h) th)) end
    (* The scheme {a(0), a(1), ...}: if PA proves "for all n_, a", some proof gives such a selector. *)
    val strongly_provable_scheme_has_selector =
      let
        val all_ = A.forall bound_name va
        val h = assume (shows all_)
        val goal = shows (A.forall bound_name (has_selected_proof (Pr.quotation vu, Pr.quotation va)))
        val th = members (impE (allInE MKTDSTreeProofs.trees_have_tree_proofs (M.tree [ta] all_)) h, fn (hu, proof_) =>
              exInI u goal hu (impE (allInE (allInE strong_proof_gives_selector_in_arithmetic hu) ta) proof_))
      in allInI a M.trees (impI (concl h) th) end

    (* ---- the function on numerals, which are trees ----
       For a numeral n of PA the numeral of the number n is the quotation of n; and the term of the graph is there the quotation of instance_proof(u, a, n). *)
    val numerals_are_quoted =        (* n in numerals: PA proves that the quotation of n is the numeral of n *)
      let
        val hn = assume (mem vn numerals)
        fun claim n = numeral (tree_point n) (P.point n)
        val tn = allInE T.numerals_are_trees hn
        val base = move (fn w => numeral w (P.point A.pa_zero)) (sym (point_of_tree_term [] A.pa_zero)) (move (numeral zero_code) (P.is_def P.zero_) zero_is_numeral)
        fun step (hm, ih) =
          let val m = element hm val tm = allInE T.numerals_are_trees hm
              val th = impE (at_points next_is_numeral [tree_point_in tm, allInE P.point_in (E.term_of (E.closed_numeral hm))]) ih
              val th = move (numeral (next_point (tree_point m))) (sym (allInE P.point_of_succ (E.term_of (E.closed_numeral hm)))) th
          in move (fn w => numeral w (P.point (A.succ m))) (sym (point_of_tree_term [tm] (A.succ m))) th end
        val in_h = allInE (E.numeral_induction (n, claim) base step) hn
        val c = code_numeral r r'
        val (_, th) = by_points c (fn goal => renamed_to goal (move (fn w => numeral w (P.point r')) (sym (point_of_quotation (r, tn)))
              (move (fn w => numeral (tree_point vn) (P.point w)) (sym (assume (eq r' vn))) in_h)))
        val th = for_closed [hr, hr'] (impIs [own (r, vn), eq r' vn] th)
        val th = impEs (allInE (allInE th (closed_number (quotation_number tn))) (E.closed_numeral hn)) [refl (Pr.quotation vn), refl vn]
      in allInI n numerals th end
    val instance_term_is_right =     (* u, a and q trees: PA proves that the term of the graph at their quotations is the quotation of instance_proof(u, a, q) *)
      allInI u M.trees (allInI a M.trees (allInI q M.trees (term_at_quotations "instance_proof" [tu, ta, assume (mem vq M.trees)])))
    val () = define_term ("strong_selector", ["u", "a"], let val (x, y, p) = selector_rule (fn x => sy "instance_proof" [vu, va, x]) in pairs_with x y p end)
    val strong_selector_is_primitive_recursive =
      allInI u M.trees (allInI a M.trees (recursive_selector (sy "strong_selector" [vu, va]) [tu, ta] (fn x => sy "instance_proof" [vu, va, x])
        (numerals, fn h => allInE T.numerals_are_trees h)))
  end
end;
