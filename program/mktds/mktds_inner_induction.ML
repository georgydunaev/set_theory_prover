(* program/mktds/mktds_inner_induction.ML: Example 1 of S. Artemov, arXiv:2403.12272, inside Peano arithmetic: a term of PA, and PA proves for all formulas p at
   once that its value is a proof of complete induction for p. Untrusted: every theorem is a value of MKTDSPedestal.thm.
   Choices: mktds_complete_induction.ML.dev.md. *)
use "mktds/mktds_inner_proofs.ML";
use "mktds/mktds_induction_selector.ML";
structure MKTDSInnerInduction =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSExplicitProofs
    structure A = MKTDSArithmetic
    structure C = MKTDSTreeCodes
    structure F = MKTDSArithmeticFormulas
    structure M = MKTDSArithmeticNumbers
    structure P = MKTDSExtensionPoints
    structure R = MKTDSExtensionTruth
    structure CI = MKTDSCompleteInduction
    open MKTDSExtensionArithmetic MKTDSExtensionTruths MKTDSExtensionRules MKTDSExtensionProofs MKTDSExtensionQuotations MKTDSExtensionTrees
         MKTDSExtensionProvability MKTDSExtensionSubstitution MKTDSExtensionReflection MKTDSExtensionNumeralSums MKTDSOpenProvability
         MKTDSInnerExamples MKTDSInnerProofs
    open MKTDSExtensionTuples.Words MKTDSExtensionOpenFormulas
    val (x_, b_, d_) = (F.x_, F.b_, F.d_)
    val [p, e', w, y', u'] = List.map V ["p", "e", "w", "y", "u"]
    val [vp, ve, vw] = List.map Var [p, e', w]
    val (forall, variable, succ, zero_) = (A.forall, A.variable, A.succ, A.pa_zero)
    val x = variable x_
    val all_ = [vy, vp, ve, vu, vw]
    val induction = sy "complete_induction" [vy, vp, ve]
    val [x0, b0, d0] = List.map point_term [x_, b_, d_]
    val _ = List.map (make_symbols all_) [CI.written_proof, induction, CI.last_law]
  in
    (* ---- in a complete extension ----
       y is a name, not x and not the variable that "at most" binds, and not free in p; e is p with y for x; u and w are proofs of the two theorems. *)
    fun differs y z = neg (eq y z)
    fun conditions_at (y, p, e) = [is_name y, differs y x0, differs y d0, absent y p, puts (e, p, x0, var_point y)]
    val given_laws = [proves_point (vu, point_term CI.nothing_law), proves_point (vw, point_term CI.last_law)]
    val hs = List.map point_of all_
    val [hy, hp, he, hu, hw] = hs
    val given_ = List.map assume (conditions_at (vy, vp, ve) @ given_laws)
    (* the true judgements that the axioms need *)
    val [y_name, y_x, y_d, y_p, hput, hu_proof, hw_proof] = given_
    val y_tree = impE (at_points names_are_trees [hy]) y_name
    fun apart z no = let val c = impE (at_points (same_or_different (point_term z)) [hy]) y_tree in case concl c of
        Node (_, _, [e, d]) => let val th = orE2 c (raa d (notE no (assume e))) (assume d) in [andE1 th, andE2 th] end | _ => raise MKTDS "apart" end
    val constants = List.concat (List.map (fn z => truth [] ("says_tree", [z]) [] :: truth [] ("says_name", [z]) [F.name_of z] ::
          List.mapPartial (fn z' => if z = z' then NONE else SOME (truth [] ("says_different", [z, z']) [F.apart z z'])) [x_, b_, d_]) [x_, b_, d_])
    val at_y = var_point vy
    val apart_y = apart x_ y_x @ apart d_ y_d
    fun put_ ts name q = use_rule name hs ts (puts q)
    fun absent_ ts z t = true_absent hs ts z t
    (* "at most" is "for some d_, ...": the substitution of t for z in it needs that d_ is not z and not in t. [WHY] add_put_lemma does not know the quantifier
       "for some", so it is opened here. *)
    val () =
      let
        val vs as [z, t, a, b, a', b'] = List.take (leaves, 6)
        val hs = List.map (point_of o Var) vs
        val (vz, vt) = (Var z, Var t)
        val start = List.map (assume o tree) [vz, vt] @
              List.map assume [judgement ("says_different", [d0, vz]), absent d0 vt, puts (var_point d0, var_point d0, vz, vt)]
        val given_ = List.map (fn (e, c) => assume (puts (Var e, Var c, vz, vt))) [(a', a), (b', b)]
        fun opened_ (a, b) = let val e = R.definition (symbol "code_at_most" [Var a, Var b]) in trans e (R.definition (definiens e)) end
        val (e1, e2) = (opened_ (a', b'), opened_ (a, b))
        val ths = start @ given_ @ truth [] ("says_tree", [d_]) [] :: List.concat (List.map (fn h => List.take (trees_of_put hs h, 2)) given_)
        val th = put_by hs ths (definiens e1, definiens e2, vz, vt)
        val th = move (fn w => puts (w, left_side e2, vz, vt)) (sym e1) (move (fn w => puts (definiens e1, w, vz, vt)) (sym e2) th)
      in put_lemmas := ("point_code_at_most", all_points vs (impIs (List.map concl (start @ given_)) th)) :: !put_lemmas end
    (* ts with the substitutions of t for z in the variables; kept: |- z does not occur in c, for the parts c that stay *)
    fun with_puts ts z t kept =
      let
        val (z, t) = (point_term z, point_term t)
        val ts = List.filter (fn th => concl th <> absent z t) kept @ ts
        val own = [put_ ts "put_variable" (t, var_point z, z, t), absent_ ts d0 t]
        val same = List.map (fn th => case concl th of
              Node (_, _, [_, Node (_, _, [_, _, c])]) => put_ (th :: ts) "put_absent" (c, c, z, t) | _ => raise MKTDS "with_puts") kept
      in own @ same @ true_tree hs ts t :: ts end
    fun put_at ts (e, c, z, t) = put_by hs ts (point_term e, point_term c, point_term z, point_term t)
    val facts =
      let
        fun tree_of_proof hu h = #1 (trees_of_proof hu (point hs (List.nth (arguments_of h, 1))) h)
        val trees_ = List.take (trees_of_put hs hput, 2) @ [tree_of_proof hu hu_proof, tree_of_proof hw hw_proof]
      in y_tree :: trees_ @ given_ @ apart_y @ constants end
    val terms_ = List.map (fn u => use_rule "term_variable" hs facts (judgement ("says_term", [u]))) [at_y, var_point x0]
    val not_x = absent_ facts x0 at_y                                    (* x is not y, so x does not occur in e *)
    val e_x = impEs (at_points replaced_is_absent [he, hp, point [] x0, point hs at_y]) [hput, not_x]
    val p_itself = impE (at_points variable_for_itself [he, hp, point [] x0, point hs at_y]) hput
    (* c: the closed formula "for all b_, q(b_)". The axioms c --> q(y) and c --> for all y, c *)
    fun law_axioms c q =
      let
        val body = q (variable b_)
        val ts = with_puts facts b_ (variable vy) [absent_ facts b0 (var_point d0), absent_ facts b0 (var_point x0)]
        val e = R.definition (point_term c)
        val first = by_theorem instance [(2, at_y)] hs (put_at ts (q (variable vy), body, b_, variable vy) :: terms_ @ facts)
              (is_axiom (p_imp (symbol "code_forall" [b0, point_term body]) (point_term (q (variable vy)))))
        val absent_y = MKTDSArithmeticBounds.by_cases vy b0 (fn same => move (fn w => absent w (point_term c)) (sym same) (absent_ facts b0 (point_term c)))
              (fn no => absent_ (apart b_ no @ facts) vy (point_term c))
      in [move (fn w => is_axiom (p_imp w (point_term (q (variable vy))))) (sym e) first,
          use_rule "axiom_vacuous" hs (absent_y :: facts) (is_axiom (point_term (oimp c (forall vy c))))] end
    val axioms_ =
      let
        fun ending t c = put_at (absent_ facts vy (point_term t) :: with_puts facts x_ t [not_x, e_x, absent_ facts x0 (var_point d0)]) (c, CI.at_x, x_, t)
        val ends = [ending zero_ CI.at_zero, ending (succ x) CI.at_next]
        fun axiom_ name ths q = use_rule name hs (ths @ terms_ @ facts) (is_axiom (point_term q))
      in law_axioms CI.nothing_law CI.nothing_below @ law_axioms CI.last_at CI.last_below @
         [axiom_ "axiom_replacement" [p_itself] (oimp CI.shown (oimp CI.last_ (oimp vp ve))),
          axiom_ "axiom_induction" ends (oimp CI.at_zero (oimp CI.advance (forall x_ CI.at_x))), axiom_ "axiom_vacuous" [] (oimp vp (forall vy vp))] end
    val inner_induction_is_proved =
      let
        val th = inner_check {hs = hs, ts = facts, proofs = [hu_proof, hw_proof], axioms = axioms_} CI.written_proof
        val e = R.definition (point_term induction)
        val below_ = symbol "code_for_all_below" [vy, var_point x0, ve]
        val e = trans e (cong (fn w => p_imp (symbol "code_forall" [x0, p_imp w vp]) (symbol "code_forall" [x0, vp])) (R.definition below_))
      in all_points [y', p, e', u', w] (impIs (List.map concl given_) (as_formula (sym e) th)) end

    (* ---- inside PA ----
       PA proves for all y, p and e: if y is a name, not x and not d_, y does not occur in p, and e is p with y for x, then s(y, p, e) is a proof of complete
       induction for p. s(y, p, e) = number_induction_end_proof(...) is a term of PA, for the quotations r and r' of proofs of the two theorems; so
       "exactly one number is s(y, p, e)" is pure logic, and is not said. *)
    fun code_term u = C.tree_code (fn v => v) u
    fun term_at vs u = List.foldl (fn ((x, t), u) => put [] t x u) (code_term u) (ListPair.zip ([y', p, e', u', w], vs))
    val () = define_term ("code_induction_conditions", ["y", "p", "e"],
          let fun both (a, b) = sy "code_and" [a, b] fun holds_ f us = code_truth (number f us)
          in both (holds_ "says_name" [vy], both (oneg (A.equal vy (code_term x_)), both (oneg (A.equal vy (code_term d_)),
               both (holds_ "says_absent" [vy, vp], holds_ "says_substitution" [ve, vp, code_term x_, number "code_var" [vy]])))) end)
    val () = constructors := !constructors @ ["code_induction_conditions"]
    fun selected (y, p, e, u, w) = oimp (sy "code_induction_conditions" [y, p, e])
          (code_is_proof_of (term_at [y, p, e, u, w] CI.written_proof, number "complete_induction" [y, p, e]))
    fun selected_for_all (u, w) =
      forall F.y_ (forall F.z_ (forall F.u_ (selected (variable F.y_, variable F.z_, variable F.u_, u, w))))
    val induction_selected_in_arithmetic =         (* u and w: proofs of the two theorems *)
      let
        val [tu, tw] = List.map (fn x => assume (mem x M.trees)) [vu, vw]
        val proofs_ = [assume (proof vu CI.nothing_law A.pa), assume (proof vw CI.last_law A.pa)]
        val [hr, hr'] = List.take (R.closed_variables, 2)
        val [r, r'] = List.map element [hr, hr']
        val (e, e') = (point_of_quotation (r, tu), point_of_quotation (r', tw))
        val (_, th) = by_points (selected_for_all (r, r')) (fn q =>
          let
            fun law (e, t, h, c) = move (fn w => proves_point (w, point_term c)) (sym e)
                  (move (fn w => proves_point (tree_point (element t), w)) (make_symbols [] c) (truth [t, M.tree [] c] ("says_proof", [element t, c]) [h]))
            val laws = [law (e, tu, hd proofs_, CI.nothing_law), law (e', tw, List.last proofs_, CI.last_law)]
            fun go hs (Node (_, [x], [_, q])) = let val z = fresh () in allInI z points (go (hs @ [point_of (Var z)]) (put [] (Var z) x q)) end
              | go hs (Node (_, _, [p, q])) =
                  impI p (renamed_to q (impEs (at_points inner_induction_is_proved (hs @ [point_theorem hr, point_theorem hr'])) (parts 5 (assume p) @ laws)))
              | go _ _ = raise MKTDS "induction_selected_in_arithmetic"
          in go [] q end)
        val th = at_quotations (for_closed [hr, hr'] (impIs [own (r, vu), own (r', vw)] th)) [tu, tw]
      in allInI u' M.trees (allInI w M.trees (impIs (List.map concl proofs_) th)) end
    (* so for some u and w: this theorem of PA, for their quotations *)
    val arithmetic_verifies_induction_selector =
      let
        fun quoted u = MKTDSProvability.quotation u
        fun some_tree th use = members (impE (allInE MKTDSTreeProofs.trees_have_tree_proofs (M.tree [] (left_formula th))) th, use)
        and left_formula th = case concl th of Node (_, _, [_, c]) => c | _ => raise MKTDS "left_formula"
        fun goal u w = conjs [proof u CI.nothing_law A.pa, proof w CI.last_law A.pa, proves A.pa (selected_for_all (quoted u, quoted w))]
        fun some_w u = ex_in w M.trees (goal u vw)
      in some_tree CI.nothing_is_proved (fn (hu, p1) => some_tree CI.last_is_proved (fn (hw, p2) =>
           let val (u, w1) = (element hu, element hw)
               val th = impEs (allInE (allInE induction_selected_in_arithmetic hu) hw) [p1, p2]
           in exInI u' (some_w vu) hu (exInI w (goal u vw) hw (andIs [p1, p2, th])) end)) end

    (* ---- the conditions hold at the numbers of each instance ----
       So the theorem of PA speaks about each instance of the series, and its term has the number of the proof there. *)
    val different_is_not_equal =         (* in h: if "a is not b" is true, a and b are not the same point *)
      let val v = variable o (fn i => List.nth (F.places, i))
      in MKTDSExtensionInversion.rule_induction ("says_different", List.take (F.places, 2), oneg (A.equal (v 0) (v 1))) (fn (hxs as [ha, hb], h, ih) =>
           let val (a, b) = (element ha, element hb)
           in MKTDSExtensionInversion.by_rules hxs (neg (eq a b)) h (fn {points = ps, premises, equations, ...} =>
                let val hs = hxs @ ps
                    val e = trans (trans (sym (equation_of equations a)) (assume (eq a b))) (equation_of equations b)
                    val no = List.hd (by_smaller "says_different" hs ih premises) handle List.Empty => e
                    val th = (let val es = MKTDSExtensionInversion.solve hs e
                                  val (s, t) = (case concl no of Node (_, _, [Node (_, _, [s, t])]) => (s, t) | _ => raise MKTDS "different_is_not_equal")
                              in notE no (valOf (List.find (fn e => concl e = eq s t) es) handle Option =>
                                          sym (valOf (List.find (fn e => concl e = eq t s) es))) end)
                             handle MKTDSExtensionInversion.Clash no => no
                in notI (eq a b) th end) end
         | _ => raise MKTDS "different_is_not_equal") end
    val instance_conditions_in_arithmetic =   (* y, p, e as in complete_induction_is_proved: PA proves the conditions at their quotations *)
      let
        val trees_ = List.map (fn x => assume (mem x M.trees)) [vy, vp, ve]
        val [ty, tp, te] = trees_
        val facts_ = List.map assume CI.conditions
        val [name_, y_x, y_d, y_p, s_] = facts_
        val closed_ = List.take (R.closed_variables, 3)
        val rs = List.map element closed_
        val es = List.map point_of_quotation (ListPair.zip (rs, trees_))
        val given_at =          (* the conditions at the points of y, p and e *)
          let
            val ty_ = tree_point_in ty
            fun not_ z no = impE (at_points different_is_not_equal [ty_, point [] (point_term z)]) (truth [ty] ("says_different", [vy, z]) [no])
          in [truth [ty] ("says_name", [vy]) [name_], not_ x_ y_x, not_ d_ y_d, truth [ty, tp] ("says_absent", [vy, vp]) [y_p],
              move (fn w => puts (tree_point ve, tree_point vp, x0, w)) (point_of_tree_term [ty] (variable vy))
                (truth [ty, tp, te, M.tree [ty] (variable vy)] ("says_substitution", [ve, vp, x_, variable vy]) [s_])] end
        val (_, th) = by_points (sy "code_induction_conditions" rs) (fn q =>
          let val zs = List.map (fn _ => fresh ()) rs
              val at_z = conjs (conditions_at (case List.map Var zs of [y, p, e] => (y, p, e) | _ => raise MKTDS "conditions"))
              fun go [] _ th = th
                | go (e :: es) done th =
                    let val i = length done
                        fun at w k = if k < i then P.point (List.nth (rs, k)) else if k = i then w else tree_point (List.nth ([vy, vp, ve], k))
                        fun f w = List.foldl (fn ((k, z), q) => put [] (at w k) z q) at_z (ListPair.zip ([0, 1, 2], zs))
                    in go es (e :: done) (move f (sym e) th) end
          in renamed_to q (go es [] (andIs given_at)) end)
        val th = at_quotations (for_closed closed_ (impIs (List.map own (ListPair.zip (rs, [vy, vp, ve]))) th)) trees_
      in List.foldr (fn (x, th) => allInI x M.trees th) (impIs CI.conditions th) [y', p, e'] end
    val induction_term_is_right =             (* PA proves that s has the number of the proof, at the quotations *)
      let
        val ts = List.map (fn x => assume (mem x M.trees)) all_
        val s = CI.written_proof
        val own = C.number_of (List.map quotation_number ts) s
        val own' = quotation_number (#1 (C.number_parts own))                (* [WHY] M.tree would open each symbol of s *)
        fun code h = case concl h of Node (_, _, [c, _]) => c | _ => raise MKTDS "induction_term_is_right"
        val th = impEs (at_with [] [code own, code own', s] MKTDSTrueNumbers.equal_numbers) [own, own']
      in List.foldr (fn (x, th) => allInI x M.trees th) (MKTDSFreshNames.given_consistency th) [y', p, e', u', w] end
  end
end;
