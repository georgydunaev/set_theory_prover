(* program/mktds/mktds_extension_instances.ML: PA proves each true number at each of its names, and refutes each other number; and what PA proves, it
   proves for all values of a variable. In each complete extension. Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices:
   mktds_complete_extensions.ML.dev.md. *)
use "mktds/mktds_extension_search.ML";
use "mktds/mktds_extension_conditions.ML";
structure MKTDSExtensionInstances =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes
    structure A = MKTDSArithmetic
    structure F = MKTDSArithmeticFormulas
    structure P = MKTDSExtensionPoints
    structure Pr = MKTDSProvability
    structure R = MKTDSExtensionTruth
    open MKTDSExtensionArithmetic MKTDSExtensionTruths MKTDSExtensionRules MKTDSExtensionInversion MKTDSExtensionProofs MKTDSExtensionQuotations MKTDSExtensionTrees
         MKTDSExtensionProvability MKTDSExtensionSubstitution MKTDSExtensionReflection MKTDSExtensionRulesProvable MKTDSExtensionNumerals MKTDSExtensionNumeralSums
         MKTDSExtensionNamed MKTDSExtensionTuples MKTDSExtensionRefutation MKTDSExtensionSearch
    val element = A.element
    val points = P.points
    val v = A.variable
    fun point_of u = assume (mem u points)
    fun move f e th = let val z = fresh () in impE (replace z (f (Var z)) e) th end
    fun members (th, k) = obtain th (fn (_, h) => cut (andE1 h) (k (andE1 h, andE2 h)))
    val (k, n, q, t, a, y, s, x) = (V "k", V "n", V "q", V "t", V "a", V "y", V "s", V "x")
    val [vk, vn, vq, vt, va, vy, vs, vx] = List.map Var [k, n, q, t, a, y, s, x]
    val [hk, hn, hq, ht, ha, hy, hs_, hx] = List.map point_of [vk, vn, vq, vt, va, vy, vs, vx]
    val [xx, xy, _, _, _, _] = List.map v rule_names
    val [n1, n2, _, _, _, _] = rule_names
    val (equal, succ) = (A.equal, A.succ)
    val xn = v bound_name
    val (pa_pair, pair_) = (F.pa_pair, R.point_pair)
    fun p_pair s t = symbol "pa_pair" [s, t]
    fun number f us = sy ("number_" ^ f) us
    fun place i = List.nth ([F.y_, F.u_, F.t_], i)              (* [WHY] not F.places: code_provable binds the first of them *)
    val truth_ = truth_predicate
    fun p_imp a b = symbol "code_imp" [a, b]
  in
    fun quotation_closed hs h = let val [t1, t2, a] = facts_of_quotation hs h val q = hd (arguments_of h)
          in renamed_to (closed_facts q) (andIs [t1, t2, a]) end
    fun name_tree hs h =           (* |- y is a tree, from |- y is a name *)
      let val [y] = arguments_of h
      in by_rules hs (tree y) h (fn {points = ps, premises, equations, ...} =>
           let val e = equation_of equations y in move tree (sym e) (true_tree (hs @ ps) (List.map #2 premises) (definiens e)) end) end
    fun axiom_provable hs facts h =      (* |- a is provable, from |- a is an axiom; facts: the parts of a are trees *)
      let val [a] = arguments_of h val u = symbol "by_axiom" [a]
      in provable_by (point hs u) (use_rule "proof_axiom" hs [h, true_tree hs facts a] (proves_point (u, a))) end
    (* ---- true and other numbers at their names ---- *)
    val quotation_has_numeral = rule_induction ("says_quotation", [place 0, place 1], A.forall F.t_ (oimp (code_numeral (v F.t_) (v (place 1)))
          (Pr.provable (number "pa_eq" [v (place 0), v F.t_])))) (fn (hxs as [hq, hn], h, ih) =>
        let
          val (q, n) = (element hq, element hn)
          fun goal_at (q, n) = all_in k points (imp (numeral vk n) (provable_point (p_eq q vk)))
        in by_rules hxs (goal_at (q, n)) h (fn {points = ps, premises, equations, ...} =>
             let
               val (e1, e2) = (equation_of equations q, equation_of equations n)
               val (q', n') = (definiens e1, definiens e2)
               val hs = hk :: hxs @ ps
               fun name_of (less_, true_) =       (* the name of a part *)
                 let val us = List.map (point hs) (arguments_of true_)
                     val th = ih (us, less_, true_)
                     val [h1, h2] = us
                 in members (at_points numerals_exist [h2], fn (hr, kr) =>
                      name_intro (element h1, element h2) (quotation_closed hs true_) hr kr (impE (at_points th [hr]) kr)) end
               val names_ = List.map name_of (quotes_in premises)
               val name = name_by hs names_ (q', n')
               val h = assume (numeral vk n')
               val th = all_points [k] (impI (concl h) (use_law same_value_is_proved hs [q', vk, n'] [name, name_of_numeral hs h]))
             in move (fn w => goal_at (w, n)) (sym e1) (move (fn w => goal_at (q', w)) (sym e2) th) end) end
      | _ => raise MKTDS "quotation_has_numeral")
    val quotation_is_named = all_points [q, n] (      (* the quotation of a number is a name of it *)
      let val h = assume (quotes_ vq vn) val hs = [hq, hn]
      in impI (concl h) (members (at_points numerals_exist [hn], fn (hr, kr) =>
           name_intro (vq, vn) (quotation_closed hs h) hr kr (impE (at_points (impE (at_points quotation_has_numeral hs) h) [hr]) kr))) end)
    val change_truth = change_lemma truth_
    val true_is_proved =           (* n true and a tree, t a name of n: PA proves that n is true, said with t *)
      let val hs = [hn, ht] val [h, tn, name] = [assume (is_true vn), assume (tree vn), assume (named vt vn)]
      in all_points [n, t] (impIs (List.map concl [h, tn, name]) (members (impE (at_points quotations_exist [hn]) tn, fn (hq', h') =>
           let val hs = hq' :: hs
               val th = use_reflected hs (impE (at_points MKTDSExtensionConditions.true_is_reflected [hn]) h) h'
           in use_law change_truth hs [element hq', vt, vn] [use_law quotation_is_named hs [element hq', vn] [h'], name, th] end))) end
    val refuted_at_equal = theorem_about [truth_] ("aaii", code_all_ [n1, n2] (oimp (equal xx xy) (oimp (oneg (of_term truth_ xx)) (oneg (of_term truth_ xy)))))
          (fn ([h1, h2], [e, no]) => (fn q => refute q (fn h => notE no (move (fn w => case concl h of
                 Node (f, xs, [s, Node (g, ys, [Node (i, zs, [l, _]), r])]) => Node (f, xs, [s, Node (g, ys, [Node (i, zs, [l, w]), r])]) | _ => raise MKTDS "refuted_at_equal") (sym e) h)))
            | _ => raise MKTDS "refuted_at_equal")
    val untrue_is_refuted_at =     (* n not true, t a name of n: PA proves that n is not true, said with t *)
      let val hs = [hn, ht] val [no, name] = [assume (neg (is_true vn)), assume (named vt vn)]
      in all_points [n, t] (impIs (List.map concl [no, name]) (members (at_points numerals_exist [hn], fn (hr, kr) =>
           let val hs = hr :: hs val name' = name_of_numeral hs kr
           in follow [truth_] hs refuted_at_equal [name', name] [use_law same_value_is_proved hs [element hr, vt, vn] [name', name],
                impE (at_points (impE (at_points untrue_is_refuted [hn]) no) [hr]) kr] end))) end

    (* ---- what PA proves, it proves for all values of a variable ---- *)
    val p_all = fn y => fn a => symbol "code_forall" [y, a]
    val generalised_proof = rule_induction ("says_proof", [place 0, place 1], A.forall (place 2) (oimp (code_truth (number "says_name" [v (place 2)]))
          (Pr.provable (number "code_forall" [v (place 2), v (place 1)])))) (fn (hxs as [hf, ha'], h, ih) =>
        let
          val (f, a') = (element hf, element ha')
          val name_ = assume (judgement ("says_name", [vy]))
          val goal = provable_point (p_all vy a')
          val (_, ta) = trees_of_proof hf ha' h
          val th = by_rules hxs goal h (fn {rule = r, points = ps, premises, equations} =>
            let
              val hs = hy :: hxs @ ps
              val facts = name_ :: ta :: name_tree hs name_ :: List.map #2 premises
            in case r of
                 "proof_axiom" => axiom_provable hs facts (use_rule "axiom_general" hs facts (judgement ("says_axiom", [p_all vy a'])))
               | _ =>
                 let
                   fun by_ih (less_, true_) = impE (at_points (ih (List.map (point hs) (arguments_of true_), less_, true_)) [hy]) name_
                   val proofs = List.filter (fn (_, th) => case concl th of Node (_, _, [_, Node (f, _, _)]) => f = "point_says_proof" | _ => false) premises
                   val [th1, th2] = List.map by_ih proofs
                   val c = List.nth (arguments_of (#2 (List.nth (proofs, 1))), 1)
                   val u = p_imp (p_all vy (p_imp c a')) (p_imp (p_all vy c) (p_all vy a'))
                 in detached hs (axiom_provable hs facts (use_rule "axiom_distribution" hs facts (judgement ("says_axiom", [u])))) [th1, th2] end end)
        in all_points [y] (impI (concl name_) th) end
      | _ => raise MKTDS "generalised_proof")
    val generalised = all_points [y, a] (                    (* from a: for all y, a *)
      let val (h1, h2) = (assume (judgement ("says_name", [vy])), assume (provable_point va))
      in impIs [concl h1, concl h2] (with_proof h2 (fn (hf, p) => impE (at_points (impE (at_points generalised_proof [hf, ha]) p) [hy]) h1)) end)

    (* ---- "q is the numeral of x" is provable, if it is so ---- *)
    val is_numeral_ = define_predicate (fn _ => []) ("code_is_numeral", sy "code_numeral_number" [xn])
    val zero_numeral_proved = theorem_about [is_numeral_] ("ai", of_term is_numeral_ (pa_pair zero_numeral A.pa_zero))
          (fn (_, [e]) => (fn _ => move is_numeral (sym e) zero_is_numeral) | _ => raise MKTDS "zero_numeral_proved")
    val next_numeral_proved = theorem_about [is_numeral_] ("aaiai", code_all_ [n1, n2] (oimp (of_term is_numeral_ (pa_pair xx xy))
          (of_term is_numeral_ (pa_pair (next_numeral xx) (succ xy)))))
          (fn ([h1, h2, _], [h, e]) => (fn _ => move is_numeral (sym e) (impE (at_points next_is_numeral [h1, h2]) (said h (point [h1, h2] (pair_ (element h1) (element h2))))))
            | _ => raise MKTDS "next_numeral_proved")
    val change_numeral = change_lemma is_numeral_
    val numeral_is_proved =           (* all n q k. q is the numeral of n, and k that of q --> PA proves that q is the numeral of n *)
      with_numbers (is_numeral_, is_numeral_) (fn es =>
        let
          fun goal w (k, q) = provable_point (symbol "code_for_term" [w, p_pair k q])
          fun own n (w, _) = all_in q points (imp (numeral vq n) (all_in k points (imp (numeral vk vq) (goal w (vk, vq)))))
          val r = element (hd R.closed_variables)
          val claim = A.forall F.u_ (oimp (code_numeral (v F.u_) xn) (A.forall F.t_ (oimp (code_numeral (v F.t_) (v F.u_))
                (Pr.provable (number "code_for_term" [r, number "pa_pair" [v F.t_, v F.u_]])))))
          val w0 = #point is_numeral_
          fun prove_ hm use =
            let val (h1, h2) = (assume (numeral vq (element hm)), assume (numeral vk vq))
            in all_points [q] (impI (concl h1) (all_points [k] (impI (concl h2) (use (h1, name_of_numeral [hq] h1, name_of_numeral [hk, hq] h2))))) end
          (* s and t are names of q and m, and PA proves "s is the numeral of t": the same for k and q *)
          fun shown_ hs m (n1, n2) (s1, s2) th =
            let val ((s, _), (t, _)) = (named_parts s1, named_parts s2)
                val whole = pair_ vq m
            in use_law change_numeral hs [p_pair s t, p_pair vk vq, whole] [name_by hs [s1, s2] (p_pair s t, whole), name_by hs [n2, n1] (p_pair vk vq, whole), th] end
          val base = prove_ zero_point (fn (h1, n1, n2) =>
            let val hs = [hk, hq]
                val e = is_zero_numeral hs h1
                val s1 = move (named (symbol "number_pa_zero" [])) (sym e) (name_by hs [] (symbol "number_pa_zero" [], n0))
            in shown_ hs zero_ (n1, n2) (s1, zero_is_named) zero_numeral_proved end)
          fun step (hm, ih) =
            let val m = element hm in prove_ (point [hm] (next m)) (fn (h1, n1, n2) =>
              let val hs = [hm, hk, hq]
              in next_parts hs h1 (goal w0 (vk, vq)) (fn hq' => fn e => fn kq => members (at_points numerals_exist [hq'], fn (hk', kk) =>
                   let val hs = hq' :: hk' :: hs
                       val (q', k') = (element hq', element hk')
                       val th = impE (at_points (impE (at_points ih [hq']) kq) [hk']) kk
                       val (m1, m2) = (name_of_numeral hs kk, name_of_numeral hs kq)
                       val th = follow [is_numeral_] hs next_numeral_proved [m1, m2] [th]
                       val s1 = move (named (symbol "number_pa_succ" [k'])) (sym e) (name_by hs [m1] (symbol "number_pa_succ" [k'], next_point q'))
                   in shown_ hs (next m) (n1, n2) (s1, name_by hs [m2] (next_point q', next m)) th end)) end) end
          val (w1, w2) = (P.point r, P.point (element (hd (tl R.closed_variables))))
          fun there m th = moved_to (own m) (is_numeral_, is_numeral_) es th
          fun here m th = moved (own m) es (renamed_to (own m (w1, w2)) th)
          val th = number_induction claim (fn m => own m (w1, w2)) (there zero_ base) (fn (hm, ih) => there (next (element hm)) (step (hm, here (element hm) ih)))
        in moved (fn ws => all_in n points (own vn ws)) es (renamed_to (all_in n points (own vn (w1, w2))) th) end)
  end
end;
