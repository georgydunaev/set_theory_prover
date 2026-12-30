(* program/mktds/mktds_extension_search.ML: a number of a complete extension that is not true is refuted by PA, by a search over all steps that could
   lead to it. Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_complete_extensions.ML.dev.md. *)
use "mktds/mktds_extension_refutation.ML";
structure MKTDSExtensionSearch =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure F = MKTDSArithmeticFormulas
    structure J = MKTDSJudgements
    structure O = MKTDSExtensionOrder
    structure P = MKTDSExtensionPoints
    structure Pr = MKTDSProvability
    structure R = MKTDSExtensionTruth
    open MKTDSExtensionArithmetic MKTDSExtensionTruths MKTDSExtensionRules MKTDSExtensionInversion MKTDSExtensionProofs MKTDSExtensionQuotations MKTDSExtensionTrees
         MKTDSExtensionProvability MKTDSExtensionSubstitution MKTDSExtensionReflection MKTDSExtensionRulesProvable MKTDSExtensionNumerals MKTDSExtensionNumeralSums
         MKTDSExtensionNamed MKTDSExtensionTuples MKTDSExtensionRefutation
    val element = A.element
    val points = P.points
    val v = A.variable
    fun point_of u = assume (mem u points)
    fun move f e th = let val z = fresh () in impE (replace z (f (Var z)) e) th end
    fun members (th, k) = obtain th (fn (_, h) => cut (andE1 h) (k (andE1 h, andE2 h)))
    val (k, m, n, s, t, x) = (V "k", V "m", V "n", V "s", V "t", V "x")
    val [vk, vm, vn, vs, vt, vx] = List.map Var [k, m, n, s, t, x]
    val [hk, hm, hn, hs_, ht, hx] = List.map point_of [vk, vm, vn, vs, vt, vx]
    val [xx, xy, xz, _, _, _] = List.map v rule_names
    val [n1, n2, n3, _, _, _] = rule_names
    val (equal, succ) = (A.equal, A.succ)
    val xn = v bound_name
    val (pa_pair, pair_) = (F.pa_pair, R.point_pair)
    fun p_pair s t = symbol "pa_pair" [s, t]
    fun number f us = sy ("number_" ^ f) us
    val truth_ = truth_predicate
    val env0 = R.environment_of []
  in
    (* ---- no step by any rule ---- *)
    val by_rule_ = List.map (fn (_, p, _) => p : predicate) steps_are_refuted
    val no_step = define_predicate (fn _ => []) ("code_no_step", and_code (List.map #code by_rule_))
    val () = name_predicate no_step "isNoStepIn"
    fun is_no_step z = sy "isNoStepIn" [vh_, z]
    val no_step_joined = theorem_about (no_step :: by_rule_) ("a" ^ String.implode (List.map (fn _ => #"i") by_rule_) ^ "ai",
          code_all_ [n1] (List.foldr (fn (p, q) => oimp (of_term p xx) q) (of_term no_step xx) by_rule_))
        (fn ([_, hz], es) => (fn _ => folded_ (is_no_step (element hz)) (andIs (List.map (fn h => impE (allInE h hz) (List.last es)) (List.take (es, length by_rule_)))))
          | _ => raise MKTDS "no_step_joined")
    val refuted_at_tuples =
      let val hs = hn :: ht :: List.map (point_of o Var) (us @ qs)
          val given_ = assume (named vt vn) :: assume (refuted_below vn) :: assume (neg (is_true vn)) :: ListPair.map (fn (q, u) => assume (named (Var q) (Var u))) (qs, us)
          val ths = List.map (fn (_, _, th) => impEs (at_points th hs) given_) steps_are_refuted
          val (q, u) = (term_tuple (List.map Var qs), number_tuple (List.map Var us))
      in all_points (n :: t :: us @ qs) (impIs (List.map concl given_) (follow (no_step :: by_rule_) hs no_step_joined [name_by hs given_ (p_pair vt q, pair_ vn u)] ths)) end
    val refuted_at_others = theorem_about [no_tuple 6, no_step] ("aaiai", code_all_ [n1, n2] (oimp (of_term (no_tuple 6) xy) (of_term no_step (pa_pair xx xy))))
        (fn ([h1, h2, hz], [h, e]) => (fn _ =>
           let val none = said h h2
               fun one (r, _, _) =
                 let val u = no_step_at r (element hz)
                     val zs = List.map (fn _ => fresh ()) (n :: us)
                     val hzs = List.map (point_of o Var) zs
                     fun inside q hs = case (q, hs) of
                         (Node (_, [x], [_, q]), h :: hs) => inside (put [] (element h) x q) hs | (Node (_, _, [p, q]), []) => (p, q) | _ => raise MKTDS "refuted_at_others"
                     val (p, q) = inside (body_of u) hzs
                     val rest = point hzs (number_tuple (List.map element (tl hzs)))
                     val both = impE (at_points pair_is_injective [h1, h2, hd hzs, rest]) (trans (sym e) (assume p))
                 in folded_ u (all_points zs (impI p (raa q (notE (at_points none (tl hzs)) (andE2 both))))) end
           in folded_ (is_no_step (element hz)) (andIs (List.map one no_steps)) end) | _ => raise MKTDS "refuted_at_others")
    val change_no_step = change_lemma no_step
    val given_n = [assume (named vt vn), assume (refuted_below vn), assume (neg (is_true vn))]
    val step_is_impossible =           (* for n that is not true: no number m, with the name s, gives a step to n *)
      let val hs = [hn, ht, hm, hs_] val [h1, _, _] = given_n val h = assume (named vs vm)
          val some = use_law tuples_are_decided hs [vm, vs] [h]
          val (p, q) = (case concl some of Node (_, _, [p, q]) => (p, q) | _ => raise MKTDS "step_is_impossible")
          val tuple_case = with_tuple 6 (assume p) (fn (hus, e) =>
            let fun named_all (hu :: more) ks = numeral_of [hu] (element hu) (fn (_, k) => named_all more (k :: ks))
                  | named_all [] ks =
                      let val ks = List.rev ks
                          val hqs = List.map (fn k => point_of (#1 (named_parts k))) ks
                          val hs = hqs @ hus @ hs
                          val q = term_tuple (List.map element hqs)
                          val th = impEs (at_points refuted_at_tuples (hn :: ht :: hus @ hqs)) (given_n @ ks)
                          val k = move (named q) (sym e) (name_by hs ks (q, number_tuple (List.map element hus)))
                          val whole = pair_ vn vm
                      in use_law change_no_step hs [p_pair vt q, p_pair vt vs, whole] [name_by hs [h1, k] (p_pair vt q, whole), name_by hs [h1, h] (p_pair vt vs, whole), th] end
            in named_all hus [] end)
      in all_points [n, t, m, s] (impIs (List.map concl (given_n @ [h])) (orE2 some tuple_case (follow [no_tuple 6, no_step] hs refuted_at_others [h1, h] [assume q]))) end

    (* ---- the search ----
       the predicate holds for the pair (x, y) if no number up to y gives a step to x *)
    val none_below = define_predicate (fn _ => []) ("code_no_step_below",
          code_all_ [n1, n2, n3] (oimp (equal xn (pa_pair xx xy)) (oimp (code_most xz xy) (of_term no_step (pa_pair xx xz)))))
    val () = name_predicate none_below "isNoStepBelowIn"
    fun is_none_below z = sy "isNoStepBelowIn" [vh_, z]
    (* |- the predicate holds for the pair (x, y), where prove gets |- z in points and |- z is at most y, and proves that (x, z) is no step *)
    fun none_below_intro (hx, hy) prove =
      let val whole = pair_ (element hx) (element hy)
          val [z1, z2, z3, z4] = List.map (fn _ => fresh ()) [1, 2, 3, 4]
          val [h1, h2, h3, h4] = List.map (point_of o Var) [z1, z2, z3, z4]
          val e = assume (eq whole (pair_ (Var z1) (Var z2)))
          val both = impE (at_points pair_is_injective [hx, hy, h1, h2]) e
          val small = assume (at_most (Var z3) (Var z2))
          val e4 = assume (eq (Var z4) (pair_ (Var z1) (Var z3)))
          val th = prove (h3, move (at_most (Var z3)) (sym (andE2 both)) small)
          val th = move is_no_step (trans (move (fn w => eq (pair_ (element hx) (Var z3)) (pair_ w (Var z3))) (andE1 both) (refl (pair_ (element hx) (Var z3)))) (sym e4)) th
      in folded_ (is_none_below whole) (all_points [z1, z2, z3] (impIs [concl e, concl small] (allInI z4 points (impI (concl e4) th)))) end
    fun none_below_at h (hx, hy, hz) small =
      let val whole = point [hx, hy] (pair_ (element hx) (element hy))
      in said (impEs (at_points (opened_fresh (said h whole)) [hx, hy, hz]) [refl (element whole), small]) (point [hx, hz] (pair_ (element hx) (element hz))) end
    val search_starts = theorem_about [no_step, none_below] ("aiai", code_all_ [n1] (oimp (of_term no_step (pa_pair xx A.pa_zero)) (of_term none_below (pa_pair xx A.pa_zero))))
        (fn ([hx, _], [h, e]) => (fn _ => move is_none_below (sym e) (none_below_intro (hx, zero_point) (fn (hz, small) =>
           with_most small (fn (hk, e) => with_cases hz
             (fn z => move (fn w => is_no_step (pair_ (element hx) w)) (sym z) (said h (point [hx] (pair_ (element hx) zero_))))
             (fn (hj, z) => absurd (is_no_step (pair_ (element hx) (element hz))) [hz, hk, hj] [(one_, e), (one_, sym z)] (sum (element hj) (element hk)))))))
         | _ => raise MKTDS "search_starts")
    val search_goes_on = theorem_about [no_step, none_below] ("aaiiai", code_all_ [n1, n2] (oimp (of_term none_below (pa_pair xx xy))
          (oimp (of_term no_step (pa_pair xx (succ xy))) (of_term none_below (pa_pair xx (succ xy))))))
        (fn ([hx, hy, _], [h1, h2, e]) => (fn _ => move is_none_below (sym e) (none_below_intro (hx, point [hy] (next (element hy))) (fn (hz, small) =>
           let val (z, y) = (element hz, element hy)
           in with_most small (fn (hk, e) => with_cases hk
             (fn e0 => move (fn w => is_no_step (pair_ (element hx) w)) (sym (combine [hz, hk, hy] [(one_, e), (one_, sym e0)] (z, next y)))
                         (said h2 (point [hx, hy] (pair_ (element hx) (next y)))))
             (fn (hj, e0) => none_below_at h1 (hx, hy, hz) (most_intro (z, y) hj (combine [hz, hk, hy, hj] [(one_, e), (one_, sym e0)] (sum z (element hj), y))))) end)))
         | _ => raise MKTDS "search_goes_on")
    (* ---- predicates inside formulas about provability ----
       [WHY] In a formula of PA the number of a predicate stands as a closed term: a variable r or r' with the hypothesis that its point is that of the
       predicate. with_numbers removes the hypotheses. *)
    val [r, r'] = List.map element (List.take (R.closed_variables, 2))
    val (w1, w2) = (P.point r, P.point r')
    fun with_numbers (p1 : predicate, p2 : predicate) prove =
      let
        val (e1, e2) = (assume (eq w1 (#point p1)), assume (eq w2 (#point p2)))
        val [h1, h2] = List.take (R.closed_variables, 2)
        val th = E.given (List.map A.member_set [h1, h2]) (impIs [concl e1, concl e2] (prove (e1, e2)))
        val th = allInI (V "r") E.closed_terms (allInI (V "r'") E.closed_terms th)
        fun closed_ (p : predicate) = closed_number (quotation_number (#tree p))
      in impEs (allInE (allInE th (closed_ p1)) (closed_ p2)) [sym (is_tree_point (#code p1)), sym (is_tree_point (#code p2))] end
    fun moved own (e1, e2) th = (* from r and r' to the points of the predicates *)
      let val th = move (fn w => own (w, w2)) e1 th in case concl e1 of Node (_, _, [_, p1]) => move (fn w => own (p1, w)) e2 th | _ => raise MKTDS "moved" end
    fun moved_to own (p1 : predicate, p2 : predicate) (e1, e2) th = (* first r', then r *)
      move (fn w => own (w1, w)) (sym e2) (move (fn w => own (w, #point p2)) (sym e1) (renamed_to (own (#point p1, #point p2)) th))
    val [xy', xu, xw, xt] = List.map v [F.y_, F.u_, F.w_, F.t_]
    fun provable_for w t = provable_point (symbol "code_for_term" [w, t])
    fun code_provable_for r t = Pr.provable (number "code_for_term" [r, t])
    fun all_steps w u = let val j = V "j" in all_in s points (all_in j points (imp (numeral (Var j) vs) (provable_for w (p_pair u (Var j))))) end
    fun search_own (w1, w2) b = all_in x points (all_in t points (imps [numeral vt vx, all_steps w1 vt] (all_in k points (imp (numeral vk b) (provable_for w2 (p_pair vt vk))))))
    val search_code = code_all_ [F.y_, F.u_] (oimp (code_numeral xu xy') (oimp
          (code_all_ [F.w_, F.t_] (oimp (code_numeral xt xw) (code_provable_for r (number "pa_pair" [xu, xt]))))
          (A.forall F.t_ (oimp (code_numeral xt xn) (code_provable_for r' (number "pa_pair" [xu, xt]))))))
    val search_is_provable = with_numbers (no_step, none_below) (fn es =>       (* all numbers b: PA proves that no number up to b gives a step *)
      let
        val ps = [no_step, none_below]
        val own = (fn b => fn ws => search_own ws b)
        val goal_of = fn k => provable_point (of_point none_below (p_pair vt k))
        val (h1, h2) = (assume (numeral vt vx), assume (all_steps (#point no_step) vt))
        val hs = [hx, ht, hk]
        fun prove_ b use = let val h = assume (numeral vk b)
                           in all_points [x, t] (impIs [concl h1, concl h2] (all_points [k] (impI (concl h) (use h)))) end
        fun step_at hq h = impE (at_points h2 [hq, point [hk] (case concl h of Node (_, _, [_, Node (_, _, [_, q, _])]) => q | _ => raise MKTDS "step_at")]) h
        val base = prove_ zero_ (fn h => move goal_of (sym (same_numeral hs h zero_is_numeral))
              (follow ps hs search_starts [name_of_numeral hs h1] [impEs (at_points h2 [zero_point, point [] n0]) [zero_is_numeral]]))
        fun step (hm, ih) = prove_ (next (element hm)) (fn h =>
          let val hs = hm :: hs in next_parts hs h (goal_of vk) (fn hq => fn e => fn kq =>
            let val hs = hq :: hs
                val before_ = impE (at_points (impEs (at_points ih [hx, ht]) [h1, h2]) [hq]) kq
                val here = move (fn w => provable_point (of_point no_step (p_pair vt w))) e (impE (at_points h2 [point [hm] (next (element hm)), hk]) h)
            in move goal_of (sym e) (follow ps hs search_goes_on [name_of_numeral hs h1, name_of_numeral hs kq] [before_, here]) end) end)
        fun at_numbers b th = moved_to (own b) (no_step, none_below) es th
        fun at_points_ b th = moved (own b) es (renamed_to (own b (w1, w2)) th)
      in moved (fn ws => all_in n points (search_own ws vn)) es (renamed_to (all_in n points (search_own (w1, w2) vn)) (number_induction search_code (fn b => own b (w1, w2)) (at_numbers zero_ base)
           (fn (hm, ih) => at_numbers (next (element hm)) (step (hm, at_points_ (element hm) ih))))) end)

    (* ---- numbers that are not true ----
       PA proves for all x: if y is the tuple of x, ..., x and no number up to y gives a step to x, then x is not true. *)
    val bound_code = code_tuple (List.map (fn _ => xx) rule_names)
    fun bound_number u = number_tuple (List.map (fn _ => u) us)
    (* |- a tuple is at most another, from |- each part is *)
    fun tuples_grow [h] = h
      | tuples_grow (h :: more) =
          let val th = tuples_grow more
              fun ends h = case concl h of Node (_, _, [_, s, t]) => (point_of_part s, point_of_part t) | _ => raise MKTDS "tuples_grow"
              and point_of_part u = point [] u
              val ((h1, h3), (h2, h4)) = (ends h, ends th)
          in impEs (at_points O.both_grow [h1, h2, h3, h4]) [h, th] end
      | tuples_grow [] = raise MKTDS "tuples_grow"
    fun conjuncts q = case q of Node ("And", _, [p, q]) => p :: conjuncts q | _ => [q]
    val untrue_after_search = theorem_about [none_below, truth_] ("aaii", code_all_ [n1, n2] (oimp (equal xy bound_code)
          (oimp (of_term none_below (pa_pair xx xy)) (oneg (of_term truth_ xx)))))
        (fn ([hx, hy], [e, h]) => (fn q => refute q (fn h' =>
           let
             val h_true = said h' hx
             val x = element hx
             fun number_in t = (case t of Node (_, _, [_, n]) => n | _ => raise MKTDS "untrue_after_search")
             fun by_name (r : J.rule, _, _) th =
               let
                 fun go hs small th = case concl th of
                     Node ("ExIn", _, _) => members (th, fn (h, th) => go (h :: hs) (andE1 th :: small) (andE2 th))
                   | q =>
                     let
                       val e_n :: facts = parts (length (conjuncts q)) th
                       val hs = List.rev hs
                       val hus = hs @ List.tabulate (6 - length hs, fn _ => zero_point)
                       val u = number_tuple (List.map element hus)
                       val small_ = tuples_grow (List.rev small @ List.tabulate (6 - length hs, fn _ => at_points O.zero_is_most [hx]))
                       val none = none_below_at h (hx, hy, point hus u) (move (at_most u) (sym e) small_)
                       val parts_ = parts (length no_steps) (opened_fresh none)
                       val own = valOf (List.find (fn th => case concl th of Node (f, _, _) => f = "isNoStepIn_" ^ #name r | _ => false) parts_)
                       val th = impE (at_points (opened_fresh own) (hx :: hus)) (refl (pair_ x u))
                       val th = impE th e_n
                       fun next_ (f, th) = case concl th of
                           Node (_, _, [Node (_, [z], [_, Node (_, _, [e, q])]), _]) =>
                             let val both = open_def_with [] f
                                 val p = (case concl both of Node (_, _, [_, t]) => number_in t | _ => raise MKTDS "untrue_after_search")
                                 val yes = impE (iffE2 (at_points smaller_meaning [point (hx :: hs) p, hx])) both
                             in impE th (allInI z points (impI e (move is_smaller (sym (assume e)) yes))) end
                         | _ => raise MKTDS "untrue_after_search"
                     in List.foldl next_ th facts end
               in go [] [] (open_def th) end
             fun cases (r :: more) th = (case (more, concl th) of
                   ([], p) => impE (impI p (by_name r (assume p))) th
                 | (_, Node (_, _, [p, q])) => orE2 th (by_name r (assume p)) (cases more (assume q)) | _ => raise MKTDS "untrue_after_search")
               | cases [] _ = raise MKTDS "untrue_after_search"
           in cases no_steps (impE (at_points some_rule [hx]) h_true) end)) | _ => raise MKTDS "untrue_after_search")
    fun close_refuted_below n th =        (* |- refuted_below n, from the same with one implication after the other *)
      let val h1 = assume (less vx n) val h2 = assume (neg (is_true vx))
      in renamed_to (refuted_below n) (all_points [x] (impIs [concl h1, concl h2] (impEs (at_points th [hx]) [h1, h2]))) end
    val untrue_is_refuted =           (* all numbers n. n is not true --> PA proves so for each numeral of n *)
      with_numbers (truth_, truth_) (fn es =>
        let
          val claim = oimp (oneg (code_truth xn)) (A.forall F.u_ (oimp (code_numeral xu xn) (Pr.provable (number "code_neg" [number "code_for_term" [r, xu]]))))
          fun own n (w, _) = imp (neg (is_true n)) (all_in k points (imp (numeral vk n) (provable_point (p_not (symbol "code_for_term" [w, vk])))))
          fun below_ n ws = all_in x points (imp (less vx n) (own vx ws))
          val th = strong_induction env0 (bound_name, claim) (fn (hm, below) =>
            let
              val m = element hm
              val below = moved (below_ m) es (renamed_to (below_ m (w1, w2)) below)
              val no = assume (neg (is_true m))
              val (i, hi) = (V "i", point_of (Var (V "i")))          (* [WHY] not k, which search_is_provable binds *)
              val vi = Var i
              val h = assume (numeral vi m)
              val hs = [hm, hi]
              val name = name_of_numeral hs h
              val below = close_refuted_below m below
              val steps = let val h' = assume (numeral vt vs)
                          in all_points [s, t] (impI (concl h') (impEs (at_points step_is_impossible [hm, hi, hs_, ht]) [name, below, no, name_of_numeral [ht, hs_] h'])) end
              val steps = renamed_to (all_steps (#point no_step) vi) steps
              val b = bound_number m
              val th = members (at_points numerals_exist [point hs b], fn (hq, kq) =>
                let val hs = hq :: hs
                    val none = impE (at_points (impEs (at_points search_is_provable [point hs b, hm, hi]) [h, steps]) [hq]) kq
                    val named_b = name_of_numeral (point hs b :: hs) kq
                    val u = term_tuple (List.map (fn _ => vi) us)
                    val same = use_law same_value_is_proved hs [element hq, u, b] [named_b, name_by hs [name] (u, b)]
                in follow [none_below, truth_] hs untrue_after_search [name, named_b] [same, none] end)
              val th = impI (concl no) (all_points [i] (impI (concl h) th))
              val target = R.says env0 bound_name claim hm
            in renamed_to target (moved_to (own m) (truth_, truth_) es th) end)
        in moved (fn ws => all_in n points (own vn ws)) es (renamed_to (all_in n points (own vn (w1, w2))) th) end)
  end
end;
