(* program/mktds/mktds_extension_numeral_sums.ML: in a complete extension each number has one numeral, and PA proves the sums, the products and the
   differences of numerals. Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_complete_extensions.ML.dev.md. *)
use "mktds/mktds_extension_numerals.ML";
structure MKTDSExtensionNumeralSums =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes
    structure A = MKTDSArithmetic
    structure C = MKTDSTreeCodes
    structure F = MKTDSArithmeticFormulas
    structure M = MKTDSArithmeticNumbers
    structure P = MKTDSExtensionPoints
    structure Pr = MKTDSProvability
    structure R = MKTDSExtensionTruth
    open MKTDSExtensionArithmetic MKTDSExtensionTruths MKTDSExtensionRules MKTDSExtensionProofs MKTDSExtensionQuotations MKTDSExtensionTrees
         MKTDSExtensionProvability MKTDSExtensionReflection MKTDSExtensionRulesProvable MKTDSExtensionNumerals
    val element = A.element
    val points = P.points
    val v = A.variable
    fun point_of u = assume (mem u points)
    fun move f e th = let val z = fresh () in impE (replace z (f (Var z)) e) th end
    fun members (th, k) = obtain th (fn (_, h) => cut (andE1 h) (k (andE1 h, andE2 h)))
    fun right_side th = case concl th of Node (_, _, [_, q]) => q | _ => raise MKTDS "right_side"
    val [q, r, s, x, y] = List.map V ["q", "r", "s", "x", "y"]
    val [vq, vr, vs, vx, vy] = List.map Var [q, r, s, x, y]
    val [hq, hr, hs_, hx, hy] = List.map point_of [vq, vr, vs, vx, vy]
    val w' = V "w'"
    val (n_, y_, u_, w_, t_) = (F.n_, F.y_, F.u_, F.w_, F.t_)
    val [xn, xy, xu, xw, xt] = List.map v [n_, y_, u_, w_, t_]
    fun number f us = sy ("number_" ^ f) us
    val env0 = R.environment_of []
  in
    (* ---- one numeral for each number ---- *)
    (* |- all x in points. own x, where the formula c with the variable n_ says own; base proves own 0, and step own (next m) from |- own m *)
    fun number_induction c own base step =
      let fun at hm th = renamed_to (R.says env0 n_ c hm) th
          val th = R.induction env0 (n_, c) (at zero_point base) (fn (hm, ih) => at (point [hm] (next (element hm))) (step (hm, renamed_to (own (element hm)) ih)))
      in allInI (V "n") points (renamed_to (own (Var (V "n"))) (allInE th (point_of (Var (V "n"))))) end
    fun alls_in xs p = List.foldr (fn (x, p) => all_in x points p) p xs
    fun code_all_ ys c = List.foldr (fn (y, c) => A.forall y c) c ys
    val numerals_exist =
      number_induction (R.exists y_ (code_numeral xy xn)) (fn m => ex_in w' points (numeral (Var w') m))
        (exInI w' (numeral (Var w') zero_) (point [] n0) zero_is_numeral)
        (fn (hm, ih) => members (ih, fn (h1, h) => exInI w' (numeral (Var w') (next (element hm))) (point [h1] (next_point (element h1))) (impE (at_points next_is_numeral [h1, hm]) h)))
    val numeral_is_unique =
      number_induction (code_all_ [y_, u_] (oimp (code_numeral xy xn) (oimp (code_numeral xu xn) (A.equal xy xu))))
        (fn m => alls_in [q, r] (imps [numeral vq m, numeral vr m] (eq vq vr)))
        (let val (h1, h2) = (assume (numeral vq zero_), assume (numeral vr zero_))
             fun is_zero hu h = by_numeral [hu] h (eq (element hu) n0) (fn (e, _) => e)
                   (fn (_, h2) => fn (_, e, _) => raa (eq (element hu) n0) (notE (at_points P.next_not_zero [h2]) (sym e)))
         in all_points [q, r] (impIs [concl h1, concl h2] (trans (is_zero hq h1) (sym (is_zero hr h2)))) end)
        (fn (hm, ih) =>
          let val m' = next (element hm)
              val (h1, h2) = (assume (numeral vq m'), assume (numeral vr m'))
              fun parts_of hu h goal use = by_numeral [hu, hm] h goal
                    (fn (_, e) => raa goal (notE (at_points P.next_not_zero [hm]) e))
                    (fn (h1, h2) => fn (e1, e2, k) => use h1 e1 (move (numeral (element h1)) (sym (impE (at_points P.next_injective [hm, h2]) e2)) k))
              val th = parts_of hq h1 (eq vq vr) (fn hq' => fn e1 => fn k1 => parts_of hr h2 (eq vq vr) (fn hr' => fn e2 => fn k2 =>
                    let val e = impEs (at_points ih [hq', hr']) [k1, k2] in trans e1 (trans (move (fn w => eq (next_point (element hq')) (next_point w)) e (refl (next_point (element hq')))) (sym e2)) end))
          in all_points [q, r] (impIs [concl h1, concl h2] th) end)
    fun same_numeral hs k1 k2 = case (concl k1, concl k2) of
        (Node (_, _, [_, Node (_, _, [_, q, x])]), Node (_, _, [_, Node (_, _, [_, r, _])])) => impEs (at_points numeral_is_unique (List.map (point hs) [x, q, r])) [k1, k2]
      | _ => raise MKTDS "same_numeral"

    (* a numeral is a tree and a term, and no variable occurs in it *)
    fun closed_facts q = conjs [tree q, judgement ("says_term", [q]), all_in w' points (imp (tree (Var w')) (judgement ("says_absent", [Var w', q])))]
    val hw = point_of (Var w')
    val tw = assume (tree (Var w'))
    fun closed_by q (t1, t2, a) = andIs [t1, t2, allInI w' points (impI (concl tw) a)]
    val numeral_facts =
      number_induction (A.forall y_ (oimp (code_numeral xy xn) (sy "code_and" [code_truth (number "says_tree" [xy]), sy "code_and" [code_truth (number "says_term" [xy]),
            A.forall u_ (oimp (code_truth (number "says_tree" [xu])) (code_truth (number "says_absent" [xu, xy])))]])))
        (fn m => all_in q points (imp (numeral vq m) (closed_facts vq)))
        (let val h = assume (numeral vq zero_)
             val th0 = closed_by n0 (true_tree [] [] n0, true_term [] [] n0, true_absent [hw] [tw] (Var w') n0)
             val th = by_numeral [hq] h (closed_facts vq) (fn (e, _) => move closed_facts (sym e) th0)
                        (fn (_, h2) => fn (_, e, _) => raa (closed_facts vq) (notE (at_points P.next_not_zero [h2]) (sym e)))
         in all_points [q] (impI (concl h) th) end)
        (fn (hm, ih) =>
          let val h = assume (numeral vq (next (element hm)))
              val th = by_numeral [hq, hm] h (closed_facts vq) (fn (_, e) => raa (closed_facts vq) (notE (at_points P.next_not_zero [hm]) e))
                (fn (h1, h2) => fn (e1, e2, k) =>
                  let val q1 = element h1
                      val k = move (numeral q1) (sym (impE (at_points P.next_injective [hm, h2]) e2)) k
                      val [t1, t2, a] = parts 3 (impE (at_points ih [h1]) k)
                      val a = impE (allInE a hw) tw
                      val u = next_point q1
                  in move closed_facts (sym e1) (closed_by u (true_tree [h1] [t1] u, true_term [h1] [t1, t2] u, true_absent [hw, h1] [tw, t1, a] (Var w') u)) end)
          in all_points [q] (impI (concl h) th) end)
    (* a numeral as MKTDSExtensionRulesProvable puts it for a variable *)
    fun numeral_term hs k : quoted = case concl k of
        Node (_, _, [_, Node (_, _, [_, q, x])]) =>
          let val hq = point hs q val [t1, t2, a] = parts 3 (impE (at_points numeral_facts [point hs x, hq]) k)
          in {point = hq, is_tree = t1, is_term = t2, absent = a, quotes = t1} end
      | _ => raise MKTDS "numeral_term"

    (* ---- theorems of PA by completeness, and their instances ---- *)
    (* |- PA proves c, where prove gets what c says about points *)
    fun by_points c prove =
      let val hc = R.over [] c
          val i = R.reading env0 c
          val q = right_side i
      in (hc, shown (proved_by_completeness hc (impE (iffE2 i) (renamed_to q (prove q))))) end
    (* |- the point of c is provable in h, written with the symbols of c *)
    fun provable_theorem (hc, th) =
      let val tc = allInE M.codes_are_trees (R.plain_is_code hc)
      in move provable_point (point_of_tree_term [] (element hc)) (impE (allInE theorem_is_provable tc) th) end
    fun at_numerals hs th ks =
      let fun go _ [] th = th | go before_ (k :: ks) th = go (before_ @ [k]) ks (instantiated hs k (fn x => List.map (opaque_quoted x) before_) th) in go [] ks th end

    (* ---- sums ---- *)
    fun p_eq s t = symbol "pa_eq" [s, t]
    fun p_sum s t = symbol "pa_plus" [s, t]
    fun p_product s t = symbol "pa_times" [s, t]
    fun p_not a = symbol "code_neg" [a]
    val [z1, z2, z3, z4] = List.map (fn i => V ("z" ^ Int.toString i)) [1, 2, 3, 4]
    fun walk n q prove = (* q = all x1 ... xn in points. p: prove gets the points and p *)
      let fun go 0 hs q = prove (List.rev hs) q
            | go i hs (Node (_, [_], [_, q0])) = raise MKTDS "walk"
            | go _ _ _ = raise MKTDS "walk"
          fun step 0 hs q = prove (List.rev hs) q
            | step i hs (Node (_, [x], [_, p])) = let val z = fresh () in allInI z points (step (i - 1) (point_of (Var z) :: hs) (put [] (Var z) x p)) end
            | step _ _ _ = raise MKTDS "walk"
      in step n [] q end
    fun given_premises p f = let fun go hs (Node ("Imp", _, [p, q])) = impI p (go (assume p :: hs) q) | go hs q = f (List.rev hs) q in go [] p end
    fun ring_goal hs eqs q = case q of Node (_, _, [s, t]) => combine hs (List.map (fn e => (one_, e)) eqs) (s, t) | _ => raise MKTDS "ring_goal"
    fun equation_theorem ys c = provable_theorem (by_points (code_all_ ys c) (fn q => walk (length ys) q (fn hs => fn p => given_premises p (fn eqs => fn q => ring_goal hs eqs q))))
    val (plus, times, succ, equal, zero) = (A.plus, A.times, A.succ, A.equal, A.pa_zero)
    val sum_with_zero = equation_theorem [w_] (equal (plus xw zero) xw)
    val sum_with_next = equation_theorem [w_, t_, u_] (oimp (equal (plus xw xt) xu) (equal (plus xw (succ xt)) (succ xu)))
    val product_with_zero = equation_theorem [w_] (equal (times xw zero) zero)
    val product_with_next = equation_theorem [w_, t_, u_, y_] (oimp (equal (times xw xt) xu) (oimp (equal (plus xu xw) xy) (equal (times xw (succ xt)) xy)))
    fun three_numerals f m g = alls_in [x, q, r, s] (imps [numeral vq vx, numeral vr m, numeral vs (g vx m)] (provable_point (p_eq (f vq vr) vs)))
    fun code_three f g = code_all_ [y_, u_, w_, t_] (oimp (code_numeral xu xy) (oimp (code_numeral xw xn) (oimp (code_numeral xt (g xy xn))
          (Pr.provable (number "pa_eq" [number f [xu, xw], xt])))))
    val _ = List.map (fn f => C.tree_code (fn u => u) (sy f [va, vb])) ["pa_eq", "pa_plus", "pa_times"]
    val _ = C.tree_code (fn u => u) (oneg va)
    val hs3 = [hx, hq, hr, hs_]
    fun next_parts hs h goal use =      (* h: |- (r, S m) is a numeral: use gets r', |- r = S(r') and |- (r', m) is a numeral *)
      by_numeral hs h goal (fn (_, e) => case concl e of Node (_, _, [Node (_, _, [_, m]), _]) => raa goal (notE (at_points P.next_not_zero [point hs m]) e) | _ => raise MKTDS "next_parts")
        (fn (h1, h2) => fn (e1, e2, k) => case concl e2 of Node (_, _, [Node (_, _, [_, m]), _]) =>
             use h1 e1 (move (numeral (element h1)) (sym (impE (at_points P.next_injective [point hs m, h2]) e2)) k) | _ => raise MKTDS "next_parts")
    fun is_zero_numeral hs h = (* |- r = the numeral 0, from |- (r, 0) is a numeral *)
      same_numeral hs h zero_is_numeral
    fun three_induction (f, code_f) g base step =
      number_induction (code_three code_f (case code_f of "pa_plus" => plus | _ => times)) (fn m => three_numerals f m g)
        (let val hs = List.map assume [numeral vq vx, numeral vr zero_, numeral vs (g vx zero_)]
             val e = is_zero_numeral hs3 (List.nth (hs, 1))
             val th = move (fn w => provable_point (p_eq (f vq w) vs)) (sym e) (base hs)
         in all_points [x, q, r, s] (impIs (List.map concl hs) th) end)
        (fn (hm, ih) =>
          let val m = element hm
              val hs = List.map assume [numeral vq vx, numeral vr (next m), numeral vs (g vx (next m))]
              val goal = provable_point (p_eq (f vq vr) vs)
              val th = next_parts (hm :: hs3) (List.nth (hs, 1)) goal (fn h1 => fn e1 => fn k1 =>
                    move (fn w => provable_point (p_eq (f vq w) vs)) (sym e1) (step (hm, ih) hs (h1, k1)))
          in all_points [x, q, r, s] (impIs (List.map concl hs) th) end)
    val sums_are_provable = three_induction (p_sum, "pa_plus") sum
      (fn [k1, _, k3] =>
         let val e = same_numeral hs3 k1 (move (numeral vs) (allInE P.sum_zero hx) k3)
         in move (fn w => provable_point (p_eq (p_sum vq n0) w)) e (at_numerals hs3 sum_with_zero [numeral_term hs3 k1]) end | _ => raise MKTDS "sums")
      (fn (hm, ih) => fn [k1, _, k3] => (fn (h1, k2) =>
         let val m = element hm val hs = hm :: h1 :: hs3
         in next_parts (point hs (sum vx m) :: hs) (move (numeral vs) (at_points P.sum_next [hx, hm]) k3) (provable_point (p_eq (p_sum vq (next_point (element h1))) vs)) (fn h4 => fn e4 => fn k4 =>
              let val hs = h4 :: hs
                  val th = impEs (at_points ih [hx, hq, h1, h4]) [k1, k2, k4]
                  val law = at_numerals hs sum_with_next (List.map (numeral_term (point hs (sum vx m) :: hs)) [k1, k2, k4])
              in move (fn w => provable_point (p_eq (p_sum vq (next_point (element h1))) w)) (sym e4) (detached hs law [th]) end) end) | _ => raise MKTDS "sums")
    val products_are_provable = three_induction (p_product, "pa_times") product
      (fn [k1, _, k3] =>
         let val e = same_numeral hs3 zero_is_numeral (move (numeral vs) (allInE P.product_zero hx) k3)
         in move (fn w => provable_point (p_eq (p_product vq n0) w)) e (at_numerals hs3 product_with_zero [numeral_term hs3 k1]) end | _ => raise MKTDS "products")
      (fn (hm, ih) => fn [k1, _, k3] => (fn (h1, k2) =>
         let val m = element hm val hs = hm :: h1 :: hs3
             val w = product vx m val hw = point hs w
         in members (at_points numerals_exist [hw], fn (h4, k4) =>
              let val hs = h4 :: hw :: hs
                  val th = impEs (at_points ih [hx, hq, h1, h4]) [k1, k2, k4]
                  val k3 = move (numeral vs) (at_points P.product_next [hx, hm]) k3
                  val th2 = impEs (at_points sums_are_provable [hx, hw, h4, hq, hs_]) [k4, k1, k3]
                  val law = at_numerals hs product_with_next (List.map (numeral_term (point hs (sum w vx) :: hs)) [k1, k2, k4, k3])
              in detached hs law [th, th2] end) end) | _ => raise MKTDS "products")

    (* ---- different numbers ---- *)
    fun different_theorem ys c prove = provable_theorem (by_points (code_all_ ys c) (fn q => walk (length ys) q prove))
    fun not_ p f = case p of Node ("Not", _, [e]) => notI e (f (assume e)) | _ => raise MKTDS "not_"
    val zero_is_no_next = different_theorem [w_] (oneg (equal zero (succ xw))) (fn [h] => (fn p => not_ p (fn e => notE (at_points P.next_not_zero [h]) (sym e))) | _ => raise MKTDS "")
    val next_is_no_zero = different_theorem [w_] (oneg (equal (succ xw) zero)) (fn [h] => (fn p => not_ p (fn e => notE (at_points P.next_not_zero [h]) e)) | _ => raise MKTDS "")
    val nexts_are_different = different_theorem [w_, t_] (oimp (oneg (equal xw xt)) (oneg (equal (succ xw) (succ xt))))
      (fn [h1, h2] => (fn p => given_premises p (fn [no] => (fn p => not_ p (fn e => notE no (impE (at_points P.next_injective [h1, h2]) e))) | _ => raise MKTDS "")) | _ => raise MKTDS "")
    val hs2 = [hx, hq, hr]
    val differences_are_provable =         (* all y x q r. (q, x) and (r, y) are numerals, not x = y: PA proves not q = r *)
      let
        fun goal_ (q, r) = provable_point (p_not (p_eq q r))
        fun own m = alls_in [x, q, r] (imps [numeral vq vx, numeral vr m, neg (eq vx m)] (goal_ (vq, vr)))
        fun at_ m use = let val hs = List.map assume [numeral vq vx, numeral vr m, neg (eq vx m)]
                        in all_points [x, q, r] (impIs (List.map concl hs) (use hs)) end
        val c = code_all_ [y_, u_, w_] (oimp (code_numeral xu xy) (oimp (code_numeral xw xn) (oimp (oneg (equal xy xn)) (Pr.provable (number "code_neg" [number "pa_eq" [xu, xw]])))))
      in number_induction c own
           (at_ zero_ (fn [k1, k2, no] =>
              let val e2 = is_zero_numeral hs2 k2 val goal = goal_ (vq, vr)
              in by_numeral hs2 k1 goal (fn (_, e) => raa goal (notE no e)) (fn (h1, h2) => fn (e1, _, k) =>
                   move (fn w => goal_ (vq, w)) (sym e2) (move (fn w => goal_ (w, n0)) (sym e1) (at_numerals (h1 :: h2 :: hs2) next_is_no_zero [numeral_term [h1, h2] k]))) end | _ => raise MKTDS ""))
           (fn (hm, ih) => at_ (next (element hm)) (fn [k1, k2, no] =>
              let val m = element hm val goal = goal_ (vq, vr) val hs = hm :: hs2
              in next_parts hs k2 goal (fn hr' => fn e2 => fn k2 => move (fn w => goal_ (vq, w)) (sym e2)
                   (by_numeral hs k1 (goal_ (vq, next_point (element hr')))
                      (fn (e1, _) => move (fn w => goal_ (w, next_point (element hr'))) (sym e1) (at_numerals (hr' :: hs) zero_is_no_next [numeral_term (hr' :: hs) k2]))
                      (fn (h1, h2) => fn (e1, e, k) =>
                        let val hs = h1 :: h2 :: hr' :: hs
                            val same = assume (eq (element h2) m)
                            val no' = notI (concl same) (notE no (trans e (move (fn w => eq (next (element h2)) (next w)) same (refl (next (element h2))))))
                            val th = impEs (at_points ih [h2, h1, hr']) [k, k2, no']
                            val law = at_numerals hs nexts_are_different (List.map (numeral_term hs) [k, k2])
                        in move (fn w => goal_ (w, next_point (element hr'))) (sym e1) (detached hs law [th]) end))) end | _ => raise MKTDS "")) end
  end
end;
