(* program/mktds/mktds_inner_product_selector.ML: Example 2 of S. Artemov, arXiv:2403.12272, verified in Peano arithmetic: for all numbers x and y of
   polynomials exactly one number is selected, the least pair of the number z of a polynomial and a proof of the equation x * y = z. Untrusted: every theorem
   is a value of MKTDSPedestal.thm. Choices: mktds_inner_polynomials.ML.dev.md. *)
use "mktds/mktds_inner_products.ML";
structure MKTDSInnerProductSelector =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure F = MKTDSArithmeticFormulas
    structure K = MKTDSArithmeticBounds
    structure M = MKTDSArithmeticNumbers
    structure Pr = MKTDSProvability
    structure Q = MKTDSPolynomials
    structure R = MKTDSExtensionTruth
    open MKTDSExtensionArithmetic MKTDSExtensionTruths MKTDSExtensionRules MKTDSExtensionProofs MKTDSExtensionTrees MKTDSExtensionProvability
         MKTDSExtensionReflection MKTDSExtensionNumerals MKTDSExtensionNumeralSums MKTDSExtensionOpenFormulas MKTDSExtensionAssignments
         MKTDSOpenProvability MKTDSExtensionSets MKTDSInnerPolynomials
         MKTDSInnerPolynomialLaws MKTDSInnerPolynomialSums MKTDSInnerProducts
    val v = A.variable
    val (n_, y_, z_, x_, u_, t_, w_) = (F.n_, F.y_, F.z_, F.x_, F.u_, F.t_, F.w_)
    val [f, g, k] = List.map V ["f1", "g1", "k1"]
    val [vf, vg, vk] = List.map Var [f, g, k]
    fun code_product s t = times_in in_terms (s, t)
    fun wrong s = raise MKTDS ("inner product selector: " ^ s)
  in
    (* ---- PA proves for all polynomials y_ and z_: for the number of a polynomial u_ PA proves y_ * z_ = u_ ----
       [WHY] The names of the variables are none that the formula for "PA proves" binds. *)
    fun for_polynomials c = code_all_ [y_, z_] (oimp (code_polynomial (v y_)) (oimp (code_polynomial (v z_)) c))
    (* |- PA proves this for c, where prove gets the points, |- they are numbers of polynomials, and what is to be shown *)
    fun about_polynomials c prove = #2 (by_points (for_polynomials c) (fn q => walk 2 q (fn hs => fn p => given_premises p (fn hs' => fn goal =>
         prove (hs, hs', goal)))))
    val polynomial_products_in_arithmetic =
      about_polynomials (code_equals_polynomial (code_product (v y_) (v z_))) (fn (hs, hs', _) => impEs (at_points products_of_polynomials hs) hs')

    (* ---- the selector ----
       k is a product proof for f and g, if it is the pair of the number z of a polynomial and a proof of the equation f * g = z in PA *)
    val () = define_said ("code_product_proof", "isProductProofIn", ["f1", "g1", "k1"], some_ [t_, w_] (code_and_ [A.equal vk (F.pa_pair (v t_) (v w_)),
          code_polynomial (v t_), code_is_proof_of (v w_, number "pa_eq" [code_product vf vg, v t_])]))
    fun code_product_proof f g k = sy "code_product_proof" [f, g, k]
    val () = define_said ("code_selects_product", "selectsProductIn", ["f1", "g1", "k1"], sy "code_and" [code_product_proof vf vg vk,
          A.forall u_ (oimp (code_less (v u_) vk) (oneg (code_product_proof vf vg (v u_))))])
    fun code_selects f g k = sy "code_selects_product" [f, g, k]
    fun product_proof f g k = sy "isProductProofIn" [vh_, f, g, k]
    fun selects f g k = sy "selectsProductIn" [vh_, f, g, k]
    val exactly_one_selected = R.exists x_ (sy "code_and" [code_selects (v y_) (v z_) (v x_),
         A.forall n_ (oimp (code_selects (v y_) (v z_) (v n_)) (A.equal (v n_) (v x_)))])
    val product_selector_verified_in_arithmetic =
      about_polynomials exactly_one_selected (fn (hs, hs', goal) =>
        let
          val [hf, hg] = hs
          val (f, g) = (element hf, element hg)
          val env = R.environment_of [(y_, hf), (z_, hg)]
          val c = code_product_proof (v y_) (v z_) (v x_)
          val some = opened_fresh (impEs (at_points products_of_polynomials hs) hs')
        in with_points_ 1 some (fn hz => fn th => with_proof (andE2 th) (fn (hu, proof_) =>
             let
               val (z, u) = (element (hd hz), element hu)
               val all_ = hu :: hz @ hs
               val k = R.point_pair z u
               val first = let val p = product_proof f g k in folded_ p (intro_ (body_of p) [hd hz, hu] (fn q =>
                    renamed_to q (andIs [refl k, andE1 th, proof_]))) end
             in with_least env (x_, c) goal (point all_ k, renamed_to (R.says env x_ c (point all_ k)) first) (fn (hm, own, minimal) =>
                  let
                    val m = element hm
                    fun part i p = (case body_of p of Node (_, _, ps) => List.nth (ps, i) | _ => wrong "the selector")
                    val p = selects f g m
                    val selected = folded_ p (andI2 (renamed_to (part 0 p) own) (renamed_to (part 1 p) minimal))
                    val hn = new_point ()
                    val n = element hn
                    val other = assume (selects f g n)
                    val (o1, o2) = let val th = opened_fresh other in (andE1 th, andE2 th) end
                    val (s1, s2) = let val th = opened_fresh selected in (andE1 th, andE2 th) end
                    val same = by_three (hn, hm)
                          (fn h => raa (eq n m) (notE (impE (allInE s2 hn) h) o1))
                          (fn e => e)
                          (fn h => raa (eq n m) (notE (impE (allInE o2 hm) h) s1))
                  in intro_ goal [hm] (fn q => renamed_to q (andI2 selected (allInI (name_of hn) points (impI (concl other) same)))) end) end)) end)

    (* ---- the formula holds at the numbers of the polynomials ---- *)
    val numerals_are_trees = MKTDSTreePrograms.numerals_are_trees
    val m' = V "m1"
    fun some_numeral u = ex_in m' points (numeral (tree_point u) (Var m'))
    val numerals_have_points =          (* the point of a numeral is the numeral of a point *)
      E.numeral_induction (V "n1", some_numeral)
        (exInI m' (numeral (tree_point A.pa_zero) (Var m')) zero_point (move (fn w => numeral w zero_) (sym (point_of_tree_term [] A.pa_zero)) zero_is_numeral))
        (fn (ha, ih) => cut_members (ih, fn (hm, k) =>
          let val a = element ha val ta = allInE numerals_are_trees ha
              val e = point_of_tree_term [ta] (A.succ a)
              val m = next (element hm)
              val th = impE (at_points next_is_numeral [tree_point_in ta, hm]) k
          in exInI m' (numeral (tree_point (A.succ a)) (Var m')) (point [hm] m) (move (fn w => numeral w m) (sym e) th) end))
    val x_tree = M.tree [] Q.variable_
    val x_point = point_of_tree_term [] Q.variable_
    fun has_power w = conj (mem w M.trees) (power (tree_point w))
    (* |- p of the point of the tree u, from |- p of this written with the points of its parts *)
    fun at_tree ts u p th = move p (sym (point_of_tree_term (x_tree :: ts) u)) th
    val x_there = move (fn w => eq (tree_point Q.variable_) w) x_point (refl (tree_point Q.variable_))
    fun with_x p th = move p (sym x_there) th                                          (* X is the point of the tree x *)
    val powers_have_points = K.least_induction ("isPowersClosed", Q.powers) has_power
      [fn _ => andI2 x_tree (with_x power first_power),
       fn hs => let val h = valOf (#2 (hd hs)) val (t, p) = (andE1 h, andE2 h) val w = (case concl t of Node (_, _, [w, _]) => w | _ => wrong "powers")
                    val u = A.times w Q.variable_
                in andI2 (M.tree [t, x_tree] u) (at_tree [t] u power (move (fn w' =>
                     power (times_ (tree_point w, w'))) (sym x_there) (next_power [tree_point_in t] p))) end]
    val parts_have_points =             (* all w s. (w, s) in higher_parts: s is a tree, and (w, s) is a part *)
      let
        val (w, s) = (V "w1", V "s1")
        fun p w s = conj (mem s M.trees) (part_of (tree_point w) (tree_point s))
        val h = assume (mem (pair (Var w) (Var s)) Q.higher)
        fun power_at hw = let val th = allInE powers_have_points hw in (element hw, andE1 th, andE2 th) end
        fun with_numeral hb use = cut_members (allInE numerals_have_points hb, fn (hm, k) => use (element hb, allInE numerals_are_trees hb, k, hm))
        val th = Q.higher_induction (w, s, p (Var w) (Var s))
          [fn (_, _, [(hw, _), (ha, _)]) => with_numeral ha (fn (a, ta, k, hm) =>
                let val (w, tw, pw) = power_at hw val u = A.times a w
                in andI2 (M.tree [ta, tw] u) (at_tree [ta, tw] u (part_of (tree_point w)) (first_part (hm :: List.map tree_point_in [ta, tw]) pw k)) end)
             | _ => wrong "parts",
           fn (_, _, [(hw, _), (_, SOME ih), (hb, _)]) => with_numeral hb (fn (b, tb, k, hm) =>
                let val (w, tw, pw) = power_at hw val (ts, p') = (andE1 ih, andE2 ih)
                    val s = (case concl ts of Node (_, _, [s, _]) => s | _ => wrong "parts")
                    val w1 = A.times w Q.variable_
                    val e = trans (point_of_tree_term [tw, x_tree] w1) (cong (fn x' => times_ (tree_point w, x')) x_there)
                    val p' = move (fn w1 => part_of w1 (tree_point s)) e p'
                    val u = A.plus s (A.times b w)
                in andI2 (M.tree [ts, tb, tw] u) (at_tree [ts, tb, tw] u (part_of (tree_point w)) 
                     (next_part (hm :: List.map tree_point_in [ts, tb, tw]) pw p' k)) end)
             | _ => wrong "parts"] h
      in allSetI w (allSetI s (impI (concl h) th)) end
    (* p of f, for f in polynomials: numeral gets |- f is in numerals, sum_ gets |- (x, s) is in higher_parts and |- b is in numerals, with f = s + b *)
    fun for_all_polynomials p numeral_ sum_ =
      let
        val opened_ = unfold [fresh (), fresh (), fresh ()] Q.polynomials
        val (x, body) = (case definiens opened_ of Node ("Class", [x], [p]) => (x, p) | _ => wrong "polynomials")
        val th = impE (class_elim x body vf) (move (fn w => mem vf w) opened_ (assume (mem vf Q.polynomials)))
        val (c1, c2) = (case concl th of Node (_, _, [c1, c2]) => (c1, c2) | _ => wrong "polynomials")
      in allInI f Q.polynomials (orE2 th (numeral_ (assume c1))
           (members (assume c2, fn (hs, h) => members (h, fn (hb, h) => move p (sym (andE2 h)) (sum_ (hs, andE1 h, hb)))))) end
    val polynomials_are_trees =         (* [WHY] by itself, because it does not depend on the extension h *)
      for_all_polynomials (fn u => mem u M.trees) (fn ha => allInE numerals_are_trees ha)
        (fn (hs, h, hb) => MKTDSNumeralPrograms.term_tree (Q.inner_plus (andE1 (Q.at_pair Q.higher_facts [A.member_set hs, A.member_set x_tree] h),
             Q.inner_numeral hb)))
    val polynomials_have_points =       (* all f in polynomials. the point of f is the number of a polynomial *)
      let fun with_numeral hb use = cut_members (allInE numerals_have_points hb, fn (hm, k) => use (element hb, allInE numerals_are_trees hb, k, hm))
      in for_all_polynomials (polynomial o tree_point) (fn ha => with_numeral ha (fn (_, ta, k, hm) => numeral_polynomial [hm, tree_point_in ta] k))
           (fn (hs, h, hb) => with_numeral hb (fn (b, tb, k, hm) =>
              let val s = element hs
                  val both = impE (at_with [A.member_set hs, A.member_set x_tree] [Q.variable_, s] parts_have_points) h
                  val (ts, p') = (andE1 both, move (fn w => part_of w (tree_point s)) x_there (andE2 both))
              in at_tree [ts, tb] (A.plus s b) polynomial (sum_polynomial (hm :: List.map tree_point_in [ts, tb]) p' k) end)) end
    val polynomials_recognised_in_arithmetic =       (* all f in polynomials. PA proves that the quotation of f is the number of a polynomial *)
      let val hf = assume (mem vf Q.polynomials)
          val tf = allInE polynomials_are_trees hf
          val hr = hd R.closed_variables
          val r = element hr
          val e = point_of_quotation (r, tf)
          val (_, th) = by_points (code_polynomial r) (fn q => renamed_to q (move polynomial (sym e) (allInE polynomials_have_points hf)))
      in allInI f Q.polynomials (at_quotations (for_closed [hr] (impI (own (r, vf)) th)) [tf]) end
  end
end;
