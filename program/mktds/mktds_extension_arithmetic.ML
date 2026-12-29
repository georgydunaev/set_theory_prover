(* program/mktds/mktds_extension_arithmetic.ML: arithmetic of the points of a complete extension. Load after mktds_extension_truth.ML.
   Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_complete_extensions.ML.dev.md.

   The points with 0, next, sum and product are an ordered semiring. ring proves equations of polynomials. *)
structure MKTDSExtensionArithmetic =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes
    structure A = MKTDSArithmetic
    structure F = MKTDSArithmeticFormulas
    structure P = MKTDSExtensionPoints
    structure R = MKTDSExtensionTruth
    val [k, l, m, n, p, q] = List.map V ["k", "l", "m", "n", "p", "q"]
    val [vk, vl, vm, vn, vp, vq] = List.map Var [k, l, m, n, p, q]
    val (vh, t) = (Var (V "h"), V "t")
    val vt = Var t
    val element = A.element
    val points = P.points
    val (n_, a_, b_, c_, d_) = (F.n_, F.a_, F.b_, F.c_, F.d_)
    val [xn, xa, xb, xc, xd] = List.map A.variable [n_, a_, b_, c_, d_]
    fun move f e th = let val z = fresh () in impE (replace z (f (Var z)) e) th end
    fun cong f e = case concl e of Node (_, _, [s, _]) => move (fn u => eq (f s) (f u)) e (refl (f s)) | _ => raise MKTDS "cong"
    fun members (th, k) = obtain th (fn (_, h) => k (andE1 h, andE2 h))
    val law = MKTDSArithmeticLaws.renamed
    fun lhs th = case concl th of Node (_, _, [s, _]) => s | _ => raise MKTDS "lhs"
    fun rhs th = case concl th of Node (_, _, [_, t]) => t | _ => raise MKTDS "rhs"
  in
    val (zero_, next, sum, product, zero_point) = (P.zero_, P.next, P.sum, P.product, P.zero_point)
    val one_ = next zero_
    (* ---- terms for points: |- u in points, from hs for the parts without a known symbol ---- *)
    val point_laws = List.map (fn (f, th) => (f, law th)) [("point_next", P.next_point), ("point_sum", P.sum_point), ("point_product", P.product_point), ("point_pair", R.points_of_pairs)]
    fun point hs u =
      case List.find (fn h => element h = u) hs of
        SOME h => h
      | NONE => (case u of
          Node ("point_zero", _, _) => zero_point
        | Node (f, _, _ :: us) => (case List.find (fn (g, _) => g = f) point_laws of
              SOME (_, th) => List.foldl (fn (u, th) => allInE th (point hs u)) th us | NONE => raise MKTDS ("point: " ^ f))
        | Var x => assume (mem u points)
        | _ => raise MKTDS "point")
    fun at_points th hs = List.foldl (fn (h, th) => allInE th h) (law th) hs
    val [ha, hb, hc, hm, hn] = List.map (fn v => assume (mem v points)) [va, vb, vc, vm, vn]
    val in_env = R.environment_of
    fun all_points xs th = List.foldr (fn (x, th) => allInI x points th) th xs

    (* ---- the laws of + and * ---- *)
    val (e_plus, e_times) = (A.plus, A.times)
    val zero_sum =                                                                (* 0 + n = n *)
      R.induction (in_env []) (n_, A.equal (e_plus A.pa_zero xn) xn) (allInE P.sum_zero zero_point)
        (fn (hm, ih) => trans (at_points P.sum_next [zero_point, hm]) (cong next ih))
    val next_sum = all_points [a] (                                             (* S(a) + n = S(a + n) *)
      R.induction (in_env [(a_, ha)]) (n_, A.equal (e_plus (A.succ xa) xn) (A.succ (e_plus xa xn)))
        (trans (allInE P.sum_zero (allInE P.next_point ha)) (sym (cong next (allInE P.sum_zero ha))))
        (fn (hm, ih) => trans (at_points P.sum_next [allInE P.next_point ha, hm]) (trans (cong next ih) (sym (cong next (at_points P.sum_next [ha, hm]))))))
    val sum_commutes = all_points [a] (                                             (* a + n = n + a *)
      R.induction (in_env [(a_, ha)]) (n_, A.equal (e_plus xa xn) (e_plus xn xa))
        (trans (allInE P.sum_zero ha) (sym (allInE zero_sum ha)))
        (fn (hm, ih) => trans (at_points P.sum_next [ha, hm]) (trans (cong next ih) (sym (at_points next_sum [hm, ha])))))
    val sum_associates = all_points [a, b] (                                 (* (a + b) + n = a + (b + n) *)
      R.induction (in_env [(a_, ha), (b_, hb)]) (n_, A.equal (e_plus (e_plus xa xb) xn) (e_plus xa (e_plus xb xn)))
        (trans (allInE P.sum_zero (point [] (sum va vb))) (sym (cong (sum va) (allInE P.sum_zero hb))))
        (fn (hm, ih) => trans (at_points P.sum_next [point [] (sum va vb), hm]) (trans (cong next ih)
             (sym (trans (cong (sum va) (at_points P.sum_next [hb, hm])) (at_points P.sum_next [ha, point [hm] (sum vb (element hm))]))))))
    val zero_product =                                                                 (* 0 * n = 0 *)
      R.induction (in_env []) (n_, A.equal (e_times A.pa_zero xn) A.pa_zero) (allInE P.product_zero zero_point)
        (fn (hm, ih) => trans (at_points P.product_next [zero_point, hm]) (trans (allInE P.sum_zero (point [hm] (product zero_ (element hm)))) ih))
    val swap_sums = all_points [a, b, c]                                         (* a + (b + c) = b + (a + c) *)
      (trans (sym (at_points sum_associates [ha, hb, hc])) (trans (cong (fn w => sum w vc) (at_points sum_commutes [ha, hb])) (at_points sum_associates [hb, ha, hc])))
    val next_product = all_points [a] (                                             (* S(a) * n = a * n + n *)
      R.induction (in_env [(a_, ha)]) (n_, A.equal (e_times (A.succ xa) xn) (e_plus (e_times xa xn) xn))
        (trans (allInE P.product_zero (point [] (next va))) (sym (trans (allInE P.sum_zero (point [] (product va zero_))) (allInE P.product_zero ha))))
        (fn (hm, ih) =>
          let val m' = element hm
              val am = product va m'
              val pt = point [hm]
              val e1 = trans (at_points P.product_next [pt (next va), hm]) (cong (fn w => sum w (next va)) ih)         (* (a*m + m) + S(a) *)
              val e2 = trans (at_points P.sum_next [pt (sum am m'), ha]) (cong next (at_points sum_associates [pt am, hm, ha]))
              val e3 = cong (fn w => next (sum am w)) (at_points sum_commutes [hm, ha])
              val f1 = trans (cong (fn w => sum w (next m')) (at_points P.product_next [ha, hm])) (at_points P.sum_next [pt (sum am va), hm])
              val f2 = cong next (at_points sum_associates [pt am, ha, hm])
          in trans (trans e1 (trans e2 e3)) (sym (trans f1 f2)) end))
    val product_commutes = all_points [a] (                                       (* a * n = n * a *)
      R.induction (in_env [(a_, ha)]) (n_, A.equal (e_times xa xn) (e_times xn xa))
        (trans (allInE P.product_zero ha) (sym (allInE zero_product ha)))
        (fn (hm, ih) => trans (at_points P.product_next [ha, hm]) (trans (cong (fn w => sum w va) ih) (sym (at_points next_product [hm, ha])))))
    val distributes = all_points [a, b] (                                (* a * (b + n) = a * b + a * n *)
      R.induction (in_env [(a_, ha), (b_, hb)]) (n_, A.equal (e_times xa (e_plus xb xn)) (e_plus (e_times xa xb) (e_times xa xn)))
        (trans (cong (product va) (allInE P.sum_zero hb)) (sym (trans (cong (sum (product va vb)) (allInE P.product_zero ha)) (allInE P.sum_zero (point [] (product va vb))))))
        (fn (hm, ih) =>
          let val m' = element hm
              val pt = point [hm]
              val e = trans (cong (product va) (at_points P.sum_next [hb, hm])) (trans (at_points P.product_next [ha, pt (sum vb m')]) (cong (fn w => sum w va) ih))
          in trans e (trans (at_points sum_associates [pt (product va vb), pt (product va m'), ha]) (sym (cong (sum (product va vb)) (at_points P.product_next [ha, hm])))) end))
    val distributes_left = all_points [a, b, c]                                     (* (a + b) * c = a * c + b * c *)
      (trans (at_points product_commutes [point [] (sum va vb), hc]) (trans (at_points distributes [hc, ha, hb])
        (trans (cong (fn w => sum w (product vc vb)) (at_points product_commutes [hc, ha])) (cong (sum (product va vc)) (at_points product_commutes [hc, hb])))))
    val product_associates = all_points [a, b] (                                (* (a * b) * n = a * (b * n) *)
      R.induction (in_env [(a_, ha), (b_, hb)]) (n_, A.equal (e_times (e_times xa xb) xn) (e_times xa (e_times xb xn)))
        (trans (allInE P.product_zero (point [] (product va vb))) (sym (trans (cong (product va) (allInE P.product_zero hb)) (allInE P.product_zero ha))))
        (fn (hm, ih) =>
          let val m' = element hm
              val pt = point [hm]
          in trans (at_points P.product_next [pt (product va vb), hm]) (trans (cong (fn w => sum w (product va vb)) ih)
               (sym (trans (cong (product va) (at_points P.product_next [hb, hm])) (at_points distributes [ha, pt (product vb m'), hb])))) end))
    val swap_products = all_points [a, b, c]                                    (* a * (b * c) = b * (a * c) *)
      (trans (sym (at_points product_associates [ha, hb, hc])) (trans (cong (fn w => product w vc) (at_points product_commutes [ha, hb])) (at_points product_associates [hb, ha, hc])))
    val zero_or_next = let val g = conj in                              (* n = 0 or n = S(k) for a point k *)
      R.induction (in_env []) (n_, sy "code_or" [A.equal xn A.pa_zero, R.exists d_ (A.equal xn (A.succ xd))])
        (orI1 (ex_in (R.number 1) points (eq zero_ (next (Var (R.number 1))))) (refl zero_))
        (fn (hm, _) => let val x = R.number 1 val g = eq (next (element hm)) (next (Var x))
           in orI2 (eq (next (element hm)) zero_) (exInI x g hm (refl (next (element hm)))) end) end
    val sums_cancel = all_points [a, b] (                                      (* a + n = b + n --> a = b *)
      R.induction (in_env [(a_, ha), (b_, hb)]) (n_, oimp (A.equal (e_plus xa xn) (e_plus xb xn)) (A.equal xa xb))
        (impI (eq (sum va zero_) (sum vb zero_)) (trans (sym (allInE P.sum_zero ha)) (trans (assume (eq (sum va zero_) (sum vb zero_))) (allInE P.sum_zero hb))))
        (fn (hm, ih) =>
          let val m' = element hm
              val e = eq (sum va (next m')) (sum vb (next m'))
              val e' = trans (sym (at_points P.sum_next [ha, hm])) (trans (assume e) (at_points P.sum_next [hb, hm]))
          in impI e (impE ih (impE (at_points P.next_injective [point [hm] (sum va m'), point [hm] (sum vb m')]) e')) end))

    (* ---- a procedure for equations of polynomials ----
       A polynomial is a list of monomials, a monomial a list of atoms (their places in the list atoms), both sorted. *)
    val product_one = all_points [a]                                                        (* 1 * a = a *)
      (trans (at_points next_product [zero_point, ha]) (trans (cong (fn w => sum w va) (allInE zero_product ha)) (allInE zero_sum ha)))
    fun atoms_of u found = case u of
        Node ("point_zero", _, _) => found | Node ("point_next", _, [_, a]) => atoms_of a found
      | Node ("point_sum", _, [_, a, b]) => atoms_of b (atoms_of a found) | Node ("point_product", _, [_, a, b]) => atoms_of b (atoms_of a found)
      | _ => if List.exists (fn v => v = u) found then found else found @ [u]
    fun normal hs atoms u =
      let
        fun atom i = List.nth (atoms, i)
        fun mono xs = List.foldr (fn (i, e) => product (atom i) e) one_ xs
        fun poly ms = List.foldr (fn (m, e) => sum (mono m) e) zero_ ms
        val known = List.map (fn u => point hs u) atoms
        val pt = point known
        fun use th us = at_points th (List.map pt us)
        fun compare ([], []) = EQUAL | compare ([], _) = LESS | compare (_, []) = GREATER
          | compare (i :: xs : int list, j :: ys) = if i < j then LESS else if i > j then GREATER else compare (xs, ys)
        (* mono m + poly ms *)
        fun add_one m [] = ([m], refl (sum (mono m) zero_))
          | add_one m (m1 :: ms) =
              if compare (m, m1) <> GREATER then (m :: m1 :: ms, refl (sum (mono m) (poly (m1 :: ms))))
              else let val (ms', e) = add_one m ms
                   in (m1 :: ms', trans (use swap_sums [mono m, mono m1, poly ms]) (cong (sum (mono m1)) e)) end
        fun add [] q = (q, use zero_sum [poly q])
          | add (m :: r) q =
              let val (r1, e1) = add r q val (r2, e2) = add_one m r1
              in (r2, trans (use sum_associates [mono m, poly r, poly q]) (trans (cong (sum (mono m)) e1) e2)) end
        fun times_atom i [] = ([i], refl (product (atom i) one_))
          | times_atom i (j :: xs) =
              if i <= j then (i :: j :: xs, refl (product (atom i) (mono (j :: xs))))
              else let val (xs', e) = times_atom i xs
                   in (j :: xs', trans (use swap_products [atom i, atom j, mono xs]) (cong (product (atom j)) e)) end
        fun times_mono [] q = (q, use product_one [mono q])
          | times_mono (i :: r) q =
              let val (r1, e1) = times_mono r q val (r2, e2) = times_atom i r1
              in (r2, trans (use product_associates [atom i, mono r, mono q]) (trans (cong (product (atom i)) e1) e2)) end
        fun times_poly m [] = ([], use P.product_zero [mono m])
          | times_poly m (m1 :: r) =
              let val (m2, e1) = times_mono m m1 val (r1, e2) = times_poly m r val (r2, e3) = add_one m2 r1
              in (r2, trans (use distributes [mono m, mono m1, poly r])
                    (trans (cong (fn w => sum w (product (mono m) (poly r))) e1) (trans (cong (sum (mono m2)) e2) e3))) end
        fun multiply [] q = ([], use zero_product [poly q])
          | multiply (m :: r) q =
              let val (q1, e1) = times_poly m q val (r1, e2) = multiply r q val (r2, e3) = add q1 r1
              in (r2, trans (use distributes_left [mono m, poly r, poly q])
                    (trans (cong (fn w => sum w (product (poly r) (poly q))) e1) (trans (cong (sum (poly q1)) e2) e3))) end
        fun go u = case u of
            Node ("point_zero", _, _) => ([], refl zero_)
          | Node ("point_next", _, [_, a]) =>              (* S(a) = 1 + a *)
              let val (p, e) = go a val (p', e') = add_one [] p
                  val first = trans (use next_sum [zero_, poly p]) (cong next (use zero_sum [poly p]))
              in (p', trans (cong next e) (trans (sym first) e')) end
          | Node ("point_sum", _, [_, a, b]) =>
              let val ((p, e1), (q, e2)) = (go a, go b) val (r, e) = add p q
              in (r, trans (cong (fn w => sum w b) e1) (trans (cong (sum (poly p)) e2) e)) end
          | Node ("point_product", _, [_, a, b]) =>
              let val ((p, e1), (q, e2)) = (go a, go b) val (r, e) = multiply p q
              in (r, trans (cong (fn w => product w b) e1) (trans (cong (product (poly p)) e2) e)) end
          | _ =>
              let fun place i (v :: vs) = if v = u then i else place (i + 1) vs | place _ [] = raise MKTDS "normal"
                  val i = place 0 atoms
                  (* u = u * 1 + 0 *)
                  val one = trans (use product_commutes [u, one_]) (use product_one [u])
              in ([[i]], sym (trans (use P.sum_zero [product u one_]) one)) end
      in go u end
    (* |- u = v for polynomials that are equal; hs: |- the atoms are points (for variables this is assumed) *)
    fun ring hs u v =
      let val atoms = atoms_of v (atoms_of u [])
          val ((p, e1), (q, e2)) = (normal hs atoms u, normal hs atoms v)
      in if p = q then trans e1 (sym e2) else raise MKTDS "ring: different polynomials" end
    (* |- u = v from |- si = ti, if u + c1 * t1 + ... = v + c1 * s1 + ... as polynomials; eqs: the pairs (ci, |- si = ti) *)
    fun combine hs eqs (u, v) =
      let
        fun all_ f = List.foldr (fn (p, e) => sum (f p) e) zero_ eqs
        val (left, right) = (all_ (fn (c, th) => product c (lhs th)), all_ (fn (c, th) => product c (rhs th)))
        fun same [] = refl zero_
          | same ((c, th) :: more) =
              let val rest = same more
              in trans (cong (fn w => sum (product c w) (lhs rest)) th) (cong (sum (product c (rhs th))) rest) end
        val e = trans (ring hs (sum u right) (sum v left)) (cong (sum v) (same eqs))                    (* u + right = v + right *)
      in impE (at_points sums_cancel [point hs u, point hs v, point hs right]) e end
    (* Bot from |- S(u) = 0 *)
    fun next_is_not_zero hu e = notE (at_points P.next_not_zero [hu]) e
    (* from |- s = t, where s = t + S(u) as polynomials, or c times both: goal *)
    fun absurd goal hs eqs u = raa goal (next_is_not_zero (point hs u) (combine hs eqs (next u, zero_)))

    (* ---- order ---- *)
    val x1 = R.number 1
    fun at_most m n = R.at_most m n
    fun less m n = at_most (next m) n
    (* |- m at most n from |- k in points and |- m + k = n; and back *)
    fun most_intro (m, n) hk e = let val z = fresh () in close_def_with [z] (at_most m n) (exInI z (eq (sum m (Var z)) n) hk e) end
    fun with_most h use = members (open_def_with [fresh ()] h, use)                         (* use gets |- k in points and |- m + k = n *)
    fun with_cases hm use_zero use_next =                                     (* goal by m = 0, or m = S(k) *)
      orE2 (allInE zero_or_next hm) (use_zero (assume (eq (element hm) zero_)))
        (let val th = allInE zero_or_next hm val g = case concl th of Node (_, _, [_, g]) => g | _ => raise MKTDS "with_cases" in members (assume g, use_next) end)
    val order_is_total =                                                             (* m at most n, or n less than m *)
      let
        fun code_most u v = R.exists d_ (A.equal (e_plus u xd) v)
        fun back (m, n) h = members (h, fn (hk, e) => most_intro (m, n) hk e)
        val th = R.induction (in_env [(a_, ha)]) (n_, sy "code_or" [code_most xn xa, code_most (A.succ xa) xn])
          (orI1 (ex_in x1 points (eq (sum (next va) (Var x1)) zero_)) (exInI x1 (eq (sum zero_ (Var x1)) va) ha (allInE zero_sum ha)))
          (fn (hm, ih) =>
            let
              val m' = element hm
              val (p1, p2) = case concl ih of Node (_, _, [p, q]) => (p, q) | _ => raise MKTDS "order"
              val (q1, q2) = (ex_in x1 points (eq (sum (next m') (Var x1)) va), ex_in x1 points (eq (sum (next va) (Var x1)) (next m')))
              fun put_ q hk e = let val body = case q of Node (_, _, [_, b]) => b | _ => raise MKTDS "order" in exInI x1 body hk e end
              val case1 = members (assume p1, fn (hk, e) => with_cases hk
                (fn z => orI2 q1 (put_ q2 zero_point (combine [hm, hk, ha] [(one_, z), (one_, sym e)] (sum (next va) zero_, next m'))))
                (fn (hj, z) => orI1 q2 (put_ q1 hj (combine [hm, hk, hj, ha] [(one_, e), (one_, sym z)] (sum (next m') (element hj), va)))))
              val case2 = members (assume p2, fn (hk, e) => orI2 q1 (put_ q2 (point [hk] (next (element hk)))
                (combine [hm, hk, ha] [(one_, e)] (sum (next va) (next (element hk)), next m'))))
            in orE2 ih case1 case2 end)
        val at_m = allInE th hm
        val goal = disj (at_most vm va) (less va vm)
      in all_points [m, a] (orE2 at_m (orI1 (less va vm) (back (vm, va) (assume (case concl at_m of Node (_, _, [p, _]) => p | _ => raise MKTDS "order"))))
           (orI2 (at_most vm va) (back (next va, vm) (assume (case concl at_m of Node (_, _, [_, p]) => p | _ => raise MKTDS "order"))))) end
    fun by_order (h1, h2) case1 case2 =
      let val th = at_points order_is_total [h1, h2]
          val (p, q) = case concl th of Node (_, _, [p, q]) => (p, q) | _ => raise MKTDS "by_order"
      in orE2 th (case1 (assume p)) (case2 (assume q)) end
    (* goal by m < n, m = n or n < m *)
    fun by_three (h1, h2) f_less f_same f_more =
      by_order (h1, h2) (fn h => with_most h (fn (hk, e) => with_cases hk
          (fn z => f_same (combine [h1, h2, hk] [(one_, e), (one_, sym z)] (element h1, element h2)))
          (fn (hj, z) => f_less (most_intro (next (element h1), element h2) hj (combine [h1, h2, hk, hj] [(one_, e), (one_, sym z)] (sum (next (element h1)) (element hj), element h2))))))
        f_more

    (* ---- pairs ---- *)
    fun pair_equation hs (m, n) =          (* |- pair(m, n) = its polynomial *)
      unfold [] (R.point_pair m n)
    val pairs_are_larger =                       (* m + n < m' + n' refutes pair(m, n) = pair(m', n') *)
      let
        val hs = [ha, hb, hc, hm]
        val e = assume (eq (R.point_pair va vb) (R.point_pair vc vm))
        val less_ = assume (less (sum va vb) (sum vc vm))
        val e1 = trans (sym (pair_equation hs (va, vb))) (trans e (pair_equation hs (vc, vm)))
      in all_points [a, b, c, m] (impIs [concl less_, concl e] (with_most less_ (fn (hk, e2) =>
           let
             (* with s = a + b and t = s + S(k): t * t + c = s * s + a, and t * t = s * s + 2 s S(k) + S(k) * S(k) *)
             val (s, t, j) = (sum va vb, sum vc vm, next (element hk))
             val two = next one_
             val rest = sum (product two (product s (element hk))) (sum (sum va (product two vb)) (sum (product (element hk) (element hk)) (sum (product two (element hk)) vc)))
           in absurd (bot ()) (hk :: hs) [(one_, sym e1), (sum s (sum j t), e2)] rest end))) end
    val pair_is_injective =
      let
        val hs = [ha, hb, hc, hm]
        val e = assume (eq (R.point_pair va vb) (R.point_pair vc vm))
        val e1 = trans (sym (pair_equation hs (va, vb))) (trans e (pair_equation hs (vc, vm)))
        val goal = conj (eq va vc) (eq vb vm)
        val (h1, h2) = (point hs (sum va vb), point hs (sum vc vm))
        val th = by_three (h1, h2) (fn h => raa goal (impEs (at_points pairs_are_larger hs) [h, e]))
          (fn e2 => let val e3 = combine hs [(one_, e1), (sum (sum va vb) (sum vc vm), sym e2)] (va, vc)
                    in andI2 e3 (combine hs [(one_, e2), (one_, sym e3)] (vb, vm)) end)
          (fn h => raa goal (impEs (at_points pairs_are_larger [hc, hm, ha, hb]) [h, sym e]))
      in all_points [a, b, c, m] (impI (concl e) th) end
    val pair_is_not_small =                                                   (* pair(a, b) is not 0 and not 1 *)
      let val (e0, e1) = (assume (eq (R.point_pair va vb) zero_), assume (eq (R.point_pair va vb) one_))
          val s = sum va vb
          val inside = sum (product s s) va
          fun plain e = trans (sym (pair_equation [] (va, vb))) e
      in all_points [a, b] (andI2 (notI (concl e0) (absurd (bot ()) [ha, hb] [(one_, plain e0)] (next inside)))
           (notI (concl e1) (absurd (bot ()) [ha, hb] [(one_, plain e1)] inside))) end
    val parts_are_less =                                                       (* a < pair(a, b) and b < pair(a, b) *)
      let val s = sum va vb
          val e = sym (pair_equation [] (va, vb))
          val v = R.point_pair va vb
          val opened_ = rhs (pair_equation [] (va, vb))
          val hs = [ha, hb]
          val first = most_intro (next va, v) (point [] (next (product s s))) (trans (ring hs (sum (next va) (next (product s s))) opened_) e)
          (* b < S(S(s * s + a)): with b = 0 at once, else b at most b * b *)
          val second = with_cases hb
            (fn z => let val k' = next (sum (product s s) va)
                     in most_intro (next vb, v) (point [] k') (trans (combine hs [(one_, z)] (sum (next vb) k', opened_)) e) end)
            (fn (hj, z) =>
              let val j = element hj
                  val hs = hj :: hs
                  (* s * s = a * a + 2 a b + b * b, b * b = b * j + b *)
                  val k' = next (sum (sum (product va va) (product (next one_) (product va vb))) (sum (product vb j) va))
              in most_intro (next vb, v) (point hs k') (trans (combine hs [(vb, sym z)] (sum (next vb) k', opened_)) e) end)
      in all_points [a, b] (andI2 first second) end

    (* ---- formulas for "at most", "divides" and "if and only if", with readings of their own ---- *)
    val () = define_form ("dividesIn", ["h", "q", "a"], ex_in k points (eq (product vq vk) va))
    fun divides q a = sy "dividesIn" [vh, q, a]
    val () = List.app define_term
      [("code_at_most", ["s", "t"], R.exists d_ (A.equal (e_plus vs xd) vt)), ("code_divides", ["s", "t"], R.exists d_ (A.equal (e_times vs xd) vt)),
       ("code_iff", ["a", "b"], sy "code_and" [oimp va vb, oimp vb va])]
    val () = constructors := !constructors @ ["code_at_most", "code_divides", "code_iff"]
    val (code_most, code_divides, code_iff) = (fn t => fn u => sy "code_at_most" [t, u], fn t => fn u => sy "code_divides" [t, u], fn a => fn b => sy "code_iff" [a, b])
    fun code_less t u = code_most (A.succ t) u
    (* the reading of the definition of c, and what then is said for short: name_ gets the reading, and gives |- reading <-> short *)
    fun named_atom f name_ = (f, fn env : R.environment => fn us =>
      let val c = sy f us
          val e = unfold (body_variables c) c
          val th = R.reading env (definiens e)
          val whole = move (fn w => iff (R.holds w (R.assignment_name (#hs env))) (rhs th)) (sym e) th
      in F.iff_trans whole (name_ env (rhs th)) end)
    fun value_at env u = R.value_name (R.value env u)
    fun by_form p_of f = named_atom f (fn env => fn q =>
      let val x = R.number (#depth env + 1)
          val p = p_of q
      in iffI (fold [x] p) (unfold [x] p) end)
    val () = R.atoms := [by_form (fn Node (_, _, [_, Node (_, _, [Node (_, _, [_, m, _]), n])]) => at_most m n | _ => raise MKTDS "code_at_most") "code_at_most",
                         by_form (fn Node (_, _, [_, Node (_, _, [Node (_, _, [_, m, _]), n])]) => divides m n | _ => raise MKTDS "code_divides") "code_divides",
                         named_atom "code_iff" (fn _ => fn q => case q of
                            Node (_, _, [Node (_, _, [p, p']), _]) => iffI (impI q (iffI (andE1 (assume q)) (andE2 (assume q)))) (impI (iff p p') (andI2 (iffE1 (assume (iff p p'))) (iffE2 (assume (iff p p')))))
                          | _ => raise MKTDS "code_iff")] @ !R.atoms

    (* ---- division ---- *)
    fun divides_intro (q, a) hk e = let val z = fresh () in close_def_with [z] (divides q a) (exInI z (eq (product q (Var z)) a) hk e) end
    fun with_quotient h use = members (open_def_with [fresh ()] h, use)                   (* use gets |- k in points and |- q * k = a *)
    val hq = assume (mem vq points)
    val product_is_not_zero = all_points [a, b]                                         (* a, b not 0: a * b is not 0 *)
      (let val e = eq (product va vb) zero_
       in impIs [neg (eq va zero_), neg (eq vb zero_)] (notI e
            (with_cases ha (fn z => notE (assume (neg (eq va zero_))) z) (fn (hj, z) => with_cases hb (fn z => notE (assume (neg (eq vb zero_))) z)
              (fn (hi, z') => let val (j, i) = (element hj, element hi)
                 in absurd (bot ()) [hi, hj, ha, hb] [(one_, assume e), (next i, sym z), (va, sym z')] (sum (product j i) (sum i j)) end)))) end)
    val difference_is_divided = all_points [q, a, b, c]                                 (* q * b = q * c + a: q divides a *)
      (let
         val e = assume (eq (product vq vb) (sum (product vq vc) va))
         val hs = [ha, hb, hc, hq]
       in impI (concl e) (by_order (hc, hb)
            (fn h => with_most h (fn (hz, e2) => divides_intro (vq, va) hz (combine (hz :: hs) [(one_, e), (vq, e2)] (product vq (element hz), va))))
            (fn h => with_most h (fn (hz, e2) =>                                          (* S(b) + z = c, so a = 0 *)
               let val z = element hz
                   val hs = hz :: hs
                   val a_zero = with_cases ha (fn e => e) (fn (hj, e3) =>
                     absurd (eq va zero_) (hj :: hs) [(one_, sym e), (vq, e2), (one_, sym e3)] (sum (sum (element hj) vq) (product vq z)))
               in divides_intro (vq, va) zero_point (trans (allInE P.product_zero hq) (sym a_zero)) end))) end)
    fun modulus m b = next (product (next m) b)
    fun member_of m (a, b) = divides (modulus m b) a
    val coprime = all_points [m, a, b, c]                    (* c divides b: if modulus(m, b) divides a * (c * b), it divides a *)
      (let
         val hs = [ha, hb, hc, hm]
         val (d1, d2) = (assume (divides vc vb), assume (member_of vm (product va (product vc vb), vb)))
         val qm = modulus vm vb
       in impIs [concl d1, concl d2] (with_quotient d1 (fn (ht, e1) => with_quotient d2 (fn (hx, e2) =>
            let val (t', x') = (element ht, element hx)
                val hs = ht :: hx :: hs
                val s2 = product (next vm) (next vm)
                val z = product s2 (product t' x')
                val two = next one_
                (* q * (z + 2 a) = q * (a * q) + a, where q * z = a * (S(m) * b) * (S(m) * b) *)
                val (u, v) = (sum z (product two va), product va qm)
                val e = combine hs [(product s2 t', e2), (product (product s2 va) vb, e1)] (product qm u, sum (product qm v) va)
            in impE (at_points difference_is_divided [point hs qm, ha, point hs u, point hs v]) e end))) end)
    val common_multiple = R.induction (in_env []) (n_, R.exists F.v0 (sy "code_and" [oneg (A.equal (A.variable F.v0) A.pa_zero),
          A.forall F.v1 (oimp (code_most (A.variable F.v1) xn) (oimp (oneg (A.equal (A.variable F.v1) A.pa_zero)) (code_divides (A.variable F.v1) (A.variable F.v0))))]))
      (let val x2 = R.number 2
           fun body n b = conj (neg (eq b zero_)) (all_in x2 points (imp (at_most (Var x2) n) (imp (neg (eq (Var x2) zero_)) (divides (Var x2) b))))
           val h2 = assume (mem (Var x2) points)
           val small = assume (at_most (Var x2) zero_)
           val no = assume (neg (eq (Var x2) zero_))
           val none = with_most small (fn (hk, e) => with_cases h2 (fn z => raa (divides (Var x2) one_) (notE no z))
                        (fn (hj, z) => absurd (divides (Var x2) one_) [hj, hk, h2] [(one_, e), (one_, sym z)] (sum (element hj) (element hk))))
       in exInI x1 (body zero_ (Var x1)) (point [] one_) (andI2 (at_points P.next_not_zero [zero_point]) (allInI x2 points (impIs [concl small, concl no] none))) end)
      (fn (hm, ih) =>
        let
          val x2 = R.number 2
          val m' = element hm
          fun body n b = conj (neg (eq b zero_)) (all_in x2 points (imp (at_most (Var x2) n) (imp (neg (eq (Var x2) zero_)) (divides (Var x2) b))))
          val h2 = assume (mem (Var x2) points)
          val small = assume (at_most (Var x2) (next m'))
          val no = assume (neg (eq (Var x2) zero_))
        in members (ih, fn (hb, th) =>
             let
               val b' = element hb
               val b2 = product b' (next m')
               val hs = [hb, hm, h2]
               val th2 = with_most small (fn (hk, e) => with_cases hk
                 (fn z => divides_intro (Var x2, b2) hb (combine (hk :: hs) [(b', e), (b', sym z)] (product (Var x2) b', b2)))
                 (fn (hj, z) => with_quotient (impEs (allInE (andE2 th) h2)
                    [most_intro (Var x2, m') hj (combine (hj :: hk :: hs) [(one_, e), (one_, sym z)] (sum (Var x2) (element hj), m')), no]) (fn (hx, e2) =>
                      divides_intro (Var x2, b2) (point (hx :: hs) (product (element hx) (next m'))) (combine (hx :: hs) [(next m', e2)]
                        (product (Var x2) (product (element hx) (next m')), b2)))))
               val nz = impEs (at_points product_is_not_zero [hb, point hs (next m')]) [andE1 th, at_points P.next_not_zero [hm]]
             in exInI x1 (body (next m') (Var x1)) (point hs b2) (andI2 nz (allInI x2 points (impIs [concl small, concl no] th2))) end) end)

    (* ---- finite sets of points ----
       a and b name the set of the points m whose modulus divides a. *)
    val x2 = R.number 2
    fun is_multiple c b = conj (neg (eq b zero_)) (all_in x2 points (imp (at_most (Var x2) c) (imp (neg (eq (Var x2) zero_)) (divides (Var x2) b))))
    val factors_are_apart =          (* m and k different, up to c; b a multiple of the points up to c: if m is in the set of a * modulus(k, b), it is in that of a *)
      let
        val hk = assume (mem vk points)
        val hs = [ha, hb, hc, hm, hk]
        val given_ = [is_multiple vc vb, at_most vm vc, at_most vk vc, neg (eq vm vk), member_of vm (product va (modulus vk vb), vb)]
        val [multiple, m_small, k_small, no, d] = List.map assume given_
        val (q, r) = (modulus vm vb, modulus vk vb)
        fun point_ hs u = point (hs @ [ha, hb, hc, hm, hk]) u
        (* larger = smaller + S(j) and at most c *)
        fun finish (hj, hi, e, small) use =
          let val d = next (element hj)
              val hs' = hj :: hi :: hs
              val d_small = with_most small (fn (hl, e2) => most_intro (d, vc) (point_ [hl, hi] (sum (element hl) (element hi)))
                              (combine (hl :: hs') [(one_, e2), (one_, e)] (sum d (sum (element hl) (element hi)), vc)))
              val part = impEs (allInE (andE2 multiple) (point_ [hj] d)) [d_small, at_points P.next_not_zero [hj]]
              val rest = product va (product d vb)
              val inside = use (hj, d, rest)
          in impEs (at_points coprime [hm, ha, hb, point_ [hj] d]) [part, inside] end
        val th = with_quotient d (fn (hx, e1) =>
          let val x' = element hx in
            by_three (hm, hk)
              (fn h => with_most h (fn (hj, e) => finish (hj, hm, combine (hj :: hs) [(one_, e)] (sum (next (element hj)) vm, vk), k_small) (fn (hj, d, rest) =>
                 impE (at_points difference_is_divided [point_ [] q, point_ [hj] rest, hx, ha])
                   (combine (hx :: hj :: hs) [(one_, e1), (product va vb, sym e)] (product q x', sum (product q va) rest)))))
              (fn e => raa (member_of vm (va, vb)) (notE no e))
              (fn h => with_most h (fn (hj, e) => finish (hj, hk, combine (hj :: hs) [(one_, e)] (sum (next (element hj)) vk, vm), m_small) (fn (hj, d, rest) =>
                 impE (at_points difference_is_divided [point_ [] q, point_ [hj] rest, ha, hx])
                   (combine (hx :: hj :: hs) [(one_, sym e1), (product va vb, sym e)] (product q va, sum (product q x') rest))))) end)
      in all_points [m, k, a, b, c] (impIs given_ th) end
    (* sets with one more point: up to c as before, and S(c) in the set exactly if e = 0 *)
    fun extended_set (a, b, c, e) m = disj (conj (at_most m c) (member_of m (a, b))) (conj (eq m (next c)) (eq e zero_))
    fun names_extension (a, b, c, e) (a', b') = all_in x2 points (imp (at_most (Var x2) (next c)) (iff (member_of (Var x2) (a', b')) (extended_set (a, b, c, e) (Var x2))))
    val not_less_itself = all_points [m] (let val h = assume (less vm vm)
      in notI (concl h) (with_most h (fn (hk, e) => absurd (bot ()) [hk, hm] [(one_, e)] (element hk))) end)
    (* m < S(n), m not n: m < n; and m < n gives m < S(n) *)
    val less_next = all_points [m, n] (
      let val (h, no, h') = (assume (less vm (next vn)), assume (neg (eq vm vn)), assume (less vm vn))
      in andI2 (impIs [concl h, concl no] (with_most h (fn (hk, e) => with_cases hk
             (fn z => raa (less vm vn) (notE no (combine [hk, hm, hn] [(one_, e), (one_, sym z)] (vm, vn))))
             (fn (hj, z) => most_intro (next vm, vn) hj (combine [hj, hk, hm, hn] [(one_, e), (one_, sym z)] (sum (next vm) (element hj), vn))))))
           (impI (concl h') (with_most h' (fn (hk, e) => most_intro (next vm, next vn) (point [hk] (next (element hk)))
             (combine [hk, hm, hn] [(one_, e)] (sum (next vm) (next (element hk)), next vn))))) end)
    fun code_modulus m b = A.succ (e_times (A.succ m) b)
    fun code_member m (a, b) = code_divides (code_modulus m b) a
    val sets_can_be_extended =
      let
        val he = assume (mem (Var (V "e")) points)
        val e = element he
        val hu = assume (mem vu points)                    (* the new b *)
        val [xv0, xv1, xq, xu] = List.map A.variable [F.v0, F.v1, F.q_, F.u_]
        val rule = sy "code_or" [sy "code_and" [code_most xv1 xc, code_member xv1 (xa, xb)], sy "code_and" [A.equal xv1 (A.succ xc), A.equal xq A.pa_zero]]
        val claim = R.exists F.v0 (A.forall F.v1 (oimp (code_most xv1 (A.succ xc)) (code_iff (code_member xv1 (xv0, xu)) (sy "code_and" [code_less xv1 xn, rule]))))
        val multiple = assume (is_multiple (next vc) vu)
        val h2 = assume (mem (Var x2) points)
        val v2 = Var x2
        val phi = extended_set (va, vb, vc, e)
        fun inner n a' = all_in x2 points (imp (at_most v2 (next vc)) (iff (member_of v2 (a', vu)) (conj (less v2 n) (phi v2))))
        val small = assume (at_most v2 (next vc))
        val base =
          let val h = assume (member_of v2 (one_, vu))
              val s = product (next v2) vu
              val none = with_quotient h (fn (hx, e1) => with_cases hx
                (fn z => absurd (bot ()) [h2, hu, hx] [(one_, sym e1), (modulus v2 vu, z)] zero_)
                (fn (hj, z) => with_cases hu (fn z => notE (andE1 multiple) z) (fn (hi, z') =>
                  let val (j, i) = (element hj, element hi)
                      (* S(x2 + ...) * S(j) = 1 *)
                      val s' = product (next v2) i
                  in absurd (bot ()) [hi, hj, h2, hu, hx] [(one_, e1), (modulus v2 vu, sym z), (product (next v2) (next j), sym z')]
                       (sum (sum j j) (sum (sum (product s' j) s') (sum (product v2 j) v2))) end)))
              val less_ = assume (less v2 zero_)
              val no_less = with_most less_ (fn (hk, e1) => absurd (bot ()) [hk, h2] [(one_, e1)] (sum v2 (element hk)))
              val p = member_of v2 (one_, vu) val q = conj (less v2 zero_) (phi v2)
          in exInI x1 (inner zero_ (Var x1)) (point [] one_) (allInI x2 points (impI (concl small)
               (by [notI p none, notI (less v2 zero_) no_less] (iff p q)))) end
        fun step (hm, ih) = members (ih, fn (ha', th) =>
          let
            val (m', a') = (element hm, element ha')
            val at_2 = impE (allInE th h2) small
            val yes = conj (phi m') (at_most m' (next vc))
            val now = less v2 (next m')
            val shift = at_points less_next [h2, hm]                      (* x2 < S(m) and not x2 = m: x2 < m; and back *)
            val rhs_ = conj now (phi v2)
            fun result ha2 body = exInI x1 (inner (next m') (Var x1)) ha2 (allInI x2 points (impI (concl small) body))
            val same = eq v2 m'
            fun split yes no = orE2 (by [] (disj same (neg same))) (yes (assume same)) (no (assume (neg same)))
            fun at_same e p th = move p (sym e) th                                          (* p(x2) from p(m) *)
            val with_m =
              let
                val yes = assume yes
                val r = modulus m' vu
                val a2 = product a' r
                val h_a2 = point [ha', hm] a2
                val p = member_of v2 (a2, vu)
                val same_ = fn e => at_same e (fn w => iff (member_of w (a2, vu)) (conj (less w (next m')) (phi w)))
                    (let val here = divides_intro (r, a2) ha' (ring [ha', hm, hu] (product r a') a2)
                         val less_ = most_intro (next m', next m') zero_point (allInE P.sum_zero (point [hm] (next m')))
                     in by [here, less_, andE1 yes] (iff (member_of m' (a2, vu)) (conj (less m' (next m')) (phi m'))) end)
                val other = fn no =>
                  let val out = impI p (impEs (at_points factors_are_apart [h2, hm, ha', hu, point [] (next vc)]) [multiple, small, andE2 yes, no, assume p])
                      val into = impI (member_of v2 (a', vu)) (with_quotient (assume (member_of v2 (a', vu))) (fn (hx, e1) =>
                        divides_intro (modulus v2 vu, a2) (point [hx, hm] (product (element hx) r)) (combine [hx, hm, ha', h2, hu] [(r, e1)] (product (modulus v2 vu) (product (element hx) r), a2))))
                  in by [out, into, at_2, no, andE1 shift, andE2 shift] (iff p rhs_) end
              in result h_a2 (split same_ other) end
            val without =
              let
                val no_yes = assume (neg yes)
                val p = member_of v2 (a', vu)
                val same_ = fn e =>
                  let val e' = e
                      val not_less = notI (less v2 m') (notE (at_points not_less_itself [hm]) (move (fn w => less w m') e (assume (less v2 m'))))
                      val not_phi = by [move (fn w => neg (conj (phi w) (at_most w (next vc)))) (sym e) no_yes, small] (neg (phi v2))
                  in by [at_2, not_less, not_phi] (iff p rhs_) end
                val other = fn no => by [at_2, no, andE1 shift, andE2 shift] (iff p rhs_)
              in result ha' (split same_ other) end
          in orE2 (by [] (disj yes (neg yes))) with_m without end)
        val th = R.induction (in_env [(a_, ha), (b_, hb), (c_, hc), (F.q_, he), (F.u_, hu)]) (n_, claim) base step
        val y1 = V "y1"
        val some = ex_in x1 points (ex_in y1 points (names_extension (va, vb, vc, e) (Var x1, Var y1)))
        val all_ = members (allInE common_multiple (point [] (next vc)), fn (hu', multiple') =>
          let val last = next (next vc)
              val th = impE (allInE (allInI u points (impI (concl multiple) (allInE th (point [] last)))) hu') multiple'
          in members (th, fn (ha', th) =>
               let val u' = element hu'
                   val at_2 = impE (allInE th h2) small
                   val less_ = with_most small (fn (hk, e1) => most_intro (next v2, last) hk (combine [hk, h2, hc] [(one_, e1)] (sum (next v2) (element hk), last)))
                   val body = by [at_2, less_] (iff (member_of v2 (element ha', u')) (phi v2))
                   val goal2 = names_extension (va, vb, vc, e) (element ha', Var y1)
               in exInI x1 (ex_in y1 points (names_extension (va, vb, vc, e) (Var x1, Var y1))) ha' (exInI y1 goal2 hu' (allInI x2 points (impI (concl small) body))) end) end)
      in all_points [a, b, c, V "e"] all_ end

    (* ---- formulas that differ in the names of bound variables, and in parts that leaf proves equivalent: |- p <-> q ---- *)
    fun cut h th = impE (impI (concl h) th) h
    fun iff_same p = iffI (impI p (assume p)) (impI p (assume p))
    fun congruence leaf p q =
      if p = q then iff_same p else case (p, q) of
        (Node ("And", _, [a, b]), Node ("And", _, [c, d])) => F.iff_and (congruence leaf a c, congruence leaf b d)
      | (Node ("Or", _, [a, b]), Node ("Or", _, [c, d])) => F.iff_or (congruence leaf a c, congruence leaf b d)
      | (Node ("Imp", _, [a, b]), Node ("Imp", _, [c, d])) => R.iff_imp (congruence leaf a c, congruence leaf b d)
      | (Node ("Not", _, [a]), Node ("Not", _, [b])) => F.iff_not (congruence leaf a b)
      | (Node ("Iff", _, [a, b]), Node ("Iff", _, [c, d])) => by [congruence leaf a c, congruence leaf b d] (iff p q)
      | (Node ("AllIn", [x], [t, a]), Node ("AllIn", [y], [_, b])) =>
          let val w = fresh ()
              val hw = assume (mem (Var w) t)
              val i = congruence leaf (put [] (Var w) x a) (put [] (Var w) y b)
              val all_ = allI w (impI (concl hw) i)
              fun way (p, y, f) = impI p (let val hy = assume (mem (Var y) t) in allInI y t (impE (f (impE (allE (Var y) all_) hy)) (allInE (assume p) hy)) end)
          in iffI (way (p, y, iffE1)) (way (q, x, iffE2)) end
      | (Node ("ExIn", [x], [t, a]), Node ("ExIn", [y], [_, b])) =>
          let val out = impI p (members (assume p, fn (hw, h) =>
                    let val w = element hw in exInI y b hw (impE (iffE1 (cut hw (congruence leaf (put [] w x a) (put [] w y b)))) h) end))
              val back = impI q (members (assume q, fn (hw, h) =>
                    let val w = element hw in exInI x a hw (impE (iffE2 (cut hw (congruence leaf (put [] w x a) (put [] w y b)))) h) end))
          in iffI out back end
      | _ => leaf p q
    fun other_names p q = congruence (fn _ => fn _ => raise MKTDS "other_names: different formulas") p q
    fun renamed_to q th = impE (iffE1 (other_names (concl th) q)) th

    (* ---- induction from all smaller points, and the least point ----
       for a formula c with the variable y, and without w_: prove gets |- m in points and |- all k. k < m --> says k, and gives |- says m *)
    val w_ = F.w_
    fun strong_induction env (y, c) prove =
      let
        val claim = A.forall y (oimp (code_less (A.variable y) (A.variable w_)) c)
        val hk = assume (mem (Var (fresh ())) points)
        val k' = element hk
        fun p hm = R.says env y c hm
        fun below n = let val z = fresh () val hz = assume (mem (Var z) points) in (z, all_in z points (imp (less (Var z) n) (p hz))) end
        fun plain n th = renamed_to (#2 (below n)) th
        fun folded n prove_ =          (* prove_ |- k in points, |- k < n: |- says k *)
          let val hz = assume (mem (Var (fresh ())) points) val z = case element hz of Var z => z | _ => raise MKTDS "strong_induction"
              val h = assume (less (Var z) n)
              val th = allInI z points (impI (concl h) (prove_ hz h))
          in fn target => renamed_to target th end
        fun at hn = R.says env w_ claim hn
        val base = folded zero_ (fn hz => fn h => with_most h (fn (hj, e) => absurd (p hz) [hz, hj] [(one_, e)] (sum (element hz) (element hj)))) (at zero_point)
        fun step (hm, ih) =
          let val m' = element hm
              val at_m = prove (hm, plain m' ih)
          in folded (next m') (fn hz => fn h =>
               orE2 (by [] (disj (eq (element hz) m') (neg (eq (element hz) m'))))
                 (let val e = assume (eq (element hz) m')
                      val z = fresh ()                           (* says m for m = z *)
                      val general = p (assume (mem (Var z) points))
                  in impE (replace z general (sym e)) at_m end)
                 (let val no = assume (neg (eq (element hz) m'))
                  in impE (allInE (plain m' ih) hz) (impEs (andE1 (at_points less_next [hz, hm])) [h, no]) end)) (at (allInE P.next_point hm)) end
        val th = R.induction env (w_, claim) base step
        val hm = assume (mem vm points)
        val self = most_intro (next vm, next vm) zero_point (allInE P.sum_zero (point [] (next vm)))
      in allInI m points (impE (allInE (plain (next vm) (allInE th (allInE P.next_point hm))) hm) self) end
    (* goal, from |- says n and |- n in points: use gets |- m in points, |- says m and |- all k. k < m --> not (says k) *)
    fun with_least env (y, c) goal (hn, h) use =
      let
        val no = assume (neg goal)
        val none = strong_induction env (y, oneg c) (fn (hm, ih) =>
          let val yes = R.says env y c hm
          in notI yes (notE no (use (hm, assume yes, ih))) end)
      in raa_not goal (notE (allInE none hn) h) end
  end
end;
