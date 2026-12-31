(* program/mktds/mktds_extension_sets.ML: finite sets of numbers in a complete extension. Untrusted: every theorem is a value of
   MKTDSPedestal.thm. Choices: mktds_partial_truth.ML.dev.md.

   a and b name the set of the points m whose modulus S(S(m) * b) divides a (Goedel). sets_by env (y, c): for each point w some a and b name
   the set of the points x up to w for which the formula c holds with x for y. For b take a multiple of the numbers up to w. Then the moduli
   have no common factors, and a is the product of the moduli of the members. *)
use "mktds/mktds_extension_order.ML";
structure MKTDSExtensionSets =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure F = MKTDSArithmeticFormulas
    structure P = MKTDSExtensionPoints
    structure R = MKTDSExtensionTruth
    structure O = MKTDSExtensionOrder
    open MKTDSExtensionArithmetic
    val v = A.variable
    val two = next one_
    val h_one = point [] one_
    val (k, m, p, q, x) = (V "k", V "m", V "p'", V "q'", V "x'")
    val [vk, vm, vx] = List.map Var [k, m, x]
    val [ha, hb, hc, hk, hm, hx] = List.map point_of [va, vb, vc, vk, vm, vx]
    val [x1, x2] = List.map R.number [1, 2]
  in
    fun new_point () = point_of (Var (fresh ()))
    fun name_of h = case element h of Var x => x | _ => raise MKTDS "name_of: no variable"
    fun some_member goal h th = case goal of Node (_, [x], [_, p]) => exInI x p h th | _ => raise MKTDS "some_member"

    (* ---- the moduli of different numbers ---- *)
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
    (* b is not 0, and each number up to c but 0 divides it *)
    fun is_multiple c b = conj (neg (eq b zero_)) (all_in x2 points (imp (at_most (Var x2) c) (imp (neg (eq (Var x2) zero_)) (divides (Var x2) b))))
    val divides_product = all_points [m, a, b] (                              (* m divides a: it divides a * b *)
      let val h = assume (divides vm va)
      in impI (concl h) (with_quotient h (fn (hk, e) => let val rest = product (element hk) vb in
           divides_intro (vm, product va vb) (point [hk] rest) (combine [hk, hm, ha, hb] [(vb, e)] (product vm rest, product va vb)) end)) end)
    val common_multiple =                                    (* c! is a multiple: 1 for c = 0, and b * S(c) for S(c) if b is one for c *)
      let
        val [y0, y1] = List.map v [F.v0, F.v1]
        val claim = R.exists F.v0 (sy "code_and" [oneg (A.equal y0 A.pa_zero),
              A.forall F.v1 (oimp (code_most y1 (v F.n_)) (oimp (oneg (A.equal y1 A.pa_zero)) (code_divides y1 y0)))])
        val hz = point_of (Var x2)
        val no = assume (neg (eq (Var x2) zero_))
        fun give c hb not_zero prove =
          let val small = assume (at_most (Var x2) c)
          in some_member (ex_in x1 points (is_multiple c (Var x1))) hb (andI2 not_zero (allInI x2 points (impIs [concl small, concl no] (prove small)))) end
        val start = give zero_ h_one (at_points P.next_not_zero [zero_point])
          (fn small => raa (divides (Var x2) one_) (notE no (impE (iffE1 (at_points O.most_zero [hz])) small)))
        fun step (hc, ih) = members (ih, fn (hb, th) =>
          let val (sc, b) = (next (element hc), element hb)
              val h_sc = point [hc] sc
              val goal = divides (Var x2) (product b sc)
          in give sc (point [hb] (product b sc)) (impEs (at_points product_is_not_zero [hb, h_sc]) [andE1 th, at_points P.next_not_zero [hc]]) (fn small =>
               orE2 (impE (iffE1 (at_points O.most_next [hz, hc])) small)
                 (impE (at_points divides_product [hz, hb, h_sc]) (impEs (allInE (andE2 th) hz) [assume (at_most (Var x2) (element hc)), no]))
                 (move (fn w => divides w (product b sc)) (sym (assume (eq (Var x2) sc))) (divides_intro (sc, product b sc) hb (ring [hb, hc] (product sc b) (product b sc))))) end)
      in R.induction (in_env []) (F.n_, claim) start step end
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
    val product_has_one_more =          (* k and m up to c: m is in the set of a * modulus(k, b) if it is in that of a, or m = k *)
      let
        val given_ = [is_multiple vc vb, at_most vm vc, at_most vk vc]
        val a' = product va (modulus vk vb)
        val (new, old, same) = (member_of vm (a', vb), member_of vm (va, vb), eq vm vk)
        val out = impIs [neg same, new] (impEs (at_points factors_are_apart [hm, hk, ha, hb, hc]) (List.map assume (given_ @ [neg same, new])))
        val back = at_points divides_product [point [] (modulus vm vb), ha, point [] (modulus vk vb)]
        val e = assume same
        val here = impI same (move (fn w => member_of w (a', vb)) (sym e) (divides_intro (modulus vk vb, a') ha (ring [ha, hb, hk] (product (modulus vk vb) va) a')))
      in all_points [m, k, a, b, c] (impIs given_ (by [out, back, here] (iff new (disj old same)))) end
    val one_names_nothing = all_points [m, b] (               (* b not 0: 1 and b name the empty set, because the modulus is greater than 1 *)
      let val no = assume (neg (eq vb zero_)) val d = assume (member_of vm (one_, vb))
      in impI (concl no) (notI (concl d) (with_quotient d (fn (hx, e) => with_cases hb (notE no) (fn (hi, z) => with_cases hx
           (fn z' => absurd (bot ()) [hm, hb, hx] [(one_, sym e), (modulus vm vb, z')] zero_)
           (fn (hj, z') => let val (i, j) = (element hi, element hj) val s = product (next vm) i in                      (* S(S(m) S(i)) * S(j) = 1 *)
              absurd (bot ()) [hm, hb, hx, hi, hj] [(one_, e), (modulus vm vb, sym z'), (product (next vm) (next j), sym z)]
                (sum (sum j j) (sum (sum (product s j) s) (sum (product vm j) vm))) end))))) end)
    val zero_is_out = impE (at_points one_names_nothing [zero_point, h_one]) (allInE P.next_not_zero zero_point)

    (* ---- the set of the points up to w that a formula describes ---- *)
    fun set_of_all says w (a, b) = all_in x points (imp (at_most vx w) (iff (member_of vx (a, b)) (says vx)))
    fun some_set says w = ex_in p points (ex_in q points (set_of_all says w (Var p, Var q)))
    (* c is without the names v0, v1, v2 and w_; |- all w in points. some_set says w. By induction on n: some a names, with this b, the set of the
       points less than n that c describes; n is added by the factor modulus(n, b). *)
    fun sets_by env (y, c) =
      let
        fun says u = put [] u x (R.says env y c hx)
        val (hw, hb, hn) = (new_point (), new_point (), new_point ())
        val (w, b) = (element hw, element hb)
        val [xa, xb, xn, xw] = List.map v [F.v0, F.v1, F.v2, F.w_]
        val claim = R.exists F.v0 (A.forall y (oimp (code_most (v y) xw) (code_iff (code_member (v y) (xa, xb)) (sy "code_and" [code_less (v y) xn, c]))))
        val multiple = assume (is_multiple w b)
        val small = assume (at_most vx w)
        fun below n a = all_in x points (imp (at_most vx w) (iff (member_of vx (a, b)) (conj (less vx n) (says vx))))
        fun some_below n = ex_in p points (below n (Var p))
        val env' = List.foldl (fn (p, env) => R.extended env p) env [(F.w_, hw), (F.v1, hb)]
        fun at hn th = renamed_to (R.says env' F.v2 claim hn) th
        fun give n ha th = some_member (some_below n) ha (allInI x points (impI (concl small) th))
        val none = impE (at_points one_names_nothing [hx, hb]) (andE1 multiple)
        val start = give zero_ h_one (by [none, at_points O.not_less_zero [hx]] (iff (member_of vx (one_, b)) (conj (less vx zero_) (says vx))))
        fun step (hn, ih) = cut_members (renamed_to (some_below (element hn)) ih, fn (ha, th) =>
          let
            val (n, a) = (element hn, element ha)
            val old = impE (allInE th hx) small
            val up_to_n = at_points less_next [hx, hn]                                      (* x < S(n) <-> x < n or x = n *)
            val same = eq vx n
            (* what holds of n holds of x, if x = n *)
            fun at_n f = impI same (move (fn u => iff (f u) (f n)) (sym (assume same)) (iff_same (f n)))
            val not_twice = impI same (move (fn u => neg (less u n)) (sym (assume same)) (at_points not_less_itself [hn]))
            val new = conj (at_most n w) (says n)
            fun result ha' facts = let val a' = element ha' in
                  give (next n) ha' (by (facts @ [old, up_to_n, at_n says, at_n (fn u => at_most u w), not_twice, small]) (iff (member_of vx (a', b)) (conj (less vx (next n)) (says vx)))) end
          in two_cases new
               (fn h => result (point [ha, hn, hb] (product a (modulus n b)))
                          [h, impEs (at_points product_has_one_more [hx, hn, ha, hb, hw]) [multiple, small, andE1 h]])
               (fn no => result ha [no]) end)
        val h_next = point [hw] (next w)
        val th = R.induction env' (F.v2, claim) (at zero_point start) (fn (hn, ih) => at (point [hn] (next (element hn))) (step (hn, ih)))
        val th = cut_members (renamed_to (some_below (next w)) (allInE th h_next), fn (ha, th) =>
          let val a = element ha
              val less_ = impE (iffE2 (at_points O.next_most [hx, hw])) small
              val body = by [impE (allInE th hx) small, less_] (iff (member_of vx (a, b)) (says vx))
          in some_member (some_set says w) ha (some_member (ex_in q points (set_of_all says w (a, Var q))) hb (allInI x points (impI (concl small) body))) end)
      in allInI (name_of hw) points (cut_members (allInE common_multiple hw, fn (hb', multiple') =>
           impE (allInE (allInI (name_of hb) points (impI (concl multiple) th)) hb') (renamed_to (is_multiple w (element hb')) multiple'))) end
    fun with_set env (y, c) hw use = cut_members (allInE (sets_by env (y, c)) hw, fn (ha, th) => cut_members (th, fn (hb, th) => use (ha, hb, th)))
  end
end;
