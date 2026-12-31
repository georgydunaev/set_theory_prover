(* program/mktds/mktds_extension_order.ML: numbers of pairs compared in a complete extension. Untrusted: every theorem is a value of
   MKTDSPedestal.thm. Choices: mktds_complete_extensions.ML.dev.md.

   A part is less than the whole, and a pair grows with its parts. less_by finds such a proof for two given points, as MKTDSTreeOrder.below does
   for two trees. *)
use "mktds/mktds_extension_arithmetic.ML";
structure MKTDSExtensionOrder =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure P = MKTDSExtensionPoints
    structure R = MKTDSExtensionTruth
    open MKTDSExtensionArithmetic
    val [m, n, p, q, i, j] = List.map V ["m", "n", "p", "q", "i", "j"]
    val [vm, vn, vp, vq, vi, vj] = List.map Var [m, n, p, q, i, j]
    val [hm, hn, hp, hq, hi, hj, ha, hb] = List.map (fn v => assume (mem v points)) [vm, vn, vp, vq, vi, vj, va, vb]
    val pair_ = R.point_pair
    val two = next one_
    fun square u = product u u
  in
    val most_itself = all_points [m] (most_intro (vm, vm) zero_point (allInE P.sum_zero hm))
    val zero_is_most = all_points [n] (most_intro (zero_, vn) hn (ring [hn] (sum zero_ vn) vn))
    val less_is_most = all_points [m, n] (let val h = assume (less vm vn) in impI (concl h) (with_most h (fn (hk, e) =>
          most_intro (vm, vn) (point [hk] (next (element hk))) (trans (ring [hm, hk] (sum vm (next (element hk))) (sum (next vm) (element hk))) e))) end)
    fun transitive first = all_points [m, n, p] (
      let val (h1, h2) = (assume (at_most (first vm) vn), assume (at_most vn vp))
      in impIs [concl h1, concl h2] (with_most h1 (fn (hk, e1) => with_most h2 (fn (hl, e2) =>
           let val w = sum (element hk) (element hl) val hs = [hm, hn, hp, hk, hl]
           in most_intro (first vm, vp) (point hs w) (combine hs [(one_, e1), (one_, e2)] (sum (first vm) w, vp)) end))) end)
    val most_most = transitive (fn u => u)
    val less_most = transitive next
    val next_most = all_points [m, n] (                                            (* S(m) at most S(n) <-> m at most n *)
      let val (h, h') = (assume (at_most (next vm) (next vn)), assume (at_most vm vn))
      in iffI (impI (concl h) (with_most h (fn (hk, e) => most_intro (vm, vn) hk (combine [hm, hn, hk] [(one_, e)] (sum vm (element hk), vn)))))
           (impI (concl h') (with_most h' (fn (hk, e) => most_intro (next vm, next vn) hk (combine [hm, hn, hk] [(one_, e)] (sum (next vm) (element hk), next vn))))) end)
    val most_zero = all_points [m] (                                                               (* m at most 0 <-> m = 0 *)
      let val (h, e) = (assume (at_most vm zero_), assume (eq vm zero_))
      in iffI (impI (concl h) (with_most h (fn (hk, e) => with_cases hm (fn z => z) (fn (hj, z) =>
             absurd (eq vm zero_) [hm, hk, hj] [(one_, e), (one_, sym z)] (sum (element hj) (element hk))))))
           (impI (concl e) (move (fn w => at_most w zero_) (sym e) (at_points most_itself [zero_point]))) end)
    val not_less_zero = all_points [m] (
      let val h = assume (less vm zero_) in notI (concl h) (next_is_not_zero hm (impE (iffE1 (at_points most_zero [point [] (next vm)])) h)) end)
    val most_next = all_points [m, n] (                                     (* m at most S(n) <-> m at most n or m = S(n) *)
      let val h_next = point [] (next vn)
      in by [at_points less_next [hm, h_next], at_points next_most [hm, h_next], at_points next_most [hm, hn]]
           (iff (at_most vm (next vn)) (disj (at_most vm vn) (eq vm (next vn)))) end)
    (* (m + i, n + j) for (m, n): with k = i + j the number grows by 2 (m + n) k + k * k + i *)
    fun growth (m, n, i, j) = let val k = sum i j in sum (sum (product two (product (sum m n) k)) (square k)) i end
    val pair_grows =
      let val hs = [hm, hn, hi, hj]
          fun opened_ (m, n) = let val e = unfold [] (pair_ m n) val f' = (case concl e of Node (_, _, [_, t]) => t | _ => raise MKTDS "pair_grows") in (e, f') end
          val (e1, u) = opened_ (vm, vn)
          val (e2, v) = opened_ (sum vm vi, sum vn vj)
          val w = growth (vm, vn, vi, vj)
      in all_points [m, n, i, j] (trans (move (fn x => eq (sum (pair_ vm vn) w) (sum x w)) e1 (refl (sum (pair_ vm vn) w))) (trans (ring hs (sum u w) v) (sym e2))) end
    fun grown (h1, h2) (kind1, kind2) =     (* kinds: 0 for "at most", 1 for "less" *)
      with_most h1 (fn (hk, e1) => with_most h2 (fn (hl, e2) =>
        let
          val (k, l) = (element hk, element hl)
          fun plus_ (kind, w) = if kind = 1 then next w else w
          val (i', j') = (plus_ (kind1, k), plus_ (kind2, l))
          val hs = [hm, hn, hp, hq, hk, hl]
          fun shifted (m, i, j, e) = trans (ring hs (sum m i) j) e
          val e1' = if kind1 = 1 then shifted (vm, i', sum (next vm) k, e1) else e1
          val e2' = if kind2 = 1 then shifted (vn, j', sum (next vn) l, e2) else e2
          val s = sum vm vn
          val (w, first) =
            if kind1 = 0 andalso kind2 = 0 then (growth (vm, vn, i', j'), pair_ vm vn)
            else let val k' = sum i' j'
                     (* the growth less 1: i is S(k), or k' * k' has the part S(l) *)
                     val w = if kind1 = 1 then sum (sum (product two (product s k')) (square k')) k
                             else sum (sum (sum (product two (product s k')) (product k' (sum i' l))) (sum i' l)) i'
                 in (w, next (pair_ vm vn)) end
          val hs' = point hs (pair_ vm vn) :: hs
          val th = at_points pair_grows [hm, hn, point hs i', point hs j']
          val th = if kind1 = 0 andalso kind2 = 0 then th else trans (ring hs' (sum first w) (sum (pair_ vm vn) (growth (vm, vn, i', j')))) th
          val th = move (fn x => eq (sum first w) (pair_ x (sum vn j'))) e1' th
          val th = move (fn x => eq (sum first w) (pair_ vp x)) e2' th
        in most_intro (first, pair_ vp vq) (point hs' w) th end))
    fun pairs_grow (r1, r2) kinds =
      let val (h1, h2) = (assume (r1 vm vp), assume (r2 vn vq)) in all_points [m, n, p, q] (impIs [concl h1, concl h2] (grown (h1, h2) kinds)) end
    val both_grow = pairs_grow (at_most, at_most) (0, 0)
    val first_grows = pairs_grow (less, at_most) (1, 0)
    val second_grows = pairs_grow (at_most, less) (0, 1)
    fun part_is_less first = all_points [m, a, b] (
      let val h = assume (at_most vm (if first then va else vb))
          val part = (if first then andE1 else andE2) (at_points parts_are_less [ha, hb])
      in impI (concl h) (with_most h (fn (hk, e1) => with_most part (fn (hl, e2) =>
           let val hs = [hm, ha, hb, hk, hl, point [] (pair_ va vb)] val w = sum (element hk) (element hl)
           in most_intro (next vm, pair_ va vb) (point hs w) (combine hs [(one_, e1), (one_, e2)] (sum (next vm) w, pair_ va vb)) end))) end)
    val less_first = part_is_less true
    val less_second = part_is_less false
    val zero_less = all_points [a, b] (impE (at_points less_first [zero_point, ha, hb]) (at_points zero_is_most [ha]))
    val one_less = all_points [a, b] (
      let val s = sum va vb val w = sum (square s) va val hs = [ha, hb] val e = unfold [] (pair_ va vb)
          val v = (case concl e of Node (_, _, [_, t]) => t | _ => raise MKTDS "one_less")
      in most_intro (two, pair_ va vb) (point hs w) (trans (ring hs (sum two w) v) (sym e)) end)
    val zero_less_one = most_intro (one_, one_) zero_point (allInE P.sum_zero (point [] one_))

    (* ---- the search ----
       less_by hyps (s, t): |- less s t, for points s and t; hyps: known theorems at_most s r. As in MKTDSTreeOrder a way is looked for first,
       without proofs. *)
    val basic = ["point_pair", "point_zero", "point_next", "point_sum", "point_product"]
    fun view u = case u of                          (* |- u = u', where u' is a pair or a constant, if it can be *)
        Node (f, _, _ :: _) => if List.exists (fn g => f = g) basic then refl u
                               else let val e = R.definition u in trans e (view (definiens e)) end
      | _ => refl u
    fun shape u = definiens (view u)
    val answers = ref [] : (((expr * expr) list * expr * expr) * bool) list ref
    fun facts_of hyps = List.map (fn h => case concl h of Node (_, _, [_, s, t]) => (s, t) | _ => raise MKTDS "less_by") hyps
    fun can_most hyps (s, t) = s = t orelse s = zero_ orelse can hyps (s, t) orelse
          List.exists (fn (s', r) => s' = s andalso can_most (List.filter (fn h => h <> (s', r)) hyps) (r, t)) hyps
    and can hyps (s, t) =
      case List.find (fn ((hs, s', t'), _) => s' = s andalso t' = t andalso hs = hyps) (!answers) of
        SOME (_, b) => b
      | NONE => let val b = s <> t andalso look hyps (s, t) in (answers := ((hyps, s, t), b) :: !answers; b) end
    and look hyps (s, t) = case shape t of
        Node ("point_pair", _, [_, c, d]) =>
          can_most hyps (s, c) orelse can_most hyps (s, d) orelse
            (case shape s of
               Node ("point_pair", _, [_, a, b]) => (can hyps (a, c) andalso can_most hyps (b, d)) orelse (can_most hyps (a, c) andalso can hyps (b, d))
             | s' => s' = zero_ orelse s' = one_)
      | t' => t' = one_ andalso s = zero_
    fun opened_to s = let val e = view s in (definiens e, e) end
    fun is u = point [] u
    fun prove_most hyps (s, t) =
      if s = t then at_points most_itself [is s]
      else if s = zero_ then at_points zero_is_most [is t]
      else case List.find (fn h => case facts_of [h] of [(s', r)] => s' = s andalso can_most (facts_of (List.filter (fn h' => concl h' <> concl h) hyps)) (r, t) | _ => false) hyps of
          SOME h => let val [(_, r)] = facts_of [h] in impEs (at_points most_most [is s, is r, is t]) [h, prove_most (List.filter (fn h' => concl h' <> concl h) hyps) (r, t)] end
        | NONE => impE (at_points less_is_most [is s, is t]) (prove_less hyps (s, t))
    and prove_less hyps (s, t) =
      let
        val known = facts_of hyps
        val (t', e') = opened_to t
        val th = case t' of
            Node ("point_pair", _, [_, c, d]) =>
              if can_most known (s, c) then impE (at_points less_first [is s, is c, is d]) (prove_most hyps (s, c))
              else if can_most known (s, d) then impE (at_points less_second [is s, is c, is d]) (prove_most hyps (s, d))
              else let val (s', e) = opened_to s
                       val th = case s' of
                           Node ("point_pair", _, [_, a, b]) =>
                             let val hs = List.map is [a, b, c, d]
                             in if can known (a, c) andalso can_most known (b, d) then impEs (at_points first_grows hs) [prove_less hyps (a, c), prove_most hyps (b, d)]
                                else impEs (at_points second_grows hs) [prove_most hyps (a, c), prove_less hyps (b, d)] end
                         | _ => if s' = zero_ then at_points zero_less [is c, is d] else at_points one_less [is c, is d]
                   in move (fn w => less w t') (sym e) th end
          | _ => zero_less_one
      in move (fn w => less s w) (sym e') th end
    fun less_by hyps (s, t) = if can (facts_of hyps) (s, t) then prove_less hyps (s, t) else raise MKTDS "less_by: no proof that a number is smaller"
    fun most_by hyps (s, t) = if can_most (facts_of hyps) (s, t) then prove_most hyps (s, t) else raise MKTDS "most_by: no proof that a number is at most another"

    (* ---- two pairs side by side ----
       m at most a: (a, m) < ((a, b), n), and (a, m) < ((b, a), n) *)
    val pairs_by_sums = all_points [m, n, p, q] (             (* m + n < p + q: (m, n) < (p, q) *)
      let val h = assume (less (sum vm vn) (sum vp vq))
          val hs = [hm, hn, hp, hq]
          fun poly (m, n) = unfold [] (pair_ m n)
          fun rhs_ e = case concl e of Node (_, _, [_, t]) => t | _ => raise MKTDS "pairs_by_sums"
          val (e1, e2) = (poly (vm, vn), poly (vp, vq))
      in impI (concl h) (with_most h (fn (hk, e) =>
           let
             val hs = hk :: hs
             val (s, t, k) = (sum vm vn, sum vp vq, next (element hk))
             (* t = s + k: t * t = s * s + (s + t) k, and (s + t) k = (s + t) (k - 1) + s + t, where s = m + n and t = s + k *)
             val w = sum (sum (sum (product (sum s t) (element hk)) (sum s vn)) (element hk)) vp
             val e' = combine hs [(sum (sum s t) one_, e)] (sum (next (rhs_ e1)) w, rhs_ e2)
           in most_intro (next (pair_ vm vn), pair_ vp vq) (point hs w) (move (fn x => eq (sum (next x) w) (pair_ vp vq)) (sym e1) (trans e' (sym e2))) end)) end)
    fun side_by_side first = all_points [m, n, a, b] (
      let
        val h = assume (at_most vm va)
        val inner = if first then pair_ va vb else pair_ vb va
        val e = unfold [] inner
        val v = (case concl e of Node (_, _, [_, t]) => t | _ => raise MKTDS "side_by_side")
        val hs = [hm, hn, ha, hb]
        val goal = less (sum va vm) (sum inner vn)
        (* 2 a < S(S((a + b) * (a + b) + ...)): with a = 0 at once, else a at most a * a *)
        fun with_ hs eqs w (hk, e1) =
          most_intro (next (sum va vm), sum inner vn) (point (hk :: hs) w)
            (move (fn x => eq (sum (next (sum va vm)) w) (sum x vn)) (sym e) (combine (hk :: hs) ((one_, e1) :: eqs) (sum (next (sum va vm)) w, sum v vn)))
        val square_ = square (sum va vb)
        val th = with_most h (fn (hk, e1) =>
          let val rest = sum vn (element hk)
          in with_cases ha
            (fn z => with_ hs [(if first then one_ else two, z)] (if first then next (sum square_ rest) else next (sum square_ (sum vb rest))) (hk, e1))
            (fn (hj, z) => let val j = element hj val others = sum (product two (product va vb)) (sum (square vb) rest)       (* a = S(j) *)
                           in if first then with_ (hj :: hs) [(va, sym z)] (next (sum (product va j) others)) (hk, e1)
                              else with_ (hj :: hs) [(sum va j, sym z), (one_, z)] (sum (square j) (sum vb others)) (hk, e1) end) end)
      in impI (concl h) (impE (at_points pairs_by_sums [ha, hm, point hs inner, hn]) th) end)
    val doubled_first = side_by_side true
    val doubled_second = side_by_side false
  end
end;
