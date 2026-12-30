(* program/mktds/mktds_extension_numerals.ML: the numeral of each number of a complete extension, also of a number that is the number of no tree.
   Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_complete_extensions.ML.dev.md.

   The formula code_numeral_number(t) says that t is the pair of q and x, where q is the number of the numeral S(...S(0)) with x signs S. *)
use "mktds/mktds_extension_rules_provable.ML";
structure MKTDSExtensionNumerals =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes
    structure A = MKTDSArithmetic
    structure C = MKTDSTreeCodes
    structure F = MKTDSArithmeticFormulas
    structure O = MKTDSExtensionOrder
    structure P = MKTDSExtensionPoints
    structure R = MKTDSExtensionTruth
    open MKTDSExtensionArithmetic MKTDSExtensionSteps MKTDSExtensionTruths MKTDSExtensionRules MKTDSExtensionProofs MKTDSExtensionProvability
    val element = A.element
    val points = P.points
    val v = A.variable
    fun point_of u = assume (mem u points)
    fun move f e th = let val z = fresh () in impE (replace z (f (Var z)) e) th end
    fun members (th, k) = obtain th (fn (_, h) => cut (andE1 h) (k (andE1 h, andE2 h)))
    fun right_side th = case concl th of Node (_, _, [_, q]) => q | _ => raise MKTDS "right_side"
    val [j, m, n, p, q] = List.map V ["j", "m", "n", "p", "q"]
    val [vj, vm, vn, vp, vq] = List.map Var [j, m, n, p, q]
    val vt = Var (V "t")
    val [ha, hb, hc, hj, hm, hn, hp, hq, hx] = List.map point_of [va, vb, vc, vj, vm, vn, vp, vq, vx]
    val (n_, a_, b_, c_, z_, v0, v1, v2) = (F.n_, F.a_, F.b_, F.c_, F.z_, F.v0, F.v1, F.v2)
    val pair_ = R.point_pair
  in
    (* ---- the formula ----
       As for certificates: a and b name a finite set in which each member n is the pair of the numeral 0 and 0, or comes from a smaller member (q, x) as (S q, S x).
       [WHY] No judgement of MKTDSJudgements: a judgement is about trees, and x is any number. *)
    val zero_numeral = C.tree_code (fn u => u) A.pa_zero
    fun next_numeral t = C.tree_code (fn _ => t) (A.succ va)
    fun some_below y c = sy F.bounded_ex [y, z_, v n_, c]
    val () = List.app define_term
      [("code_numeral_rule", [], sy "code_or" [A.equal (v n_) (F.pa_pair zero_numeral A.pa_zero), some_below v0 (some_below v1 (sy "code_and"
          [A.equal (v n_) (F.pa_pair (next_numeral (v v0)) (A.succ (v v1))), sy "code_checked" [F.pa_pair (v v0) (v v1)]]))]),
       ("code_numeral_set", [], sy F.bounded_all [n_, z_, v c_, sy "code_or" [oneg (sy "code_in_set" [n_]), sy "code_numeral_rule" []]]),
       ("code_numeral_number", ["t"], R.exists a_ (R.exists b_ (R.exists c_ (sy "code_and" [A.equal (v c_) vt,
          sy "code_and" [sy "code_numeral_set" [], sy "code_in_set" [c_]]]))))]
    val () = constructors := !constructors @ ["code_numeral_rule", "code_numeral_set", "code_numeral_number"]
    fun code_numeral q x = sy "code_numeral_number" [F.pa_pair q x]
    (* a symbol for what the formula f says, with the values of these names as arguments *)
    fun name_reading f us (symbol, names_) =
      let val xs = List.map #1 names_
          val i = R.reading (R.environment_of names_) (sy f us)
          fun name_of h = case element h of Var x => (case x of V s => s | MV s => s) | _ => raise MKTDS "name_reading"
          val () = define_form (symbol, "h" :: List.map (name_of o #2) names_, #2 (F.sides i))
      in fn values => R.atoms := named_atom f (fn env => with_symbol (sy symbol (vh_ :: values env))) :: !R.atoms end
    fun values_of xs env = List.map (fn x => element (#2 (R.value_in env x))) xs
    val () = name_reading "code_numeral_rule" [] ("isNumeralRuleIn", [(n_, hn), (a_, ha), (b_, hb)]) (values_of [n_, a_, b_])
    val () = name_reading "code_numeral_set" [] ("isNumeralSetIn", [(a_, ha), (b_, hb), (c_, hc)]) (values_of [a_, b_, c_])
    val () = 
      let val i = R.reading (R.environment_of [(n_, hn)]) (sy "code_numeral_number" [v n_])
          val () = define_form ("isNumeralIn", ["h", "n"], #2 (F.sides i))
      in R.atoms := ("code_numeral_number", fn env : R.environment => fn us =>
           let val c = sy "code_numeral_number" us
               val e = R.definition c
               val th = R.reading env (definiens e)
               val whole = move (fn w => iff (R.holds w (R.assignment_name (#hs env))) (right_side th)) (sym e) th
           in F.iff_trans whole (with_symbol (sy "isNumeralIn" [vh_, value_at env (hd us)]) (right_side th)) end) :: !R.atoms end
    fun numeral_rule n (a, b) = sy "isNumeralRuleIn" [vh_, n, a, b]
    fun numeral_set (a, b) c = sy "isNumeralSetIn" [vh_, a, b, c]
    fun is_numeral n = sy "isNumeralIn" [vh_, n]
    fun numeral q x = is_numeral (pair_ q x)
    val zero_ = zero_
    val n0 = zero_code
    fun next_point q = symbol "pa_succ" [q]
    fun opened_fresh th = open_def_with (List.map (fn _ => fresh ()) (body_variables (concl th))) th
    (* |- the definition of p, with bound variables as in q *)
    fun folded_ p th = let val f = fold (body_variables p) p in case concl f of Node (_, _, [q, _]) => impE f (renamed_to q th) | _ => raise MKTDS "folded_" end
    fun some_member q h th = case q of Node (_, [x], [_, p]) => exInI x p h th | _ => raise MKTDS "some_member"
    fun body_of p = case concl (unfold (body_variables p) p) of Node (_, _, [_, q]) => q | _ => raise MKTDS "body_of"
    (* the two ways to get into a set *)
    fun first_rule e = case concl e of Node (_, _, [n, _]) => fn ab =>
          let val p = numeral_rule n ab in case body_of p of q as Node (_, _, [_, q2]) => folded_ p (renamed_to q (orI1 q2 e)) | _ => raise MKTDS "first_rule" end | _ => raise MKTDS "first_rule"
    fun second_rule (hq, hx) e ch = case (concl e, concl ch) of
        (Node (_, _, [n, w]), Node (_, _, [_, _, _, a, b])) =>
          let val p = numeral_rule n (a, b) val q = body_of p
              fun small u = move (fn w => at_most u w) (sym e) (O.most_by [most_self hx] (u, w))
              and most_self hx = most_intro (element hx, next (element hx)) (point [] one_) (ring [hx] (sum (element hx) one_) (next (element hx)))
              val (q1, q2) = (case q of Node (_, _, [q1, q2]) => (q1, q2) | _ => raise MKTDS "second_rule")
              fun body_ q u = case q of Node (_, [x], [_, Node (_, _, [_, r])]) => put [] u x r | _ => raise MKTDS "second_rule"
              val inner = body_ q2 (element hq)
              val th = some_member inner hx (andI2 (small (element hx)) (andI2 e ch))
          in folded_ p (orI2 q1 (some_member q2 hq (andI2 (small (element hq)) th))) end
      | _ => raise MKTDS "second_rule"
    (* goal by the two rules *)
    fun by_numeral_rule h goal case1 case2 =
      let val th = opened_fresh h
          val (q1, q2) = (case concl th of Node (_, _, [q1, q2]) => (q1, q2) | _ => raise MKTDS "by_numeral_rule")
      in orE2 th (case1 (assume q1)) (members (assume q2, fn (hq, th) => members (andE2 th, fn (hx, th) => case2 (hq, hx) (andE1 (andE2 th)) (andE2 (andE2 th))))) end
    (* ---- sets with one more number ---- *)
    val x2 = R.number 2
    fun empty_beyond (a, b, c) w (a', b') x = imp (at_most x w) (iff (member_of x (a', b')) (conj (at_most x c) (member_of x (a, b))))
    val sets_can_be_longer =        (* some a' and b' name the same numbers up to c, and no others up to c + n *)
      let
        val xs as [xa, xb, xc, xn] = List.map v [a_, b_, c_, n_]
        val [y0, y1, y2] = List.map v [v0, v1, v2]
        val claim = R.exists v0 (R.exists v1 (A.forall v2 (oimp (code_most y2 (A.plus xc xn))
              (code_iff (code_member y2 (y0, y1)) (sy "code_and" [code_most y2 xc, code_member y2 (xa, xb)])))))
        val env = in_env [(a_, ha), (b_, hb), (c_, hc)]
        fun goal_at hm = R.says env n_ claim hm
        fun shown_ hm (h1, h2) prove =      (* prove gets |- x in points and |- x at most c + m *)
          let val g = goal_at hm
              val Node (_, [y], [_, g1]) = g
              val g1 = put [] (element h1) y g1
              val hz = point_of (Var (fresh ()))
              val z = element hz
              val w = sum vc (element hm)
              val h = assume (at_most z w)
              val th = allInI (case z of Var z => z | _ => raise MKTDS "z") points (impI (concl h) (prove (hz, h)))
              val g2 = (case g1 of Node (_, [y], [_, g2]) => put [] (element h2) y g2 | _ => raise MKTDS "sets_can_be_longer")
          in some_member g h1 (some_member g1 h2 (renamed_to g2 th)) end
        val base = shown_ zero_point (ha, hb) (fn (hz, h) =>
          let val small = move (fn w => at_most (element hz) w) (allInE P.sum_zero hc) h
          in by [small] (iff (member_of (element hz) (va, vb)) (conj (at_most (element hz) vc) (member_of (element hz) (va, vb)))) end)
        fun step (hm, ih) = members (ih, fn (h1, th) => members (th, fn (h2, th) =>
          let val (a1, b1, m') = (element h1, element h2, element hm)
              val w = sum vc m'
              val hw = point [hm] w
              val e_w = at_points P.sum_next [hc, hm]
          in members (at_points sets_can_be_extended [h1, h2, hw, point [] one_], fn (h3, th') => members (th', fn (h4, th') =>
               shown_ (point [hm] (next m')) (h3, h4) (fn (hz, h) =>
                 let val z = element hz
                     val new = impE (allInE th' hz) (move (fn u => at_most z u) e_w h)
                     val old = allInE th hz
                     val never = at_points P.next_not_zero [zero_point]
                     val beyond = (* z = S(c + m): not at most c *)
                       let val e = assume (eq z (next w)) val s = assume (at_most z vc)
                       in impIs [concl e] (notI (concl s) (with_most s (fn (hk, e2) => absurd (bot ()) [hk, hm, hc, hz] [(one_, e2), (one_, sym e)] (sum m' (element hk))))) end
                     val within = let val s = assume (at_most z vc) in impI (concl s) (with_most s (fn (hk, e2) =>
                           most_intro (z, w) (point [hk, hm] (sum (element hk) m')) (combine [hk, hm, hc, hz] [(one_, e2)] (sum z (sum (element hk) m'), w)))) end
                     val upto =       (* z at most S w: at most w or S w *)
                       with_most (move (fn u => at_most z u) e_w h) (fn (hk, e2) => with_cases hk
                         (fn e0 => orI2 (at_most z w) (combine [hk, hm, hc, hz] [(one_, e2), (one_, sym e0)] (z, next w)))
                         (fn (hi, e0) => orI1 (eq z (next w)) (most_intro (z, w) hi (combine [hi, hk, hm, hc, hz] [(one_, e2), (one_, sym e0)] (sum z (element hi), w)))))
                 in by [new, old, never, beyond, within, upto] (iff (member_of z (element h3, element h4)) (conj (at_most z vc) (member_of z (va, vb)))) end))) end))
      in all_points [a, b, c] (R.induction env (n_, claim) base step) end
    fun set_with (a, b, p) n (a', b') x = imp (at_most x n) (iff (member_of x (a', b')) (disj (conj (at_most x p) (member_of x (a, b))) (eq x n)))
    val x1 = R.number 1
    val y1 = V "y1" val y2 = V "y2"
    val sets_can_get_a_number =    (* p < n: some a' and b' name the numbers up to p that a and b name, and n, and no others up to n *)
      let
        val h = assume (less vp vn)
        val some = ex_in y1 points (ex_in y2 points (all_in x2 points (set_with (va, vb, vp) vn (Var y1, Var y2) (Var x2))))
        val th = with_most h (fn (hk, e) =>
          let val k = element hk val w = sum vp k val hw = point [hk] w
              val e_n = combine [hp, hk, hn] [(one_, e)] (next w, vn)
          in members (at_points sets_can_be_longer [ha, hb, hp, hk], fn (h1, th) => members (th, fn (h2, old) =>
               members (at_points sets_can_be_extended [h1, h2, hw, zero_point], fn (h3, th') => members (th', fn (h4, new) =>
                 let val hz = point_of (Var x2) val z = Var x2
                     val s = assume (at_most z vn)
                     val s' = move (at_most z) (sym e_n) s
                     val new = impE (allInE new hz) s'
                     val old = allInE old hz
                     val within = let val s = assume (at_most z vp) in impI (concl s) (with_most s (fn (hi, e2) =>
                           most_intro (z, w) (point [hi, hk] (sum (element hi) k)) (combine [hi, hk, hp, hz] [(one_, e2)] (sum z (sum (element hi) k), w)))) end
                     val same1 = impI (eq z (next w)) (trans (assume (eq z (next w))) e_n)
                     val same2 = impI (eq z vn) (trans (assume (eq z vn)) (sym e_n))
                     val body = by [new, old, within, same1, same2, refl zero_] (iff (member_of z (element h3, element h4)) (disj (conj (at_most z vp) (member_of z (va, vb))) (eq z vn)))
                     val inner = all_in x2 points (set_with (va, vb, vp) vn (element h3, Var y2) (Var x2))
                 in some_member some h3 (exInI y2 inner h4 (allInI x2 points (impI (concl s) body))) end)))) end)
      in all_points [a, b, p, n] (impI (concl h) th) end
    fun with_number (ha, hb, hp, hn) less_ use = members (impE (at_points sets_can_get_a_number [ha, hb, hp, hn]) less_, fn (h1, th) => members (th, fn (h2, th) => use (h1, h2, th)))

    (* ---- the numerals ---- *)
    fun with_numeral h use =          (* use gets |- a, b in points, |- the set of a and b is right up to n and |- n is in it *)
      members (opened_fresh h, fn (ha, th) => members (th, fn (hb, th) => members (th, fn (hc, th) =>
        let val [e, s, m] = parts 3 th
        in use (ha, hb, move (numeral_set (element ha, element hb)) e s, move (fn w => member_of w (element ha, element hb)) e m) end)))
    fun numeral_intro hn (ha, hb) s m =
      let val p = is_numeral (element hn) val q = body_of p
          fun step q h = case q of Node (_, [x], [_, p]) => put [] (element h) x p | _ => raise MKTDS "numeral_intro"
          val q1 = step q ha val q2 = step q1 hb
      in folded_ p (some_member q ha (some_member q1 hb (some_member q2 hn (andIs [refl (element hn), s, m])))) end
    fun set_intro (a, b) c prove =       (* prove gets |- x in points, |- x at most c and |- x is in the set, and gives |- a rule for x *)
      let val hz = point_of (Var (fresh ())) val z = element hz
          val (s, m) = (assume (at_most z c), assume (member_of z (a, b)))
          val r = numeral_rule z (a, b)
      in folded_ (numeral_set (a, b) c) (allInI (case z of Var z => z | _ => raise MKTDS "z") points (impI (concl s)
           (by [impI (concl m) (prove (hz, s, m))] (disj (neg (concl m)) r)))) end
    fun set_at h (hz, s, m) = let val th = impE (allInE (opened_fresh h) hz) s in case concl th of Node (_, _, [_, r]) => by [th, m] r | _ => raise MKTDS "set_at" end
    val zero_is_numeral =
      let
        val n = pair_ n0 zero_
        val hn = point [] n
        val two = next one_
        val none =        (* 0 is not in the set of 1 and 1 *)
          let val d = assume (member_of zero_ (one_, one_))
          in notI (concl d) (with_quotient d (fn (hx, e) => with_cases hx (fn z => absurd (bot ()) [hx] [(one_, sym e), (two, z)] zero_)
               (fn (hj, z) => absurd (bot ()) [hx, hj] [(one_, e), (two, sym z)] (product two (element hj))))) end
        val only_zero = fn (hz, s) => with_most s (fn (hk, e) => with_cases hz (fn z => z) (fn (hj, z) =>
              absurd (eq (element hz) zero_) [hz, hk, hj] [(one_, e), (one_, sym z)] (sum (element hj) (element hk))))
      in with_number (point [] one_, point [] one_, zero_point, hn) (at_points O.zero_less [point [] n0, zero_point]) (fn (h1, h2, th) =>
           let
             val ab = (element h1, element h2)
             fun at_ hz s = impE (allInE th hz) s
             val s = set_intro ab n (fn (hz, s, m) =>
               let val z = element hz
                   val old = conj (at_most z zero_) (member_of z (one_, one_))
                   val no = notI old (notE none (move (fn w => member_of w (one_, one_)) (only_zero (hz, andE1 (assume old))) (andE2 (assume old))))
               in first_rule (by [at_ hz s, m, no] (eq z n)) ab end)
             val own = at_points O.most_itself [hn]
           in numeral_intro hn (h1, h2) s (by [at_ hn own, refl n] (member_of n ab)) end) end
    val next_is_numeral = all_points [q, x] (
      let
        val h = assume (numeral vq vx)
        val (p, n) = (pair_ vq vx, pair_ (next_point vq) (next vx))
        val (hp, hn) = (point [] p, point [] n)
        val grows = most_intro (vx, next vx) (point [] one_) (ring [hx] (sum vx one_) (next vx))
        val less_ = O.less_by [grows] (p, n)
        val p_small = impE (at_points O.less_is_most [hp, hn]) less_
        val th = with_numeral h (fn (ha, hb, s, m) => with_number (ha, hb, hp, hn) less_ (fn (h1, h2, th) =>
          let
            val (old_, new_) = ((element ha, element hb), (element h1, element h2))
            fun at_ hz s = impE (allInE th hz) s
            fun checked_ (hy, hz) e = (* |- y < z and |- y at most p and in the old set: checked in the new one *)
              let val (less_z, s, m) = e
                  val y = element hy
                  val s' = impEs (at_points O.most_most [hy, hp, hn]) [s, p_small]
              in close_def_with [] (checked y (element hz) new_) (andI2 less_z (by [at_ hy s', s, m] (member_of y new_))) end
            val s = set_intro new_ n (fn (hz, sz, mz) =>
              let val z = element hz
                  val goal = numeral_rule z new_
                  val cases_ = by [at_ hz sz, mz] (disj (conj (at_most z p) (member_of z old_)) (eq z n))
                  fun as_before h' = by_numeral_rule (set_at s (hz, andE1 h', andE2 h')) goal (fn e => first_rule e new_)
                        (fn (hq, hx) => fn e => fn ch =>
                          let val y = pair_ (element hq) (element hx) val hy = point [hq, hx] y
                              val c = open_def_with [] ch
                              val y_small = impEs (at_points O.most_most [hy, hz, hp]) [impE (at_points O.less_is_most [hy, hz]) (andE1 c), andE1 h']
                          in second_rule (hq, hx) e (checked_ (hy, hz) (andE1 c, y_small, andE2 c)) end)
                  val e = assume (eq z n)
                  val now = second_rule (hq, hx) e (checked_ (hp, hz) (move (less p) (sym e) less_, at_points O.most_itself [hp], m))
              in orE2 cases_ (as_before (assume (conj (at_most z p) (member_of z old_)))) now end)
            val own = at_points O.most_itself [hn]
          in numeral_intro hn (h1, h2) s (by [at_ hn own, refl n] (member_of n new_)) end))
      in impI (concl h) th end)
    (* from |- (q, x) is a numeral: q is the numeral 0 and x = 0, or q = S(q') and x = S(x') for a numeral (q', x') *)
    val [q', x'] = List.map V ["q'", "x'"]
    fun numeral_cases_ (q, x) = disj (conj (eq q n0) (eq x zero_)) (ex_in q' points (ex_in x' points (conjs [eq q (next_point (Var q')), eq x (next (Var x')), numeral (Var q') (Var x')])))
    val numeral_forms = all_points [q, x] (
      let
        val h = assume (numeral vq vx)
        val p = pair_ vq vx
        val hp = point [] p
        val goal = numeral_cases_ (vq, vx)
        val (g1, g2) = (case goal of Node (_, _, [g1, g2]) => (g1, g2) | _ => raise MKTDS "numeral_forms")
        val th = with_numeral h (fn (ha, hb, s, m) =>
          by_numeral_rule (set_at s (hp, at_points O.most_itself [hp], m)) goal
            (fn e => orI1 g2 (impE (at_points pair_is_injective [hq, hx, point [] n0, zero_point]) e))
            (fn (h1, h2) => fn e => fn ch =>
              let val (u, w) = (element h1, element h2)
                  val y = pair_ u w val hy = point [h1, h2] y
                  val both = impE (at_points pair_is_injective [hq, hx, point [h1] (next_point u), point [h2] (next w)]) e
                  val c = open_def_with [] ch
                  val y_small = impE (at_points O.less_is_most [hy, hp]) (andE1 c)
                  val s' = set_intro (element ha, element hb) y (fn (hz, sz, mz) => set_at s (hz, impEs (at_points O.most_most [hz, hy, hp]) [sz, y_small], mz))
                  val inner = (case g2 of Node (_, [x], [_, r]) => put [] u x r | _ => raise MKTDS "numeral_forms")
              in orI2 g1 (some_member g2 h1 (some_member inner h2 (andIs [andE1 both, andE2 both, numeral_intro hy (ha, hb) s' (andE2 c)]))) end))
      in impI (concl h) th end)
    (* goal by the two forms *)
    fun by_numeral hs h goal case0 case1 =
      let val (q, x) = (case concl h of Node (_, _, [_, Node (_, _, [_, q, x])]) => (q, x) | _ => raise MKTDS "by_numeral")
          val th = impE (at_points numeral_forms [point hs q, point hs x]) h
          val (g1, g2) = (case concl th of Node (_, _, [g1, g2]) => (g1, g2) | _ => raise MKTDS "by_numeral")
      in orE2 th (case0 (andE1 (assume g1), andE2 (assume g1)))
           (members (assume g2, fn (h1, th) => members (th, fn (h2, th) => let val [e1, e2, k] = parts 3 th in case1 (h1, h2) (e1, e2, k) end))) end
  end
end;
