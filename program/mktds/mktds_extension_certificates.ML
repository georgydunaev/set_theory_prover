(* program/mktds/mktds_extension_certificates.ML: certificates in a complete extension. Untrusted: every
   theorem is a value of MKTDSPedestal.thm. Choices: mktds_complete_extensions.ML.dev.md.

   isCorrectIn(h, a, b, c): the set that a and b name has each number up to c exactly if a rule leads to it from smaller members. Such sets exist
   for each c, and any two agree. isTrueIn(h, n): n is a member of such a set. *)
use "mktds/mktds_extension_steps.ML";
structure MKTDSExtensionCertificates =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes
    structure A = MKTDSArithmetic
    structure F = MKTDSArithmeticFormulas
    structure Q = MKTDSCertificates
    structure P = MKTDSExtensionPoints
    structure R = MKTDSExtensionTruth
    open MKTDSExtensionArithmetic MKTDSExtensionSteps
    val [k, l, m, n, p, q, t, e] = List.map V ["k", "l", "m", "n", "p", "q", "t", "e"]
    val [vk, vl, vm, vn, vp, vq, vt, ve] = List.map Var [k, l, m, n, p, q, t, e]
    val vh = Var (V "h")
    val [a', b', c'] = List.map V ["a'", "b'", "c'"]
    val [va', vb', vc'] = List.map Var [a', b', c']
    val element = A.element
    val points = P.points
    val variable = A.variable
    fun move f e th = let val z = fresh () in impE (replace z (f (Var z)) e) th end
    fun members (th, k) = obtain th (fn (_, h) => k (andE1 h, andE2 h))
    fun point_of v = assume (mem v points)
    val [hm, hn, ha, hb, hc, ha', hb', hc'] = List.map point_of [vm, vn, va, vb, vc, va', vb', vc']
    fun symmetric i = iffI (iffE2 i) (iffE1 i)
  in
    (* ---- correct sets ---- *)
    val x1 = R.number 1
    fun both_ways p q = conj (disj (neg p) q) (disj (neg q) p)
    val () = define_form ("isCorrectIn", ["h", "a", "b", "c"], all_in x1 points (imp (at_most (Var x1) vc) (both_ways (step (Var x1) (va, vb)) (member_of (Var x1) (va, vb)))))
    fun correct (a, b, c) = sy "isCorrectIn" [vh, a, b, c]
    fun factor_of q = case q of Node (_, [x], [_, Node (_, _, [_, Node (_, _, [Node (_, _, [_, m, _]), a])])]) => (x, m, a) | _ => raise MKTDS "factor_of"
    val () = R.atoms := [named_atom "code_in_set" (fn env => fn q =>        (* for some x up to a, m * x = a *)
        let
          val (x, m, a) = factor_of q
          val body = case q of Node (_, _, [_, body]) => body | _ => raise MKTDS "code_in_set"
          val hs = List.map (#2 o #2) (#values env)
          val small = case m of Node (_, _, [_, r]) => r | _ => raise MKTDS "code_in_set"                  (* m = S(small) *)
          val out = impI q (members (assume q, fn (hx, th) => divides_intro (m, a) hx (andE2 th)))
          val back = impI (divides m a) (with_quotient (assume (divides m a)) (fn (hx, e) => let val rest = product small (element hx) in
            exInI x body hx (andI2 (most_intro (element hx, a) (point (hx :: hs) rest) (trans (ring (hx :: hs) (sum (element hx) rest) (product m (element hx))) e)) e) end))
        in iffI out back end),
      named_atom "code_is_correct" (fn env => fn q =>
        let val [a, b, c] = List.map (fn x => element (point_named env x)) [F.a_, F.b_, F.c_]
            val x = case q of Node (_, [x], _) => x | _ => raise MKTDS "code_is_correct"
        in iffI (fold [x] (correct (a, b, c))) (unfold [x] (correct (a, b, c))) end)] @ !R.atoms
    val code_correct = sy "code_is_correct" []
    fun env_of vs' = R.environment_of vs'
    val correct_env = env_of [(F.a_, ha), (F.b_, hb), (F.c_, hc)]
    val _ = R.reading correct_env code_correct
    (* |- step m <-> member m, for |- m at most c *)
    fun correct_at h hm small = case concl h of
        Node (_, _, [_, a, b, c]) => by [impE (allInE (open_def_with [fresh ()] h) hm) small] (iff (step (element hm) (a, b)) (member_of (element hm) (a, b))) | _ => raise MKTDS "correct_at"
    fun correct_by (a, b, c) f =       (* f gets |- m in points and |- m at most c, and proves step m <-> member m *)
      let val hx = point_of (Var (fresh ())) val x = element hx val z = case x of Var z => z | _ => raise MKTDS "correct_by"
          val small = assume (at_most x c)
      in close_def_with [z] (correct (a, b, c)) (allInI z points (impI (concl small) (by [f (hx, small)] (both_ways (step x (a, b)) (member_of x (a, b)))))) end
    fun below_by (a, b) (a', b') m f =         (* the sets agree below m *)
      let val z = fresh () val hz = point_of (Var z) val h = assume (less (Var z) m)
      in renamed_to (agree_below m (a, b) (a', b')) (allInI z points (impI (concl h) (f (hz, h)))) end
    val most_of_less = all_points [k, m, c] (             (* k < m and m at most c: k at most c, and k < S(c) *)
      let val hk = point_of vk val (h1, h2) = (assume (less vk vm), assume (at_most vm vc))
      in impIs [concl h1, concl h2] (with_most h1 (fn (hi, e1) => with_most h2 (fn (hj, e2) =>
           let val hs = [hk, hm, hc, hi, hj] val rest = sum (element hi) (element hj)
           in most_intro (vk, vc) (point hs (next rest)) (combine hs [(one_, e1), (one_, e2)] (sum vk (next rest), vc)) end))) end)
    fun most_trans (h1, h2, h3) k_less m_small = impEs (at_points most_of_less [h1, h2, h3]) [k_less, m_small]
    val correct_sets_agree =
      let
        val (h1, h2) = (assume (correct (va, vb, vc)), assume (correct (va', vb', vc')))
        val [xa, xb, xc, xq, xu, xw, xn] = List.map variable [F.a_, F.b_, F.c_, F.q_, F.u_, F.t_, F.n_]
        val claim = oimp (code_most xn xc) (oimp (code_most xn xw) (code_iff (code_member xn (xa, xb)) (code_member xn (xq, xu))))
        val env = env_of [(F.a_, ha), (F.b_, hb), (F.c_, hc), (F.q_, ha'), (F.u_, hb'), (F.t_, hc')]
        val th = strong_induction env (F.n_, claim) (fn (hm, ih) =>
          let
            val m' = element hm
            val (s1, s2) = (assume (at_most m' vc), assume (at_most m' vc'))
            val agrees = below_by (va, vb) (va', vb') m' (fn (hz, h) => impEs (allInE ih hz) [h, most_trans (hz, hm, hc) h s1, most_trans (hz, hm, hc') h s2])
            val same = impE (at_points step_is_local [hm, ha, hb, ha', hb']) agrees
          in impIs [concl s1, concl s2] (by [same, correct_at h1 hm s1, correct_at h2 hm s2] (iff (member_of m' (va, vb)) (member_of m' (va', vb')))) end)
        val s1 = assume (at_most vm vc) val s2 = assume (at_most vm vc')
      in all_points [a, b, c, a', b', c', m] (impIs (List.map concl [h1, h2, s1, s2]) (impEs (allInE th hm) [s1, s2])) end
    val most_reflexive = all_points [m] (most_intro (vm, vm) zero_point (allInE P.sum_zero hm))
    fun some_correct c = ex_in a' points (ex_in b' points (correct (va', vb', c)))
    val correct_sets_exist =
      let
        val claim = R.exists F.a_ (R.exists F.b_ code_correct)
        val [x1, x2] = List.map R.number [1, 2]
        fun give c ha hb h =
          let val inner = ex_in x2 points (correct (element ha, Var x2, c))
          in exInI x1 (ex_in x2 points (correct (Var x1, Var x2, c))) ha (exInI x2 (correct (element ha, Var x2, c)) hb h) end
        (* a set for c = 0: with 0, or without *)
        val zero_only = fn (hm, small) => with_most small (fn (hk, e) => with_cases hm (fn z => z) (fn (hj, z) =>
              absurd (eq (element hm) zero_) [hm, hk, hj] [(one_, e), (one_, sym z)] (sum (element hj) (element hk))))
        fun nothing_below (a, b) (c, d) = below_by (a, b) (c, d) zero_ (fn (hz, h) => with_most h (fn (hk, e) =>
              absurd (iff (member_of (element hz) (a, b)) (member_of (element hz) (c, d))) [hz, hk] [(one_, e)] (sum (element hz) (element hk))))
        val two = next one_
        val at_0 = step zero_ (zero_, zero_)
        val (h_one, h_two) = (point [] one_, point [] two)
        fun base (a, ha) no_or_yes =
          give zero_ ha h_one (correct_by (a, one_, zero_) (fn (hm, small) =>
            let val e = zero_only (hm, small)
                val same = impE (at_points step_is_local [zero_point, zero_point, zero_point, ha, h_one]) (nothing_below (zero_, zero_) (a, one_))
                val at0 = by [same, no_or_yes] (iff (step zero_ (a, one_)) (member_of zero_ (a, one_)))
            in move (fn w => iff (step w (a, one_)) (member_of w (a, one_))) (sym e) at0 end))
        val with_0 =
          let val h = assume at_0
              val m0 = divides_intro (modulus zero_ one_, two) h_one (ring [] (product (modulus zero_ one_) one_) two)
          in base (two, h_two) (by [h, m0] (iff at_0 (member_of zero_ (two, one_)))) end
        val without_0 =
          let val h = assume (neg at_0)
              val d = assume (member_of zero_ (one_, one_))
              val no = with_quotient d (fn (hx, e) => with_cases hx
                (fn z => absurd (bot ()) [hx] [(one_, sym e), (two, z)] zero_)
                (fn (hj, z) => absurd (bot ()) [hx, hj] [(one_, e), (two, sym z)] (product two (element hj))))
          in base (one_, h_one) (by [h, notI (concl d) no] (iff at_0 (member_of zero_ (one_, one_)))) end
        val start = orE2 (by [] (disj at_0 (neg at_0))) with_0 without_0
        fun continue (hm, ih) = members (ih, fn (ha, th) => members (th, fn (hb, h) =>
          let
            val (m', a0, b0) = (element hm, element ha, element hb)
            val sm = next m'
            val h_sm = point [hm] sm
            val is_step = step sm (a0, b0)
            fun extend (he, says) =           (* says: |- step (S m) <-> e = 0 *)
              members (at_points sets_can_be_extended [ha, hb, hm, he], fn (ha1, th) => members (th, fn (hb1, th) =>
                let
                  val (a1, b1) = (element ha1, element hb1)
                  fun at_ hz small = impE (allInE th hz) small
                  fun different hz small = notI (eq (element hz) sm) (let val e = assume (eq (element hz) sm)
                    in with_most small (fn (hk, e1) => absurd (bot ()) [hz, hk, hm] [(one_, e1), (one_, sym e)] (element hk)) end)
                  fun up hz small = with_most small (fn (hk, e1) => most_intro (element hz, sm) (point [hk] (next (element hk)))
                        (combine [hz, hk, hm] [(one_, e1)] (sum (element hz) (next (element hk)), sm)))
                  fun old hz small = by [at_ hz (up hz small), different hz small, small] (iff (member_of (element hz) (a0, b0)) (member_of (element hz) (a1, b1)))
                in give sm ha1 hb1 (correct_by (a1, b1, sm) (fn (hz, small) =>
                     let
                       val z = element hz
                       fun below_z shorter = below_by (a0, b0) (a1, b1) z (fn (hk, less_) => old hk (shorter hk less_))
                       val same = eq z sm
                       val whole = iff (step z (a1, b1)) (member_of z (a1, b1))
                       val case1 =
                         let val e = assume same
                             val agrees = below_by (a0, b0) (a1, b1) sm (fn (hk, less_) => old hk (with_most less_ (fn (hi, e1) =>
                                   most_intro (element hk, m') hi (combine [hk, hi, hm] [(one_, e1)] (sum (element hk) (element hi), m')))))
                             val local_ = impE (at_points step_is_local [h_sm, ha, hb, ha1, hb1]) agrees
                             val own = at_ h_sm (at_points most_reflexive [h_sm])
                             val not_small = notI (at_most sm m') (with_most (assume (at_most sm m')) (fn (hk, e1) => absurd (bot ()) [hk, hm] [(one_, e1)] (element hk)))
                         in move (fn w => iff (step w (a1, b1)) (member_of w (a1, b1))) (sym e)
                              (by [local_, says, own, not_small, refl sm] (iff (step sm (a1, b1)) (member_of sm (a1, b1)))) end
                       val case2 =
                         let val no = assume (neg same)
                             val below = with_most small (fn (hk, e1) => with_cases hk
                               (fn zz => raa (at_most z m') (notE no (combine [hz, hk, hm] [(one_, e1), (one_, sym zz)] (z, sm))))
                               (fn (hj, zz) => most_intro (z, m') hj (combine [hz, hk, hj, hm] [(one_, e1), (one_, sym zz)] (sum z (element hj), m'))))
                             val local_ = impE (at_points step_is_local [hz, ha, hb, ha1, hb1]) (below_z (fn hk => fn less_ => most_trans (hk, hz, hm) less_ below))
                         in by [local_, correct_at h hz below, old hz below] whole end
                     in orE2 (by [] (disj same (neg same))) case1 case2 end)) end))
            val yes = let val h = assume is_step in extend (zero_point, by [h, refl zero_] (iff is_step (eq zero_ zero_))) end
            val no = let val h = assume (neg is_step) in extend (h_one, by [h, allInE P.next_not_zero zero_point] (iff is_step (eq one_ zero_))) end
          in orE2 (by [] (disj is_step (neg is_step))) yes no end))
        val th = R.induction (env_of []) (F.c_, claim) start continue
      in all_points [c] (renamed_to (some_correct vc) (allInE th hc)) end
  end
end;
