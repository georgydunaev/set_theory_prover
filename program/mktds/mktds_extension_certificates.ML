(* program/mktds/mktds_extension_certificates.ML: certificates in a complete extension. Untrusted: every
   theorem is a value of MKTDSPedestal.thm. Choices: mktds_complete_extensions.ML.dev.md.

   isCorrectIn(h, a, b, c): the set that a and b name has each number up to c exactly if a rule leads to it from smaller members. Such sets exist
   for each c, and any two agree. isTrueIn(h, n): n is a member of such a set. *)
use "mktds/mktds_extension_steps.ML";
use "mktds/mktds_extension_sets.ML";
structure MKTDSExtensionCertificates =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure F = MKTDSArithmeticFormulas
    structure Q = MKTDSCertificates
    structure P = MKTDSExtensionPoints
    structure R = MKTDSExtensionTruth
    structure O = MKTDSExtensionOrder
    open MKTDSExtensionArithmetic MKTDSExtensionSteps MKTDSExtensionSets
    val [k, l, m, n, p, q, t, e] = List.map V ["k", "l", "m", "n", "p", "q", "t", "e"]
    val [vk, vl, vm, vn, vp, vq, vt, ve] = List.map Var [k, l, m, n, p, q, t, e]
    val vh = Var (V "h")
    val [a', b', c'] = List.map V ["a'", "b'", "c'"]
    val [va', vb', vc'] = List.map Var [a', b', c']
    val variable = A.variable
    val [hm, hn, ha, hb, hc, ha', hb', hc'] = List.map point_of [vm, vn, va, vb, vc, va', vb', vc']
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
    fun most_of_less (h1, h2, h3) k_less m_small =          (* k at most c, from |- k < m and |- m at most c, for these three points *)
      impE (at_points O.less_is_most [h1, h3]) (impEs (at_points O.less_most [h1, h2, h3]) [k_less, m_small])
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
            val agrees = below_by (va, vb) (va', vb') m' (fn (hz, h) => impEs (allInE ih hz) [h, most_of_less (hz, hm, hc) h s1, most_of_less (hz, hm, hc') h s2])
            val same = impE (at_points step_is_local [hm, ha, hb, ha', hb']) agrees
          in impIs [concl s1, concl s2] (by [same, correct_at h1 hm s1, correct_at h2 hm s2] (iff (member_of m' (va, vb)) (member_of m' (va', vb')))) end)
        val s1 = assume (at_most vm vc) val s2 = assume (at_most vm vc')
      in all_points [a, b, c, a', b', c', m] (impIs (List.map concl [h1, h2, s1, s2]) (impEs (allInE th hm) [s1, s2])) end
    (* From a set that is correct for all numbers less than c: the numbers up to c to which a rule leads from it are a set that is correct
       up to c. The two sets agree below c, and a step depends on nothing else. *)
    fun next_correct (ha, hb, hc) below use =          (* below: |- step z <-> member z, from |- z in points and |- z < c *)
      with_set (env_of [(F.a_, ha), (F.b_, hb)]) (F.n_, Q.code_step) hc (fn (ha', hb', all_) =>
        let
          val (c, old, new) = (element hc, (element ha, element hb), (element ha', element hb'))
          val correct_ = correct_by (#1 new, #2 new, c) (fn (hx, x_small) =>
            let
              val x = element hx
              val agrees = below_by old new x (fn (hz, z_less) =>
                let val z_small = most_of_less (hz, hx, hc) z_less x_small
                    val z_below = impEs (at_points O.less_most [hz, hx, hc]) [z_less, x_small]
                in by [below (hz, z_below), impE (allInE all_ hz) z_small] (iff (member_of (element hz) old) (member_of (element hz) new)) end)
              val same = impE (at_points step_is_local [hx, ha, hb, ha', hb']) agrees
            in by [same, impE (allInE all_ hx) x_small] (iff (step x new) (member_of x new)) end)
        in use (ha', hb', correct_) end)
    fun some_correct c = ex_in a' points (ex_in b' points (correct (va', vb', c)))
    val correct_sets_exist =
      let
        val claim = R.exists F.a_ (R.exists F.b_ code_correct)
        fun give c (ha, hb, h) = renamed_to (R.says (env_of []) F.c_ claim c)
              (exInI a' (ex_in b' points (correct (va', vb', element c))) ha (exInI b' (correct (element ha, vb', element c)) hb h))
        val start = next_correct (zero_point, zero_point, zero_point) (fn (hz, h) =>
              raa (iff (step (element hz) (zero_, zero_)) (member_of (element hz) (zero_, zero_))) (notE (at_points O.not_less_zero [hz]) h)) (give zero_point)
        fun continue (hm, ih) = cut_members (ih, fn (ha, th) => cut_members (th, fn (hb, h) =>
          let val h_next = point [hm] (next (element hm))
          in next_correct (ha, hb, h_next) (fn (hz, less_) => correct_at h hz (impE (iffE1 (at_points O.next_most [hz, hm])) less_)) (give h_next) end))
        val th = R.induction (env_of []) (F.c_, claim) start continue
      in all_points [c] (renamed_to (some_correct vc) (allInE th hc)) end
  end
end;
