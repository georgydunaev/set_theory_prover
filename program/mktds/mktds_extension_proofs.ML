(* program/mktds/mktds_extension_proofs.ML: what the formulas for proofs say in a complete extension. Load after
   mktds_extension_arithmetic.ML. Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_complete_extensions.ML.dev.md.

   isTrueIn(h, n): some certificate of the extension has n in its set. This class of points is closed under the rules of
   mktds_judgements.ML, and each member is reached by a rule from smaller members. *)
structure MKTDSExtensionProofs =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes
    structure A = MKTDSArithmetic
    structure F = MKTDSArithmeticFormulas
    structure G = MKTDSRuleFormulas
    structure J = MKTDSJudgements
    structure Q = MKTDSCertificates
    structure P = MKTDSExtensionPoints
    structure R = MKTDSExtensionTruth
    structure L = MKTDSExtensionArithmetic
    structure Model = MKTDSArithmeticModel
    open MKTDSExtensionArithmetic
    val [k, l, m, n, p, q, t] = List.map V ["k", "l", "m", "n", "p", "q", "t"]
    val [vk, vl, vm, vn, vp, vq, vt] = List.map Var [k, l, m, n, p, q, t]
    val vh = Var (V "h")
    val [a', b', c'] = List.map V ["a'", "b'", "c'"]
    val [va', vb', vc'] = List.map Var [a', b', c']
    val element = A.element
    val points = P.points
    val variable = A.variable
    fun move f e th = let val z = fresh () in impE (replace z (f (Var z)) e) th end
    fun members (th, k) = obtain th (fn (_, h) => k (andE1 h, andE2 h))
    fun point_of v = assume (mem v points)
    fun sides i = F.sides i
  in
    (* ---- "p is less than n, and in the set" ---- *)
    val () = define_form ("isCheckedIn", ["h", "p", "n", "a", "b"], conj (less vp vn) (member_of vp (va, vb)))
    fun checked p n (a, b) = sy "isCheckedIn" [vh, p, n, a, b]
    (* the reading "for some k up to n, p + S(k) = n, and for some k up to a, modulus * k = a", and what it says *)
    fun checked_reading (hp, hn, ha, hb) q =
      let
        val (p, n, a, b) = (element hp, element hn, element ha, element hb)
        val hs = [hp, hn, ha, hb]
        val small = checked p n (a, b)
        val (q1, q2) = case q of Node (_, _, [q1, q2]) => (q1, q2) | _ => raise MKTDS "checked_reading"
        fun some q hk e_bound e = case q of Node (_, [x], [_, body]) => exInI x body hk (andI2 e_bound e) | _ => raise MKTDS "checked_reading"
        val h = assume q
        val out = close_def_with [] small (andI2
          (members (andE1 h, fn (hk, th) => most_intro (next p, n) hk (trans (ring (hk :: hs) (sum (next p) (element hk)) (sum p (next (element hk)))) (andE2 th))))
          (members (andE2 h, fn (hk, th) => divides_intro (modulus p b, a) hk (andE2 th))))
        val h' = open_def_with [] (assume small)
        val back = andI2
          (with_most (andE1 h') (fn (hk, e) => let val k' = element hk in
             some q1 hk (most_intro (k', n) (point hs (next p)) (trans (ring (hk :: hs) (sum k' (next p)) (sum (next p) k')) e))
               (trans (ring (hk :: hs) (sum p (next k')) (sum (next p) k')) e) end))
          (with_quotient (andE2 h') (fn (hk, e) => let val k' = element hk val rest = product (product (next p) b) k' in
             some q2 hk (most_intro (k', a) (point (hk :: hs) rest) (trans (ring (hk :: hs) (sum k' rest) (product (modulus p b) k')) e)) e end))
      in iffI (impI q out) (impI small back) end
    fun point_named (env : R.environment) x = #2 (R.value_in env x)
    fun value_point env u =            (* |- the value of the term u is a point, from those of the names *)
      point (List.map (fn (_, (_, hm)) => hm) (#values env)) (value_at env u)
    val () = R.atoms := named_atom "code_checked" (fn env => fn q =>
      let val (hn, ha, hb) = (point_named env F.n_, point_named env F.a_, point_named env F.b_)
          val p = case q of Node (_, _, [Node (_, _, [_, Node (_, _, [_, Node (_, _, [Node (_, _, [_, p, _]), _])])]), _]) => p | _ => raise MKTDS "code_checked"
      in checked_reading (point (List.map (#2 o #2) (#values env)) p, hn, ha, hb) q end) :: !R.atoms

    (* ---- one step ---- *)
    val [hn, ha, hb, hc] = List.map point_of [vn, va, vb, vc]
    val short_env = R.environment_of [(F.n_, hn), (F.a_, ha), (F.b_, hb)]
    val s0 = R.assignment_name (#hs short_env)
    val () = define_form ("isStepIn", ["h", "n", "a", "b"], R.holds Q.code_step s0)
    fun step n (a, b) = sy "isStepIn" [vh, n, a, b]
    val (step_meaning, step_general) =
      let
        val hs = assume (R.assignment vs)
        fun value_ (x, h) = (x, (assume (eq (Model.row vs x) (element h)), h))
        val values = List.map value_ [(F.n_, hn), (F.a_, ha), (F.b_, hb)]
        val env : R.environment = {hs = hs, values = values, depth = 0}
        val th = R.reading env Q.code_step
        fun in_general th = allI s (impIs (concl hs :: List.map (fn (_, (e, _)) => concl e) values) th)
        val own = impEs (impE (allE s0 (in_general th)) (#hs short_env)) (List.map (fn x => #1 (R.value_in short_env x)) [F.n_, F.a_, F.b_])
        val meaning = F.iff_trans (iffI (unfold [] (step vn (va, vb))) (fold [] (step vn (va, vb)))) own
        val back = iffI (iffE2 meaning) (iffE1 meaning)
      in (meaning, all_points [n, a, b] (in_general (F.iff_trans th back))) end
    val () = R.atoms := ("code_step", fn env : R.environment => fn _ =>
      let val [(e1, h1), (e2, h2), (e3, h3)] = List.map (R.value_in env) [F.n_, F.a_, F.b_]
      in impEs (allE (R.assignment_name (#hs env)) (at_points step_general [h1, h2, h3])) [#hs env, e1, e2, e3] end) :: !R.atoms
    (* the step depends only on the members below n *)
    fun agree_below n (a, b) (a', b') = all_in k points (imp (less vk n) (iff (member_of vk (a, b)) (member_of vk (a', b'))))
    val step_is_local =
      let
        val [ha', hb'] = List.map point_of [va', vb']
        val agrees = assume (agree_below vn (va, vb) (va', vb'))
        fun leaf (u as Node ("isCheckedIn", _, [_, p, _, _, _])) u' =
              let val hp = point [] p
                  val here = allInE agrees hp
              in by [iffI (unfold [] u) (fold [] u), iffI (unfold [] u') (fold [] u'), here] (iff u u') end
          | leaf _ _ = raise MKTDS "step_is_local"
        val other = allInE (allInI a points (allInE (allInI b points step_meaning) hb')) ha'
        val same = congruence leaf (#2 (sides step_meaning)) (#2 (sides other))
      in all_points [n, a, b, a', b'] (impI (concl agrees) (F.iff_trans step_meaning (F.iff_trans same (iffI (iffE2 other) (iffE1 other))))) end
  end
end;
