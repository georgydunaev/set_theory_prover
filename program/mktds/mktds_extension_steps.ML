(* program/mktds/mktds_extension_steps.ML: what the formula code_step says in a complete extension.
   Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_complete_extensions.ML.dev.md.

   isStepIn(h, n, a, b): a rule leads to n from numbers that are smaller than n and in the set that a and b name. *)
use "mktds/mktds_extension_arithmetic.ML";
structure MKTDSExtensionSteps =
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

    (* ---- the rules, and one step ----
       [WHY] A theorem for each rule: one formula with all rules has thousands of symbols, and each proof step with it is slow. *)
    val [hn, ha, hb, hc] = List.map point_of [vn, va, vb, vc]
    val short_env = R.environment_of [(F.n_, hn), (F.a_, ha), (F.b_, hb)]
    val s0 = R.assignment_name (#hs short_env)
    val () = define_form ("ruleHoldsIn", ["h", "c", "n", "a", "b"], R.holds vc s0)
    fun rule_holds c n (a, b) = sy "ruleHoldsIn" [vh, c, n, a, b]
    (* for the formula c of a rule: |- rule_holds c n (a, b) <-> what it says; and the reading of c in any environment as rule_holds *)
    val hs = assume (R.assignment vs)
    fun value_ (x, h) = (x, (assume (eq (Model.row vs x) (element h)), h))
    val values = List.map value_ [(F.n_, hn), (F.a_, ha), (F.b_, hb)]
    val env : R.environment = {hs = hs, values = values, depth = 0}
    fun meaning_of c =
      let
        val th = R.reading env c
        fun in_general th = allI s (impIs (concl hs :: List.map (fn (_, (e, _)) => concl e) values) th)
        val own = impEs (impE (allE s0 (in_general th)) (#hs short_env)) (List.map (fn x => #1 (R.value_in short_env x)) [F.n_, F.a_, F.b_])
        val short = rule_holds c vn (va, vb)
        val meaning = F.iff_trans (iffI (unfold [] short) (fold [] short)) own
      in (meaning, all_points [n, a, b] (in_general (F.iff_trans th (iffI (iffE2 meaning) (iffE1 meaning))))) end
    fun add_atom (f, general) = R.atoms := (f, fn env : R.environment => fn _ =>
      let val [(e1, h1), (e2, h2), (e3, h3)] = List.map (R.value_in env) [F.n_, F.a_, F.b_]
      in impEs (allE (R.assignment_name (#hs env)) (at_points general [h1, h2, h3])) [#hs env, e1, e2, e3] end) :: !R.atoms
    val rule_meanings = List.map (fn r => let val (meaning, general) = meaning_of (G.rule_code r) in (add_atom (G.rule_symbol r, general); (r, meaning)) end) J.rules
    fun step n (a, b) = rule_holds Q.code_step n (a, b)
    val (step_meaning, step_general) = meaning_of Q.code_step                   (* one of the rules holds *)
    val () = add_atom ("code_step", step_general)
    (* a rule depends only on the members below n *)
    fun agree_below n (a, b) (a', b') = all_in k points (imp (less vk n) (iff (member_of vk (a, b)) (member_of vk (a', b'))))
    val [ha', hb'] = List.map point_of [va', vb']
    val agrees = assume (agree_below vn (va, vb) (va', vb'))
    fun other_set th = allInE (allInI a points (allInE (allInI b points th) hb')) ha'
    val rules_are_local =
      let
        fun leaf (u as Node ("isCheckedIn", _, [_, p, _, _, _])) u' =
              let val here = allInE agrees (point [] p)
              in by [iffI (unfold [] u) (fold [] u), iffI (unfold [] u') (fold [] u'), here] (iff u u') end
          | leaf _ _ = raise MKTDS "rules_are_local"
      in List.map (fn (r, meaning) =>
           let val other = other_set meaning
               val same = congruence leaf (#2 (sides meaning)) (#2 (sides other))
           in F.iff_trans meaning (F.iff_trans same (iffI (iffE2 other) (iffE1 other))) end) rule_meanings end
    val step_is_local =
      let
        val other = other_set step_meaning
        fun leaf p q = valOf (List.find (fn th => concl th = iff p q) rules_are_local)
        val same = congruence leaf (#2 (sides step_meaning)) (#2 (sides other))
      in all_points [n, a, b, a', b'] (impI (concl agrees) (F.iff_trans step_meaning (F.iff_trans same (iffI (iffE2 other) (iffE1 other))))) end
  end
end;
