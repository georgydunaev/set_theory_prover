(* program/mktds/mktds_extension_truths.ML: the true numbers of a complete extension, and the rules that lead to them.
   Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_complete_extensions.ML.dev.md.

   isTrueIn(h, n): n is in the set of some certificate. n is true exactly if a rule leads to n from smaller true numbers. *)
use "mktds/mktds_extension_certificates.ML";
structure MKTDSExtensionTruths =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes
    structure A = MKTDSArithmetic
    structure F = MKTDSArithmeticFormulas
    structure J = MKTDSJudgements
    structure P = MKTDSExtensionPoints
    structure R = MKTDSExtensionTruth
    open MKTDSExtensionArithmetic MKTDSExtensionSteps MKTDSExtensionCertificates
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
    val [hk, hm, hn, hp, ha, hb, hc, hd_] = List.map point_of [vk, vm, vn, vp, va, vb, vc, vd]
    val pair_ = R.point_pair
  in
    (* ---- true numbers ---- *)
    val [x1, x2, x3] = List.map R.number [1, 2, 3]
    fun true_by n (a, b, c) = conj (correct (a, b, c)) (conj (at_most n c) (member_of n (a, b)))
    fun some_true n = ex_in x1 points (ex_in x2 points (ex_in x3 points (true_by n (Var x1, Var x2, Var x3))))
    val () = define_form ("isTrueIn", ["h", "n"], some_true vn)
    fun is_true n = sy "isTrueIn" [vh, n]
    val () = define_term ("code_truth", ["t"], R.exists F.a_ (R.exists F.b_ (R.exists F.c_ (sy "code_and" [code_correct,
          sy "code_and" [code_most vt (variable F.c_), code_member vt (variable F.a_, variable F.b_)]]))))
    val () = constructors := !constructors @ ["code_truth"]
    fun code_truth t = sy "code_truth" [t]                                             (* t without the variables a_, b_, c_ and d_ *)
    val () = R.atoms := named_atom "code_truth" (fn _ => fn q =>
      let fun number_in q = case q of
              Node ("ExIn", [x], [_, q]) => let val (xs, n) = number_in q in (x :: xs, n) end
            | Node (_, _, [_, Node (_, _, [Node (_, _, [_, n, _]), _])]) => ([], n) | _ => raise MKTDS "code_truth"
          val (xs, n) = number_in q
      in iffI (fold xs (is_true n)) (unfold xs (is_true n)) end) :: !R.atoms
    val _ = R.reading (R.environment_of [(F.n_, hn)]) (code_truth (variable F.n_))
    fun true_intro n (ha, hb, hc) h =
      close_def_with [x1, x2, x3] (is_true n) (exInI x1 (ex_in x2 points (ex_in x3 points (true_by n (Var x1, Var x2, Var x3)))) ha
        (exInI x2 (ex_in x3 points (true_by n (element ha, Var x2, Var x3))) hb (exInI x3 (true_by n (element ha, element hb, Var x3)) hc h)))
    (* in a correct set up to c: the members up to c are the true numbers *)
    val members_are_true = all_points [a, b, c, n] (
      let
        val (h, small) = (assume (correct (va, vb, vc)), assume (at_most vn vc))
        val out = impI (is_true vn) (members (open_def_with [x1, x2, x3] (assume (is_true vn)), fn (h1, th) => members (th, fn (h2, th) => members (th, fn (h3, th) =>
          let val [own, small', d] = parts 3 th
          in impE (iffE1 (impEs (at_points correct_sets_agree [h1, h2, h3, ha, hb, hc, hn]) [own, h, small', small])) d end))))
        val back = impI (member_of vn (va, vb)) (true_intro vn (ha, hb, hc) (andIs [h, small, assume (member_of vn (va, vb))]))
      in impIs [concl h, concl small] (iffI back out) end)
    val () = define_form ("isReachedIn", ["h", "p", "n"], conj (less vp vn) (is_true vp))
    fun reached p n = sy "isReachedIn" [vh, p, n]
    (* For each rule the formula reached_by: n is its conclusion for some points up to n, and the numbers of its premises are reached. For a set that
       is correct up to n it says the same as the rule. *)
    fun swap_leaves u = case u of
        Node ("isCheckedIn", _, [_, p, n, _, _]) => reached p n
      | Node (s, xs, us) => if List.exists (fn s' => s = s') ["And", "Or", "ExIn"] then Node (s, xs, List.map swap_leaves us) else u | _ => u
    val h_correct = assume (correct (va, vb, vn))
    val own = at_points most_reflexive [hn]
    fun known hz small = impEs (at_points members_are_true [ha, hb, hn, hz]) [h_correct, small]
    val rules_reach =
      let
        val leaf_law =        (* [WHY] once with a variable, not for each premise with its long term *)
          let val (u, v) = (sy "isCheckedIn" [vh, vp, vn, va, vb], reached vp vn)
              val less_ = assume (less vp vn)
              val i = impI (concl less_) (known hp (with_most less_ (fn (hj, e) => most_intro (vp, vn) (point [hj] (next (element hj)))
                        (combine [hp, hj, hn] [(one_, e)] (sum vp (next (element hj)), vn)))))
          in allInI p points (by [iffI (unfold [] u) (fold [] u), iffI (unfold [] v) (fold [] v), i] (iff u v)) end
        fun leaf (Node ("isCheckedIn", _, [_, p, _, _, _])) _ = allInE leaf_law (point [] p)
          | leaf _ _ = raise MKTDS "rules_reach"
      in List.map (fn (r, meaning) =>
           let val p = #2 (F.sides meaning)
           in (r, F.iff_trans meaning (congruence leaf p (swap_leaves p))) end) rule_meanings end
    val true_is_step = by [known hn own, correct_at h_correct hn own] (iff (is_true vn) (step vn (va, vb)))
    val any_rule = F.iff_trans true_is_step step_meaning                       (* n is true <-> one of the rules holds *)
    fun with_correct goal th =          (* removes a and b, and the hypothesis that they are correct up to n *)
      members (allInE correct_sets_exist hn, fn (h1, th') => members (th', fn (h2, h) =>
        impE (allInE (allInI b points (allInE (allInI a points (impI (concl h_correct) th)) h1)) h2) h))
    (* |- each member of the nested "or" implies the whole, from |- the rest implies it. [WHY] orI for each rule by itself is quadratic in the number
       of rules, and took most of the time of this library. *)
    fun members_imply th = case concl th of
        Node (_, _, [Node ("Or", _, [u, v]), _]) =>
          let val (hu, hv) = (assume u, assume v)
          in impI u (impE th (orI1 v hu)) :: members_imply (impI v (impE th (orI2 u hv))) end
      | _ => [th]
    val leading = let val q = #2 (F.sides any_rule) in members_imply (impI q (impE (iffE2 any_rule) (assume q))) end
    (* |- all n. reached_by(n) --> n is true *)
    fun rule_leads ((name, i), leads) =
      let
        val q = #2 (F.sides i)
        val h = assume q
        val th = impE leads (impE (iffE2 i) h)
      in (name, all_points [n] (impI q (with_correct (is_true vn) th))) end
    val rules_lead = List.map (fn ((r : J.rule, i), leads) => rule_leads ((#name r, i), leads)) (ListPair.zipEq (rules_reach, leading))
  end
end;
