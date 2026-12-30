(* program/mktds/mktds_truth_sentences.ML: theorems of PA about true numbers and correct sets, in the form that the program for true numbers needs.
   Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_decision_programs.ML.dev.md.

   given(u): n_ = u, and the set (a_, b_) is correct up to n_.
   is_true(u): for all n_, if n_ = u, then n_ is a true number; is_untrue(u): the same with "not". [WHY] So a term is only put into an equation. *)
use "mktds/mktds_step_programs.ML";
structure MKTDSTruthSentences =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSNumeralPrograms
    structure A = MKTDSArithmetic
    structure R = MKTDSExtensionTruth
    structure F = MKTDSArithmeticFormulas
    structure G = MKTDSRuleFormulas
    structure K = MKTDSArithmeticBounds
    structure M = MKTDSArithmeticNumbers
    structure X = MKTDSExtensionArithmetic
    structure Y = MKTDSExtensionNumeralSums
    open MKTDSExtensionArithmetic MKTDSExtensionSteps MKTDSExtensionCertificates MKTDSExtensionTruths
    val (element, plus, succ, equal, zero_) = (A.element, A.plus, A.succ, A.equal, A.pa_zero)
    val variable = A.variable
    fun wrong _ = raise MKTDS "truth_sentences"
    val [n, a', b'] = List.map V ["n", "a", "b"]
    val rule_is_truth = all_points [n, a', b'] (impI (correct (va, vb, Var n)) true_is_step)
  in
    val outer = [F.n_, F.a_, F.b_]
    val [xw, xt, xu] = List.map variable (first_names 3)
    val n_is = fn u => equal (variable F.n_) u
    val set_is_correct = A.forall F.c_ (oimp (equal (variable F.c_) (variable F.n_)) code_correct)
    val nothing = oimp code_bot code_bot
    fun given_ u = sy "code_and" [n_is u, set_is_correct]
    fun answer f u = A.forall F.n_ (oimp (n_is u) (f (code_truth (variable F.n_))))
    fun same c = c
    val (is_true, is_untrue) = (answer same, answer oneg)
    (* what three layers for n_, a_ and b_ make of c *)
    fun in_layers u c = A.forall F.n_ (oimp nothing (A.forall F.a_ (oimp nothing (A.forall F.b_ (oimp (given_ u) c)))))

    (* |- the formula is a tree, |- PA proves it, for a formula with the free variables n_, a_, b_. prove: as for sentence *)
    fun open_sentence n c prove =
      let val c = forall_all (first_names n) c
          val (_, th) = Y.by_points (forall_all outer c) (fn q => Y.walk (3 + n) q (fn hs => fn p => Y.given_premises p (fn eqs => fn q => prove (hs, eqs) q)))
          fun at_itself th = case concl th of
              Node (_, _, [_, Node ("code_forall", _, [y, c])]) =>
                let val hy = F.name_of y
                    val hc = R.over [] c
                    val s = allInE (at_with [A.member_set hy] [y] K.substitution_of_itself) (R.plain_is_code hc)
                in A.in_pa [A.member_set hc] c (App (Known (K.instance_of hy (A.variable_term hy) s), Known th)) end
            | _ => wrong ()
      in (MKTDSExtensionReflection.plain_tree (R.over [] c), at_itself (at_itself (at_itself th))) end

    (* what these formulas say in a complete extension: h: |- n = u and the set is correct up to n *)
    fun set_correct hn h = impE (allInE (andE2 h) hn) (refl (element hn))
    fun is_member hs h small = impEs (at_points members_are_true hs) [h, small]
    val number_is_given = open_sentence 1 (oimp (given_ xw) (n_is xw)) (fn (_, [h]) => (fn _ => andE1 h) | _ => wrong)
    fun checked_goal make = open_sentence 3 (oimp (equal (plus xw (succ xt)) xu) (oimp (given_ xu) (oimp (answer make xw) (make (G.code_checked xw)))))
      (fn (hs as [hn, ha, hb, hw, ht, hu], [e, h, truth]) => (fn q =>
         let
           val (n, w, t) = (element hn, element hw, element ht)
           val small = X.most_intro (X.next w, n) ht (X.combine hs [(X.one_, e), (X.one_, sym (andE1 h))] (X.sum (X.next w) t, n))
           val at_most_ = X.most_intro (w, n) (X.point hs (X.next t)) (X.combine hs [(X.one_, e), (X.one_, sym (andE1 h))] (X.sum w (X.next t), n))
           val i = is_member [ha, hb, hn, hw] (set_correct hn h) at_most_
           val answer_ = impE (allInE truth hw) (refl w)
           val u = checked w n (element ha, element hb)
         in case q of
              Node ("Not", _, _) => notI u (notE answer_ (impE (iffE1 i) (andE2 (open_def_with [] (assume u)))))
            | _ => close_def_with [] u (andI2 small (impE (iffE2 i) answer_)) end) | _ => wrong)
    val (smaller_is_true, smaller_is_untrue) = (checked_goal same, checked_goal oneg)
    val larger_is_unchecked = open_sentence 3 (oimp (equal (plus xu xt) xw) (oimp (given_ xu) (oneg (G.code_checked xw))))
      (fn (hs as [hn, _, _, hw, ht, _], [e, h]) => (fn q => case q of
           Node ("Not", _, [u]) => notI u (X.with_most (andE1 (open_def_with [] (assume u))) (fn (hj, e') =>
             X.absurd (bot ()) (hj :: hs) [(X.one_, e'), (X.one_, andE1 h), (X.one_, e)] (X.sum (element hj) (element ht))))
         | _ => wrong ()) | _ => wrong)
    (* what a rule leads to, or not, for each such set, is true, or not *)
    fun decided_by_rules make =
      sentence 1 (oimp (in_layers xw (make MKTDSTrueNumbers.code_step)) (answer make xw)) (fn (_, [h]) => (fn q => case q of
          Node (_, [x], [_, Node (_, _, [_, _])]) =>
            let
              val z = fresh () val hz = X.point_of (Var z)
              val (e, goal) = case put [] (Var z) x (case q of Node (_, _, [_, p]) => p | _ => wrong ()) of Node (_, _, [e, g]) => (assume e, g) | _ => wrong ()
              val trivial = impI (bot ()) (assume (bot ()))
              val th = members (allInE correct_sets_exist hz, fn (ha, th) => members (th, fn (hb, correct_) =>
                let
                  val c = fresh ()
                  val hc = X.point_of (Var c) val ec = assume (eq (Var c) (Var z))
                  val upto = impI (concl ec) (move (fn w => correct (element ha, element hb, w)) (sym ec) correct_)
                  val step1 = allInE (impE (allInE (impE (allInE h hz) trivial) ha) trivial) hb
                  val premise = case concl step1 of Node (_, _, [Node (_, _, [_, p]), _]) => p | _ => wrong ()
                  val step_ = impE step1 (andI2 e (renamed_to premise (allInI c points upto)))
                in by [impE (at_points rule_is_truth [hz, ha, hb]) correct_, step_] goal end))
            in renamed_to q (allInI z points (impI (concl e) th)) end
        | _ => wrong ()) | _ => wrong)
    val (rules_give_true, rules_give_untrue) = (decided_by_rules same, decided_by_rules oneg)
  end
end;
