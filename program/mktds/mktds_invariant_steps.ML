(* program/mktds/mktds_invariant_steps.ML: Peano arithmetic proves how the number goes up to which a truth formula meets Tarski's conditions: it starts
   at 0, and it goes up by one with each step. Untrusted: every theorem is a value of MKTDSPedestal.thm.
   Choices: mktds_invariant_statements.ML.dev.md.

   agreesUpTo(h, t, n): t meets Tarski's conditions at each formula c with a number at most n, and each assignment e. *)
use "mktds/mktds_complete_extensions.ML";
use "mktds/mktds_extension_arithmetic.ML";
use "mktds/mktds_extension_assignments.ML";
use "mktds/mktds_extension_inversion.ML";
use "mktds/mktds_extension_numerals.ML";
use "mktds/mktds_extension_order.ML";
use "mktds/mktds_extension_points.ML";
use "mktds/mktds_extension_proofs.ML";
use "mktds/mktds_extension_provability.ML";
use "mktds/mktds_extension_rules.ML";
use "mktds/mktds_extension_sets.ML";
use "mktds/mktds_extension_truth.ML";
use "mktds/mktds_extension_truth_clauses.ML";
use "mktds/mktds_extension_values.ML";
use "mktds/mktds_truth_definitions.ML";
use "mktds/mktds_invariant_statements.ML";
structure MKTDSInvariantSteps =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure F = MKTDSArithmeticFormulas
    structure Model = MKTDSArithmeticModel
    structure O = MKTDSExtensionOrder
    structure P = MKTDSExtensionPoints
    structure R = MKTDSExtensionTruth
    structure S = MKTDSInvariantStatements
    structure W = MKTDSExtensionValues
    open MKTDSExtensionArithmetic MKTDSExtensionRules MKTDSExtensionInversion MKTDSExtensionProofs MKTDSExtensionProvability MKTDSExtensionNumerals
         MKTDSExtensionSets MKTDSExtensionAssignments MKTDSTruthDefinitions MKTDSExtensionTruthClauses
    val pair_ = R.point_pair
    val (c, e, n, s, t, u, x) = (V "c", V "e'", V "n'", V "s'", V "t", V "u'", V "x")
    val [vc, ve, vn, vs, vt, vu, vx] = List.map Var [c, e, n, s, t, u, x]
    val [hc, he, hn, hx] = List.map point_of [vc, ve, vn, vx]
    val (ht, hu) = (assume (mem vt R.plain_codes), assume (mem vu R.plain_codes))
  in
    (* |- the formula t is uniform, for a variable t: a hypothesis *)
    val h_uniform = assume (uniform vt)
    fun formula_facts t = (R.over [assume (mem t R.plain_codes)] (truth_from t), impE (allInE truth_is_uniform (assume (mem t R.plain_codes))) (assume (uniform t)))
    val () = define_form ("agreesUpTo", ["h", "t", "n'"],
          all_in c points (all_in e points (imp (at_most vc vn) (iff (holds_at vt (pair_ vc ve)) (true_from vt (pair_ vc ve))))))
    fun agrees_up_to t n = sy "agreesUpTo" [vh_, t, n]
    val () = R.atoms := ("code_agrees_up_to", fn env : R.environment => fn us =>
      let
        val (t, u) = (case us of [t, u] => (t, u) | _ => raise MKTDS "code_agrees_up_to")
        val d = R.definition (sy "code_agrees_up_to" us)
        val i = R.reading env (definiens d)
        val (plain_, both) = formula_facts t
        val i = cut (andE1 both) (cut plain_ i)
        val p = agrees_up_to t (value_at env u)
        val ys = body_variables p
        fun leaf q _ = (case q of
              Node (_, _, [_, _, w]) => let val th = allInE (andE2 both) (point [] w)
                in if #1 (F.sides th) = q then th else raise MKTDS "code_agrees_up_to" end
            | _ => raise MKTDS "code_agrees_up_to")
        val j = congruence leaf (#2 (F.sides i)) (right_side (unfold ys p))
      in move (fn w => iff (R.holds w (R.assignment_name (#hs env))) p) (sym d) (F.iff_trans i (F.iff_trans j (iffI (fold ys p) (unfold ys p)))) end) :: !R.atoms
    (* from |- t agrees up to n, |- c and e are points, |- c is at most n: |- t is true of c at e <-> it is so from t *)
    fun agreement h (hc, he, small) = impE (allInE (allInE (opened_fresh h) hc) he) small
    fun agreement_intro t hn prove =
      let val (hc, he) = (new_point (), new_point ())
          val small = assume (at_most (element hc) (element hn))
      in folded_ (agrees_up_to t (element hn)) (allInI (name_of hc) points (allInI (name_of he) points (impI (concl small) (prove (hc, he, small))))) end

    (* ---- true_from asks about the parts only ----
       same_below t u n: t and u say the same of the formulas with a number smaller than n *)
    fun same_below t u n = all_in x points (all_in e points (imp (less vx n) (iff (holds_at t (pair_ vx ve)) (holds_at u (pair_ vx ve)))))
    (* the ways to a true formula with a number c that stays: use gets the number i of the way, the points of its variables, |- the pair of c and e =
       the pair of the shape i and an assignment, and what the way says *)
    fun by_shape goal h use =
      let fun way i p = with_points_ (if i = 0 then 4 else 3) (assume p) (fn hs => fn th => use (i, hs, andE1 th, andE2 th))
      in case opened_fresh h of th => (case concl th of
          Node (_, _, [p, q as Node (_, _, [q1, q2])]) => orE2 th (way 0 p) (orE2 (assume q) (way 1 q1) (way 2 q2))
        | _ => raise MKTDS "by_shape") end
    (* |- true_from t u, from the points of the way i and the proof of what it says: prove gets the statement *)
    fun in_shape i goal hs prove =
      let val q = body_of goal
          val (p, wrap) = case q of
              Node (_, _, [p0, q' as Node (_, _, [p1, p2])]) => List.nth ([(p0, orI1 q'), (p1, fn th => orI2 p0 (orI1 p2 th)), (p2, fn th => orI2 p0 (orI2 p1 th))], i)
            | _ => raise MKTDS "in_shape"
      in folded_ goal (wrap (intro_ p hs prove)) end
    fun close_same_at t u hc prove =          (* prove gets |- x and f are points and |- x < c *)
      let val (hx, hf) = (new_point (), new_point ())
          val less_ = assume (less (element hx) (element hc))
          val th = allInI (name_of hx) points (allInI (name_of hf) points (impI (concl less_) (prove (hx, hf, less_))))
      in renamed_to (same_below t u (element hc)) th end
    val parts_decide_one_way =
      let
        val h = assume (same_below vt vu vc)
        val p = true_from vt (pair_ vc ve)
        val goal = true_from vu (pair_ vc ve)
        val th = by_shape goal (assume p) (fn (i, hs, e_, says) =>
          let
            val hs' = hs @ [hc, he]
            val shape = (case concl e_ of Node (_, _, [_, Node (_, _, [_, c', _])]) => c' | _ => raise MKTDS "parts_decide")
            val f = (case concl e_ of Node (_, _, [_, Node (_, _, [_, _, f])]) => f | _ => raise MKTDS "parts_decide")
            val e_c = andE1 (impE (at_points pair_is_injective [hc, he, point hs' shape, point hs' f]) e_)
            fun leaf (Node (_, _, [_, _, Node (_, _, [_, a, f'])])) _ =
                  let val less_ = move (less a) (sym e_c) (O.less_by [] (a, shape)) in impE (allInE (allInE h (point hs' a)) (point hs' f')) less_ end
              | leaf _ _ = raise MKTDS "parts_decide"
          in in_shape i goal hs (fn q => case q of
               Node (_, _, [_, q']) => andI2 e_ (impE (iffE1 (congruence leaf (concl says) q')) says) | _ => raise MKTDS "parts_decide") end)
      in all_points [c, e] (impI (concl h) (impI p th)) end
    val parts_decide =
      let val h = assume (same_below vt vu vc)
          val back = close_same_at vu vt hc (fn (hx, hf, less_) => let val i = impE (allInE (allInE h hx) hf) less_ in iffI (iffE2 i) (iffE1 i) end)
          val general = allIs [t, u] parts_decide_one_way
          fun way ts h = impE (at_points (at ts general) [hc, he]) h
      in all_points [c, e] (impI (concl h) (by [way [vt, vu] h, way [vu, vt] back] (iff (true_from vt (pair_ vc ve)) (true_from vu (pair_ vc ve))))) end

    (* ---- the next truth formula ---- *)
    val names_ = [S.first_name, S.second_name]
    (* next_truth(p, t) is uniform if t is, and says at x what is true from t *)
    val next_truth_meanings = List.map (fn p =>
      let
        val c = S.next_truth p vt
        val hs_ = assume (R.assignment vs)
        val (plain_, both) = formula_facts vt
        val own = allInE (andE2 both) hx
        fun meaning env =
          let val i = cut (andE1 both) (cut plain_ (R.reading (R.extended env (F.n_, hx)) c))
              val q = #2 (F.sides i)
              val goal = true_from vt vx
              val out = impI q (impE (iffE1 own) (impE (allInE (assume q) hx) (refl vx)))
              val k = fresh () val hk = point_of (Var k) val e = assume (eq (Var k) vx)
              val back = impI goal (renamed_to q (allInI k points (impI (concl e) (move (holds_at (truth_from vt)) (sym e) (impE (iffE2 own) (assume goal))))))
          in F.iff_trans i (iffI out back) end
        val at_0 = meaning (R.environment_of [])
        val u = holds_at c vx
        val at_0 = F.iff_trans (iffI (unfold [] u) (fold [] u)) at_0
        val any = F.iff_trans (meaning {hs = hs_, values = [], depth = 0}) (iffI (iffE2 at_0) (iffE1 at_0))
        val th = close_def_with [s, x] (uniform c) (allI s (impI (concl hs_) (allInI x points any)))
      in (p, allInI t R.plain_codes (impI (concl h_uniform) (andI2 th (allInI x points at_0)))) end) names_
    fun next_facts p ht hu = impE (allInE (#2 (valOf (List.find (fn (q, _) => q = p) next_truth_meanings))) ht) hu

    (* ---- in an extension: how the number goes up ----
       u is the next formula after t: it says what is true from t *)
    val follows_ = assume (all_in x points (iff (holds_at vu vx) (true_from vt vx)))
    fun follow w = allInE follows_ (point [] w)
    (* what u says of c, if t and u say the same of the smaller formulas *)
    fun next_agrees (hc, he) same =
      let val i = impE (at_points parts_decide [hc, he]) same
      in F.iff_trans (follow (pair_ (element hc) (element he))) i end
    fun none_is_less hx h = with_most h (fn (hk, e) => absurd (bot ()) [hx, hk] [(one_, e)] (sum (element hx) (element hk)))
    val agreement_starts =         (* u agrees up to 0 *)
      let val th = agreement_intro vu zero_point (fn (hc, he, small) => next_agrees (hc, he) (close_same_at vt vu hc (fn (hx, hf, less_) =>
            let val e = impE (at_points only_zero [hc]) small
            in raa (iff (holds_at vt (pair_ (element hx) (element hf))) (holds_at vu (pair_ (element hx) (element hf)))) (none_is_less hx (move (less (element hx)) e less_)) end)))
      in impI (concl follows_) th end
    val h_agrees = assume (agrees_up_to vt vn)
    fun goes_up n' to_old =         (* to_old: from |- x < c and |- c at most n', |- x is at most n *)
      let val th = agreement_intro vu (point [hn] n') (fn (hc, he, small) => next_agrees (hc, he) (close_same_at vt vu hc (fn (hx, hf, less_) =>
            let val i = agreement h_agrees (hx, hf, to_old (hx, hc) less_ small)
                val j = follow (pair_ (element hx) (element hf))
            in F.iff_trans i (iffI (iffE2 j) (iffE1 j)) end)))
      in all_points [n] (impIs [concl follows_, concl h_agrees] th) end
    val agreement_goes_up = goes_up (next vn) (fn (hx, hc) => fn less_ => fn small =>        (* x < c, c at most S(n): S(x) at most S(n) *)
          with_most (impEs (at_points O.most_most [point [hx] (next (element hx)), hc, point [hn] (next vn)]) [less_, small]) (fn (hk, e) =>
            most_intro (element hx, vn) hk (impE (at_points P.next_injective [point [hx, hk] (sum (element hx) (element hk)), hn])
              (trans (sym (at_points next_sum [hx, hk])) e))))
    val agreement_is_kept = goes_up vn (fn (hx, hc) => fn less_ => fn small =>
          impEs (at_points O.most_most [hx, hc, hn]) [impE (at_points O.less_is_most [hx, hc]) less_, small])

    (* ---- formulas that are uniform in each complete extension ---- *)
    val complete = MKTDSCompleteExtensions.complete
    fun uniform_everywhere t = all (V "h") (imp (complete vh_) (uniform t))
    fun uniform_here h = impE (allE vh_ h) (assume (complete vh_))
    (* |- c is uniform, if prove gives |- with_values(c, s) = d for each s with the value x of n_, where d is one code for all s *)
    fun uniform_by c prove =
      let
        val hs_ = assume (R.assignment vs)
        val here = holds_at c vx
        fun at_ h =
          let val s0 = R.updated h (is_set [] F.n_) hx
              val u = R.holds c (R.assignment_name s0)
          in F.iff_trans (iffI (unfold [] u) (fold [] u)) (move (fn w => iff (mem (values_at s0 c) vh_) (mem w vh_)) (prove h s0) (iff_same (mem (values_at s0 c) vh_))) end
        val i = by [at_ hs_, at_ R.none_for_all, unfold [] here, fold [] here] (iff (R.holds c (Model.update vs F.n_ vx)) here)
        val th = close_def_with [s, x] (uniform c) (allI s (impI (concl hs_) (allInI x points i)))
      in allI (V "h") (impI (complete vh_) (MKTDSFreshNames.given_consistency th)) end
    and values_at hs c = W.with_values c (R.assignment_name hs)
    val falsity_is_uniform = uniform_by code_bot (fn _ => fn hs =>
          at_with [R.set_of_assignment hs] [R.assignment_name hs] (#2 (valOf (List.find (fn (g, _) => g = "code_bot") W.symbol_lemmas))))
    val letter_is_uniform =
      let
        val (sign, x_n) = (sy "letter_sign" [], A.variable F.n_)
        val d = R.definition sign
        val y0 = (case definiens d of Node (_, _, [y0]) => y0 | _ => raise MKTDS "letter_is_uniform")
      in uniform_by S.letter (fn h => fn hs =>
           let
             val s0 = R.assignment_name hs
             val sets = [R.set_of_assignment hs, R.set_of_assignment h]
             fun at_ us th = at_with (List.map (is_set sets) us) us th
             fun values c = W.with_values c s0
             val e = trans (cong values (R.definition S.letter)) (at_ [sign, x_n, s0] W.values_of_application)
             val e1 = trans (trans (cong values d) (at_ [y0, s0] W.values_of_constant)) (sym d)
             val row_ = at_with (is_set [] F.n_ :: A.member_set hx :: sets) [R.assignment_name h, F.n_, vx] Model.update_same
             val e2 = trans (at_ [F.n_, s0] W.values_of_variable) (trans (cong (W.value_or F.n_) row_)
                   (impE (allE vx (allE F.n_ W.value_of_some)) (allInE R.points_are_not_empty hx)))
           in trans e (trans (cong (fn w => code_app w (values x_n)) e1) (cong (code_app sign) e2)) end) end

    (* ---- in Peano arithmetic ---- *)
    (* |- PA proves c, from |- c in plain_codes and |- c holds in h *)
    fun proved hc th = MKTDSFreshNames.given_consistency (MKTDSExtensionProvability.by_completeness (R.plain_is_code hc)
          (impE (iffE1 (R.holds_is_member (R.plain_is_code hc))) th))
    (* PA proves the statement c about t; hu: |- t is uniform in each h. prove gets what c says in h, and what each next formula in ps is there *)
    fun about ht hu ps c prove =
      let
        val t = element ht
        val nexts = List.map (fn p => (R.over [ht] (S.next_truth p t), next_facts p ht (uniform_here hu))) ps
        val i = R.reading (R.environment_of []) c
        val i = List.foldl (fn ((plain_, both), i) => cut (andE1 both) (cut plain_ i)) i nexts
        val q = #2 (F.sides i)
      in proved (R.over [ht] c) (impE (iffE2 (cut (uniform_here hu) (cut ht i))) (renamed_to q (prove (List.map #2 nexts)))) end
    fun use_next ht th both = impE (at [element ht, next_name both] (allIs [t, u] th)) (andE2 both)
    and next_name both = (case concl both of Node (_, _, [Node (_, _, [_, u]), _]) => u | _ => raise MKTDS "next_name")
    fun one_of _ [both] = both | one_of name _ = raise MKTDS name
    fun invariant_starts_proved p =
      let val ht = R.over [] code_bot
      in about ht falsity_is_uniform [p] (S.invariant_starts p) (fn both => use_next ht agreement_starts (one_of "starts" both)) end
    fun step_proved (statement, name, law) p ht hu = about ht hu [p] (statement p (element ht)) (fn boths =>
      let val hj = new_point ()
      in allInI (name_of hj) points (use_next ht (allInE law hj) (one_of name boths)) end)
    val invariant_goes_up_proved = step_proved (S.invariant_goes_up, "goes_up", agreement_goes_up)
    val invariant_is_kept_proved = step_proved (S.invariant_is_kept, "is_kept", agreement_is_kept)
    (* the letter, for both names p *)
    val starts = List.map invariant_starts_proved names_
    val letter_goes_up = List.map (fn p => invariant_goes_up_proved p S.letter_is_plain letter_is_uniform) names_
    val letter_is_kept = List.map (fn p => invariant_is_kept_proved p S.letter_is_plain letter_is_uniform) names_
  end
end;
