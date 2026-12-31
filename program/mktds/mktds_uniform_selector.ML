(* program/mktds/mktds_uniform_selector.ML: one primitive recursive program that PA verifies as the selector of its consistency scheme: for all x at once, PA
   proves that s(x) is defined and is a proof of "x is no proof of falsity". This is section 3 of S. Artemov, arXiv:2403.12272, inside Peano arithmetic.
   Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_invariant_statements.ML.dev.md. *)
use "mktds/mktds_selector_proofs.ML";
use "mktds/mktds_arithmetic_equations.ML";
use "mktds/mktds_arithmetic_laws.ML";
use "mktds/mktds_arithmetic_bounds.ML";
use "mktds/mktds_arithmetic_model.ML";
use "mktds/mktds_arithmetic_numbers.ML";
use "mktds/mktds_tree_programs.ML";
use "mktds/mktds_tree_codes.ML";
use "mktds/mktds_proof_formula.ML";
use "mktds/mktds_diagonal_lemma.ML";
use "mktds/mktds_provability.ML";
use "mktds/mktds_fresh_names.ML";
use "mktds/mktds_extension_points.ML";
use "mktds/mktds_extension_arithmetic.ML";
use "mktds/mktds_extension_truths.ML";
use "mktds/mktds_extension_rules.ML";
use "mktds/mktds_extension_proofs.ML";
use "mktds/mktds_extension_trees.ML";
use "mktds/mktds_extension_provability.ML";
use "mktds/mktds_extension_reflection.ML";
use "mktds/mktds_extension_numerals.ML";
use "mktds/mktds_extension_numeral_sums.ML";
use "mktds/mktds_extension_open_formulas.ML";
use "mktds/mktds_extension_assignments.ML";
use "mktds/mktds_open_provability.ML";
use "mktds/mktds_consistency_selector.ML";
use "mktds/mktds_proof_notions.ML";
use "mktds/mktds_inner_runs.ML";
use "mktds/mktds_inner_examples.ML";
use "mktds/mktds_truth_definitions.ML";
use "mktds/mktds_invariant_statements.ML";
use "mktds/mktds_invariant_steps.ML";
use "mktds/mktds_letter_symbols.ML";
use "mktds/mktds_letter_proofs.ML";
use "mktds/mktds_invariant_conclusions.ML";
use "mktds/mktds_inner_programs.ML";
use "mktds/mktds_inner_recursion.ML";
use "mktds/mktds_uniform_steps.ML";
structure MKTDSUniformSelector =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure C = MKTDSTreeCodes
    structure E = MKTDSArithmeticEquations
    structure F = MKTDSArithmeticFormulas
    structure Fr = MKTDSFreshNames
    structure K = MKTDSArithmeticBounds
    structure M = MKTDSArithmeticNumbers
    structure P = MKTDSExtensionPoints
    structure Pr = MKTDSProvability
    structure R = MKTDSExtensionTruth
    structure T = MKTDSTreePrograms
    open MKTDSExtensionArithmetic MKTDSExtensionTruths MKTDSExtensionRules MKTDSExtensionProofs MKTDSExtensionTrees MKTDSExtensionProvability MKTDSExtensionReflection
         MKTDSExtensionNumerals MKTDSExtensionNumeralSums MKTDSExtensionOpenFormulas MKTDSExtensionAssignments MKTDSOpenProvability MKTDSConsistencySelector MKTDSInnerExamples
         MKTDSInvariantStatements MKTDSInnerRuns MKTDSInnerPrograms MKTDSInnerRecursion MKTDSUniformSteps
    val h_complete = MKTDSLetterProofs.h_complete
    val [h', y', a', q0, q', m', c', n', p', t'] = List.map V ["h", "y'", "a'", "q0", "q'", "m'", "c'", "n'", "p'", "t'"]
    val [vy', va', vq0, vq', vm', vc', vn', vp', vt'] = List.map Var [y', a', q0, q', m', c', n', p', t']
    val variable = A.variable
    val pair_ = R.point_pair
    val shows = E.shows
    fun all_points_ xs q = List.foldr (fn (x, q) => all_in x points q) q xs
    fun name_of h = case element h of Var x => x | _ => raise MKTDS "name_of"
  in
    (* ---- proofs in each complete extension are proofs ----
       y and a trees: if the points of y and a are a proof and its formula in each complete extension, y is a proof of a. Else PA refutes the proof predicate at
       the number i of (y, a), and then each complete extension refutes it, and so there is none: but PA is consistent. *)
    val true_proofs_are_proofs =
      let
        val (ty, ta) = (assume (mem vy' M.trees), assume (mem va' M.trees))
        val always = assume (all h' (imp (concl h_complete) (proves_point (tree_point vy', tree_point va'))))
        val none = assume (neg (proof vy' va' A.pa))
        val both = pair vy' va'
        val (pred, x_) = (MKTDSProofFormula.predicate, F.x_)
        val hr = R.closed_variable
        fun each r = A.forall x_ (oimp (A.equal (variable x_) r) pred)                         (* the predicate holds at the value of r *)
        fun of_closed f = allInI (name_of hr) E.closed_terms (E.given [A.member_set hr] (f (oneg (each (element hr)))))
        val (plain_, reading_) = (of_closed (R.over []), of_closed (R.reading (R.environment_of [])))
        val th = members (allInE M.trees_have_numbers (M.tree [ty, ta] both), fn (hi, has_) => MKTDSDiagonalLemma.put_closed x_ (E.closed_numeral hi) Pr.predicate_code (fn sub =>
          let
            val i = element hi val ci = E.closed_numeral hi
            val e = (case concl sub of Node (_, _, e :: _) => e | _ => raise MKTDS "true_proofs_are_proofs")
            val own_sets = List.map A.member_set [ty, ta, hi]
            val sets = hd (parts 3 (open_def sub)) :: own_sets
            val refuted = impE (andE2 (impEs (allE e (at_with own_sets [vy', va', i] Pr.instances_are_decided)) [has_, sub])) none
            val put_ =                                                                         (* i for x_ in "x_ = i --> predicate" *)
              let val v = fresh () val hv = assume (A.substitution e (Var v) x_ i)
                  val th = Pr.put_with [E.not_free_in (is_set [] x_) ci] [hv] (assume (set (Var v)) :: sets) (oimp (A.equal i i) e, oimp (A.equal (variable x_) i) (Var v), x_, i)
              in impE (at_with [is_set [] pred] [pred] (allSetI v (impI (concl hv) th))) sub end
            val all_ = each i
            val no = A.in_pa sets (oneg all_) (Lam (all_, App (Known refuted, App (App (Known (K.instance_of (F.name_of x_) (E.term_of ci) put_), Hyp all_),
                  Known (MKTDSArithmeticLaws.reflexive [ci] i)))))
            val hc = R.plain_is_code (allInE plain_ ci)
            val no = impE (iffE1 (allInE reading_ ci)) (impE (iffE2 (R.holds_is_member hc)) (P.theorem_in hc no))
            val e_i = trans (sym (impEs (at_with [] [i, both, P.point i] number_has_point) [C.numeral_number (hi, has_, M.tree [ty, ta] both), R.closed_value (#hs (R.environment_of [])) ci]))
                            (point_of_tree_term [ty, ta] both)
            val true_ = impE (iffE2 (at_points proof_number_meaning [tree_point_in ty, tree_point_in ta])) (impE (allE vh_ always) h_complete)
            val z = fresh () val ez = assume (eq (Var z) (P.point i))
            val yes = allInI z points (impI (concl ez) (move proof_number (sym (trans ez e_i)) true_))
          in E.given own_sets (notE no (case concl no of Node (_, _, [q]) => renamed_to q yes | _ => raise MKTDS "true_proofs_are_proofs")) end))
        val th = by_completeness (R.plain_is_code (R.over [] code_bot)) (raa (mem code_bot vh_) th)
        val th = raa_not (proof vy' va' A.pa) (notE (open_def_with [] MKTDSArithmeticModel.arithmetic_is_consistent) (Fr.given_consistency th))
      in allInI y' M.trees (allInI a' M.trees (impI (concl always) th)) end

    (* ---- "the state (x, c) is good for the numeral q", as a formula of PA ----
       isGoodStateIn of MKTDSUniformSteps speaks of the tree q0; here q0 is any number. *)
    fun code_is u = code_truth u
    val name_code = C.tree_code (fn u => u) F.n_
    val () = define_said ("code_letter_formula", "saysLetterFormulaIn", ["m'"], sy "code_and" [code_is (number "says_tree" [vm']), A.forall F.u_
          (oimp (code_is (number "says_tree" [variable F.u_])) (oimp (code_is (number "says_different" [variable F.u_, name_code]))
            (code_is (number "says_absent" [variable F.u_, vm']))))])
    val () = define_said ("code_good_state", "saysGoodStateIn", ["q0", "q'", "m'", "c'"], sy "code_and" [sy "code_letter_formula" [vm'],
          code_is (number "says_proof" [vc', number "code_agrees_up_to" [number "code_wrapped" [vq0, vm'], vq']])])
    val hx = point_of vm'
    val [hq', hc_] = List.map point_of [vq', vc']
    val good_ = good vq' (vm', vc')
    val said_ = sy "saysGoodStateIn" [vh_, tree_point vq0, vq', vm', vc']
    val n_is = point_of_tree_term [] F.n_
    val good_is_said = all_points [q', m', c'] (iffI                                        (* good <-> what the formula says of the point of q0 *)
      (let val (l, pr) = let val th = open_def (assume good_) in (andE1 th, andE2 th) end
           val [_, t, a] = parts 3 (open_def l)
           val u = fresh () val hu = point_of (Var u)
           val (tu, no) = (assume (tree (Var u)), assume (judgement ("says_different", [Var u, tree_point F.n_])))
           val a = allInI u points (impIs [concl tu, concl no] (impEs (allInE a hu) [tu, no]))
           val a = move (fn w => all_in u points (imps [concl tu, judgement ("says_different", [Var u, w])] (judgement ("says_absent", [Var u, vm'])))) n_is a
           val inner = folded_ (sy "saysLetterFormulaIn" [vh_, vm']) (andI2 t a)
       in impI good_ (folded_ said_ (andI2 inner pr)) end)
      (let val th = opened_fresh (assume said_)
           val th' = opened_fresh (andE1 th)
           val u = V "y'" val hu = point_of (Var u)
           val (tu, no) = (assume (tree (Var u)), assume (judgement ("says_different", [Var u, tree_point F.n_])))
           val a = impEs (allInE (andE2 th') hu) [tu, move (fn w => judgement ("says_different", [Var u, w])) n_is no]
           val l = close_def_with [u] (sy "isInnerLetterFormula" [vh_, vm']) (andIs [hx, andE1 th', allInI u points (impIs [concl tu, concl no] a)])
       in impI said_ (close_def_with [] good_ (andI2 l (andE2 th))) end))

    (* ---- a good state for the numeral of each number ----
       g and q0 trees, r and r' their quotations: for each point n some q, x and c, where q is the numeral of n, g gives (x, c) for q, and (x, c) is good. *)
    val [hr, hr'] = List.take (R.closed_variables, 2)
    val [r, r'] = List.map element [hr, hr']
    val tq0 = assume (mem vq0 M.trees)
    val hg = assume (mem vp' T.programs)
    val [x1', x2', x3'] = List.map V ["x1'", "x2'", "x3'"]
    val [vx1, vx2, vx3] = List.map Var [x1', x2', x3']
    fun state_at n g q (x, c) = conj (numeral q n) (conj (has_run (g, q, pair_ x c)) (good q (x, c)))
    fun some_state n = ex_in x1' points (ex_in x2' points (ex_in x3' points (state_at n (tree_point vp') vx1 (vx2, vx3))))
    fun state_intro n (h1, h2, h3) facts =
      let val g = tree_point vp'
      in exInI x1' (ex_in x2' points (ex_in x3' points (state_at n g vx1 (vx2, vx3)))) h1
          (exInI x2' (ex_in x3' points (state_at n g (element h1) (vx2, vx3))) h2 (exInI x3' (state_at n g (element h1) (element h2, vx3)) h3 (andIs facts))) end
    fun with_state th use = cut_members (th, fn (h1, th) => cut_members (th, fn (h2, th) => cut_members (th, fn (h3, th) => use (h1, h2, h3) (parts 3 th))))
    val starts_ = assume (has_run (tree_point vp', zero_code, pair_ first_letter first_proof))
    val next_state = (next_letter vm', next_proof (vq', vm', vc'))
    val runs_on = assume (all_points_ [q', m', c'] (imps [tree vq', tree vm', tree vc', has_run (tree_point vp', vq', pair_ vm' vc')]
          (has_run (tree_point vp', succ_ vq', pair_ (#1 next_state) (#2 next_state)))))
    fun in_h th hs given_ = impE (allE vh_ (impEs (List.foldl (fn (h, th) => allInE th h) th hs) given_)) h_complete
    val good_at_zero = in_h first_is_good [hq0, hzs] [given_start]
    val stays_good = in_h step_is_good [hq0, hzu, hzk] [given_up, given_kept]
    fun pair_trees_of hs r = pair_trees hs (List.nth (trees_of_run hs r, 2))                  (* from |- g gives (x, c) for q: |- x and c are trees *)
    val states_exist =
      let
        val tg = program_tree hg
        val (e_g, e_q) = (point_of_quotation (r, tg), point_of_quotation (r', tq0))
        val [q_, x_, c_] = [F.y_, F.x_, F.z_]
        val formula = R.exists q_ (R.exists x_ (R.exists c_ (sy "code_and" [code_numeral (variable q_) (variable F.n_),
              sy "code_and" [code_program_gives (r, variable q_, F.pa_pair (variable x_) (variable c_)), sy "code_good_state" [r', variable q_, variable x_, variable c_]]])))
        fun said_at n q (x, c) = conj (numeral q n) (conj (has_run (P.point r, q, pair_ x c)) (sy "saysGoodStateIn" [vh_, P.point r', q, x, c]))
        fun some_said n = ex_in x1' points (ex_in x2' points (ex_in x3' points (said_at n vx1 (vx2, vx3))))
        fun to_said (h1, h2, h3) [k, g, s] =
              let val (q, x, c) = (element h1, element h2, element h3)
              in andIs [k, move (fn w => has_run (w, q, pair_ x c)) (sym e_g) g,
                        move (fn w => sy "saysGoodStateIn" [vh_, w, q, x, c]) (sym e_q) (impE (iffE1 (at_points good_is_said [h1, h2, h3])) s)] end
          | to_said _ _ = raise MKTDS "to_said"
        fun of_said (h1, h2, h3) [k, g, s] =
              let val (q, x, c) = (element h1, element h2, element h3)
              in [k, move (fn w => has_run (w, q, pair_ x c)) e_g g,
                  impE (iffE2 (at_points good_is_said [h1, h2, h3])) (move (fn w => sy "saysGoodStateIn" [vh_, w, q, x, c]) e_q s)] end
          | of_said _ _ = raise MKTDS "of_said"
        fun said_intro n (h1, h2, h3) facts = exInI x1' (ex_in x2' points (ex_in x3' points (said_at n vx1 (vx2, vx3)))) h1
              (exInI x2' (ex_in x3' points (said_at n (element h1) (vx2, vx3))) h2 (exInI x3' (said_at n (element h1) (element h2, vx3)) h3 (to_said (h1, h2, h3) facts)))
        val base = said_intro zero_ (point [] zero_code, #1 first_points, #2 first_points) [zero_is_numeral, starts_, good_at_zero]
        fun step (hm, ih) = with_state ih (fn three as (h1, h2, h3) => fn facts =>
              case of_said three facts of
                [k, g, s] =>
                  let
                    val hs = [h1, h2, h3, hm, tree_point_in tg]
                    val (q, x, c) = (element h1, element h2, element h3)
                    val (tx, tc) = pair_trees_of hs g
                    val closed_ = impE (at_points numeral_facts [hm, h1]) k
                    val g' = impEs (at_points runs_on [h1, h2, h3]) [andE1 closed_, tx, tc, g]
                    val s' = impEs (at_points stays_good [h1, h2, h3]) [closed_, s]
                    val (h2', h3') = next_points three
                  in said_intro (next (element hm)) (point hs (succ_ q), h2', h3') [impE (at_points next_is_numeral [h1, hm]) k, g', s'] end
              | _ => raise MKTDS "states_exist")
        val th = number_induction formula some_said base step
        val hn = point_of vn'
        val th = with_state (allInE th hn) (fn three => fn facts => state_intro vn' three (of_said three facts))
        val th = at_quotations (for_closed [hr, hr'] (impIs [own (r, vp'), own (r', vq0)] (all_points [n'] th))) [tg, tq0]
        val th = cut (M.name_tree (allInE Fr.parameters_are_names hq0)) th
      in allInI p' T.programs (impIs [concl starts_, concl runs_on] th) end

    (* ---- the formula "the program p gives t at the numeral of n_" ---- *)
    val () = define_term ("code_program_selects", ["p'", "t'"], R.exists F.u_ (sy "code_and" [code_numeral (variable F.u_) (variable F.n_),
          code_program_gives (vp', variable F.u_, vt')]))
    val () = constructors := !constructors @ ["code_program_selects"]
    fun program_selects (p, t) = sy "code_program_selects" [p, t]
    (* for some y: p gives y, y is a proof of the formula with the number r at the numeral of n_, and each w that p gives is y *)
    fun has_uniform_proof (p, r) =
      let val (y, w) = (variable F.y_, variable F.w_)
      in R.exists F.y_ (sy "code_and" [sy "code_and" [program_selects (p, y), MKTDSArithmeticProofNotion.proof_at (r, y)], A.forall F.w_ (oimp (program_selects (p, w)) (A.equal w y))]) end
    val no_proof_ = oneg (code_proof_of falsity_quoted)                              (* the formula "n_ is no proof of falsity" *)
    fun at_term t = sy "code_for_term" [no_proof_, t]
    fun verified s = shows (A.forall F.n_ (has_uniform_proof (Pr.quotation s, Pr.quotation no_proof_)))
    fun correct_ s = all_in n' A.numerals (ex_in y' M.trees (conj (T.computes s vn' vy') (proof vy' (at_term vn') A.pa)))
    fun point_no_proof q = symbol "code_for_term" [tree_point no_proof_, q]

    (* ---- a program s that has proofs in each extension is verified by PA, and is correct ----
       law: for each point n some q and y, where q is the numeral of n, s gives y for q, and y is a proof of "n_ is no proof of falsity" at q *)
    fun proof_at n s q y = conj (numeral q n) (conj (has_run (tree_point s, q, y)) (proves_point (y, point_no_proof q)))
    fun some_proof s = all_in n' points (ex_in x1' points (ex_in x2' points (proof_at vn' s vx1 vx2)))
    val hprog = assume (mem vp' T.programs)
    val always = assume (all h' (imp (concl h_complete) (some_proof vp')))
    val law = impE (allE vh_ always) h_complete
    fun with_proof_at hn use = cut_members (allInE law hn, fn (hq, th) => cut_members (th, fn (hy, th) => use (hq, hy) (parts 3 th)))
    val program_is_verified =
      let
        val ts = program_tree hprog
        val (e_s, e_a) = (point_of_quotation (r, ts), point_of_quotation (r', no_proof_tree))
        val [k, w, m] = List.map V ["k'", "w'", "m1'"] val [vk, vw, vm] = List.map Var [k, w, m]
        val ps = P.point r
        val th = for_all_numbers (has_uniform_proof (r, r')) (fn hn => fn goal => with_proof_at hn (fn (hq, hy) => fn facts => case facts of
              [kq, run, pr] =>
                let
                  val (n, q, y) = (element hn, element hq, element hy)
                  fun graph t = ex_in k points (conj (numeral vk n) (has_run (ps, vk, t)))
                  fun proof_ t = ex_in k points (conj (numeral vk n) (proves_point (t, symbol "code_for_term" [P.point r', vk])))
                  fun body_ q = case q of Node (_, _, [_, p]) => p | _ => raise MKTDS "body_"
                  val run = move (fn w => has_run (w, q, y)) (sym e_s) run
                  val pr = move (fn w => proves_point (y, symbol "code_for_term" [w, q])) (sym e_a) pr
                  val own_ = andI2 (exInI k (body_ (graph y)) hq (andI2 kq run)) (exInI k (body_ (proof_ y)) hq (andI2 kq pr))
                  val hw = point_of vw
                  val other = assume (graph vw)
                  val only = cut_members (other, fn (hk, th) =>
                        let val e = same_numeral [hk, hq, hn] (andE1 th) kq
                        in impEs (at_points runs_have_one_result [point_theorem hr, hq, hy, hw]) [run, move (fn u => has_run (ps, u, vw)) e (andE2 th)] end)
                  val p = conj (conj (graph vm) (proof_ vm)) (all_in w points (imp (graph vw) (eq vw vm)))
                in renamed_to goal (exInI m p hy (andI2 own_ (allInI w points (impI (concl other) only)))) end
            | _ => raise MKTDS "program_is_verified"))
        val th = at_quotations (for_closed [hr, hr'] (impIs [own (r, vp'), own (r', no_proof_)] th)) [ts, no_proof_tree]
      in allInI p' T.programs (impI (concl always) th) end
    val numeral_of_numeral =       (* in h, n a numeral of PA: the point of the tree n is the numeral of its value *)
      let
        val hn = assume (mem vn' A.numerals)
        fun claim n = numeral (tree_point n) (P.point n)
        val base = move (fn w => numeral w (P.point A.pa_zero)) (sym (point_of_tree_term [] A.pa_zero)) (move (numeral zero_code) (P.is_def P.zero_) zero_is_numeral)
        fun step (hm, ih) =
          let val m = element hm val tm = allInE T.numerals_are_trees hm
              val value_ = E.term_of (E.closed_numeral hm)
              val th = impE (at_points next_is_numeral [tree_point_in tm, allInE P.point_in value_]) ih
              val th = move (numeral (next_point (tree_point m))) (sym (allInE P.point_of_succ value_)) th
          in move (fn w => numeral w (P.point (A.succ m))) (sym (point_of_tree_term [tm] (A.succ m))) th end
      in allInI n' A.numerals (allInE (E.numeral_induction (n', claim) base step) hn) end
    val program_is_correct =
      let
        val hn = assume (mem vn' A.numerals)
        val tn = allInE T.numerals_are_trees hn
        val ts = program_tree hprog
        val th = members (allInE (allInE T.programs_are_total hprog) tn, fn (ty, comp) =>
          let
            val y = element ty
            val own_run = impE (at_with [A.member_set ty] [y] (allInE (allInE computations_run_in_extensions ts) tn)) comp
            val th = with_proof_at (allInE P.point_in (E.term_of (E.closed_numeral hn))) (fn (hq, hy) => fn facts => case facts of
                  [kq, run, pr] =>
                    let
                      val e = same_numeral [hq, tree_point_in tn, allInE P.point_in (E.term_of (E.closed_numeral hn))] kq (allInE numeral_of_numeral hn)
                      val run = move (fn u => has_run (tree_point vp', u, element hy)) e run
                      val pr = move (fn u => proves_point (element hy, point_no_proof u)) e pr
                      val e_y = impEs (at_points runs_have_one_result [tree_point_in ts, tree_point_in tn, tree_point_in ty, hy]) [own_run, run]
                      val pr = move (fn u => proves_point (u, point_no_proof (tree_point vn'))) e_y pr
                    in move (fn u => proves_point (tree_point y, u)) (sym (point_of_tree_term [no_proof_tree, tn] (at_term vn'))) pr end
                | _ => raise MKTDS "program_is_correct")
            val th = allI h' (impI (concl h_complete) (Fr.given_consistency th))
            val th = impE (allInE (allInE true_proofs_are_proofs ty) (MKTDSLetterSymbols.tree_is [no_proof_tree, tn] (at_term vn'))) th
          in exInI y' (conj (T.computes vp' vn' vy') (proof vy' (at_term vn') A.pa)) ty (andI2 comp th) end)
      in allInI p' T.programs (impI (concl always) (allInI n' A.numerals th)) end

    (* ---- the program ----
       From the four templates: the start (x0, c0), the step f and the end e as programs; the selector is e after the recursion with x0, c0 and f. *)
    fun uniform s = conj (verified s) (correct_ s)
    val first_tree = MKTDSLetterSymbols.tree_is [] (MKTDSTruthDefinitions.truth_from code_bot)
    val program_from_templates =
      with_template hzs (fn (hp0, _, law0) => with_template hzu (fn up => with_template hzk (fn kept => with_template hze (fn last =>
        members (allInE (allInE T.programs_are_total hp0) first_tree, fn (tc0, comp) =>
          let
            val input = pair_ vq' (pair_ vm' vc')
            val (x0, c0) = (element first_tree, element tc0)
            fun program_for templates u = program_of_term {names = [q', m', c'], input = input, trees = [M.name_tree (allInE Fr.parameters_are_names hq0), no_proof_tree], templates = templates} u
            val f = program_for [up, kept] (pair_ (#1 next_state) (#2 next_state))
            val e = program_for [last] (last_proof (vq', vm', vc'))
            val start = pair x0 c0
            val ts = M.tree [first_tree, tc0] start
            val hG = allInE (allInE numeral_recursion_is_program ts) (#program f)
            val G = element hG
            val hS = allInE (allInE with_input_is_program (#program e)) hG
            val S = element hS
            (* the first proof is the point of the tree c0 *)
            val c0_is = impEs (at_points runs_have_one_result [tree_point_in (program_tree hp0), tree_point_in first_tree, #2 first_points, tree_point_in tc0])
                          [impE (at_points law0 [tree_point_in first_tree]) (is_tree first_tree),
                           impE (at_with [A.member_set tc0] [c0] (allInE (allInE computations_run_in_extensions (program_tree hp0)) first_tree)) comp]
            val start_is = trans (point_of_tree_term [first_tree, tc0] start) (cong (pair_ first_letter) c0_is)
            val starts = move (fn w => has_run (tree_point G, zero_code, w)) start_is (allInE (allInE recursion_starts ts) (#program f))
            val three = (hq', hx, hc_)
            val hs = [hq', hx, hc_]
            val given_ = List.map assume [tree vq', tree vm', tree vc', has_run (tree_point G, vq', pair_ vm' vc')]
            val runs =
              let val (h1, h2) = next_points three
                  val step_ = impEs (at_points (#law f) hs) (List.take (given_, 3))
              in all_points [q', m', c'] (impIs (List.map concl given_) (impEs (at_points (allInE (allInE recursion_goes_on ts) (#program f))
                   [hq', point hs (pair_ vm' vc'), point [h1, h2] (pair_ (element h1) (element h2))]) [List.last given_, step_])) end
            val states = impEs (allInE states_exist hG) [starts, runs]
            val hn = point_of vn'
            val proofs = all_points [n'] (with_state (allInE states hn) (fn three as (h1, h2, h3) => fn facts => case facts of
                  [k, run, good_] =>
                    let
                      val (q, x, c) = (element h1, element h2, element h3)
                      val hs = [h1, h2, h3]
                      val (tx, tc) = pair_trees_of (tree_point_in (program_tree hG) :: hs) run
                      val closed_ = impE (at_points numeral_facts [hn, h1]) k
                      val pr = impEs (at_points (in_h last_is_proof [hq0, hze] [given_end]) hs) [closed_, good_]
                      val hy = last_point three
                      val end_ = impEs (at_points (#law e) hs) [andE1 closed_, tx, tc]
                      val run = impEs (at_points (allInE (allInE with_input_gives (#program e)) hG) [h1, point hs (pair_ x c), hy]) [run, end_]
                    in exInI x1' (ex_in x2' points (proof_at vn' S vx1 vx2)) h1 (exInI x2' (proof_at vn' S q vx2) hy (andIs [k, run, pr])) end
                | _ => raise MKTDS "program_from_templates"))
            val always_ = allI h' (impI (concl h_complete) (Fr.given_consistency proofs))
          in exInI p' (uniform vp') hS (andI2 (impE (allInE program_is_verified hS) always_) (impE (allInE program_is_correct hS) always_)) end)))))
    (* some s in tree_programs: PA verifies s for all n_ at once, and s is correct *)
    val uniform_selector_exists =
      let
        val given_ = [(hzs, given_start), (hzu, given_up), (hzk, given_kept), (hze, given_end)]
        val general = List.foldr (fn (h, th) => case concl h of Node (_, _, [_, a]) => allInI (name_of h) a th | _ => raise MKTDS "uniform_selector_exists")
              (impIs (List.map (concl o #2) given_) program_from_templates) (hq0 :: List.map #1 given_)
      in with_templates [hd MKTDSInvariantSteps.starts, hd MKTDSInvariantSteps.letter_goes_up, hd MKTDSInvariantSteps.letter_is_kept, MKTDSInvariantConclusions.letter_ends]
           (fn (hq, found) => impEs (List.foldl (fn (h, th) => allInE th h) general (hq :: List.map #1 found)) (List.map #2 found)) end
    fun corollary p f = members (uniform_selector_exists, fn (hp, th) => exInI p' (p vp') hp (f hp th))
    (* PA proves for all n_: s gives some y_ at the numeral of n_, y_ is a proof of "n_ is no proof of falsity" at this numeral, and s gives nothing else *)
    val uniform_selector_is_verified_in_arithmetic = corollary verified (fn _ => andE1)
    val uniform_selector_is_correct = corollary correct_ (fn _ => andE2)

    (* ---- the function on numerals ---- program_function(p): the pairs of a numeral and the result of p *)
    fun function_rule p = (V "@x", V "@y", conj (mem (Var (V "@x")) A.numerals) (T.computes p (Var (V "@x")) (Var (V "@y"))))
    val () = define_term ("program_function", ["p'"], let val (x, y, p) = function_rule vp' in pairs_with x y p end)
    fun value_at p n = sy "value" [sy "program_function" [p], n]
    fun function_value hp (hn, ty, comp) =                            (* |- its value at n is y, from |- p gives y for n *)
      let val (p, n, y) = (element hp, element hn, element ty)
          val sets = List.map A.member_set [hp, hn, ty]
          val th = MKTDSSelectorProofs.value_of_pairs sets (function_rule p) (n, y) (andI2 hn comp) (fn w => fn h =>
                impEs (at_with (sets @ [assume (set w)]) [p, n, y, w] T.programs_have_one_result) [comp, andE2 h])
          val whole = sy "program_function" [p]
      in move (fn w => eq (sy "value" [w, n]) y) (sym (unfold (MKTDSArithmeticModel.own_names whole) whole)) th end
    fun recursive_and_correct p = conj (sy "isPrimitiveRecursive" [sy "program_function" [p], A.numerals])
          (all_in n' A.numerals (proof (value_at p vn') (at_term vn') A.pa))
    (* the same s: PA verifies it, its function is primitive recursive on the numerals, and its values are the proofs *)
    val uniform_selector_is_primitive_recursive = corollary (fn p => conj (verified p) (recursive_and_correct p)) (fn hp => fn th =>
      let
        val p = element hp
        val hn = assume (mem vn' A.numerals)
        fun at_n use = allInI n' A.numerals (members (allInE (andE2 th) hn, fn (ty, both) =>
              let val e = sym (function_value hp (hn, ty, andE1 both)) in use both e end))
        val j = V "j'"
        fun goal q = all_in n' A.numerals (T.computes q vn' (value_at p vn'))
        val computes_ = at_n (fn both => fn e => move (T.computes p vn') e (andE1 both))
        val recursive = close_def_with [j, n'] (sy "isPrimitiveRecursive" [sy "program_function" [p], A.numerals]) (exInI j (goal (Var j)) hp computes_)
        val proofs = at_n (fn both => fn e => move (fn w => proof w (at_term vn') A.pa) e (andE2 both))
      in andI2 (andE1 th) (andI2 recursive proofs) end)
  end
end;
