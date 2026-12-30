(* program/mktds/mktds_truth_programs.ML: one program gives for each numeral n a proof in PA of "n is a true number" or of its negation.
   Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_decision_programs.ML.dev.md.

   The program makes a table by recursion on n: the table for S(n) is the answer for n together with the table for n. *)
use "mktds/mktds_truth_tables.ML";
structure MKTDSTruthPrograms =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSProgramSteps MKTDSProofContexts MKTDSDecisionPrograms MKTDSNumeralPrograms
         MKTDSComparisonPrograms MKTDSEquationPrograms MKTDSBoundedQuantifiers MKTDSQuantifierPrograms MKTDSLayerPrograms MKTDSCheckedPrograms MKTDSTruthSentences MKTDSTableContexts MKTDSTableComparisons MKTDSTableMembers MKTDSTruthTables
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure M = MKTDSArithmeticNumbers
    structure T = MKTDSTreePrograms
    val (element, member_set, trees, programs, numerals) = (A.element, A.member_set, M.trees, T.programs, A.numerals)
    val (plus, succ, equal, zero_) = (A.plus, A.succ, A.equal, A.pa_zero)
    fun wrong _ = raise MKTDS "truth_programs"
    val [g, n, k, d', r, w, t] = List.map V ["g", "n", "j", "d'", "r", "w", "t"]
    val [vg, vn, vk, vd', vr, vw, vt] = List.map Var [g, n, k, d', r, w, t]
    val [hn, hk, hd_] = List.map (fn v => assume (mem v numerals)) [vn, vk, vd']
    val [ha, ht, hv, hy, hx, hu] = List.map (assume o is_tree) [va, vt, vv, vy, vx, vu]
    fun tree_of h = allInE T.numerals_are_trees h
    val h0 = M.tree [] zero
    val hz = M.tree [] zero_
  in
    (* ---- the entries of a table ----
       drop(t, d): t without its first d entries, for a program g with drop(t, 0) = t and drop(t, S(d)) = the right part of drop(t, d) *)
    val (right_, same_) = (T.program 3 [], T.program 1 [])
    val drop_next = T.program 5 [right_, right_]
    val drop_law = assume (recursion_of (element same_) (element drop_next) vg)
    val hg = assume (mem vg programs)
    fun computes_g u v = computes vg u v
    val law = MKTDSArithmeticLaws.renamed (open_def drop_law)
    fun drop_zero ht = impE (allInE (andE1 (allInE law ht)) ht) (#computes (input ht))
    (* |- drop(t, S(d)) = y, from |- drop(t, d) = x and |- the right part of x is y *)
    fun drop_succ (ht, hd_, hx, hy) c c' =
      let val td = tree_of hd_
          val hi = M.tree [ht, td, hx] (pair (pair (element ht) (element hd_)) (element hx))
          val r = after hi (after hi (input hi) (right_, hx, #computes (right hi (input hi) (M.tree [ht, td] (pair (element ht) (element hd_)), hx)))) (right_, hy, c')
      in impEs (allInE (allInE (allInE (andE2 (allInE law ht)) td) hx) hy) [c, #computes r] end
    val drop_first =         (* drop(t, d) = y --> drop((a, t), S(d)) = y *)
      let
        val hat = M.tree [ha, ht] (pair va vt)
        fun goal d = all_in y trees (imp (computes_g (pair vt d) vy) (computes_g (pair (pair va vt) (succ d)) vy))
        val zero_ = let val c = assume (computes_g (pair vt zero_) vy)
                        val e = unique (List.map member_set [hg, ht, hz, hy]) (drop_zero ht, c)               (* t = y *)
                    in allInI y trees (impI (concl c) (drop_succ (hat, E.zero_numeral, hat, hy) (drop_zero hat)
                         (move (fn u => computes (element right_) (pair va vt) u) e (#computes (right hat (input hat) (ha, ht)))))) end
        fun next (hm, ih) =
          let val c = assume (computes_g (pair vt (succ (element hm))) vy)
          in allInI y trees (impI (concl c) (with_total hg (M.tree [ht, tree_of hm] (pair vt (element hm))) (fn (hx, c1) => with_total right_ hx (fn (hy', c2) =>
               let val c3 = drop_succ (ht, hm, hx, hy') c1 c2
                   val e = unique (List.map member_set [hg, ht, tree_of (E.succ_numeral hm), hy, hy']) (c3, c)
               in move (fn u => computes_g (pair (pair va vt) (succ (succ (element hm)))) u) e
                    (drop_succ (hat, E.succ_numeral hm, hx, hy') (impE (allInE ih hx) c1) c2) end)))) end
      in all_trees [ha, ht] (E.numeral_induction (d', goal) zero_ next) end

    (* ---- proofs in PA from proofs in PA, for one input ----
       use gets |- u is a tree and |- u proves the conclusion, from such facts for the premises and a sentence *)
    fun with_derived th hs js use = open_context context0 (fn opened => with_sentence opened th (fn s =>
      let val p = place_of h0 (input h0) [] (List.map tree_of hs) opened
      in derive_in p (detached (at_numerals_ [] s hs) (List.map (fn (c, hu, h) => J {tree = c, proof = constant h0 hu, holds = h}) js)) (fn j => use (#result (#proof j), #holds j)) end))
    val [xw, xt, xu] = List.map A.variable (first_names 3)
    val same_successor = equation 2 (oimp (equal (plus xw (succ zero_)) (succ xt)) (equal xw xt))
    val less_successor = equation 3 (oimp (equal (plus xw (succ (succ xt))) (succ xu)) (equal (plus xw (succ xt)) xu))
    val no_smaller = refuted 2 (oneg (equal (plus xw (succ xt)) zero_)) (fn (hs as [hw, ht], [e]) =>
          MKTDSExtensionArithmetic.absurd (bot ()) hs [(MKTDSExtensionArithmetic.one_, e)] (MKTDSExtensionArithmetic.sum (element hw) (element ht)) | _ => wrong ())
    fun shown_ hc h = proves_intro (nothing_out h0 hc h)
    (* |- goal, from |- PA proves c and |- PA proves "not c" *)
    fun contradiction goal sets yes no = raa goal (notE (open_def_with [] MKTDSArithmeticModel.arithmetic_is_consistent) (A.in_pa sets code_bot (App (Known no, Known yes))))

    val [ta, tv] = [ha, hv]
    val table_names = [k, d', u, w, V "a'", V "r'"]
    fun goal_at g v k d = gives_w g (pair v d) (is_answer k)
    (* |- isTruthTable(g, n, v), from the proof of what it says for k and d, which gets |- k in numerals, |- d in numerals, the proof u and what it proves *)
    fun table_intro n v prove =
      let val h = assume (under base zero (below vk vd' n) vu)
      in close_def_with table_names (is_table vg n v) (allInI k numerals (allInI d' numerals (allInI u trees (impI (concl h) (prove h))))) end
    fun equation_tree hs c = M.tree (List.map tree_of hs) c
    val table_zero =                (* any tree is a table for 0 *)
      allInI v trees (table_intro zero_ vv (fn h =>
        let val c = below vk vd' zero_ val hc = equation_tree [hk, hd_] c val hn_ = equation_tree [hk, hd_] (oneg c)
        in with_derived no_smaller [hk, hd_] [] (fn (_, h') => contradiction (goal_at vg vv vk vd') (List.map member_set [hc, hn_]) (shown_ hc h) (shown_ hn_ h')) end))
    val table_ = assume (is_table vg vn vv)
    val answer_ = assume (choice_at va vn)
    val table_next =                (* the answer for n and a table for n: a table for S(n) *)
      let
        val (Sn, av) = (succ vn, pair va vv)
        val hav = M.tree [ha, hv] av
        val goal = goal_at vg av vk
        fun entry ha hr k h =
          let val (a1, r1) = (element ha, element hr) val w = pair a1 r1
              val (a', r') = (V "a'", V "r'")
              fun inner a r = conj (eq w (pair a r)) (choice_at a k)
          in exInI a' (ex_in r' trees (inner (Var a') (Var r'))) ha (exInI r' (inner a1 (Var r')) hr (andI2 (refl w) h)) end
        fun gives_ d hw c h = exInI w (conj (computes_g (pair av d) vw) (is_answer vk vw)) hw (andI2 c h)
        val th = table_intro Sn av (fn h =>
          by_numeral_cases hd_
            (fn e =>
               let
                 val h = move (fn d => under base zero (below vk d Sn) vu) e h
                 val hc = equation_tree [hk, hn] (below vk zero_ Sn)
                 val th = with_derived same_successor [hk, hn] [(hc, hu, h)] (fn (_, h') =>
                   let
                     val q = equal vk vn
                     val hq = equation_tree [hk, hn] q
                     val same_ = let val e = assume (eq vk vn)
                                 in gives_ zero_ hav (drop_zero hav) (entry ha hv vk (move (fn k => choice_at va k) (sym e) answer_)) end
                     val no = assume (E.shows (oneg q))
                   in orE2 (allInE (allInE (MKTDSArithmeticLaws.renamed E.different_numerals_refuted) hk) hn) same_ (contradiction (goal zero_) [member_set hq] (shown_ hq h') no) end)
               in move goal (sym e) th end)
            (fn (hb, e) =>
               let
                 val b = element hb
                 val h = move (fn d => under base zero (below vk d Sn) vu) e h
                 val hc = equation_tree [hk, hb, hn] (below vk (succ b) Sn)
                 val th = with_derived less_successor [hk, hb, hn] [(hc, hu, h)] (fn (hu', h') =>
                   members (impE (allInE (allInE (allInE (MKTDSArithmeticLaws.renamed (open_def_with table_names table_)) hk) hb) hu') h', fn (hw, h) =>
                     gives_ (succ b) hw (impE (allInE (allInE (allInE (allInE (MKTDSArithmeticLaws.renamed drop_first) ha) hv) hb) hw) (andE1 h)) (andE2 h)))
               in move goal (sym e) th end))
      in all_trees [hn, ha, hv] (impIs [concl table_, concl answer_] th) end

    (* ---- the answer for n from a table for n ---- *)
    val step = MKTDSTrueNumbers.code_step
    val (step_yes, step_no) = (formula_tree [] step, formula_tree [] (oneg step))
    (* a proof of c in the context is one of the sentence for all n_, a_ and b_ *)
    fun out_of_layers (hn, hv) hc h =
      let
        val gt = given_tree hn
        fun tree_ c = formula_tree [tree_of hn] c
        val x0 = M.tree [tree_of hn, hv] (pair (element hn) (element hv))
        fun more hx hh = M.tree [hx, hh] (pair (element hx) (element hh))
        val x1 = more x0 nothing_tree val x2 = more x1 nothing_tree
        fun down (ctx, y, hx, hh, hc) h = out_of_layer [program_of_context ctx, allInE names_are_trees (MKTDSArithmeticFormulas.name_of y), hx, hh, hc] h
        fun formula_ h = case concl h of Node (_, _, [_, _, c, _]) => tree_ c | _ => wrong ()
        val [n_, a_, b_] = outer
        val h2 = down (context2, b_, x2, gt, hc) h
        val h1 = down (context1, a_, x1, nothing_tree, formula_ h2) h2
        val h0' = down (context0, n_, x0, nothing_tree, formula_ h1) h1
      in nothing_in h0 (formula_ h0') (nothing_out x0 (formula_ h0') h0') end
    val table_gives_answer =        (* one program gives for n and a table for n the answer for n *)
      members (open_def step_is_decided_, fn (hj, j_law) =>
      let val j_law = open_def_with [fresh (), fresh ()] j_law
          fun rule_ th c a use = rule_from_in context0 th [hn] [hn] [in_layers vn c] (a vn) use
      in rule_ rules_give_true step is_true (fn r1 => rule_ rules_give_untrue (oneg step) is_untrue (fn r2 =>
           exists_program [hn, hv] [concl table_] (pair vn vv) (fn w => choice_at w vn) (fn (hi, [rn, rv]) => (fn done =>
             run_program hi (hj, j_law) (input_run hi (rn, rv)) [is_input hn hv table_] [] (fn (rw, h) =>
               let
                 val rz = constant hi h0
                 val at_ = (base, zero, is_true vn, is_untrue vn)
                 fun outcome_ r hc flag result_ : outcome1 =
                   {other = fn ru => choice_run hi flag (guessed hi (rule_input hi rz [(rn, hn)] [ru]) (#1 r)),
                    real = fn (ru, h) => fn use => use_rule_with hi r rz [(rn, hn)] [ru] [out_of_layers (hn, hv) hc h] (fn (r, h) => use (choice_run hi flag r, result_ at_ (r, h)))}
               in two_ways hi rw h (outcome_ r1 step_yes hyes first_of, outcome_ r2 step_no hno second_of) done end)) | _ => wrong))) end)

    (* ---- the program: for all numerals n, a proof that n is a true number, or that it is not ---- *)
    val numbers_are_decided =
      members (allInE (allInE (MKTDSArithmeticLaws.renamed numeral_recursion) same_) drop_next, fn (hp, p_law) => impE (allInE (allInI g programs (impI (concl drop_law) (
        members (table_gives_answer, fn pa =>
        let
          fun phi n' v = is_table vg n' v
          val hm' = assume (mem (Var (V "m'")) numerals) val hv' = assume (is_tree (Var (V "v'")))
          val ih = assume (phi (element hm') (element hv'))
          val first = exists_program [hx] [] vx (phi zero_) (fn (hi, _) => fn done => done (constant hi h0, allInE table_zero h0))
          val next = exists_program [hx, hm', hv'] [concl ih] (step_input [hx]) (phi (succ (element hm'))) (fn (hi, [_, rm, rv]) => (fn done =>
                run_program hi pa (both hi rm rv) [hm', hv'] [ih] (fn (ra, h) =>
                  done (both hi ra rv, impEs (List.foldl (fn (h, th) => allInE th h) (MKTDSArithmeticLaws.renamed table_next) [hm', #result ra, hv']) [ih, h]))) | _ => wrong)
        in members (loop [hx] [] phi first next, fn pt =>
             exists_program [hn] [] vn (fn w => choice_at w vn) (fn (hi, [rn]) => (fn done =>
               run_program hi pt (both hi (constant hi h0) rn) [h0, hn] [] (fn (rv, h) => run_program hi pa (both hi rn rv) [hn, #result rv] [h] done)) | _ => wrong)) end)))) hp) p_law)
  end
end;
