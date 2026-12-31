(* program/mktds/mktds_least_proof_search.ML: for a notion of proof (mktds_proof_notions.ML) and the statement "n is no proof of falsity": one program gives for each
   numeral n the least proof of the statement at n, and PA proves that it is the least one. Untrusted: every theorem is a value of MKTDSPedestal.thm.
   Choices: mktds_decision_programs.ML.dev.md.

   r is a closed term, the number of a formula a. "t is a proof at n" says that t is the number of a proof of the formula "a at the numeral of n". *)
use "mktds/mktds_proof_notions.ML";
use "mktds/mktds_extension_refutation.ML";
use "mktds/mktds_truth_programs.ML";
use "mktds/mktds_quotation_sizes.ML";
functor MKTDSLeastProofSearch (Notion : MKTDS_PROOF_NOTION) =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSProgramSteps MKTDSProofContexts MKTDSDecisionPrograms MKTDSNumeralPrograms
         MKTDSTruthSentences MKTDSTableContexts MKTDSTruthTables MKTDSTruthPrograms MKTDSFunctionPrograms MKTDSNumeralSentences MKTDSSentencePrograms MKTDSClosedInstances MKTDSQuotationSizes
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure F = MKTDSArithmeticFormulas
    structure M = MKTDSArithmeticNumbers
    structure N = MKTDSExtensionNumerals
    structure O = MKTDSExtensionOrder
    structure P = MKTDSExtensionPoints
    structure Pr = MKTDSProvability
    structure R = MKTDSExtensionTruth
    structure SP = MKTDSSelectorProofs
    structure X = MKTDSExtensionArithmetic
    structure Y = MKTDSExtensionNumeralSums
    structure Inside = struct
      open MKTDSExtensionArithmetic MKTDSExtensionRules MKTDSExtensionProofs MKTDSExtensionTrees MKTDSExtensionReflection MKTDSExtensionProvability MKTDSExtensionTruths MKTDSExtensionSmaller
           MKTDSExtensionRefutation MKTDSExtensionOpenFormulas MKTDSOpenProvability
    end
    val (element, member_set, trees, numerals) = (A.element, A.member_set, M.trees, A.numerals)
    val (plus, succ, equal, zero_, v) = (A.plus, A.succ, A.equal, A.pa_zero, A.variable)
    fun wrong _ = raise MKTDS "least_proof_search"
    val [n', t', d', q', y1, y2] = List.map V ["n1", "t1", "d1", "q1", "y1", "y2"]
    val [vn, vt, vd, vq, w1, w2] = List.map Var [n', t', d', q', y1, y2]
    val [hn, ht, hd_, hq] = List.map (fn v => assume (mem v numerals)) [vn, vt, vd, vq]
    val [ha, hu] = List.map (assume o is_tree) [va, vu]
    fun tree_of h = allInE MKTDSTreePrograms.numerals_are_trees h
    val h0 = M.tree [] zero
    val closed = E.closed_numeral
    val shows = E.shows
    val (code_less, code_most, number) = (Inside.code_less, Inside.code_most, MKTDSExtensionProofs.number)
    val quotation = Pr.quotation
    val quotation_closed = MKTDSExtensionTrees.quotation_closed
    (* r is the quotation of a, r' that of falsity, s that of a proof *)
    val [r_term, r'_term, s_term] = List.take (R.closed_variables, 3)
    val [r, r', s] = List.map element [r_term, r'_term, s_term]
    fun own (r, a) = eq r (quotation a)
    fun yes_ (t, a) = Inside.is_true (Notion.says (t, a))
  in
    (* ---- the formulas ---- *)
    val proof_there = Notion.proof_at (r, v v1)
    fun proof_is f n t = at_names [F.n_, v1] [n, t] (f proof_there)
    fun least_is n t = at_names [F.n_, v1] [n, t] (Notion.least_proof (r, v v1))
    fun none_below n m = at_names [F.n_, v1] [n, m] (A.forall F.z_ (oimp (code_less (v F.z_) (v v1)) (oneg (Notion.proof_at (r, v F.z_)))))
    (* [WHY] v2: code_truth binds a_, and by_values uses the other names *)
    fun proof_up_to n b = at_names [F.n_, v1] [n, b] (R.exists F.v2 (sy "code_and" [code_most (v F.v2) (v v1), Notion.proof_at (r, v F.v2)]))
    (* "v1 proves a at the term with the number v0" *)
    val a_at = number "code_for_term" [r, v v0]
    val statement_term = Notion.number_says (v v1, a_at)
    local
      open Inside
      val (element, plus, succ, equal, zero_, v) = (A.element, A.plus, A.succ, A.equal, A.pa_zero, A.variable)
      val [r_term, r'_term, s_term] = List.take (R.closed_variables, 3)
      val [r, r', s] = List.map element [r_term, r'_term, s_term]
      val [ha, hu] = List.map (fn u => assume (mem u trees)) [va, vu]
    in
    (* ---- "t is a proof at n", decided by the answer for its number ---- *)
    val [proof_yes, proof_no] = List.map (fn f =>
      by_values 4 (oimp (numeral_is xw xt) (oimp (value_is [xw, xu] statement_term xy) (oimp (answer f xy) (proof_is f xt xu))))
        (fn (hs as [hq, hn, ht, _], [k, e, h]) => (fn q => 
           let val h = move (fn w => put [] w (V "@z") (case concl h of Node ("Not", _, [_]) => neg (is_true (Var (V "@z"))) | _ => is_true (Var (V "@z")))) (sym e) h
               fun some_ q = case q of Node (_, [x], [_, p]) => (x, p) | _ => wrong ()
           in case q of
                Node ("Not", _, [p]) => notI p (cut_members (assume p, fn (hq', both) =>
                    notE h (move (fn w => yes_ (element ht, symbol "code_for_term" [P.point r, w])) (Y.same_numeral [hq', hq, hn] (andE1 both) k) (andE2 both))))
              | _ => let val (x, p) = some_ q in exInI x p hq (andI2 k h) end end) | _ => wrong)) [same, oneg]

    (* ---- the search ---- *)
    val none_below_zero = by_values 1 (none_below xw zero_) (fn (hs, _) => fn q => case q of
          Node (_, [x], [_, Node (_, _, [_, p])]) => 
            let val z = fresh () val hz = X.point_of (Var z) val h = assume (less (Var z) X.zero_)
            in renamed_to q (allInI z points (impI (concl h) (with_most h (fn (hk, e) => X.absurd (put [] (Var z) x p) [hz, hk] [(X.one_, e)] (X.sum (Var z) (element hk)))))) end
        | _ => wrong ())
    val least_found = by_values 2 (oimp (none_below xw xt) (oimp (proof_is same xw xt) (least_is xw xt))) (fn (_, [none, h]) => (fn q => renamed_to q (andI2 h none)) | _ => wrong)
    val none_below_next = by_values 2 (oimp (none_below xw xt) (oimp (proof_is oneg xw xt) (none_below xw (succ xt)))) (fn (hs as [_, ht], [none, no]) => (fn q => case q of
          Node (_, [x], [_, Node (_, _, [_, p])]) =>
            let val z = fresh () val hz = X.point_of (Var z) val t = element ht val h = assume (less (Var z) (X.next t))
                val goal = put [] (Var z) x p
                val e = assume (eq (Var z) t)
                val same_ = impI (concl e) (renamed_to goal (move (fn w => put [] w (V "@z") (put [] (Var (V "@z")) x p)) (sym e) (renamed_to (put [] t x p) no)))
                val other = assume (neg (eq (Var z) t))
                val less_ = impI (concl other) (renamed_to goal (impE (allInE none hz) (impEs (andE1 (at_points X.less_next [hz, ht])) [h, other])))
            in renamed_to q (allInI z points (impI (concl h) (by [same_, less_] goal))) end
        | _ => wrong ()) | _ => wrong)
    val some_below = by_values 2 (oimp (none_below xw (succ xt)) (oimp (proof_up_to xw xt) code_bot)) (fn (hs as [_, ht], [none, some_]) => (fn _ =>
          cut_members (some_, fn (hy, both) => notE (impE (allInE none hy) (with_most (andE1 both) (fn (hk, e) =>
            most_intro (X.next (element hy), X.next (element ht)) hk (X.combine [hy, hk, ht] [(X.one_, e)] (X.sum (X.next (element hy)) (element hk), X.next (element ht)))))) (andE2 both))) | _ => wrong)

    val least_is_unique = by_values 3 (oimp (least_is xw xt) (oimp (least_is xw xu) (equal xt xu))) (fn ([_, ht, hu], [h, h']) => (fn q =>
          let val (t, u) = (element ht, element hu) val goal = eq t u
              (* for k < m: k is a proof, and nothing below m is one *)
              fun smaller (hk, h) other k_less =
                let val no = impE (allInE (andE2 other) hk) k_less
                in raa goal (notE no (renamed_to (case concl no of Node (_, _, [p]) => p | _ => wrong ()) (andE1 h))) end
          in renamed_to q (by_three (ht, hu) (smaller (ht, h) h') (fn e => e) (smaller (hu, h') h)) end) | _ => wrong)


    (* s is a closed term. a proof s at n that is at most t *)
    val proof_is_bounded = by_values 2 (oimp (code_most s xt) (oimp (proof_is same xw s) (proof_up_to xw xt))) (fn (hs, [h, k]) => (fn q => case q of
          Node (_, [x], [_, p]) => renamed_to q (exInI x p (point_theorem s_term) (renamed_to (put [] (P.point s) x p) (andI2 h k))) | _ => wrong ()) | _ => wrong)
    (* r' is the number of falsity, and r that of "n_ is no proof of falsity" *)
    val falsity_statement = Notion.number_says (v v0, r')                     (* "v0 proves falsity" *)
    val no_falsity = oneg (Notion.proof_of r')
    fun is_no_proof n = at_names [F.n_] [n] no_falsity
    val no_proof_of_falsity = by_values 2 (oimp (value_is [xw] falsity_statement xt) (oimp (is_untrue xt) (is_no_proof xw))) (fn (_, [e, h]) => (fn q =>
          renamed_to q (move (fn w => neg (is_true w)) (sym e) h)) | _ => wrong)
    val from_falsity_term = Notion.from_falsity_term (v v0, number "code_for_term" [r, v v1])
    val falsity_gives_proof =          (* r is the quotation of a tree *)
      by_values 4 (oimp (numeral_is xw xt) (oimp (value_is [xt] falsity_statement xu) (oimp (answer same xu) (oimp (value_is [xt, xw] from_falsity_term xy) (proof_up_to xt xy)))))
        (fn (hs as [hq, hn, _, hy], [k, e, h, e']) => (fn q => case q of
            Node (_, [x], [_, p]) =>
              let
                val (n, q1) = (element hn, element hq)
                val r_is_tree = move tree (sym (point_of_quotation (r, ha))) (is_tree ha)
                val e0 = trans (point_of_quotation (r', M.tree [] code_bot)) (point_of_tree_term [] code_bot)
                val h = move (fn w => yes_ (n, w)) e0 (move is_true (sym e) h)
                val hs = [hq, hn, point_theorem r_term, point_theorem r'_term, hy]
                val a1 = symbol "code_for_term" [P.point r, q1]
              in Notion.from_falsity hs [r_is_tree, #is_tree (Y.numeral_term hs k)] q (n, a1) h (fn (hw, small, th) =>
                   let val w = element hw
                       val second = (case put [] w x p of Node (_, _, [_, p]) => p | _ => wrong ())
                       val z = V "@k"
                       val some_ = exInI z (conj (N.numeral (Var z) n) (yes_ (w, symbol "code_for_term" [P.point r, Var z]))) hq (andI2 k th)
                   in renamed_to q (exInI x p hw (andI2 (move (fn b => at_most w b) e' small) (renamed_to second some_))) end) end
          | _ => wrong ()) | _ => wrong)

    (* ---- a proof that is given as a tree ---- *)
    val hm = assume (mem r' numerals)           (* the numeral n; its name is r', which the theorems about points know as a closed term *)
    val tm = allInE MKTDSTreePrograms.numerals_are_trees hm
    fun at_name a n = sy "code_for_term" [a, n]
    (* a, u in trees, n a numeral, r and s the quotations of a and u. if u is a proof of a at n, PA proves this *)
    val real_proof =
      let
        val p = assume (Notion.is_proof (vu, at_name va r'))
        val said_ = Notion.real_proof [hu, ha, tm] (vu, at_name va r') p
        val e1 = point_of_quotation (s, hu) val e2 = point_of_quotation (r, ha)
        val (_, th) = MKTDSExtensionNumeralSums.by_points (proof_is same r' s) (fn q => intro_at q (fn q => case q of
              Node (_, [x], [_, p]) =>
                let val hq = tree_point_in tm
                    val th = move (fn w => yes_ (tree_point vu, symbol "code_for_term" [w, tree_point r'])) (sym e2) said_
                    val th = move (fn w => yes_ (w, symbol "code_for_term" [P.point r, tree_point r'])) (sym e1) th
                in renamed_to q (exInI x p hq (renamed_to (put [] (tree_point r') x p) (andI2 (allInE numeral_of_number hm) th))) end
            | _ => wrong ()))
      in th end
    end

    (* ---- "t is a proof at n" ---- *)
    fun flagged w p q = disj (conj (eq w yes) p) (conj (eq w no) q)
    val statement_parts = (statement_term, function_program [hq, ht] statement_term)
    fun proof_answer n t w = flagged w (shows (proof_is same n t)) (shows (proof_is oneg n t))
    val proofs_are_decided =
      members (numeral_numbers, fn p0 => members (#2 statement_parts, fn p1 => members (numbers_are_decided, fn p2 =>
        exists_program [hn, ht] [] (pair vn vt) (proof_answer vn vt) (fn (hi, [rn, rt]) => (fn done =>
          run_program hi p0 (both hi (constant hi h0) rn) [h0, hn] [] (fn (rq, h) =>
            with_function hi p1 statement_term [(rq, andE1 h), (rt, ht)] (fn ((ry, hy), e) =>
              run_program hi p2 ry [hy] [] (fn (rw, w) =>
                let val hq = andE1 h
                    fun case_ law f into = fn (flag, _, _, k) =>
                      done (flag, into (andI2 (refl (result_of flag)) (shown_instance law (List.map closed [hq, hn, ht, hy]) [andE2 h, e, shown_at_nothing [hy] (answer f (element hy)) k])))
                in by_choice hi rw w (case_ proof_yes same (orI1 (conj (eq yes no) (shows (proof_is oneg vn vt)))))
                                     (case_ proof_no oneg (orI2 (conj (eq no yes) (shows (proof_is same vn vt))))) end)))) | _ => wrong))))

    (* ---- the search ----
       The state after m steps is (flag, d): d is the least proof at n, or no number below m is a proof at n *)
    fun state_ n m v = ex_in d' numerals (disj (conj (eq v (pair yes vd)) (shows (least_is n vd))) (conj (eq v (pair no vd)) (shows (none_below n m))))
    fun found_state n m d h = exInI d' (disj (conj (eq (pair yes (element d)) (pair yes vd)) (shows (least_is n vd))) (conj (eq (pair yes (element d)) (pair no vd)) (shows (none_below n m)))) d
          (orI1 (conj (eq (pair yes (element d)) (pair no (element d))) (shows (none_below n m))) (andI2 (refl (pair yes (element d))) h))
    fun open_state n m d h = exInI d' (disj (conj (eq (pair no (element d)) (pair yes vd)) (shows (least_is n vd))) (conj (eq (pair no (element d)) (pair no vd)) (shows (none_below n m)))) d
          (orI2 (conj (eq (pair no (element d)) (pair yes (element d))) (shows (least_is n (element d)))) (andI2 (refl (pair no (element d))) h))
    val search =                    (* one program gives for (n, m) the state after m steps *)
      let
        val (hm, hv) = (assume (mem (Var (V "m'")) numerals), assume (is_tree (Var (V "v'"))))
        val ih = assume (state_ vn (element hm) (element hv))
        val h_zero = tree_of E.zero_numeral
        fun law th hs given_ = shown_instance th (List.map closed hs) given_
      in members (proofs_are_decided, fn p =>
           loop [hn] [] (state_ vn)
             (exists_program [hn] [] vn (state_ vn zero_) (fn (hi, _) => fn done =>
                done (both hi (constant hi hno) (constant hi h_zero), open_state vn zero_ E.zero_numeral (law none_below_zero [hn] []))))
             (exists_program [hn, hm, hv] [concl ih] (step_input [hn]) (state_ vn (succ (element hm))) (fn (hi, [rn, rm, rv]) => (fn done =>
                run_program hi p (both hi rn rm) [hn, hm] [] (fn (rf, h) => members (ih, fn (hd', state) => cases_ state
                  (fn old =>                    (* the least proof was found before *)
                    let val rv' = renamed_result (andE1 old) rv val flag = left hi rv' (hyes, tree_of hd')
                    in done (choose hi flag (rv', both hi rf rm) zero_side, found_state vn (succ (element hm)) hd' (andE2 old)) end)
                  (fn old =>
                    let val rv' = renamed_result (andE1 old) rv val flag = left hi rv' (hno, tree_of hd')
                        fun next make = fn new => let val rf' = renamed_result (andE1 new) rf
                          in done (choose hi flag (rv', both hi rf' rm) no_side, make new) end
                    in cases_ h (next (fn new => found_state vn (succ (element hm)) hm (law least_found [hn, hm] [andE2 old, andE2 new])))
                                (next (fn new => open_state vn (succ (element hm)) hm (law none_below_next [hn, hm] [andE2 old, andE2 new]))) end)))) | _ => wrong))) end

    (* ---- a bound for the least proof ----
       r' is the quotation of falsity, and r that of the tree a = "n_ is no proof of falsity". *)
    val bot_tree = M.tree [] code_bot
    val [hr, hr', hs] = [r_term, r'_term, s_term]
    val statement_tree = constant_tree no_falsity                  (* needs only |- r' in closed_terms *)
    val given_quotations = [own (r, no_falsity), own (r', code_bot)]
    fun proof_below n b = shows (proof_up_to n b)
    (* no proof of falsity: u is a proof of a at n, and the number of u is at most t *)
    val real_law =
      let val given_ = [own (r, va), own (s, vu), mem r' numerals, Notion.is_proof (vu, at_name va r')]
      in allInI a trees (allInI u trees (MKTDSOpenProvability.for_closed [hr, hr', hs] (impIs given_ real_proof))) end
    val small_law =
      let val hts = [assume (shows (sy "code_at_most" [s, vt])), assume (shows (proof_is same vn s))]
      in allInI n' numerals (allInI t' numerals (MKTDSOpenProvability.for_closed [hs] (impIs (List.map concl hts) (shown_instance proof_is_bounded [closed hn, closed ht] hts)))) end
    fun at_ th hs facts = impEs (List.foldl (fn (h, th) => allInE th h) (MKTDSArithmeticLaws.renamed th) hs) facts
    fun bounded_by_tree hn hu hb p size =         (* |- PA proves: some proof of a at n is at most b *)
      let val qu = quotation_closed hu val e = refl (quotation (element hu))
          val real_ = at_ real_law [statement_tree, hu, hr, closed hn, qu] [assume (hd given_quotations), e, hn, p]
      in at_ small_law [hn, hb, qu] [size, real_] end
    (* a proof t of falsity: the proof of a at n that is made from it is the bound *)
    val falsity_law = impE (allInE (allInI a trees (impI (own (r, va)) (#2 falsity_gives_proof))) statement_tree) (assume (hd given_quotations))
    fun is_bound n b = conj (mem b numerals) (proof_below n b)

    (* the program for the case that n is no proof of falsity: a proof in PA of a at n *)
    val no_proof_rule =
      let
        val q = is_no_proof vn
        val ps = [value_is [vn] falsity_statement vt, is_untrue vt]
        val (_, th) = no_proof_of_falsity
        val c0 = case concl th of Node (_, _, [_, c]) => c | _ => wrong ()
        fun instance s = closed_instance [] (s, c0) [closed hn, closed ht]
        val parts_ = derivation_parts (q :: ps, instance (Th (th, th, th)))
      in open_context context0 (fn opened => with_sentence opened no_proof_of_falsity (fn (s, _) =>
           rule_with opened [hn, ht] parts_ ps q (fn js => detached (instance s) js))) end
    val bounds =                    (* one program gives for each numeral n a bound for a proof of a at n *)
      members (numeral_numbers, fn numbers_ => members (function_program [hn] falsity_statement, fn falsity_ => members (numbers_are_decided, fn decides =>
      members (function_program [hn, ht] from_falsity_term, fn from_ => members (no_proof_rule, fn rule_ => members (sizes, fn sizes_ =>
        exists_program [hn] [] vn (is_bound vn) (fn (hi, [rn]) => (fn done =>
          let val r0 = constant hi h0
          in run_program hi numbers_ (both hi r0 rn) [h0, hn] [] (fn (rq, q_) =>
             with_function hi from_ from_falsity_term [(rn, hn), (rq, andE1 q_)] (fn ((ry, hy), from_value) =>
             with_function_proof hi falsity_ falsity_statement [(rn, hn)] (fn ((rt, ht'), (rp, value_)) =>
             run_program hi decides rt [ht'] [] (fn (rw, w) =>
               let
                 val value_shown = shown_at_nothing [hn, ht'] (value_is [vn] falsity_statement (element ht')) value_
                 val ns = [(rn, hn), (rt, ht')]
                 fun of_tree ru = both hi r0 ru
                 fun in_notion ru = run_for hi [ru, rn] (statement_tree :: Notion.programs) (Notion.from_arithmetic (result_of ru, at_name no_falsity vn))
               in by_choice hi rw w
                    (fn (flag, side, ru, k) =>
                       let val rb = guessed hi (of_tree (in_notion (guessed hi (rule_input hi r0 ns [rp, ru]) (#1 rule_)))) (#1 sizes_)
                           val yes_ = shown_at_nothing [ht'] (is_true (element ht')) k
                       in done (choose hi flag (ry, rb) side,
                            andI2 hy (shown_instance (#1 falsity_gives_proof, falsity_law) (List.map closed [andE1 q_, hn, ht', hy]) [andE2 q_, value_shown, yes_, from_value])) end)
                    (fn (flag, side, ru, k) => use_rule_with hi rule_ r0 ns [rp, ru] [value_, k] (fn (rproof, h) =>
                       let val a_n = at_name no_falsity vn
                           val p = up_to ["code_for_term"] (proof (result_of rproof) a_n A.pa) (nothing_out h0 (sentence_tree [hn] (is_no_proof vn)) h)
                           val p = Notion.arithmetic_proof [#result rproof, M.tree [statement_tree, tree_of hn] a_n] (result_of rproof, a_n) p
                           val rproof = in_notion rproof
                           val hu = #result rproof
                       in run_program hi sizes_ (of_tree rproof) [hu] [] (fn (rb, size) =>
                            done (choose hi flag (ry, rb) side, andI2 (andE1 size) (bounded_by_tree hn hu (andE1 size) p (andE2 size)))) end)) end)))) end) | _ => wrong)))))))

    (* ---- the least proof ---- *)
    fun is_least_proof n t = conj (mem t numerals) (shows (least_is n t))
    val least_proofs =
      members (bounds, fn bounds_ => members (search, fn search_ =>
        exists_program [hn] [] vn (is_least_proof vn) (fn (hi, [rn]) => (fn done =>
          run_program hi bounds_ rn [hn] [] (fn (rb, b_) =>
            let val (rs, hs') = succ_run hi (rb, andE1 b_)
            in run_program hi search_ (both hi rn rs) [hn, hs'] [] (fn (rv, state) => members (state, fn (hd', h) =>
                 let fun last e flag = right hi (renamed_result e rv) (flag, tree_of hd')
                 in cases_ h (fn yes_ => done (last (andE1 yes_) hyes, andI2 hd' (andE2 yes_)))
                      (fn no_ =>            (* PA is consistent *)
                         let val r = last (andE1 no_) hno
                             val falsity = shown_instance some_below (List.map closed [hn, andE1 b_]) [andE2 no_, andE2 b_]
                         in raa (gives_w (program_of r) vn (is_least_proof vn)) (notE (open_def_with [] MKTDSArithmeticModel.arithmetic_is_consistent) falsity) end) end)) end)) | _ => wrong)))

    val least_proof_is_unique =     (* n, t, w numerals: PA proves both t and w to be the least proof at n, so t = w *)
      let val hw = assume (mem vw numerals)
          val hts = [assume (shows (least_is vn vt)), assume (shows (least_is vn vw))]
          val same_ = shown_instance least_is_unique (List.map closed [hn, ht, hw]) hts
          val e = eq vt vw
          val no = assume (E.shows (oneg (A.equal vt vw)))
          val th = orE2 (allInE (allInE (MKTDSArithmeticLaws.renamed E.different_numerals_refuted) ht) hw) (assume e)
                     (contradiction e [member_set (sentence_tree [ht, hw] (A.equal vt vw))] same_ no)
      in allInI n' numerals (allInI t' numerals (allInI w numerals (impIs (List.map concl hts) th))) end

    (* ---- the selector, without assumptions ----
       least_consistency_proof(n, t): the formula "t is the least proof of the consistency statement at n". The selector is the class of the pairs (n, t)
       for which PA proves it. *)
    val r'_value = quotation code_bot
    val r_formula = put [] r'_value (V "r'") no_falsity
    val (name, selector_name) = Notion.selector_names
    val programs = List.map element Notion.programs
    val parameters = List.map (fn Var (V p) => p | _ => wrong ()) programs
    (* the closed variables of the notion stand for the quotations of its programs *)
    fun with_programs u = List.foldl (fn ((h, p), u) => (case element h of Var x => put [] (quotation p) x u | _ => wrong ())) u (ListPair.zip (Notion.closed_variables, programs))
    val r_value = quotation (with_programs r_formula)
    fun with_values u = with_programs (put [] r'_value (V "r'") (put [] r_value (V "r") u))
    val _ = define_term (name, parameters @ ["n1", "t1"], with_values (least_is vn vt))
    fun least_proof n t = sy name (programs @ [n, t])
    val (x', y') = (V "@x", V "@y")                  (* [WHY] unusual names, so that no term put for a variable is caught *)
    val rule_ = (x', y', conjs [mem (Var x') numerals, mem (Var y') numerals, shows (least_proof (Var x') (Var y'))])
    val _ = define_term (selector_name, parameters, let val (x, y, p) = rule_ in pairs_with x y p end)
    val selector = sy selector_name programs
    val statement_quotation =        (* |- the quotation of the statement is a closed term *)
      quotation_closed (List.foldl (fn (h, th) => allInE th h) (MKTDSOpenProvability.for_closed (hr' :: Notion.closed_variables) statement_tree)
                          (quotation_closed bot_tree :: List.map quotation_closed Notion.programs))
    (* |- th with these quotations; a closed variable that is not used gets 0 *)
    fun for_quotations th =
      let val zero_term = closed E.zero_numeral
          val tb = quotation_closed bot_tree
          val tps = List.map quotation_closed Notion.programs
          val terms = [statement_quotation, tb, zero_term] @ (if null tps then [zero_term] else tps)
          val th = MKTDSOpenProvability.for_closed R.closed_variables (impIs (given_quotations @ Notion.quotations) th)
      in impEs (List.foldl (fn (h, th) => allInE th h) (MKTDSArithmeticLaws.renamed th) terms)
           ([refl r_value, refl r'_value] @ List.map (refl o quotation) programs) end
    fun as_symbol p n t th = move p (sym (unfold (body_variables (least_proof n t)) (least_proof n t))) th
    (* for the program hp of least_proofs: |- t = selector(n) is a numeral, PA proves it to be the least proof at n, and the program computes it *)
    val law_ = for_quotations least_proofs
    val unique_ = for_quotations least_proof_is_unique
    fun with_value_at law use = members (allInE (MKTDSArithmeticLaws.renamed law) hn, fn (hw, h) =>
      let
        val t = element hw val (c, h) = (andE1 h, andE2 h)
        val hs_ = [member_set hn, member_set hw]
        fun shown_at u th = as_symbol shows vn u th
        val e = SP.value_of_pairs hs_ rule_ (vn, t) (andIs [hn, andE1 h, shown_at t (andE2 h)]) (fn u => fn h' =>
              let val [_, hu, k] = parts 3 h'
                  val k = move shows (unfold (body_variables (least_proof vn u)) (least_proof vn u)) k
              in sym (impEs (List.foldl (fn (h, th) => allInE th h) (MKTDSArithmeticLaws.renamed unique_) [hn, andE1 h, hu]) [andE2 h, k]) end)
        val e = move (fn w => eq (sy "value" [w, vn]) t) (sym (unfold (MKTDSArithmeticModel.own_names selector) selector)) e
      in use (sym e, c, andI2 (andE1 h) (shown_at t (andE2 h))) end)
    fun value_ n = sy "value" [selector, n]
    val least_consistency_proof_is_unique =     (* n, t, w numerals: if PA proves t and w to be the least proof at n, t = w *)
      let val hw = assume (mem vw numerals)
          val hts = [assume (shows (least_proof vn vt)), assume (shows (least_proof vn vw))]
          fun opened_ u h = move shows (unfold (body_variables (least_proof vn u)) (least_proof vn u)) h
          val th = impEs (List.foldl (fn (h, th) => allInE th h) (MKTDSArithmeticLaws.renamed unique_) [hn, ht, hw]) (ListPair.map (fn (u, h) => opened_ u h) ([vt, vw], hts))
      in allInI n' numerals (allInI t' numerals (allInI w numerals (impIs (List.map concl hts) th))) end
    val selector_is_primitive_recursive =
      let val (j, n) = (V "j", V "n1")
          fun goal p = all_in n numerals (computes p (Var n) (value_ (Var n)))
      in close_def_with [j, n] (sy "isPrimitiveRecursive" [selector, numerals])
           (members (law_, fn (hp, law) => exInI j (goal (Var j)) hp (allInI n numerals (with_value_at law (fn (e, c, _) => move (computes (element hp) vn) e c))))) end
    val selector_gives_least_proofs =   (* n in numerals: the selector gives a numeral, and PA proves it to be the least proof at n *)
      members (law_, fn (_, law) => allInI n' numerals (with_value_at law (fn (e, _, h) => move (fn w => conj (mem w numerals) (shows (least_proof vn w))) e h)))
  end
end;
