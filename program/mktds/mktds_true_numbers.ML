(* program/mktds/mktds_true_numbers.ML: the formulas of the rules describe the numbers of the true judgements. Untrusted: every theorem is a
   value of MKTDSPedestal.thm. Choices: mktds_selector_proofs.ML.dev.md.

   If the set that a and b name agrees below n with the numbers of the true judgements, then one of the formulas of the rules holds at n if and only if
   n is such a number. *)
use "mktds/mktds_rule_formulas.ML";
structure MKTDSTrueNumbers =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSJudgements
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure L = MKTDSArithmeticLaws
    structure N = MKTDSArithmeticSets
    structure M = MKTDSArithmeticNumbers
    structure O = MKTDSTreeOrder
    structure F = MKTDSArithmeticFormulas
    structure T = MKTDSArithmeticTruth
    structure W = MKTDSArithmeticValues
    structure C = MKTDSTreeCodes
    structure R = MKTDSJudgementRules
    structure G = MKTDSRuleFormulas
    val [j, k, l, n, p, q, t] = List.map V ["j", "k", "l", "n", "p", "q", "t"]
    val [vj, vk, vl, vn, vp, vq, vt] = List.map Var [j, k, l, n, p, q, t]
    open E.Numbers
    val (has, trees) = (M.has, M.trees)
    val p0 = A.pa_zero
    val is_number = C.is_number
    fun ends h = case concl h of Node (_, _, [c, t]) => (c, t) | _ => raise MKTDS "ends"
  in
    (* ---- numbers of trees ---- *)
    (* closed terms with the number of one tree are equal in PA; trees with one number are equal *)
    val equal_numbers =
      let val (h1, h2) = (assume (is_number vc vt), assume (is_number vd vt))
          val hs = [#2 (C.number_parts h1), #2 (C.number_parts h2)]
          val ht = #1 (C.number_parts h1)
      in allIs [c, d, t] (impIs [concl h1, concl h2] (C.with_value h1 (fn (hk, k1, e1) => C.with_value h2 (fn (hl, k2, e2) =>
           let val same = O.same_number (hl, k2, ht) (hk, k1, ht)       (* the numeral of d is that of c *)
               val hs = number_closed hk :: hs
           in L.chain hs [e1, L.symmetric hs (move (fn w => is vd w) same e2)] end)))) end
    val equal_trees =
      let val (h1, h2) = (assume (is_number vc vs), assume (is_number vd vt))
          val e = assume (is vc vd)
          val hs = [#2 (C.number_parts h1), #2 (C.number_parts h2)]
          val (t1, t2) = (#1 (C.number_parts h1), #1 (C.number_parts h2))
      in allIs [c, d, s, t] (impIs [concl h1, concl h2, concl e] (C.with_value h1 (fn (hk, k1, e1) => C.with_value h2 (fn (hl, k2, e2) =>
           let val hs = number_closed hk :: number_closed hl :: hs
               val same = M.same_numeral (hk, hl) (L.chain hs [L.symmetric hs e1, e, e2])
               val sets = List.map A.member_set [t1, t2, hk, hl]
               val both = impE (at_with sets [vt, A.element hl] (impE (at_with sets [vs, A.element hk] M.number_is_unique) k1)) k2
           in impE (iffE2 both) same end)))) end
    (* the numeral n is the number of t: |- has t n *)
    val number_of_numeral =
      let val (hn, h) = (assume (mem vn numerals), assume (is_number vn vt))
      in allIs [n, t] (impIs [concl hn, concl h] (C.with_value h (fn (hk, k1, e) => move (has vt) (sym (M.same_numeral (hn, hk) e)) k1))) end

    val () = define_term ("true_numbers", [], class n (conj (mem vn numerals) (ex j (conj (mem vj truths) (is_number vn vj)))))
    val true_numbers = sy "true_numbers" []
    val () = define_form ("agreesBelow", ["n", "a", "b"], all_in u numerals (imp (O.less vu vn) (iff (N.member_divides vu (va, vb)) (mem vu true_numbers))))
    fun agrees n a b = sy "agreesBelow" [n, a, b]
    fun into_numbers hn hj h =
      let val n = A.element hn
      in A.into_class (n, true_numbers) (A.member_set hn) (fn goal => case goal of
           Node (_, _, [_, Node (_, [x], [p])]) => andI2 hn (exI x p (A.element hj) (andI2 hj h)) | _ => raise MKTDS "into_numbers") end
    fun out_numbers h k = let val th = A.out_of h in obtain (andE2 th) (fn (_, th) => k (andE1 th, andE2 th)) end
    (* equal closed terms are less than n together, and in the set together *)
    fun right_of e = case concl e of Node (_, _, [_, Node (_, _, [u, v])]) => (u, v) | _ => raise MKTDS "right_of"
    fun moved_less hs e th =         (* PA |- u = v and isLess(u, n): isLess(v, n) *)
      let val (u, v) = right_of e val n = #2 (ends th)
      in members (open_def_with [l] th, fn (hl, e1) =>
           let val hs = hl :: hs val w = succ (A.element hl)
           in close_def_with [l] (O.less v n) (exInI l (is (plus v (succ vl)) n) hl (L.chain hs [L.symmetric hs (L.rewritten hs [e] (plus u w)), e1])) end) end
    fun moved_member hs (a, b) e th =      (* and the same for the membership *)
      let val (u, v) = right_of e
      in members (open_def_with [q] th, fn (hq, e1) =>
           let val hs = hq :: hs
           in MKTDSArithmeticDivisibility.divides_intro hs (N.member_modulus v b, a) (A.element hq)
                (L.chain hs [L.symmetric hs (L.rewritten hs [e] (times (N.member_modulus u b) (A.element hq))), e1]) end) end
    val closed_abn = List.map (fn v => assume (mem v closed_terms)) [va, vb, vn]
    (* what is checked is the number of a true judgement *)
    val checked_is_true =
      let
        val (hp, h, h') = (assume (mem vp closed_terms), assume (G.checked vp vn va vb), assume (agrees vn va vb))
        val th = open_def_with [] h
        val th = members (allInE E.closed_terms_have_values hp, fn (hk, e) =>
          let
            val hs = number_closed hk :: hp :: closed_abn
            val less = moved_less hs e (andE1 th)
            val mem_ = moved_member hs (va, vb) e (andE2 th)
            val here = impE (iffE1 (impE (allInE (open_def_with [u] h') hk) less)) mem_
          in out_numbers here (fn (hj, h) => exI j (conj (mem vj truths) (is_number vp vj)) (A.element hj) (andI2 hj (C.moved_number hp e h))) end)
      in allIs [p, n, a, b] (impIs (List.map concl ([hp, h, h'] @ closed_abn)) th) end
    (* the number of a true judgement that is below another one is checked *)
    val true_is_checked =
      let
        val hj = assume (mem vj truths)
        val (h, hn, h0, hb, h') = (assume (is_number vp vj), assume (mem vn numerals), assume (is_number vn vt), assume (O.below_ vj vt), assume (agrees vn va vb))
        val hp = #2 (C.number_parts h)
        val tj = #1 (C.number_parts h)
        val tt = #1 (C.number_parts h0)
        val has_n = impEs (at_with [] [vn, vt] number_of_numeral) [hn, h0]
        val closed_ = number_closed hn :: hp :: List.take (closed_abn, 2)
        val th = C.with_value h (fn (hk, k1, e) => O.with_below hb (fn (m1, m2, (hl, e1)) =>
          let
            val (k, m, m') = (A.element hk, A.element (#1 m1), A.element (#1 m2))
            val hs = List.map number_closed [hk, #1 m1, #1 m2] @ hl :: closed_
            val less_ = move (fn w => is (plus w (succ (A.element hl))) m') (O.same_number m1 (hk, k1, tj)) e1
            val less_ = move (fn w => is (plus k (succ (A.element hl))) w) (O.same_number m2 (hn, has_n, tt)) less_
            val less = close_def_with [l] (O.less k vn) (exInI l (is (plus k (succ vl)) vn) hl less_)
            val here = impE (iffE2 (impE (allInE (open_def_with [u] h') hk) less)) (into_numbers hk hj (C.numeral_number (hk, k1, tj)))
            val back = L.symmetric hs e
          in close_def_with [] (G.checked vp vn va vb) (andI2 (moved_less hs back less) (moved_member hs (va, vb) back here)) end))
      in allIs [p, j, n, t, a, b] (impIs (List.map concl ([hj, h, hn, h0, hb, h'] @ List.take (closed_abn, 2))) th) end
    (* equal numbers of pairs have equal parts. [WHY] a law with variables: for pairs of pairs the ring procedure takes minutes *)
    val pairs_equal =
      let
        val hs = List.map (fn v => assume (mem v closed_terms)) [va, vb, vc, vd]
        val (u1, u2) = (M.number_pair va vb, M.number_pair vc vd)
        val two = succ (succ A.pa_zero)
        val e = assume (is (M.code_pair va vb) (M.code_pair vc vd))
        val inside = L.law_at MKTDSArithmeticDivisibility.plus_cancels hs [two, u1, u2] [L.chain hs [L.calculate hs (plus two u1) (M.code_pair va vb), e, L.calculate hs (M.code_pair vc vd) (plus two u2)]]
      in L.law [a, b, c, d] [concl e] (L.law_at M.number_pair_injective hs [va, vb, vc, vd] [inside]) end
    (* a tree with the number of a pair is a pair of trees with the numbers c and d *)
    fun parts_form (c, d) u = ex_in a trees (ex_in b trees (conjs [eq u (pair va vb), is_number c va, is_number d vb]))
    val number_of_pair_has_parts =
      let
        val (cc, cd, h) = (assume (mem vc closed_terms), assume (mem vd closed_terms), assume (is_number (F.pa_pair vc vd) vj))
        val goal = parts_form (vc, vd) vj
        val tj = #1 (C.number_parts h)
        val th = C.with_value h (fn (hm, km, e) =>
          let
            val m = A.element hm
            val pair_ = M.code_pair vc vd
            val hs = [cc, cd, number_closed hm]
            val e' = up_to [F.pa_pair_name] (is pair_ m) e
            fun impossible number eq_ use =      (* j is 0 or {0} *)
              let val same = O.same_number (hm, move (fn w => has w m) eq_ km, #3 number) number
              in N.absurd goal (use (move (fn w => is pair_ w) same e')) end
            val down = M.number_pair vc vd
            val case0 = fn eq_ => impossible O.number_0 eq_ (fn e => L.law_at MKTDSArithmeticDivisibility.succ_not_zero hs [succ down] [L.chain hs [L.calculate hs (succ (succ down)) pair_, e]])
            val case1 = fn eq_ => impossible O.number_1 eq_ (fn e =>
              L.law_at MKTDSArithmeticDivisibility.succ_not_zero hs [down] [L.law_at MKTDSArithmeticDivisibility.plus_cancels hs [succ p0, succ down, p0]
                [L.chain hs [L.calculate hs (plus (succ p0) (succ down)) pair_, e, L.calculate hs (succ p0) (plus (succ p0) p0)]]])
            val case2 = fn h => members (h, fn (h1, h) => members (h, fn (h2, eq_) =>
              O.with_number h1 (fn n1 => O.with_number h2 (fn n2 => O.with_pair (n1, n2) (fn (r, e2) =>
                let
                  val (x, y) = (A.element (#1 n1), A.element (#1 n2))
                  val hs = number_closed (#1 n1) :: number_closed (#1 n2) :: number_closed (#1 r) :: hs
                  val same = O.same_number (hm, move (fn w => has w m) eq_ km, #3 r) r
                  val e3 = L.chain hs [move (fn w => is pair_ w) same e', L.symmetric hs e2]
                  val both = L.law_at pairs_equal hs [vc, vd, x, y] [e3]
                  val (s, t) = (A.element h1, A.element h2)
                in exInI a (ex_in b trees (conjs [eq vj (pair va vb), is_number vc va, is_number vd vb])) h1
                     (exInI b (conjs [eq vj (pair s vb), is_number vc s, is_number vd vb]) h2 (andIs [eq_,
                       C.number_by (h1, cc, #1 n1, #2 n1, andE1 both), C.number_by (h2, cd, #1 n2, #2 n2, andE2 both)])) end)))))
          in R.alternatives goal (allInE R.tree_forms tj) [case0, case1, case2] end)
      in allIs [j, c, d] (impIs [concl cc, concl cd, concl h] th) end
    (* use gets |- a in trees, |- b in trees, |- j = (a, b), |- isNumberOf(c, a) and |- isNumberOf(d, b), from |- isNumberOf(pa_pair c d, j) *)
    fun with_parts_of (cc, cd) h use =
      members (impEs (at_with [] [#2 (ends h), A.element cc, A.element cd] number_of_pair_has_parts) [cc, cd, h], fn (ha, th) =>
        members (th, fn (hb, th) => let val [e, n1, n2] = parts 3 th in use (ha, hb, e, n1, n2) end))
    (* The tree t that a term c is the number of, read off c: use gets |- t = u, where u is built as c is, from the trees in known: theorems
       |- isNumberOf(c', t'). A part c' that is no pair and has no tree in known gets a new one. h: |- isNumberOf(c, t); hs: closed terms *)
    fun read_tree hs known h use =
      let
        val (c, t) = ends h
        fun right_of_eq e = case concl e of Node (_, _, [_, u]) => u | _ => raise MKTDS "read_tree"
      in case List.find (fn k => #1 (ends k) = c) known of
          SOME k => use (known, impEs (at_with [] [c, c, t, #2 (ends k)] equal_trees) [h, k, L.reflexive [#2 (C.number_parts k)] c])
        | NONE => (case c of
            Node ("pa_pair", _, [p, q]) => with_parts_of (F.closed_of hs p, F.closed_of hs q) h (fn (_, _, e, h1, h2) =>
              read_tree hs known h1 (fn (known, e1) => read_tree hs known h2 (fn (known, e2) =>
                use (known, move (fn w => eq t (pair (right_of_eq e1) w)) e2 (move (fn w => eq t (pair w (#2 (ends h2)))) e1 e)))))
          | _ => use (h :: known, refl t)) end
    (* the number of "x is a tree": x has a number *)
    val tree_numbers_known =
      let
        val (hj, hk, h) = (assume (mem vj truths), assume (mem vk numerals), assume (is_number (C.tree_code (fn u => u) (says ("says_tree", [vk]))) vj))
        val h' = up_to ["number_says_tree"] (is_number (F.pa_pair p0 vk) vj) h
        val th = with_parts_of (E.zero_closed, number_closed hk) h' (fn (_, hb, _, _, no) => exI t (conj (mem vt trees) (is_number vk vt)) (A.element hb) (andI2 hb no))
      in allIs [j, k] (impIs [concl hj, concl hk, concl h] th) end

    (* ---- one rule ---- *)
    val h_env = G.h_env
    val h_agrees = assume (agrees vn va vb)
    val [hn, ha, hb] = G.env_numbers
    val closed_ab = List.map number_closed [ha, hb]
    fun code_ h = case concl h of Node (_, _, c :: _) => c | _ => raise MKTDS "code_"          (* c, for isNumberOf(c, t) and isChecked(c, n, a, b) *)
    (* if the formula of a rule holds, n is the number of a true judgement *)
    fun formula_is_sound (r as {n = m, conclusion, premises, ...} : rule) truth =
      let
        val h = assume (holds (G.rule_code r) vs)
        val cn = number_closed hn
        val abn = closed_ab @ [cn]
        fun true_for closed_ h k = obtain (impEs (at_with [] [code_ h, vn, va, vb] checked_is_true) ([closed_, h, h_agrees] @ abn)) (fn (_, th) => k (andE1 th, andE2 th))
        fun finish hks th =
          let
            val facts = parts (1 + m + length (premises (List.map A.element hks))) th
            val e = hd facts
            val (tree_checks, checks) = (List.take (tl facts, m), List.drop (facts, 1 + m))
            val cks = List.map number_closed hks
            fun trees_ (hk :: hks, h :: hs) known k_ =
                  true_for (F.closed_of cks (code_ h)) h (fn (hj, no) =>
                    obtain (impEs (at_with [] [snd_ no, A.element hk] tree_numbers_known) [hj, hk, no]) (fn (_, th) => trees_ (hks, hs) (known @ [(andE1 th, andE2 th)]) k_))
              | trees_ _ known k_ = k_ known
            and snd_ h = #2 (ends h)
          in trees_ (hks, tree_checks) [] (fn known =>
               let
                 val (ts, numbers) = (List.map #1 known, List.map #2 known)
                 val xs = List.map A.element ts
                 fun number u = C.number_of numbers u
                 fun premises_ ([], _) hs k = k hs
                   | premises_ (p :: ps, h :: checks) hs k =
                       let val own = number (says p) val hc = #2 (C.number_parts own)
                       in true_for hc h (fn (hj, no) =>
                            let val same = impEs (at_with [] [code_ own, code_ own, A.element hj, says p] equal_trees) [no, own, L.reflexive [hc] (code_ own)]
                            in premises_ (ps, checks) (hs @ [move (fn w => mem w truths) same hj]) k end) end
                   | premises_ _ _ _ = raise MKTDS "formula_is_sound"
               in premises_ (premises xs, checks) [] (fn hs =>
                    let
                      val th = rule_is_sound r xs (ts, hs)
                      val own = number (A.element th)
                    in into_numbers hn th (C.moved_number cn e own) end) end) end
        fun go 0 hks th = finish hks th
          | go i hks th = obtain th (fn (_, h) => go (i - 1) (hks @ [andE1 h]) (andE2 (andE2 h)))
      in impI (concl h) (go m [] (impE (iffE1 (andE2 truth)) h)) end
    (* if n is the number of a true judgement that the rule reaches, the formula of the rule holds *)
    fun formula_is_complete truth_of_rule ({rule = r, us, trees = ts, premises = hs, smaller} : R.reached) h0 =
      let
        val {n = m, conclusion, premises, ...} = r
        val truth = truth_of_rule r
        val cn = number_closed hn
        val has_n = impEs (at_with [] [vn, #2 (ends h0)] number_of_numeral) [hn, h0]
        val whole = says (conclusion us)
        fun numbers_ [] known k = k known
          | numbers_ (t :: ts) known k =          (* one numeral for a tree that stands for two variables *)
              case List.find (fn p : thm * thm * thm => concl (#3 p) = concl t) known of
                SOME p => numbers_ ts (known @ [p]) k
              | NONE => O.with_number t (fn p => numbers_ ts (known @ [p]) k)
      in numbers_ ts [] (fn known =>
           let
             val numbers = List.map C.numeral_number known
             fun number u = C.number_of numbers u
             val own = number whole
             val e = impEs (at_with [] [vn, code_ own, whole] equal_numbers) [h0, own]
             fun check (p, h) =
               let val own = number (says p)
               in impEs (at_with [] [code_ own, says p, vn, whole, va, vb] true_is_checked) ([h, own, hn, h0, smaller (says p), h_agrees] @ closed_ab) end
             val tree_facts = List.map (fn t => state ("says_tree", [A.element t]) [t]) ts
             val body = andIs (e :: List.map (fn (u, h) => check (("says_tree", [u]), h)) (ListPair.zip (us, tree_facts)) @ List.map check (ListPair.zip (premises us, hs)))
             fun at_most (hk, k1, t) = O.with_below (smaller (A.element t)) (fn (m1, m2, (hl, e)) =>
               let
                 val w = succ (A.element hl)
                 val e = move (fn u => is (plus u w) (A.element (#1 m2))) (O.same_number m1 (hk, k1, t)) e
                 val e = move (fn u => is (plus (A.element hk) w) u) (O.same_number m2 (hn, has_n, #1 (C.number_parts h0))) e
               in G.below_by [hl, cn] (hk, vn) (E.succ_closed hl, e) end)
             fun intro [] _ = body
               | intro (p :: ps) goal = (case goal of
                   Node (_, [x], [_, q]) =>
                     let val hk = #1 p val q' = put [] (A.element hk) x q
                         val rest = case q' of Node (_, _, [_, rest]) => rest | _ => raise MKTDS "formula_is_complete"
                     in exInI x q hk (andI2 (at_most p) (intro ps rest)) end
                 | _ => raise MKTDS "formula_is_complete")
             val i = andE2 truth
           in impE (iffE2 i) (intro known (#2 (F.sides i))) end) end
    val rule_truths = List.map (fn r => (#name r, G.rule_truth r)) rules
    fun truth_of_rule (r : rule) = #2 (valOf (List.find (fn (s, _) => s = #name r) rule_truths))

    (* ---- all rules ---- *)
    fun any [r] = G.rule_code r | any (r :: rs) = sy "code_or" [G.rule_code r, any rs] | any [] = raise MKTDS "any"
    val (first_rules, later_rules) = (List.take (rules, 26), List.drop (rules, 26))         (* [WHY] two definitions: at most 160 symbols *)
    val () = define_term ("code_later_rules", [], any later_rules)
    val () = define_term ("code_step", [], List.foldr (fn (r, q) => sy "code_or" [G.rule_code r, q]) (sy "code_later_rules" []) first_rules)
    val step_symbols = ["code_step", "code_later_rules"]
    val () = constructors := !constructors @ step_symbols
    val code_step = sy "code_step" []
    (* For the rules r :: rs from each place on: |- decided and |- holds(any (r :: rs), s) <-> holds(r, s) or holds(any rs, s), and at the end
       |- decided(any rules, s). [WHY] a table, since each step needs the theorem of the next place *)
    val (steps, all_decided) =
      let
        val env = G.environment_of G.rule_names h_env
        val (somewhere, sets) = (hd (#places env), #sets env)
        fun table [r] = ([], andE1 (truth_of_rule r))
          | table (r :: rs) =
              let val (steps, d) = table rs
                  val th = T.at_env sets somewhere T.disjunction_is_decided [G.rule_code r, any rs] [andE1 (truth_of_rule r), d]
              in (andE2 th :: steps, andE1 th) end
          | table [] = raise MKTDS "table"
      in table rules end
    (* whatever a and b name, PA decides whether a rule reaches n *)
    val step_is_decided = allIs [MKTDSProofCodes.s, n, a, b] (impI (concl h_env) (up_to step_symbols (decided code_step vs) all_decided))
    val rules_describe_true_numbers =
      let
        val goal = mem vn true_numbers
        fun out ([r], _) = formula_is_sound r (truth_of_rule r)
          | out (r :: rs, step :: steps) =
              let val h = assume (holds (any (r :: rs)) vs)
              in impI (concl h) (orE2 (impE (iffE1 step) h) (impE (formula_is_sound r (truth_of_rule r)) (assume (holds (G.rule_code r) vs)))
                   (impE (out (rs, steps)) (assume (holds (any rs) vs)))) end
          | out _ = raise MKTDS "out"
        fun enter (r : rule) h ([_], _) = h
          | enter r h (r' :: rs, step :: steps) =
              impE (iffE2 step) (if #name r = #name r' then orI1 (holds (any rs) vs) h else orI2 (holds (G.rule_code r') vs) (enter r h (rs, steps)))
          | enter _ _ _ = raise MKTDS "enter"
        val whole = holds (any rules) vs
        val back = let val m = assume goal in impI goal (out_numbers m (fn (hj, h0) =>
          impE (R.by_rules hj (fn j => imp (is_number vn j) whole) (fn reached =>
            let val h = assume (is_number vn (says (#conclusion (#rule reached) (#us reached))))
            in impI (concl h) (enter (#rule reached) (formula_is_complete truth_of_rule reached h) (rules, steps)) end)) h0)) end
        val th = andI2 all_decided (iffI (out (rules, steps)) back)
        val th = up_to step_symbols (conj (decided code_step vs) (iff (holds code_step vs) goal)) th
      in allIs [MKTDSProofCodes.s, n, a, b] (impIs [concl h_env, concl h_agrees] th) end
  end
end;
