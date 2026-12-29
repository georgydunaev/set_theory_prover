(* program/mktds/mktds_proof_predicate.ML: PA proves or refutes each instance of "x is the number of a proof and of its last formula", as it
   should. Load after mktds_proof_formula.ML. Untrusted: every theorem is a value of MKTDSPedestal.thm.
   Choices: mktds_selector_proofs.ML.dev.md. *)
structure MKTDSCertificateLaws =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSJudgements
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
    structure G = MKTDSRuleFormulas
    structure D = MKTDSTrueNumbers
    val (succ, plus, times, numerals, shows, closed_terms, has, trees) = (A.succ, A.plus, A.times, A.numerals, E.shows, E.closed_terms, M.has, M.trees)
    val (element, number_closed, hc) = (A.element, E.closed_numeral, N.hc)
    val [i, j, k, l, m, n] = List.map V ["i", "j", "k", "l", "m", "n"]
    val [vi, vj, vk, vl, vm, vn] = List.map Var [i, j, k, l, m, n]
    fun move f e th = let val z = fresh () in impE (replace z (f (Var z)) e) th end
    fun is s t = shows (A.equal s t)
    fun members (th, k) = obtain th (fn (_, h) => k (andE1 h, andE2 h))
    fun holds c s = sy "holds" [c, s]
    fun number x = assume (mem (Var x) numerals)
    structure P = MKTDSCertificates
    val (code_pair, pa_pair, below) = (M.code_pair, F.pa_pair, T.below)
    fun opened_pairs q th = up_to [F.pa_pair_name] q th
  in
    (* ---- the least number with a property ----
       least p from: for the statement p about numerals, |- p(n) and |- n in numerals: goal, where use gets a numeral with p and
       |- for all k in numerals, not p(k) if k + S(l) = that numeral *)
    fun smaller k n = ex_in l numerals (is (plus k (succ vl)) n)
    fun none_below p n = all_in k numerals (imp (smaller vk n) (neg (p vk)))
    fun least_with p = ex_in m numerals (conj (p vm) (none_below p vm))
    fun least_number p (hn, h) =
      let
        fun claim n = disj (none_below p n) (least_with p)
        val hk = number k
        val use_zero = orI1 (least_with p) (allInI k numerals (impI (smaller vk A.pa_zero) (members (assume (smaller vk A.pa_zero), fn (hl, e) =>
          let val hs = List.map number_closed [hk, hl] val l' = element hl
          in N.absurd (neg (p vk)) (L.law_at N.succ_not_zero hs [plus vk l'] [L.chain hs [L.symmetric hs (L.law_at L.plus_succ hs [vk, l'] []), e]]) end))))
        fun use_succ (hm, ih) =
          let
            val m' = element hm
            val none = assume (none_below p m')
            val found = orI2 (none_below p (succ m')) (exInI m (conj (p vm) (none_below p vm)) hm (andI2 (assume (p m')) none))
            val no = assume (neg (p m'))
            val s = assume (smaller vk (succ m'))
            val at_k = members (s, fn (hl, e) =>
              let
                val hs = List.map number_closed [hk, hl, hm]
                val one = succ A.pa_zero
                fun goal r = imp (is (plus vk (succ r)) (succ m')) (neg (p vk))
                fun given r = assume (is (plus vk (succ r)) (succ m'))
                fun down hs r = L.law_at N.plus_cancels hs [one, plus vk r, m'] [L.chain hs [L.calculate hs (plus one (plus vk r)) (plus vk (succ r)), given r,
                                  L.calculate hs (succ m') (plus one m')]]
                val same = impI (concl (given A.pa_zero))
                  (let val e = M.same_numeral (hk, hm) (L.chain hs [L.symmetric hs (L.law_at L.plus_zero hs [vk] []), down hs A.pa_zero])
                   in move (fn w => neg (p w)) (sym e) no end)
                fun next h = let val r = element h val hs = number_closed h :: hs
                  in impI (concl (given (succ r))) (impE (impE (allE vk (allI k (impI (concl hk) (allInE none hk)))) hk)
                       (exInI l (is (plus vk (succ vl)) m') h (down hs (succ r)))) end
              in impE (allInE (N.numeral_cases (fresh ()) goal same next) hl) e end)
            val still = orI1 (least_with p) (allInI k numerals (impI (concl s) at_k))
          in orE2 ih (orE2 (by [] (disj (p m') (neg (p m')))) found still) (orI2 (none_below p (succ m')) (assume (least_with p))) end
        val all_ = E.numeral_induction (n, claim) use_zero use_succ
        val none = assume (none_below p (succ (element hn)))
        val zero_more = let val hs = [number_closed hn] val n' = element hn
          in exInI l (is (plus n' (succ vl)) (succ n')) E.zero_numeral (L.calculate hs (plus n' (succ A.pa_zero)) (succ n')) end
      in orE2 (allInE all_ (E.succ_numeral hn)) (raa (least_with p) (notE (impE (allInE none hn) zero_more) h)) (assume (least_with p)) end

    (* the parts of a pair, from PA |- (r, s) = (r', s'). [WHY] a law with variables: for pairs of pairs the ring procedure takes minutes *)
    val pairs_equal =
      let
        val hs = List.map (fn v => assume (mem v closed_terms)) [va, vb, vc, vd]
        val (u1, u2) = (M.number_pair va vb, M.number_pair vc vd)
        val two = succ (succ A.pa_zero)
        val e = assume (is (code_pair va vb) (code_pair vc vd))
        val inside = L.law_at N.plus_cancels hs [two, u1, u2] [L.chain hs [L.calculate hs (plus two u1) (code_pair va vb), e, L.calculate hs (code_pair vc vd) (plus two u2)]]
      in L.law [a, b, c, d] [concl e] (L.law_at (impE M.number_pair_injective hc) hs [va, vb, vc, vd] [inside]) end
    fun same_parts hs (r, s, r', s') e = let val both = L.law_at pairs_equal hs [r, s, r', s'] [e] in (andE1 both, andE2 both) end
    fun closed_all hs = List.map number_closed hs
    (* "u is in the set of a and b" as the formula has it, and back *)
    fun member_out hs (m, a, b) th = members (th, fn (hq, th) => N.divides_intro (number_closed hq :: hs) (N.member_modulus m b, a) (element hq) (andE2 th))
    fun body_of goal = case goal of Node ("ExIn", [x], [_, p]) => (x, p) | _ => raise MKTDS "body_of"
    fun some goal hn th = let val (x, p) = body_of goal in exInI x p hn th end
    fun some_body goal hn = let val (x, p) = body_of goal in case put [] (element hn) x p of Node (_, _, [_, q]) => q | _ => raise MKTDS "some_body" end
    fun member_in hs (m, a, b) goal th = G.numeral_factor hs (m, a, b) th (fn (hq, small, e) => some goal hq (andI2 small e))
    fun in_set m (a, b) = N.member_divides m (a, b)
    fun true_number m = mem m D.true_numbers
    (* |- r is at most n, from r < m and |- m is at most n; hs: for m and n *)
    fun less_is_below hs (hr, m, n) less small = members (open_def_with [fresh ()] less, fn (hl, e1) => members (small, fn (hs_, e2) =>
      let
        val (r, l', s') = (element hr, element hl, element hs_)
        val hs = hl :: closed_all [hr, hs_] @ hs
        val w = plus (succ l') s'
        val whole = plus (plus r (succ l')) s'
      in G.below_by hs (hr, n) (L.closed hs w, L.chain hs [L.calculate hs (plus r w) whole, L.rewritten hs [e1] whole, e2]) end))
    (* |- a and b name the true numbers below m, from |- (r in the set) <-> (r true) for a new numeral r with r < m *)
    fun agrees_by (m, a, b) f =
      let val r = fresh () val less = O.less (Var r) m
      in close_def_with [r] (sy "agreesBelow" [m, a, b]) (allInI r numerals (impI less (f (number r) (assume less)))) end
    (* for numerals c, a, b, m: what code_step says of m, if a and b name the true numbers below m: |- holds(code_step, ...) <-> m true *)
    fun step_means env (hc_, ha, hb) (hm, agrees) =
      let val env = List.foldl (fn (p, env) => F.extended env p) env [(P.c_, hc_), (P.a_, ha), (P.b_, hb), (P.n_, hm)]
          val numbers = [hm, ha, hb]
      in andE2 (impEs (at_with [] (#s env :: List.map element numbers) D.rules_describe_true_numbers) [P.environment_for_step env numbers, agrees]) end

    (* a part of the pair (r, r') = t for numerals r and r': |- r + w = t, for the first and the second part *)
    fun first_part hs (hr, hr', e) = let val th = L.law_at O.first_below hs [element hr, element hr'] []
      in (case concl th of Node (_, _, [_, Node (_, _, [Node (_, _, [_, w]), _])]) => w | _ => raise MKTDS "first_part", L.chain hs [th, e]) end
    fun second_part hs (hr, hr', e) use = members (allInE (L.law_at O.second_below hs [element hr] []) hr', fn (hl, th) =>
      use (hl :: hs, succ (element hl), L.chain (hl :: hs) [th, e]))
    fun at_most hs (hr, n) (w, e) = G.below_by hs (hr, n) (L.closed hs w, e)
  end
end;

(* What the theorem needs for a kind of judgement: the numerals that the variables of the formula get, the judgement and its arguments as trees, and
   how the numerals name the arguments *)
signature MKTDS_JUDGEMENT_NUMBERS =
sig
  val numbers : (MKTDSLanguage.expr * MKTDSPedestal.thm) list                 (* the names, and |- a variable is a numeral *)
  val trees : MKTDSPedestal.thm list                                            (* |- the arguments of the judgement are trees *)
  val judgement : MKTDSJudgements.judgement
  type parts
  val with_parts : (parts -> MKTDSPedestal.thm) -> MKTDSPedestal.thm
  (* from |- the named_form for the numeral c: |- c is a number of the judgement; hs: |- the terms are closed *)
  val named_out : parts -> MKTDSPedestal.thm list -> MKTDSPedestal.thm * MKTDSPedestal.thm -> MKTDSPedestal.thm
  (* and back: the formula, |- c is a number of the judgement *)
  val named_in : parts -> MKTDSPedestal.thm list -> MKTDSLanguage.expr * MKTDSPedestal.thm -> MKTDSPedestal.thm
end;
signature MKTDS_JUDGEMENT_FORMULA =
sig
  val certificate_form : MKTDSLanguage.expr -> MKTDSArithmeticFormulas.form
  val folded : (MKTDSLanguage.expr -> MKTDSLanguage.expr) -> MKTDSLanguage.expr -> MKTDSPedestal.thm -> MKTDSPedestal.thm
  val parts_of : (MKTDSLanguage.expr * MKTDSArithmeticFormulas.form) list
  val r_code : MKTDSPedestal.thm
  val s_code : MKTDSPedestal.thm
  val q_code : MKTDSPedestal.thm
  val absent : MKTDSLanguage.expr -> MKTDSLanguage.expr * MKTDSArithmeticFormulas.form -> MKTDSPedestal.thm
  val least_certificate : MKTDSLanguage.expr
  val predicate : MKTDSLanguage.expr
  val least_is_set : MKTDSPedestal.thm list -> MKTDSLanguage.expr -> MKTDSPedestal.thm
  val names : {named : string, certificate : string, predicate : string}
end;

functor MKTDSJudgementPredicate (structure P0 : MKTDS_JUDGEMENT_FORMULA structure K : MKTDS_JUDGEMENT_NUMBERS) =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSJudgements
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
    structure G = MKTDSRuleFormulas
    structure D = MKTDSTrueNumbers
    structure P = struct open MKTDSCertificates P0 end
    open MKTDSCertificateLaws
    val (succ, plus, times, numerals, shows, closed_terms, has, trees) = (A.succ, A.plus, A.times, A.numerals, E.shows, E.closed_terms, M.has, M.trees)
    val (element, number_closed, hc) = (A.element, E.closed_numeral, N.hc)
    val [i, j, k, l, m, n] = List.map V ["i", "j", "k", "l", "m", "n"]
    val [vi, vj, vk, vl, vm, vn] = List.map Var [i, j, k, l, m, n]
    fun move f e th = let val z = fresh () in impE (replace z (f (Var z)) e) th end
    fun is s t = shows (A.equal s t)
    fun members (th, k) = obtain th (fn (_, h) => k (andE1 h, andE2 h))
    fun holds c s = sy "holds" [c, s]
    fun number x = assume (mem (Var x) numerals)
    val (code_pair, pa_pair, below) = (M.code_pair, F.pa_pair, T.below)
    fun opened_pairs q th = up_to [F.pa_pair_name] q th
  in
    (* ---- environments: numerals for the inputs, and then j for y_ or u_ ----
       [WHY] not k and l: the statements about bounds bind them *)
    val hj = number j
    val (names_, hks) = (List.map #1 K.numbers, List.map #2 K.numbers)
    val env0 : F.environment =
      {s = zero, places = List.map (fn x => E.given [] (allE x (allI (V "y") W.empty_environment))) F.all_names, values = [], sets = [is_set [] zero], codes = [], absent = []}
    val env1 = List.foldl (fn (p, env) => F.extended env p) env0 K.numbers
    fun env_with y hj = F.extended env1 (y, hj)
    val s1 = #s env1
    (* a code in which x is not free keeps its closing in the longer environment *)
    fun longer_closing c absent (h, hx, hn) =
      let val sets = is_set [] c :: List.map A.member_set [hx, hn]
      in W.closes_more sets (h, hx, hn, E.given sets (MKTDSSelectorProofs.substitution_theorem_with ([absent], []) sets (element hx) (element hn) c)) end
    val step_closing1 = List.foldl (fn ((x, hk), h) => longer_closing P.code_step (P.step_absent x) (h, F.name_of x, hk))
                          (W.closes_nothing (is_set [] P.code_step)) K.numbers
    fun step_closing y hj = longer_closing P.code_step (P.step_absent y) (step_closing1, F.name_of y, hj)
    (* |- closes e c s for the code c of the formula in the environment for y and j *)
    fun closing y hj (c, form) =
      let val env = env_with y hj
          val h = W.closing_of (#places env) (#sets env) (step_closing y hj :: List.map #1 (#values env)) (F.code form)
          val (_, s, e) = W.ends h
      in P.folded (fn c => W.closes e c s) c h end

    (* ---- what the two formulas say ---- *)
    val env = env_with P.y_ hj
    val is_certificate_truth = F.truth_of env (P.certificate_form P.y_)
    val answer_truth = F.truth_of env P.answer_form
    val [certificate_says, answer_says] = List.map (fn th => #2 (F.sides (andE2 th))) [is_certificate_truth, answer_truth]      (* with j free *)
    (* ---- the judgement ---- *)
    val judgement as (kind_, us) = K.judgement
    val sets_us = List.map A.member_set K.trees
    val judged = says judgement
    val fact = conjs (#4 (kind kind_) us)
    (* |- c true <-> the fact, for a number c of the judgement *)
    fun judgement_is_true (hc_, no) =
      let
        val c = element hc_
        val out = impI (true_number c) (D.out_numbers (assume (true_number c)) (fn (hj, no') =>
          let val same = impEs (at_with [] [c, c, element hj, judged] D.equal_trees) [no', no, L.reflexive [number_closed hc_] c]
          in List.last (true_facts sets_us (move (fn w => mem w truths) same hj)) end))
        val back = impI fact (D.into_numbers hc_ (state judgement (K.trees @ [assume fact])) no)
      in iffI out back end

    (* If j is a certificate, the answer is yes exactly if the judgement is true. *)
    val h_certificate = assume certificate_says
    val answer_is_right = K.with_parts (fn known =>
      members (h_certificate, fn (hc_, th) => members (andE2 th, fn (ha', th') => members (andE2 th', fn (hb', th'') =>
        let
          val (c, a', b') = (element hc_, element ha', element hb')
          val belows = List.map andE1 [th, th', th'']
          val [e_j, named, correct] = parts 3 (andE2 th'')
          val hs = closed_all (hj :: hc_ :: ha' :: hb' :: hks)
          (* c is a number of the judgement *)
          val no = K.named_out known hs (named, hc_)
          val truth_ = judgement_is_true (hc_, no)
          (* the members of the set are the true numbers, up to c: else take the least number for which this fails *)
          val abc = List.map number_closed [ha', hb', hc_]
          fun right m = iff (in_set m (a', b')) (true_number m)
          fun wrong m = conj (below m c) (neg (right m))
          fun sides_or th = case concl th of Node (_, _, [p, q]) => (p, q) | _ => raise MKTDS "sides_or"
          fun all_right hm small =
            let
              val no = assume (neg (right (element hm)))
              val least = least_number wrong (hm, andI2 small no)
            in raa_not (right (element hm)) (members (least, fn (hm, th) =>
                 let
                   val m = element hm
                   val (small, none) = (andE1 (andE1 th), andE2 th)
                   val hs = number_closed hm :: abc
                   val agrees = agrees_by (m, a', b') (fn hr => fn less =>
                     let val r = element hr
                         val shorter = members (open_def_with [fresh ()] less, fn (hl, e) => members (allInE E.closed_terms_have_values hl, fn (hv, e') =>
                           let val hs = hl :: closed_all [hv, hr] @ hs
                           in exInI l (is (plus r (succ vl)) m) hv (L.chain hs [L.symmetric hs (L.rewritten hs [e'] (plus r (succ (element hl)))), e]) end))
                     in by [impE (allInE none hr) shorter, less_is_below hs (hr, m, c) less small] (right r) end)
                   val step = step_means env (hc_, ha', hb') (hm, agrees)
                   val at_m = impE (allInE correct hm) small
                   val (one_, two) = (andE1 at_m, andE2 at_m)
                   val first = #2 (sides_or one_)
                   val second = (case #1 (sides_or two) of Node (_, _, [p]) => p | _ => raise MKTDS "all_right")
                   val out = impI first (member_out hs (m, a', b') (assume first))
                   val into = impI (in_set m (a', b')) (member_in hs (m, a', b') second (assume (in_set m (a', b'))))
                 in by [andE2 (andE1 th), step, one_, two, out, into] (bot ()) end)) end
          val zero_more = exInI l (is (plus c vl) c) E.zero_numeral (L.law_at L.plus_zero hs [c] [])
          val right_c = all_right hc_ zero_more
          val out = impI answer_says (members (assume answer_says, fn (hc2, th) => members (andE2 th, fn (ha2, th) => members (andE2 th, fn (hb2, th) =>
            let
              val (c2, a2, b2) = (element hc2, element ha2, element hb2)
              val hs = closed_all [hc2, ha2, hb2] @ hs
              val (e2, m2) = (andE1 (andE2 th), andE2 (andE2 th))
              fun plain (a, b, c) e = opened_pairs (is vj (code_pair a (code_pair b c))) e
              val (e3, e4) = same_parts hs (a2, code_pair b2 c2, a', code_pair b' c) (L.chain hs [L.symmetric hs (plain (a2, b2, c2) e2), plain (a', b', c) e_j])
              val (e5, e6) = same_parts hs (b2, c2, b', c) e4
              fun same (h, h') e = M.same_numeral (h, h') e
              val th = member_out hs (c2, a2, b2) m2
              val th = move (fn w => in_set w (a2, b2)) (same (hc2, hc_) e6) th
              val th = move (fn w => in_set c (a', w)) (same (hb2, hb') e5) (move (fn w => in_set c (w, b2)) (same (ha2, ha') e3) th)
            in by [th, right_c, truth_] fact end))))
          val back = impI fact
            (let
               val inside = by [assume fact, right_c, truth_] (in_set c (a', b'))
               val g1 = some_body answer_says hc_
               val g2 = some_body g1 ha'
               val g3 = some_body g2 hb'
               val goal = case g3 of Node (_, _, [_, q]) => q | _ => raise MKTDS "back"
             in some answer_says hc_ (andI2 (hd belows) (some g1 ha' (andI2 (List.nth (belows, 1)) (some g2 hb' (andI2 (List.last belows)
                  (andI2 e_j (member_in hs (c, a', b') goal inside))))))) end)
        in iffI out back end))))

    (* ---- some j is a certificate ---- *)
    val certificate_exists = K.with_parts (fn known => O.with_number (M.tree K.trees judged) (fn pc as (hc_, _, _) =>
      let
        val c = element hc_
        val no = C.numeral_number pc
        val named_set = allInE (allE D.true_numbers (impE N.finite_sets_have_names hc)) hc_
        val goal = ex_in j numerals certificate_says
      in members (named_set, fn (ha0, th) => members (th, fn (hb0, names) =>
           members (allInE E.closed_terms_have_values ha0, fn (ha', ea) => members (allInE E.closed_terms_have_values hb0, fn (hb', eb) =>
             members (allInE E.closed_terms_have_values (L.closed (closed_all [hb', hc_]) (code_pair (element hb') c)), fn (ht, et) =>
               members (allInE E.closed_terms_have_values (L.closed (closed_all [ha', ht]) (code_pair (element ha') (element ht))), fn (hy, ey) =>
        let
          val (a0, b0, a', b', t, y) = (element ha0, element hb0, element ha', element hb', element ht, element hy)
          val hs = [ha0, hb0] @ closed_all (hc_ :: ha' :: hb' :: ht :: hy :: hks)
          val a_small = at_most hs (ha', y) (first_part hs (ha', ht, ey))
        in second_part hs (ha', ht, ey) (fn (hs, w, e) =>               (* t + w = y *)
          let
            fun inner hs (hr, w1, e1) =              (* r + w1 = t gives r below y *)
              let val r = element hr val whole = plus (plus r w1) w
              in at_most hs (hr, y) (plus w1 w, L.chain hs [L.calculate hs (plus r (plus w1 w)) whole, L.rewritten hs [e1] whole, e]) end
            val b_small = let val (w1, e1) = first_part hs (hb', hc_, et) in inner hs (hb', w1, e1) end
          in second_part hs (hb', hc_, et) (fn (hs, w1, e1) =>
            let
              val c_small = inner hs (hc_, w1, e1)
              val whole = code_pair a' (code_pair b' c)
              val e_j = up_to [F.pa_pair_name] (is y (pa_pair a' (pa_pair b' c))) (L.symmetric hs (L.chain hs [L.rewritten hs [et] whole, ey]))
              val says_y = put [] y j certificate_says
              val g1 = some_body says_y hc_
              val g2 = some_body g1 ha'
              val [_, named, correct] = (case some_body g2 hb' of Node (_, _, [p, Node (_, _, [q, r])]) => [p, q, r] | _ => raise MKTDS "certificate_exists")
              val named_ = K.named_in known hs (named, no)
              (* the set of a and b is that of a0 and b0 *)
              fun same_set hm =
                let
                  val m = element hm
                  val hs = number_closed hm :: hs
                  fun way ((a, b), (a', b')) (ea, eb) = impI (in_set m (a, b)) (members (open_def_with [fresh ()] (assume (in_set m (a, b))), fn (hq, e) =>
                    let val hs = hq :: hs val q = element hq
                    in N.divides_intro hs (N.member_modulus m b', a') q
                         (L.chain hs [L.symmetric hs (L.rewritten hs [eb] (times (N.member_modulus m b) q)), e, ea]) end))
                in iffI (way ((a0, b0), (a', b')) (ea, eb)) (way ((a', b'), (a0, b0)) (L.symmetric hs ea, L.symmetric hs eb)) end
              (* m is in the set <-> m is a true number, for m up to c *)
              fun right hm small =
                let
                  val m = element hm
                  val at_most_ = let val r = fresh () in close_def_with [r] (N.at_most m c)
                                   (members (small, fn (hr, e) => exInI r (is (plus m (Var r)) c) hr e)) end
                in by [same_set hm, impE (allInE (open_def_with [fresh ()] names) hm) at_most_] (iff (in_set m (a', b')) (true_number m)) end
              val correct_ = case correct of Node (_, [m'], [_, Node (_, _, [small, both])]) =>
                  let
                    val hm = number m'
                    val m = Var m'
                    val h_small = assume small
                    val hs = number_closed hm :: hs
                    val agrees = agrees_by (m, a', b') (fn hr => fn less => right hr (less_is_below hs (hr, m, c) less h_small))
                    val step = step_means (env_with P.y_ hy) (hc_, ha', hb') (hm, agrees)
                    val (first, second) = (case both of Node (_, _, [Node (_, _, [_, p]), Node (_, _, [Node (_, _, [q]), _])]) => (p, q) | _ => raise MKTDS "correct_")
                    val into = impI (in_set m (a', b')) (member_in hs (m, a', b') first (assume (in_set m (a', b'))))
                    val out = impI second (member_out hs (m, a', b') (assume second))
                  in allInI m' numerals (impI small (by [right hm h_small, step, into, out] both)) end
                | _ => raise MKTDS "certificate_exists"
            in exInI j certificate_says hy (some says_y hc_ (andI2 c_small (some g1 ha' (andI2 a_small (some g2 hb' (andI2 b_small
                 (andIs [e_j, named_, correct_]))))))) end) end) end)))))) end))

    (* ---- the instances of the formula ---- *)
    val [r_part, s_part, q_part] = P.parts_of
    val [vr', vs', vq'] = List.map (fn _ => Var (fresh ())) [1, 2, 3]       (* the codes with i put for x_ *)
    val place1 = F.place env1
    (* |- c' in codes and |- closes c' c s1 *)
    val [r_facts, s_facts, q_facts] = List.map (fn (c', (c, _)) => (assume (mem c' MKTDSMetalemmaVerifier.codes), assume (W.closes c' c s1)))
                                        [(vr', r_part), (vs', s_part), (vq', q_part)]
    val sets1 = List.map (A.member_set o #1) [r_facts, s_facts, q_facts] @ #sets env1
    val able =       (* canSearch *)
      let
        val [ny, nz, nu] = List.map F.name_of [P.y_, P.z_, P.u_]
        fun absent x (c' : thm * thm, part) =
          let val (e, c) = (element (#1 c'), #1 part)
          in impEs (at_with (is_set [] c :: sets1) [c, e] (allInE (at_with [is_set [] P.y_, is_set [] x] [P.y_, x] W.closing_keeps_absence) (place1 P.y_))) [P.absent x part, #2 c'] end
        val (r_, s_, q_) = ((r_facts, r_part), (s_facts, s_part), (q_facts, q_part))
      in close_def_with [] (sy "canSearch" [P.y_, P.z_, P.u_, vr', vs', vq'])
           (andIs ([ny, nz, nu, F.apart P.y_ P.z_, F.apart P.u_ P.y_, F.apart P.u_ P.z_] @ List.map #1 [r_facts, s_facts, q_facts] @
                   [absent P.z_ r_, absent P.z_ s_, absent P.z_ q_, absent P.u_ r_, absent P.u_ q_, absent P.y_ s_])) end
    (* for the numeral j: the code r_at of "j is a certificate for i" and q_at of the answer; both are results of substitutions *)
    val [r_closed, s_closed, q_closed] = [closing P.y_ hj r_part, closing P.u_ hj s_part, closing P.y_ hj q_part]
    val (r_code, q_code) = (#3 (W.ends r_closed), #3 (W.ends q_closed))
    fun put_for y h (e', h') =
      let val (c, _, e) = W.ends h val own = is_set [] c :: is_set sets1 s1 :: sets1
      in W.closed_by_more ([is_set [] y, A.member_set hj, is_set (A.member_set hj :: own) e] @ own) h (fn (h1, h2) =>
      let val sets = W.result_sets h2 @ own
          val same = T.one_value sets (place1 y) h1 h'
      in move (fn w => A.substitution e w y vj) same h2 end) end
    val both_put = andI2 (put_for P.y_ r_closed (vr', #2 r_facts)) (put_for P.u_ s_closed (vs', #2 s_facts))
    val answer_put = put_for P.y_ q_closed (vq', #2 q_facts)
    (* |- PA proves or refutes the code e, and PA |- e <-> what the formula says *)
    fun truth_of_code h th ((c, form), says_) =
      let
        val s = #s env
        val th = P.folded (fn c => conj (sy "decided" [c, s]) (iff (holds c s) says_)) c th
        val e = #3 (W.ends h)
        val sets = #sets env
        val d = T.at_value T.undecided_ sets (hd (#places env)) h (andE1 th)
        val out = impI (shows e) (impE (iffE1 (andE2 th)) (T.holds_by sets h (assume (shows e))))
        val back = impI says_ (T.at_value shows sets (hd (#places env)) h (impE (iffE2 (andE2 th)) (assume says_)))
      in (d, iffI out back) end
    val (r_decided, r_means) = truth_of_code r_closed is_certificate_truth (r_part, certificate_says)
    val (q_decided, q_means) = truth_of_code q_closed answer_truth (q_part, answer_says)
    fun at_numeral hn th = allInE (allInI j numerals th) hn       (* th for the numeral n in place of j *)

    (* ---- the theorem ---- *)
    (* [WHY] a theorem with a variable: up_to would open each negation inside the long code that is put for it *)
    val refutation_opened = let val h = assume (shows (oneg va)) in allI a (impI (concl h) (up_to ["code_neg"] (shows (oimp va code_bot)) h)) end
    (* the hypotheses are those of numbers and trees, and that e' is the formula with the numerals put for its variables *)
    val instance_is_decided =
      let
        val ve' = Var (V "e'")
        val se = assume (set ve')
        val goal = conj (imp fact (shows ve')) (imp (neg fact) (shows (oneg ve')))
        val least' = sy "code_least" [P.y_, P.z_, P.u_, vr', vs', vq']
        val searched = members (certificate_exists, fn (hn, h) =>
          let
            fun is_certificate n = shows (put [] n j r_code)
            val shown = impE (iffE2 (at_numeral hn r_means)) h
          in members (least_number is_certificate (hn, shown), fn (hn, th) =>
               let
                 val n = element hn
                 val (yes, none) = (andE1 th, andE2 th)
                 fun at e = put [] n j e
                 val hk = number k
                 val small = assume (smaller vk n)
                 val e' = V "e"
                 val refuted = let val e = put [] vk j r_code in
                   impI (concl small) (exI e' (conj (conj (A.substitution (Var e') vr' P.y_ vk) (A.substitution (Var e') vs' P.u_ vk)) (shows (oimp (Var e') code_bot))) e
                     (andI2 (at_numeral hk both_put) (impE (allE e refutation_opened)
                       (by [at_numeral hk r_decided, impE (allInE none hk) small] (shows (oneg e)))))) end
                 val refuted_below = close_def_with [k, l, e'] (sy "refutedBelow" [n, P.y_, P.u_, vr', vs']) (allInI k numerals refuted)
                 val first_ = close_def_with [] (sy "isLeastWith" [n, at r_code, P.y_, P.u_, vr', vs']) (andIs [at_numeral hn both_put, yes, refuted_below])
                 val th = impE (at_with [] [P.y_, P.z_, P.u_, vr', vs', vq'] (impE MKTDSArithmeticSearch.least_is_decided hc)) able
                 val th = impEs (at_with [] [at r_code, at q_code] (allInE th hn)) [first_, at_numeral hn answer_put]
                 val right = at_numeral hn (impI certificate_says answer_is_right)
                 val right = impE right (impE (iffE1 (at_numeral hn r_means)) yes)
               in by [th, right, at_numeral hn q_means, at_numeral hn q_decided]
                    (conj (imp fact (shows least')) (imp (neg fact) (shows (oneg least')))) end) end)
        (* the instance is code_least of the closed parts *)
        val whole =
          let val sets = se :: sets1
              val s_open = W.closing_of (#places env1) sets (List.map #2 [r_facts, s_facts, q_facts]) P.least_certificate
              val own = up_to [#predicate P.names] (W.closes least' P.predicate s1) s_open
              val same = T.one_value (P.least_is_set sets least' :: sets) (place1 P.y_) own (assume (W.closes ve' P.predicate s1))
          in move (fn w => conj (imp fact (shows w)) (imp (neg fact) (shows (oneg w)))) same searched end
        (* the closed parts exist *)
        fun closed_part (c', (c, _), code) th =
          obtain (allInE (allInE (at_with [is_set [] P.y_] [P.y_] W.codes_are_closed) code) (place1 P.y_)) (fn (w, h) =>
            let val (Var x, body) = (c', conj (mem c' MKTDSMetalemmaVerifier.codes) (W.closes c' c s1))
            in impEs (allE (Var w) (allI x (impIs [mem c' MKTDSMetalemmaVerifier.codes, W.closes c' c s1] th))) [andE1 h, andE2 h] end)
        val th = closed_part (vr', r_part, P.r_code) (closed_part (vs', s_part, P.s_code) (closed_part (vq', q_part, P.q_code) whole))
      in impE (impI (concl hc) th) MKTDSArithmeticModel.arithmetic_is_consistent end
  end
end;

(* the numeral i of the pair (u, a) for x_ *)
structure MKTDSProofNumbers =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSJudgements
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
    structure G = MKTDSRuleFormulas
    structure D = MKTDSTrueNumbers
    val (succ, plus, times, numerals, shows, closed_terms, has, trees) = (A.succ, A.plus, A.times, A.numerals, E.shows, E.closed_terms, M.has, M.trees)
    val (element, number_closed, hc) = (A.element, E.closed_numeral, N.hc)
    val [i, j, k, l, m, n] = List.map V ["i", "j", "k", "l", "m", "n"]
    val [vi, vj, vk, vl, vm, vn] = List.map Var [i, j, k, l, m, n]
    fun move f e th = let val z = fresh () in impE (replace z (f (Var z)) e) th end
    fun is s t = shows (A.equal s t)
    fun members (th, k) = obtain th (fn (_, h) => k (andE1 h, andE2 h))
    fun holds c s = sy "holds" [c, s]
    fun number x = assume (mem (Var x) numerals)
    val (code_pair, pa_pair, below) = (M.code_pair, F.pa_pair, T.below)
    fun opened_pairs q th = up_to [F.pa_pair_name] q th
    open MKTDSCertificateLaws
    structure P = MKTDSCertificates
  in
    val hi = number i
    (* ---- the pair (u, a) with the number i ---- *)
    val sets_ua = List.map (assume o set) [vu, va]
    val h_name = assume (has (pair vu va) vi)
    val ht = #1 (M.numbered h_name)
    val (hu, ha) = let val th = impE (at_with sets_ua [vu, va] parts_are_trees) ht in (andE1 th, andE2 th) end
    val proved = proof vu va A.pa
    val judgement = ("says_proof", [vu, va])
    val judged = says judgement
    (* use gets the numerals of u and a, and PA |- their pair is i *)
    fun with_parts use = O.with_number hu (fn pu => O.with_number ha (fn pa => O.with_pair (pu, pa) (fn (r, e) =>
      use (pu, pa, move (fn w => is (code_pair (element (#1 pu)) (element (#1 pa))) w) (sym (O.same_number (hi, h_name, ht) r)) e))))
    type parts = (thm * thm * thm) * (thm * thm * thm) * thm
    val numbers = [(P.x_, hi)]
    val trees = [hu, ha]
    fun named_out (pu, pa, e_i) hs (named, hc_) =
      members (named, fn (hf, th) => members (andE2 th, fn (hg, th) =>
            let
              val (f, g, ku, ka) = (element hf, element hg, element (#1 pu), element (#1 pa))
              val hs = closed_all [hf, hg, #1 pu, #1 pa] @ hs
              val (e1, e2) = (andE1 (andE2 th), andE2 (andE2 th))
              val e1 = opened_pairs (is vi (code_pair f g)) e1
              val (ef, eg) = same_parts hs (f, g, ku, ka) (L.chain hs [L.symmetric hs e1, L.symmetric hs e_i])
              fun numbered h (hn, k1, t) e = C.number_by (t, number_closed h, hn, k1, e)
              val own = C.number_of [numbered hf pu ef, numbered hg pa eg] judged
              val hw = #2 (C.number_parts own)
            in C.with_value own (fn (hk, k1, e) => C.number_by (#1 (C.number_parts own), number_closed hc_, hk, k1, L.chain (number_closed hk :: hw :: hs) [e2, e])) end))
    fun named_in (pu, pa, e_i) hs (named, no) =
      let val c = (case concl no of Node (_, _, [c, _]) => c | _ => raise MKTDS "named_in") in
        let
          val (hku, hka) = (#1 pu, #1 pa)
          val hs = closed_all [hku, hka] @ hs
          val u_small = at_most hs (hku, vi) (first_part hs (hku, hka, e_i))
          val own = C.number_of [C.numeral_number pu, C.numeral_number pa] judged
          val code = case concl own of Node (_, _, [code, _]) => code | _ => raise MKTDS "named_in"
          val e2 = impEs (at_with [] [c, code, judged] D.equal_numbers) [no, own]
          val e1 = opened_pairs (is vi (pa_pair (element hku) (element hka))) (L.symmetric hs e_i)
          val g = some_body named hku
        in some named hku (andI2 u_small (second_part hs (hku, hka, e_i) (fn (hs, w, e) =>
             some g hka (andI2 (at_most hs (hka, vi) (w, e)) (andI2 e1 e2))))) end
      end
  end
end;

structure MKTDSProofPredicate =
struct
  structure Instances = MKTDSJudgementPredicate (structure P0 = MKTDSProofFormula structure K = MKTDSProofNumbers)
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSJudgements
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
    structure G = MKTDSRuleFormulas
    structure D = MKTDSTrueNumbers
    val (succ, plus, times, numerals, shows, closed_terms, has, trees) = (A.succ, A.plus, A.times, A.numerals, E.shows, E.closed_terms, M.has, M.trees)
    val (element, number_closed, hc) = (A.element, E.closed_numeral, N.hc)
    val [i, j, k, l, m, n] = List.map V ["i", "j", "k", "l", "m", "n"]
    val [vi, vj, vk, vl, vm, vn] = List.map Var [i, j, k, l, m, n]
    fun move f e th = let val z = fresh () in impE (replace z (f (Var z)) e) th end
    fun is s t = shows (A.equal s t)
    fun members (th, k) = obtain th (fn (_, h) => k (andE1 h, andE2 h))
    fun holds c s = sy "holds" [c, s]
    fun number x = assume (mem (Var x) numerals)
    val (code_pair, pa_pair, below) = (M.code_pair, F.pa_pair, T.below)
    fun opened_pairs q th = up_to [F.pa_pair_name] q th
    open MKTDSProofNumbers
    structure P = MKTDSProofFormula
  in
    val proof_predicate = P.predicate
    val proof_predicate_of_arithmetic =
      let
        val e_ = V "e'"
        val ve' = Var e_
        val se = assume (set ve')
        val h_named = assume (mem (pair vi (pair vu va)) M.proof_names)
        val h_inst = assume (sy "isInstance" [ve', proof_predicate, vi])
        val sets_i = assume (set vi) :: sets_ua
        val number_of_pair = obtain (A.out_of h_named) (fn (_, th) => obtain th (fn (_, th) =>
          let val [sk, sy_, e, h] = parts 4 th
              val (e1, e2) = pair_parts (sk :: sy_ :: sets_i) e
              val (k', t') = case concl h of Node (_, _, [Node (_, _, [t', k']), _]) => (k', t') | _ => raise MKTDS "number_of_pair"
          in move (fn w => has (pair vu va) w) (sym e1) (move (fn w => has w k') (sym e2) h) end))
        val i_numeral = #2 (M.numbered h_name)
        val sets = se :: A.member_set hi :: sets_ua
        val closed_ = W.closes_more (is_set [] proof_predicate :: sets) (W.closes_nothing (is_set [] proof_predicate), F.name_of P.x_, hi, open_def_with [] h_inst)
        val th = impE (impI (concl closed_) (E.given sets Instances.instance_is_decided)) closed_
        val th = impE (impI (concl h_name) (E.given (A.member_set i_numeral :: [is_set sets_ua (pair vu va)]) (impE (impI (concl hi) th) i_numeral))) number_of_pair
      in close_def_with [i, u, a, e_] (sy "isProofPredicate" [proof_predicate, M.proof_names, A.pa])
           (allSetIs [i, u, a, e_] (impIs [concl h_named, concl h_inst] th)) end
    (* the consistency scheme of PA, instance by instance: for each u with a number, PA proves "u is no proof of Bot" *)
    val consistency_instances_provable =
      impEs (at_with [] [code_bot, proof_predicate, M.proof_names, A.pa] MKTDSSelectorProofs.unprovable_is_instance_provable)
        [is_set [] code_bot, proof_predicate_of_arithmetic, open_def_with [] MKTDSArithmeticModel.arithmetic_is_consistent]
  end
end;

(* the numerals w of the tree d for the first variable, and i of the tree c for x_: "d is a diagonal pair of c" *)
functor MKTDSDiagonalNumbers (val w : MKTDSLanguage.expr) =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSJudgements
    structure A = MKTDSArithmetic
    structure L = MKTDSArithmeticLaws
    structure M = MKTDSArithmeticNumbers
    structure C = MKTDSTreeCodes
    structure D = MKTDSTrueNumbers
    val closed = MKTDSArithmeticEquations.closed_numeral
    fun named (t, k) = let val h = assume (M.has t (Var (V k))) val (ht, hk) = M.numbered h in (hk, h, ht) end
  in
    val (vd, vc) = (Var (V "d'"), Var (V "c'"))            (* [WHY] the definitions bind the usual names *)
    val (pd, pc) = (named (vd, "w'"), named (vc, "i"))
    val numbers = [(w, #1 pd), (MKTDSCertificates.x_, #1 pc)]
    val trees = [#3 pd, #3 pc]
    val judgement = ("says_diagonal", [vd, vc])
    type parts = thm                                        (* |- a term is a number of the judgement *)
    fun with_parts use = use (C.number_of [C.numeral_number pd, C.numeral_number pc] (says judgement))
    fun named_out own hs (named, hc_) = let val hw = #2 (C.number_parts own)
      in C.with_value own (fn (hk, k1, e) => C.number_by (#1 (C.number_parts own), closed hc_, hk, k1, L.chain (closed hk :: hw :: hs) [named, e])) end
    fun named_in own _ (_, no) =
      let fun ends th = case concl th of Node (_, _, [t, u]) => (t, u) | _ => raise MKTDS "named_in"
          val ((c, judged), (code, _)) = (ends no, ends own)
      in impEs (at_with [] [c, code, judged] D.equal_numbers) [no, own] end
  end
end;
structure MKTDSDiagonalPredicate = MKTDSJudgementPredicate (structure P0 = MKTDSDiagonalFormula structure K = MKTDSDiagonalNumbers (val w = MKTDSCertificates.w_));
structure MKTDSDiagonalCopyPredicate = MKTDSJudgementPredicate (structure P0 = MKTDSDiagonalCopy structure K = MKTDSDiagonalNumbers (val w = MKTDSCertificates.t_));
