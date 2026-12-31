(* program/mktds/mktds_number_parts.ML: primitive recursive functions of numbers that give the parts of the number of a pair.
   Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_number_programs.ML.dev.md.

   The number of a pair with the numbers a and b is (a + b) * (a + b) + a + 2. The largest d with d * d <= c is found by recursion on c. *)
use "mktds/mktds_number_calculus.ML";
structure MKTDSNumberParts =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSNumberPrograms MKTDSNumberCalculus
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure D = MKTDSArithmeticDivisibility
    structure L = MKTDSArithmeticLaws
    structure N = MKTDSArithmeticSets
    structure M = MKTDSArithmeticNumbers
    val (element, member_set, numerals, plus, times, succ) = (A.element, A.member_set, A.numerals, A.plus, A.times, A.succ)
    fun wrong _ = raise MKTDS "number_parts"
    val [a1, b1, d1, r1, e1] = List.map V ["a1", "b1", "d1", "r1", "e1"]
    val [va1, vb1, vd1, vr1, ve1] = List.map Var [a1, b1, d1, r1, e1]
    fun numeral v = assume (is_number v)
    fun for_all x p prove = allInI x numerals (impI p (prove (numeral (Var x), assume p)))      (* |- all x in numerals. p --> q *)
    fun use_all th hs h = impE (List.foldl (fn (h, th) => allInE th h) (L.renamed th) hs) h
    val absurd = N.absurd
    fun cancel hs (a, b, c) e = L.law_at D.plus_cancels hs [a, b, c] [e]        (* a + b = a + c gives b = c *)
    fun no_successor goal hs r e = absurd goal (L.law_at D.succ_not_zero hs [r] [e])       (* from S(r) = 0 *)
    fun use f es = Call (f, es)
  in
    (* p(n) for |- n in numerals, from p(0) and p(S(m)); these get |- n = 0, |- m in numerals and |- n = S(m) *)
    fun by_numeral_cases goal hn on_zero on_next =
      let val x = fresh () val n = element hn
          fun claim u = imp (eq n u) goal
          val th = D.numeral_cases x claim (impI (eq n n0) (on_zero (assume (eq n n0))))
                (fn h => impI (eq n (succ (element h))) (on_next (h, assume (eq n (succ (element h))))))
      in impE (allInE th hn) (refl n) end

    (* ---- the number before n, and a choice ---- *)
    fun before_fact [n] w = conj (imp (eq n n0) (eq w n0)) (all_in r1 numerals (imp (eq n (succ vr1)) (eq w vr1))) | before_fact _ _ = wrong ()
    val before_exists = exists_function 1 before_fact (recursion 0 before_fact (Zero, Arg 0)
      (fn _ => fn _ => andI2 (impI (eq n0 n0) (refl n0)) (for_all r1 (eq n0 (succ vr1)) (fn (hr, e) => raa (eq n0 vr1) (zero_is_no_next [member_set hr] e))))
      (fn _ => fn hn => fn _ => fn _ => let val n = element hn val sn = succ n
         in andI2 (impI (eq sn n0) (raa (eq n n0) (zero_is_no_next [member_set hn] (sym (assume (eq sn n0))))))
              (for_all r1 (eq sn (succ vr1)) (fn (hr, e) => next_parts [member_set hr, member_set hn] e)) end))
    fun choice_fact [t, a, b] w = conj (imp (eq t n0) (eq w a)) (all_in r1 numerals (imp (eq t (succ vr1)) (eq w b))) | choice_fact _ _ = wrong ()
    val choice_exists = exists_function 3 choice_fact (recursion 2 choice_fact (Arg 0, Arg 3)
      (fn hs => fn _ => let val (a, b) = (element (hd hs), element (List.last hs))
         in andI2 (impI (eq n0 n0) (refl a)) (for_all r1 (eq n0 (succ vr1)) (fn (hr, e) => raa (eq a b) (zero_is_no_next [member_set hr] e))) end)
      (fn hs => fn hn => fn _ => fn _ => let val (a, b) = (element (hd hs), element (List.last hs)) val sn = succ (element hn)
         in andI2 (impI (eq sn n0) (raa (eq b a) (zero_is_no_next [member_set hn] (sym (assume (eq sn n0))))))
              (for_all r1 (eq sn (succ vr1)) (fn _ => refl b)) end))

    (* ---- m - n, or 0 if n is larger, for the arguments n, m ---- *)
    fun difference_fact [n, m] w = conj (all_in r1 numerals (imp (is (plus n vr1) m) (eq w vr1))) (all_in r1 numerals (imp (is (plus m vr1) n) (eq w n0)))
      | difference_fact _ _ = wrong ()
    val difference_exists = with_function (1, before_exists) (fn before_ =>
      exists_function 2 difference_fact (recursion 1 difference_fact (Arg 0, use before_ [Arg 1])
        (fn hs => fn _ => let val hm = hd hs val m = element hm
           in andI2 (for_all r1 (is (plus n0 vr1) m) (fn (hr, e) =>
                       let val hs = closed_of [hm, hr] in same_numeral (hm, hr) (L.symmetric hs (L.chain hs [L.symmetric hs (L.law_at L.zero_plus hs [vr1]
                           []), e])) end))
                (for_all r1 (is (plus m vr1) n0) (fn (hr, e) =>
                   by_numeral_cases (eq m n0) hm (fn e' => e') (fn (hk, e') =>
                     let val hs = closed_of [hm, hr, hk] val k = element hk
                     in no_successor (eq m n0) hs (plus k vr1)
                          (L.chain hs [L.symmetric hs (L.law_at L.succ_plus hs [k, vr1] []), move (fn w => is (plus w vr1) n0) e' e]) end))) end)
        (fn hs => fn hn => fn (hz, ih) => fn (hw, _, calls) =>
           let val hm = hd hs val (m, n, w) = (element hm, element hn, element hw)
               val {fact, ...} = hd calls
           in andI2
                (for_all r1 (is (plus (succ n) vr1) m) (fn (hr, e) =>
                   let val hs = closed_of [hm, hn, hr]
                       val e_z = use_all (andE1 ih) [hS hr] (L.chain hs [L.calculate hs (plus n (succ vr1)) (plus (succ n) vr1), e])
                   in use_all (andE2 fact) [hr] e_z end))
                (for_all r1 (is (plus m vr1) (succ n)) (fn (hr, e) => by_numeral_cases (eq w n0) hr
                   (fn e' => let val hs = closed_of [hm, hn, hr]
                                 val e = L.chain hs [L.symmetric hs (L.law_at L.plus_zero hs [m] []), move (fn w => is (plus m w) (succ n)) e' e]
                                 val e_z = use_all (andE1 ih) [hS h0] (L.chain hs [L.calculate hs (plus n (succ n0)) (succ n), L.symmetric hs e])
                             in use_all (andE2 fact) [h0] e_z end)
                   (fn (hk, e') => let val hs = closed_of [hm, hn, hr, hk] val k = element hk
                                       val e = move (fn w => is (plus m w) (succ n)) e' e
                                       val one = succ n0
                                       val e = cancel hs (one, plus m k, n) (L.chain hs [L.calculate hs (plus one (plus m k)) (plus m (succ k)), e,
                                                 L.calculate hs (succ n) (plus one n)])
                                   in impE (andE1 fact) (use_all (andE2 ih) [hk] e) end))) end)))

    (* ---- the root ----
       d * d + r = c and r + e = d + d *)
    fun root_parts c d r e = conj (is (plus (times d d) r) c) (is (plus r e) (plus d d))
    fun root_fact [c] d = ex_in r1 numerals (ex_in e1 numerals (root_parts c d vr1 ve1)) | root_fact _ _ = wrong ()
    fun with_parts th use = members (th, fn (hr, th) => members (th, fn (he, h) => use (hr, he, andE1 h, andE2 h)))
    fun root_intro (c, d) (hr, he) (e1_, e2_) =
      exInI r1 (ex_in e1 numerals (root_parts c d vr1 ve1)) hr (exInI e1 (root_parts c d (element hr) ve1) he (andI2 e1_ e2_))
    val root_exists = with_arithmetic (fn (_, times_) => with_function (3, choice_exists) (fn choice => with_function (2, difference_exists) (fn difference =>
      let val next = Succ (Arg 1)
      in exists_function 1 root_fact (recursion 0 root_fact (Zero, use choice [use difference [Succ (Arg 0), times_ (next, next)], next, Arg 1])
        (fn _ => fn _ => root_intro (n0, n0) (h0, h0) (L.calculate [] (plus (times n0 n0) n0) n0, L.calculate [] (plus n0 n0) (plus n0 n0)))
        (fn _ => fn hc_ => fn (hd_, ih) => fn (hw, _, calls) =>
          let
            val (c, d, w) = (element hc_, element hd_, element hw)
            val (of_difference, of_choice) = case List.rev calls of c2 :: c1 :: _ => (c1, c2) | _ => wrong ()
            val square = List.nth (#equations of_difference, 1)              (* S(d) * S(d) = the number q *)
            val hq = List.nth (#arguments of_difference, 1)
            val goal = root_fact [succ c] w
          in with_parts ih (fn (hr, he, e1, e2) =>
            let
              val (r, e) = (element hr, element he)
              val all = [hc_, hd_, hw, hr, he, hq]
              fun below hs he' = (* S(c) + e = q *)
                L.chain hs [L.rewritten hs [L.symmetric hs e1] (plus (succ c) e),
                    L.calculate hs (plus (succ (plus (times d d) r)) e) (succ (plus (times d d) (plus r e))),
                  L.rewritten hs [e2] (succ (plus (times d d) (plus r e))), L.calculate hs (succ (plus (times d d) (plus d d))) (times (succ d) (succ d)),
                      square]
              val hs = closed_of all
              val s_is_e = use_all (andE1 (#fact of_difference)) [he] (below hs he)          (* the difference is e *)
            in by_numeral_cases goal he
                 (fn e_0 =>
                    let val w_is = impE (andE1 (#fact of_choice)) (trans s_is_e e_0)      (* w = S(d) *)
                        val e2 = move (fn u => is (plus r u) (plus d d)) e_0 e2
                        val rest = succ (succ (plus d d))
                        val hrest = members (allInE E.closed_terms_have_values (L.closed hs rest), fn (hk, ek) =>
                          let val hs = closed_of (hk :: all) val sd = succ d
                          in root_intro (succ c, sd) (h0, hk)
                               (L.chain hs [L.calculate hs (plus (times sd sd) n0) (succ (plus (times d d) (plus d d))),
                                  L.rewritten hs [L.symmetric hs e2] (succ (plus (times d d) (plus d d))),
                                  L.calculate hs (succ (plus (times d d) (plus r n0))) (succ (plus (times d d) r)), L.rewritten hs
                                      [e1] (succ (plus (times d d) r))],
                                L.chain hs [L.law_at L.zero_plus hs [element hk] [], L.symmetric hs ek, L.calculate hs rest (plus sd sd)]) end)
                    in move (fn u => root_fact [succ c] u) (sym w_is) hrest end)
                 (fn (hk, e_k) =>
                    let val w_is = use_all (andE2 (#fact of_choice)) [hk] (trans s_is_e e_k)       (* w = d *)
                        val hs = closed_of (hk :: all) val k = element hk
                        val e2 = move (fn u => is (plus r u) (plus d d)) e_k e2
                    in move (fn u => root_fact [succ c] u) (sym w_is) (root_intro (succ c, d) (hS hr, hk)
                         (L.chain hs [L.calculate hs (plus (times d d) (succ r)) (succ (plus (times d d) r)), L.rewritten hs [e1] (succ (plus (times d d) r))],
                          L.chain hs [L.calculate hs (plus (succ r) k) (plus r (succ k)), e2])) end)
            end) end)) end)))
    (* the root is unique: d * d + r = x * x + a with r + e = 2 * d and x = d + S(k) is refuted *)
    val larger_root =
      let
        val [x, d, r, e, k] = List.map V ["x1", "d1", "r1", "e1", "k1"]
        val [vx, vd, vr, ve, vk] = List.map Var [x, d, r, e, k]
        val hs = List.map (fn v => assume (mem v E.closed_terms)) [vx, vd, vr, ve, vk, va1]
        val (h1, h2, h3) = (assume (is (plus (times vd vd) vr) (plus (times vx vx) va1)), assume (is (plus vr ve) (plus vd vd)),
            assume (is (plus vd (succ vk)) vx))
        val dd = times vd vd
        val (two, sd) = (plus vd vd, plus vd (succ vk))
        val rest = plus (plus (plus (times vd (plus vk vk)) (times vk vk)) (plus vk vk)) va1
        val square = L.chain hs [h1, L.symmetric hs (L.rewritten hs [h3] (plus (times sd sd) va1)),
              L.calculate hs (plus (times sd sd) va1) (plus dd (plus two (succ rest))), L.rewritten hs [L.symmetric hs h2] (plus dd (plus two (succ rest))),
              L.calculate hs (plus dd (plus (plus vr ve) (succ rest))) (plus (plus dd vr) (succ (plus ve rest)))]
        val th = cancel hs (plus dd vr, n0, succ (plus ve rest)) (L.chain hs [L.law_at L.plus_zero hs [plus dd vr] [], square])
      in L.law [x, d, r, e, k, a1] [concl h1, concl h2, concl h3] (L.law_at D.succ_not_zero hs [plus ve rest] [L.symmetric hs th]) end
    val [ha1, hb1] = List.map numeral [va1, vb1]
    (* w is the value of the term t(a, b), if c is the number of (a, b) without the 2 *)
    fun of_pair t [c] w = all_in a1 numerals (all_in b1 numerals (imp (is (M.number_pair va1 vb1) c) (is (t (va1, vb1)) w))) | of_pair _ _ _ = wrong ()
    fun for_pair c prove = let val h = assume (is (M.number_pair va1 vb1) c) in allInI a1 numerals (allInI b1 numerals (impI (concl h) (prove h))) end
    val sum_exists_ = with_function (1, root_exists) (fn root => exists_function 1 (of_pair (fn (a, b) => plus a b))
      (defined 1 (of_pair (fn (a, b) => plus a b)) (use root [Arg 0]) (fn hs => fn (hw, _, calls) =>
        let val hc_ = hd hs val (c, d) = (element hc_, element hw)
        in with_parts (#fact (hd calls)) (fn (hr, he, e1, e2) => for_pair c (fn h =>
             members (allInE E.closed_terms_have_values (L.closed (closed_of [ha1, hb1]) (plus va1 vb1)), fn (hx, ex_) =>
               let
                 val all = [ha1, hb1, hx, hr, he, hw, hc_]
                 val hs = closed_of all
                 val (x, r, e) = (element hx, element hr, element he)
                 val goal = is (plus va1 vb1) d
                 val h' = L.chain hs [L.symmetric hs (L.rewritten hs [ex_] (M.number_pair va1 vb1)), h]          (* x * x + a = c *)
                 val e_x = L.chain hs [L.calculate hs (plus va1 (plus va1 (plus vb1 vb1))) (plus (plus va1 vb1) (plus va1 vb1)),
                             L.rewritten hs [ex_] (plus (plus va1 vb1) (plus va1 vb1))]
                 fun case_ y th = case concl th of Node ("Or", _, [p, q]) => List.nth ([p, q], y) | _ => wrong ()
                 val compared = allInE (allInE D.numerals_compare hx) hw            (* d + y = x or x + S(z) = d *)
                 val c1 = members (open_def (assume (case_ 0 compared)), fn (hy, e3) => by_numeral_cases goal hy
                       (fn e_0 => let val e3 = move (fn u => is (plus d u) x) e_0 e3
                                  in L.chain hs [ex_, L.symmetric hs e3, L.law_at L.plus_zero hs [d] []] end)
                       (fn (hk, e_k) => let val hs = closed_of (hk :: hy :: all) val e3 = move (fn u => is (plus d u) x) e_k e3
                          in absurd goal (L.law_at larger_root hs [x, d, r, e, element hk, va1] [L.chain hs [e1, L.symmetric hs h'], e2, e3]) end))
                 val c2 = members (assume (case_ 1 compared), fn (hk, e3) =>
                       let val hs = closed_of (hk :: all) val rest = plus va1 (plus vb1 vb1)
                       in absurd goal (L.law_at larger_root hs [d, x, va1, rest, element hk, r] [L.chain hs [h', L.symmetric hs e1], e_x, e3]) end)
               in orE2 compared c1 c2 end))) end)))
    val first_exists = with_arithmetic (fn (_, times_) => with_function (1, sum_exists_) (fn sum => with_function (2, difference_exists) (fn difference =>
      let val of_first = of_pair #1 val square = times_ (Arg 1, Arg 1)
          (* c - x * x for c, x *)
          val rest = defined 2 (fn [c, x] => (fn w => all_in d1 numerals (imp (is (plus (times x x) vd1) c) (is vd1 w))) | _ => wrong ()) (use difference
              [square, Arg 0])
            (fn hs => fn (hw, _, calls) => for_all d1 (is (plus (times (element (hd (tl hs))) (element (hd (tl hs)))) vd1) (element (hd hs))) (fn (hd_, h) =>
              let val {fact, arguments, equations, ...} = List.last calls
                  val hs = closed_of (hd_ :: hw :: arguments @ hs)
              in equal_terms [hd_] (sym (use_all (andE1 fact) [hd_] (L.chain hs [L.symmetric hs (L.rewritten hs
                  [hd equations] (plus (#1 (sides (hd equations))) vd1)), h]))) end))
      in exists_function 1 of_first (defined 1 of_first (use rest [Arg 0, use sum [Arg 0]]) (fn hs => fn (hw, _, calls) =>
           for_pair (element (hd hs)) (fn h =>
             let val [c1, c2] = calls
                 val e = use_all (#fact c1) [ha1, hb1] h val hs = closed_of (ha1 :: hb1 :: #value c1 :: hw :: hs)
             in use_all (#fact c2) [ha1] (L.chain hs [L.symmetric hs (L.rewritten hs [e] (M.number_pair va1 vb1)), h]) end))) end)))
    val second_exists = with_function (1, first_exists) (fn first => with_function (1, sum_exists_) (fn sum => with_function (2, difference_exists)
        (fn difference =>
      exists_function 1 (of_pair #2) (defined 1 (of_pair #2) (use difference [use first [Arg 0], use sum [Arg 0]]) (fn hs => fn (hw, _, calls) =>
        for_pair (element (hd hs)) (fn h =>
          let val [c1, c2, c3] = calls
              val (e1, e2) = (use_all (#fact c1) [ha1, hb1] h, use_all (#fact c2) [ha1, hb1] h)
              val hs = closed_of (ha1 :: hb1 :: #value c1 :: #value c2 :: hw :: hs)
              val x = element (#value c1)
          in equal_terms [hb1] (sym (use_all (andE1 (#fact c3)) [hb1] (L.chain hs [L.symmetric hs (L.rewritten hs [e1] (plus va1 vb1)), e2]))) end))))))

    (* ---- the parts of the number of a tree: a leaf has no parts, so it is its own part ---- *)
    fun part_fact t [n] w = conjs [imp (eq n n0) (eq w n0), imp (eq n (succ n0)) (eq w (succ n0)),
          all_in a1 numerals (all_in b1 numerals (imp (is (M.code_pair va1 vb1) n) (eq w (t (va1, vb1)))))] | part_fact _ _ _ = wrong ()
    fun part_exists t inner_exists = with_function (1, inner_exists) (fn inner => with_function (1, before_exists) (fn before_ => with_function (3,
        choice_exists) (fn choice =>
      exists_function 1 (part_fact t) (defined 1 (part_fact t) (use choice [use before_ [Arg 0], Arg 0, use inner [use before_ [use before_ [Arg 0]]]])
        (fn hs => fn (hw, _, [c1, c2, c3, c4, c5]) =>
          let val hn = hd hs val n = element hn val sn = [member_set hn]
              val (e, e') = (assume (eq n n0), assume (eq n (succ n0)))
              val two = fn k => succ (succ k)
              val h = assume (is (M.code_pair va1 vb1) n)
              val u = M.number_pair va1 vb1
              val whole = members (allInE E.closed_terms_have_values (L.closed (closed_of [ha1, hb1]) u), fn (hk, ek) =>
                let val k = element hk val hs = closed_of [ha1, hb1, hk, hn, hw]
                    val e_n = same_numeral (hn, hS (hS hk)) (L.chain hs [L.symmetric hs h, L.rewritten hs [ek] (two u)])        (* n = S(S(k)) *)
                    val b1_ = use_all (andE2 (#fact c1)) [hS hk] e_n
                    val b2_ = use_all (andE2 (#fact c2)) [hS hk] e_n
                    val b3_ = use_all (andE2 (#fact c3)) [hk] b2_
                    val v = use_all (#fact c4) [ha1, hb1] (move (fn w => is u w) (sym b3_) ek)
                    val hv = #value c4
                in trans (use_all (andE2 (#fact c5)) [hk] b1_) (sym (same_numeral (part_numeral t, hv) v)) end)
          in andIs [impI (concl e) (trans (impE (andE1 (#fact c5)) (impE (andE1 (#fact c1)) e)) e),
                    impI (concl e') (trans (impE (andE1 (#fact c5)) (use_all (andE2 (#fact c1)) [h0] e')) e'),
                    allInI a1 numerals (allInI b1 numerals (impI (concl h) whole))] end)))))
    and part_numeral t = if t (va1, vb1) = va1 then ha1 else hb1
    val left_exists = part_exists #1 first_exists
    val right_exists = part_exists #2 second_exists
  end
end;
