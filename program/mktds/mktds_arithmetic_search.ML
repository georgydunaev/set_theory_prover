(* program/mktds/mktds_arithmetic_search.ML: PA decides "the least number with the property r has the property q". Untrusted: every theorem
   is a value of MKTDSPedestal.thm. Choices: mktds_selector_proofs.ML.dev.md.

   The quantifier over that number has no bound. PA needs only that a number is one of 0, ..., n or greater than n, for a numeral n: then the
   least number with r is unique, and it is n if PA proves r(n) and refutes r(0), ..., r(n - 1). *)
use "mktds/mktds_arithmetic_numbers.ML";
use "mktds/mktds_substitution_values.ML";
structure MKTDSArithmeticSearch =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure K = MKTDSArithmeticBounds
    structure D = MKTDSArithmeticDivisibility
    structure L = MKTDSArithmeticLaws
    structure V = MKTDSMetalemmaVerifier
    structure U = MKTDSSubstitutionValues
    val [e, k, l, n, t] = List.map MKTDSLanguage.V ["e", "k", "l", "n", "t"]
    val [ve, vk, vl, vn, vt] = List.map Var [e, k, l, n, t]
    open E.Numbers
    val p0 = A.pa_zero
    val sub_ = A.substitution
    fun no a = oimp a code_bot
    fun free x t = sy "NotFreeIn" [x, t]
    val (y_, z_) = (K.y_, K.z_)
  in
    (* ---- codes ---- *)
    (* |- u in names, and |- u in codes, from the theorems hs for the parts that are not opened *)
    fun clause_of t i u hs = A.in_least (u, t) (is_set (List.map A.member_set hs) u) (fn (cs, lift) =>
      List.foldl (fn (h, c) => allInE c (case concl h of Node (_, _, [_, t']) => if t' = t then lift h else h | _ => h)) (List.nth (cs, i)) hs)
    fun known hs u = List.find (fn h => A.element h = u) hs
    fun name hs u =
      case known hs u of
        SOME h => h
      | NONE => (case u of
          Node ("empty_class", _, _) => A.empty_name | Node ("bit0", _, [v]) => A.name_bit0 (name hs v)
        | Node ("bit1", _, [v]) => A.name_bit1 (name hs v) | _ => raise MKTDS "name")
    fun code hs u =
      case known hs u of
        SOME h => h
      | NONE => (case u of
          Node ("code_var", _, [v]) => clause_of V.codes 0 u [name hs v]
        | Node ("code_const", _, [v]) => clause_of V.codes 1 u [name hs v]
        | Node ("code_app", _, [s, t]) => clause_of V.codes 2 u [code hs s, code hs t]
        | Node ("code_bind", _, [v, t]) => clause_of V.codes 3 u [name hs v, code hs t]
        | Node (_, [], _) => let val def = unfold (body_variables u) u in move (fn w => mem w V.codes) (sym def) (code hs (definiens def)) end
        | _ => raise MKTDS "code")

    val terms_are_codes = K.least_induction ("isTermClosed", A.terms) (fn u => mem u V.codes)
      let fun part f hs = let val ps = List.mapPartial #2 hs in code ps (f (List.map A.element ps)) end
          fun two f = part (fn ts => f (hd ts) (List.last ts))
      in [fn hs => let val h = K.first (hd hs) in code [h] (A.variable (A.element h)) end, part (fn _ => p0), part (succ o hd), two plus, two A.times] end
    val closed_terms_are_codes = allInI t closed_terms (allInE terms_are_codes (allInE E.closed_terms_are_terms (assume (mem vt closed_terms))))
    (* the code e is t, if both are results of one substitution *)
    fun same_result sets h1 h2 = case (concl h1, concl h2) of
        (Node (_, _, [r', c', x', t']), Node (_, _, [e', _, _, _])) =>
          impEs (at_with sets [x', t', e', c', r'] U.substitution_is_unique) [h2, h1]          (* r' = e' *)
      | _ => raise MKTDS "same_result"
    (* [WHY] The prover of side conditions takes it as a hypothesis that a variable is a set; given proves that. *)
    val code_symbols = K.quantifiers @ A.language
    fun absent_in facts sets x t =
      let val raw = case #1 (opened code_symbols (free x t)) of Node (_, _, [_, r]) => r | _ => raise MKTDS "absent_in"
      in E.given sets (up_to code_symbols (free x t) (#not_free (MKTDSSideConditions.prover (facts @ sets)) x raw)) end
    (* what is auxiliary beside c is so beside "not c" *)
    val auxiliary_beside_negation =
      let val no_c = oneg vc
          val absent = up_to ["code_neg"] (free vz no_c) (absent_in [K.absent] K.name_sets vz (no vc))
      in allIs [y, z, c] (impI (concl K.given_) (close_def_with [] (K.auxiliary vz vy no_c) (andIs [K.hy, K.hz, K.apart, code [K.hc] no_c, absent]))) end
    (* what results from a code is a code, if the term is one *)
    val results_are_codes =
      let
        val ht = assume (mem vt V.codes)
        val sets = [assume (set vx), A.member_set ht]
        fun p c = all e (imp (sub_ ve c vx vt) (mem ve V.codes))
        fun each c use = let val h = assume (sub_ ve c vx vt) in allI e (impI (concl h) (use (List.map (E.given sets) (U.parts_of h)))) end
        fun becomes same h = move (fn w => mem w V.codes) (sym same) h
        fun unchanged absent hc = each (A.element hc) (fn ps => becomes (impE (hd ps) absent) hc)
        fun bad _ = raise MKTDS "results_are_codes"
        fun name_or_class f = fn [(h, _)] => f h | _ => bad ()
        val var_case = name_or_class (fn h =>
          let val u = A.element h
          in K.by_cases vx u (fn same => move (p o A.variable) same (each (A.variable vx) (fn ps => becomes (impE (List.nth (ps, 1)) (refl (A.variable vx))) ht)))
               (fn no => unchanged (absent_in [no] (A.member_set h :: sets) vx (A.variable u)) (code [h] (A.variable u))) end)
        val const_case = name_or_class (fn h =>
          let val c = sy "code_const" [A.element h] in unchanged (absent_in [] (A.member_set h :: sets) vx c) (code [h] c) end)
        val app_case = K.binary (fn (h1, i1) => fn (h2, i2) =>
          let val us = [A.element h1, A.element h2] val c = sy "code_app" us
          in each c (fn ps => obtain (impE (at_with (A.member_set h1 :: A.member_set h2 :: sets) us (List.nth (ps, 2))) (refl c)) (fn (_, th) => obtain th (fn (_, th) =>
               let val [same, s1, s2] = parts 3 th
                   fun ih i s = impE (allE (case concl s of Node (_, _, [r, _, _, _]) => r | _ => bad ()) i) s
                   val (k1, k2) = (ih i1 s1, ih i2 s2)
               in becomes same (code [k1, k2] (sy "code_app" [A.element k1, A.element k2])) end))) end)
        val bind_case = K.binder (fn h => fn (ha, i1) =>
          let val (u, a') = (A.element h, A.element ha)
              fun c u = sy "code_bind" [u, a']
              val own = A.member_set h :: A.member_set ha :: sets
          in K.by_cases vx u (fn same => unchanged (move (fn w => free vx (c w)) same (absent_in [] own vx (c vx))) (code [h, ha] (c u)))
               (fn no => each (c u) (fn ps => obtain (impEs (at_with own [u, a'] (List.nth (ps, 3))) [refl (c u), notI (eq u vx) (notE no (sym (assume (eq u vx))))]) (fn (r, th) =>
                 let val k1 = impE (allE (Var r) i1) (andE2 th) in becomes (andE1 th) (code [h, k1] (sy "code_bind" [u, Var r])) end))) end)
      in allSetI x (allInI t V.codes (K.code_induction p [var_case, const_case, app_case, bind_case])) end


    (* ---- a number is one of 0, ..., n or greater ----
       If PA proves c(k) for k = 0, ..., n, and c for each number n + S(z), it proves "for all y, c". By induction on n, downwards: c(n) and
       "c for each n + S(z)" give c for each n + z. For n = 0 that is each number, and for n = S(m) it is each m + S(z). *)
    fun beyond n = shows (A.forall vy (A.forall vz (oimp (equal (plus n (succ z_)) y_) vc)))
    val numerals_split =
      let
        fun claim n = imps [K.all_proved n, beyond n] (shows (A.forall vy vc))
        fun from n u = oimp (equal (plus n u) y_) vc
        (* |- PA proves "for all z, n + z = y --> c", from c(n) and c for each n + S(z) *)
        fun from_here ({put_in, sets, facts, rewrite, sum_axiom, instance_, by_induction, ...}, hn) (all_, above) =
          let
            val n = A.element hn
            val sum = equal (plus n p0) y_
            val whole = A.forall vz (from n (succ z_))
            val at_y = App (Known (K.instance_of K.hy K.term_y (K.put_with facts [K.itself] sets (whole, whole, vy, y_))), Known above)
            val at_n = Lam (sum, App (Known (K.at_last hn all_), rewrite (plus n p0, n) (fn u => equal u y_) (sum_axiom 0 (n, p0)) (Hyp sum)))
          in by_induction K.hz (from n) at_n (fn _ => App (instance_ K.hz (fn u => from n (succ u)) z_, at_y)) end
        val (all_, above) = (fn n => assume (K.all_proved n), fn n => assume (beyond n))
        fun use_zero names3 =
          let
            val t as {prove, rewrite, sum_axiom, instance_, by_induction, ...} = K.tools names3 []
            fun sum u = equal (plus p0 u) u
            val zero_plus = by_induction K.hy sum (sum_axiom 0 (p0, p0)) (fn ih => rewrite (plus p0 y_, y_) (fn u => equal (plus p0 (succ y_)) (succ u)) ih (sum_axiom 1 (p0, y_)))
            val each = from_here (t, E.zero_numeral) (all_ p0, above p0)
          in impIs [K.all_proved p0, beyond p0] (A.generalised K.hy (prove vc (App (App (instance_ K.hz (from p0) y_, Known each), App (instance_ K.hy sum y_, Known zero_plus))))) end
        fun use_succ names3 (hm, ih) =
          let
            val cm = number_closed hm
            val m = A.element hm
            val sm = succ m
            val t as {prove, rewrite, sum_axiom, symmetric, instance_, by_induction, ...} = K.tools names3 [cm]
            val each = from_here (t, E.succ_numeral hm) (all_ sm, above sm)
            (* m + S(z) = S(m + z) = S(m) + z *)
            fun moves u = equal (plus sm u) (succ (plus m u))
            val succ_moves = by_induction K.hz moves (Known (L.calculate [cm] (plus sm p0) (succ (plus m p0)))) (fn ih =>
              rewrite (succ (plus m z_), plus m (succ z_)) (fn u => equal (plus sm (succ z_)) (succ u)) (symmetric (plus m (succ z_), succ (plus m z_)) (sum_axiom 1 (m, z_)))
                (rewrite (plus sm z_, succ (plus m z_)) (fn u => equal (plus sm (succ z_)) (succ u)) ih (sum_axiom 1 (sm, z_))))
            val sums = rewrite (succ (plus m z_), plus sm z_) (fn u => equal (plus m (succ z_)) u)
                         (symmetric (plus sm z_, succ (plus m z_)) (App (instance_ K.hz moves z_, Known succ_moves))) (sum_axiom 1 (m, z_))
            val sum = equal (plus m (succ z_)) y_
            val above_m = A.generalised K.hy (A.generalised K.hz (prove (oimp sum vc) (Lam (sum,
                            App (App (instance_ K.hz (from sm) z_, Known each), rewrite (plus m (succ z_), plus sm z_) (fn u => equal u y_) sums (Hyp sum))))))
          in impIs [K.all_proved sm, beyond sm] (impEs ih [K.up_to_smaller hm (all_ sm), above_m]) end
        val th = K.third_name (fn names3 => E.numeral_induction (n, claim) (use_zero names3) (use_succ names3))
      in allIs [y, z, c] (impI (concl K.given_) th) end

    (* ---- the least number with r has q ----
       r and q are codes with the variable y, and s is r with the variable u for y. The formula says: some y has r and q, and no smaller u
       has s. *)
    val q = V "q"
    val vq = Var q
    fun none_below t = sy "strictly_bounded_all" [vu, vz, t, no vs]
    fun opened_none t = A.forall vu (A.forall vz (oimp (equal (plus (A.variable vu) (succ z_)) t) (no vs)))
    fun fails t (r, q) = oimp r (oimp (none_below t) (no q))
    val () = define_term ("code_least", ["y", "z", "u", "r", "s", "q"], no (A.forall vy (fails y_ (vr, vq))))
    val least = sy "code_least" [vy, vz, vu, vr, vs, vq]
    fun both_put e t = conj (sub_ e vr vy t) (sub_ e vs vu t)
    (* refutedBelow(n, y, u, r, s): PA refutes r(k) for each numeral k < n; s(k) is the same code *)
    fun smaller k n = ex_in l numerals (is (plus k (succ vl)) n)
    fun refuted n = all_in k numerals (imp (smaller vk n) (ex e (conj (both_put ve vk) (shows (no ve)))))
    val () = define_form ("refutedBelow", ["n", "y", "u", "r", "s"], refuted vn)
    fun refuted_below n = sy "refutedBelow" [n, vy, vu, vr, vs]
    (* isLeastWith(n, a, y, u, r, s): PA proves a, which is r(n), and refutes r(k) for each k < n *)
    val () = define_form ("isLeastWith", ["n", "a", "y", "u", "r", "s"], conjs [both_put va vn, shows va, refuted_below vn])
    (* canSearch: the side conditions. z and u are bound beside y in r and q, and z and y beside u in s. *)
    val search_conditions = [K.auxiliary vz vy vr, K.auxiliary vu vy vr, K.auxiliary vz vu vs, K.auxiliary vy vu vs]
    val answer_conditions = [K.auxiliary vz vy vq, K.auxiliary vu vy vq]
    val () = define_form ("canSearch", ["y", "z", "u", "r", "s", "q"], conjs (search_conditions @ answer_conditions))
    val able = sy "canSearch" [vy, vz, vu, vr, vs, vq]

    fun first_set h = hd (parts 3 (open_def h))              (* |- isSet e, for |- isSubstitution(e, c, y, t) *)
    fun result h = case concl h of Node (_, _, [e, _, _, _]) => e | _ => raise MKTDS "result"
    fun no_free sets h = List.map (fn s => E.not_free_in s h) sets

    (* PA proves "no u below n has s", if it refutes s(k) for each k < n *)
    val none_below_proved =
      let
        val given_ = assume (K.auxiliary vz vu vs)
        val [hu, hz, _, hs, _] = K.auxiliary_parts given_
        val sets = List.map A.member_set [hu, hz, hs]
        val negated = impE (at_with [] [vu, vz, vs] auxiliary_beside_negation) given_
        val aux_no = up_to ["code_neg"] (K.auxiliary vz vu (no vs)) negated
        fun use th = impE (at_with [] [vu, vz, no vs] th) aux_no
        fun claim n = imp (refuted_below n) (shows (none_below n))
        fun use_succ hm =
          let
            val (m, cm) = (A.element hm, number_closed hm)
            val h = assume (refuted_below (succ m))
            val (hk, small, put_) = (assume (mem vk numerals), assume (ex_in l numerals (is (plus vk vl) m)), assume (sub_ ve (no vs) vu vk))
            val ck = number_closed hk
            val less = members (small, fn (hl, e1) =>
              let val hs = [number_closed hl, ck, cm] val l' = A.element hl
              in exInI l (is (plus vk (succ vl)) (succ m)) hl (L.chain hs [L.law_at L.plus_succ hs [vk, l'] [], L.rewritten hs [e1] (succ (plus vk l'))]) end)
            val th = obtain (impE (allInE (open_def_with [k, l, V "e"] h) hk) less) (fn (_, th) =>
              let
                val s_k = andE2 (andE1 th)
                val own = first_set s_k :: A.member_set hk :: sets
                val same = same_result own put_ (K.put_with (no_free own ck) [s_k] own (no (result s_k), no vs, vu, vk))
              in E.given [first_set s_k] (move shows (sym same) (andE2 th)) end)
            val each = close_def_with [k, e, l] (sy "instancesProved" [vu, m, no vs]) (allInI k numerals (allI e (impIs [concl small, concl put_] th)))
          in impI (concl h) (impE (allInE (use K.all_below_next) hm) each) end
      in allIs [y, z, u, r, s] (impI (concl given_) (D.numeral_cases n claim (impI (refuted_below p0) (use K.nothing_below_zero)) use_succ)) end

    local
      val hn = assume (mem vn numerals)
      val cn = number_closed hn
      val searching = List.map assume search_conditions
      val first_ = assume (sy "isLeastWith" [vn, va, vy, vu, vr, vs])
      val [puts, yes_r, below_] = parts 3 (open_def first_)
      val (put_r, put_s) = (andE1 puts, andE2 puts)
      (* the names and codes of r and s *)
      val [[hy, hz, y_z, hr, z_r], [_, hu, y_u, _, u_r], [_, _, u_z, hs, z_s], [_, _, u_y, _, y_s]] = List.map K.auxiliary_parts searching
      val names_apart = [y_z, y_u, u_z, u_y]
      val search_sets = first_set put_r :: A.member_set cn :: List.map A.member_set [hy, hz, hu, hr, hs]
      val search_facts = names_apart @ [z_r, u_r, z_s, y_s]
      val [[_, _, _, hq, z_q], [_, _, _, _, u_q]] = List.map (K.auxiliary_parts o assume) answer_conditions
      val none_n = impE (allInE (impE (at [vy, vz, vu, vr, vs] none_below_proved) (List.nth (searching, 2))) hn) below_
      (* c(t): if t has r and no smaller u has s, t = n *)
      fun only r t = oimp r (oimp (none_below t) (equal t vn))
      val only_n = only vr y_
      val only_n_code = code [hy, hz, hu, hr, hs, allInE closed_terms_are_codes cn] only_n
      val answer_hypotheses = [concl first_, sub_ (Var (V "b")) vq vy vn]
      fun for_searches th =
        let val th = List.foldl (fn (h, th) => impE (impI (concl h) th) h) th (parts 6 (open_def (assume able)))
        in allIs [y, z, u, r, s, q] (impI able (allInI n numerals (allIs [a, b] (impIs answer_hypotheses th)))) end
    in
    (* If n is the least number with r, then PA proves that no other number is: "for all y, if y has r and no smaller u has s, y = n". *)
    val least_is_unique =
      let
        val c = only_n
        val sets = search_sets
        val facts = search_facts @ no_free sets cn
        val aux = close_def_with [] (K.auxiliary vz vy c) (andIs [hy, hz, y_z, only_n_code, absent_in facts sets vz c])
        val (hk, put_) = (assume (mem vk numerals), assume (sub_ ve c vy vk))
        val ck = number_closed hk
        (* c(k), from |- isSubstitution(r(k), r, y, k) and a derivation of c(k) *)
        fun at_k h t =
          let val own = first_set h :: A.member_set ck :: is_set sets c :: sets
              val q = only (result h) vk
              val same = same_result own put_ (K.put_with (facts @ no_free own ck) [h] own (q, c, vy, vk))
          in E.given own (move shows (sym same) (A.in_pa own q (Lam (result h, Lam (none_below vk, t))))) end
        val up_to_n =
          let
            fun sum l = is (plus vk l) vn
            val hs = [ck, cn]
            val last =         (* k = n *)
              let val e1 = L.chain hs [L.symmetric hs (L.law_at L.plus_zero hs [vk] []), assume (sum p0)]
                  val same = MKTDSArithmeticNumbers.same_numeral (hk, hn) e1
              in impI (sum p0) (at_k (move (fn w => sub_ va vr vy w) (sym same) put_r) (Known e1)) end
            fun earlier hl =   (* k < n: PA refutes r(k) *)
              let val l' = A.element hl
                  val less = exInI l (is (plus vk (succ vl)) vn) hl (assume (sum (succ l')))
              in impI (sum (succ l')) (obtain (impE (allInE (open_def_with [k, l, V "e"] below_) hk) less) (fn (_, th) =>
                   let val r_k = andE1 (andE1 th) val q = equal vk vn
                   in at_k r_k (App (Classical q, Lam (no q, App (Known (andE2 th), Hyp (result r_k))))) end)) end
            val small = assume (ex_in l numerals (sum vl))
            val th = members (small, fn (hl, e1) => impE (allInE (D.numeral_cases l (fn l => imp (sum l) (shows ve)) last earlier) hl) e1)
          in close_def_with [k, e, l] (sy "instancesProved" [vy, vn, c]) (allInI k numerals (allI e (impIs [concl small, concl put_] th))) end
        val above_n =       (* n + S(z) = y: then n is below y, and it has s *)
          let
            val sum = equal (plus vn (succ z_)) y_
            val body = oimp sum (no va)
            val rn_absent = impEs (at_with sets [vu, vz, vn, va, vs] K.substitution_keeps_absence) [E.not_free_in (A.member_set hz) cn, put_s, z_s]
            val facts = rn_absent :: facts
            val at_n = K.put_with facts [put_s] sets (A.forall vz body, A.forall vz (oimp (equal (plus (A.variable vu) (succ z_)) y_) (no vs)), vu, vn)
            val at_z = K.put_with facts [] sets (body, body, vz, z_)
            val (none, goal) = (opened_none y_, equal y_ vn)
            val not_n = App (Known (K.instance_of hz (A.variable_term hz) at_z), App (Known (K.instance_of hu (E.term_of cn) at_n), Hyp none))
            val th = A.in_pa sets (oimp sum (oimp vr (oimp none goal)))
                       (Lam (sum, Lam (vr, Lam (none, App (Classical goal, Lam (no goal, App (App (not_n, Hyp sum), Known yes_r)))))))
          in A.generalised hy (A.generalised hz (K.unfolded (shows (oimp sum c)) th)) end
          (* [WHY] first at n, for a variable c: the formula c has n free, which numerals_split binds *)
          val split = let val h = assume (K.auxiliary vz vy vc)
                      in allI MKTDSProofCodes.c (impI (concl h) (allInE (impE (at [vy, vz, vc] numerals_split) h) hn)) end
        val th = impEs (allE c split) [aux, up_to_n, above_n]
      in allIs [y, z, u, r, s] (impIs search_conditions (allInI n numerals (allI a (impI (concl first_) th)))) end

    (* If n is the least number with r, PA proves that "the least number with r has q" is equivalent to q(n), which it need not decide. *)
    val least_is_equivalent =
      let
        val qn = Var (V "b")
        val put_q = assume (sub_ qn vq vy vn)
                val sets = first_set put_q :: A.member_set hq :: search_sets
        val no_q = no qn
        val g = fails y_ (vr, vq)
        val whole = A.forall vy g
        (* q(n) gives the formula: n itself is the number *)
        val at_n = K.put_with (search_facts @ [z_q, u_q] @ no_free sets cn) [put_r, put_q] sets (fails vn (va, qn), g, vy, vn)
        val yes = A.in_pa sets (oimp qn (no whole)) (Lam (qn, Lam (whole,
                    App (App (App (App (Known (K.instance_of hy (E.term_of cn) at_n), Hyp whole), Known yes_r), Known none_n), Hyp qn))))
        (* the formula gives q(n): the number is n, and it has q *)
        fun y_itself hc = E.given sets (allInE (at_with sets [vy] K.substitution_of_itself) hc)
        val moved = A.replacement hy (A.variable_term hy) (E.term_of cn) (y_itself hq) put_q
        val unique = impE (allE va (allInE (impEs (at [vy, vz, vu, vr, vs] least_is_unique) searching) hn)) first_
        val at_y = App (Known (K.instance_of hy (A.variable_term hy) (y_itself only_n_code)), Known unique)
        val is_n = App (App (at_y, Hyp vr), Hyp (none_below y_))
        val none_with_q = A.in_pa sets (oimp no_q g) (Lam (no_q, Lam (vr, Lam (none_below y_, Lam (vq, App (Hyp no_q, App (App (Known moved, is_n), Hyp vq)))))))
        val y_absent = impEs (at_with sets [vy, vn, qn, vq] U.substituted_variable_is_absent) [E.not_free_in (A.member_set hy) cn, put_q]
        val constant = A.axiom_proved "vacuous_axioms" (oimp no_q (A.forall vy no_q)) sets [vy, no_q] [hy, is_set sets no_q, absent_in [y_absent] sets vy no_q]
        val no_ = A.in_pa sets (oimp no_q (no (no whole))) (Lam (no_q, Lam (no whole, App (Hyp (no whole),
                    App (App (Known (A.distribution sets hy (no_q, g)), Known (A.generalised hy none_with_q)), App (Known constant, Hyp no_q))))))
        val th = andI2 (up_to ["code_least"] (shows (oimp qn least)) yes) (up_to ["code_least", "code_neg"] (shows (oimp (oneg qn) (oneg least))) no_)
      in for_searches th end
    val least_is_decided =
      let
        val qn = Var (V "b")
        val both = impEs (at [va, qn] (allInE (impE (at [vy, vz, vu, vr, vs, vq] least_is_equivalent) (assume able)) hn)) (List.map assume answer_hypotheses)
        (* [WHY] code_least has six arguments, too many for the lemmas of is_set, so it is opened here *)
        val def = unfold [] least
        val sets = [first_set (assume (List.last answer_hypotheses)), move set (sym def) (is_set (List.map A.member_set [hy, hz, hu, hr, hs, hq]) (definiens def))]
        fun way p q h = impI (shows p) (impEs (at_with (is_set sets p :: is_set sets q :: sets) [A.pa, p, q] proves_mp) [h, assume (shows p)])
        val th = andI2 (way qn least (andE1 both)) (way (oneg qn) (oneg least) (andE2 both))
      in for_searches th end
    end
  end
end;
