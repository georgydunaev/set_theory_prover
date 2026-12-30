(* program/mktds/mktds_arithmetic_equations.ML: PA decides each equation between closed terms.
   Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_selector_proofs.ML.dev.md. *)
use "mktds/mktds_arithmetic.ML";
structure MKTDSArithmeticEquations =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    val [k, m, n, t] = List.map V ["k", "m", "n", "t"]
    val [vk, vm, vn, vt] = List.map Var [k, m, n, t]
    val (succ, plus, times, equal, pa) = (A.succ, A.plus, A.times, A.equal, A.pa)
    val terms = A.terms
    val numerals = A.numerals
  in
    fun shows a = proves pa a
    (* removes the hypotheses that sets proves *)
    fun given sets th = List.foldl (fn (s, th) => impE (impI (concl s) th) s) th sets

    (* ---- closed terms ---- *)
    val closed_terms = sy "closed_terms" []
    val () = define_form ("isClosedTermClosed", ["r"], conjs
      [inr A.pa_zero, all_in a vr (inr (succ va)),
       all_in a vr (all_in b vr (inr (plus va vb))), all_in a vr (all_in b vr (inr (times va vb)))])
    val () = define_term ("closed_terms", [], class x (all r (imp (sy "isClosedTermClosed" [vr]) (mem vx vr))))
    fun step k f ths =
      let val u = f (List.map A.element ths)
      in A.in_least (u, closed_terms) (is_set (List.map A.member_set ths) u) (fn (cs, lift) =>
           List.foldl (fn (th, c) => allInE c (lift th)) (List.nth (cs, k)) ths) end
    val zero_closed = step 0 (fn _ => A.pa_zero) []
    fun succ_closed h = step 1 (succ o hd) [h]
    fun plus_closed h1 h2 = step 2 (fn ts => plus (hd ts) (List.last ts)) [h1, h2]
    fun times_closed h1 h2 = step 3 (fn ts => times (hd ts) (List.last ts)) [h1, h2]
    (* |- all x in the least class. p(x), from the cases of its clauses: zero, and functions of the theorems p for the parts *)
    fun induction (closed_name, least, x, p) cases =
      let
        val (a, b) = (fresh (), fresh ())              (* new names, for an induction inside an induction *)
        val (va, vb) = (Var a, Var b)
        val whole = class x (conj (mem (Var x) least) (p (Var x)))
        fun out th = impE (class_elim x (conj (mem (Var x) least) (p (Var x))) (A.element th)) th
        fun enter h th = impEs (class_intro x (conj (mem (Var x) least) (p (Var x))) (A.element h)) [A.member_set h, andI2 h th]
        val (ha, hb) = (assume (mem va whole), assume (mem vb whole))
        fun parts_of h = let val th = out h in (andE1 th, andE2 th) end
        fun prove_case (0, close, use) = enter (close []) (use [])
          | prove_case (1, close, use) = let val (h, p) = parts_of ha in allInI a whole (enter (close [h]) (use [(h, p)])) end
          | prove_case (_, close, use) =
              let val ((h1, p1), (h2, p2)) = (parts_of ha, parts_of hb)
              in allInI a whole (allInI b whole (enter (close [h1, h2]) (use [(h1, p1), (h2, p2)]))) end
        val goal = sy closed_name [whole]
        val names = if List.exists (fn (k, _, _) => k = 2) cases then [a, b] else [a]
        val h = assume (mem (Var x) least)
      in allInI x least (andE2 (out (A.least_in h (close_def_with names goal (andIs (List.map prove_case cases)))))) end
    fun term_cases use_zero use_succ use_plus use_times =
      [(0, fn _ => zero_closed, fn _ => use_zero), (1, succ_closed o hd, use_succ o hd),
       (2, fn hs => plus_closed (hd hs) (List.last hs), fn ps => use_plus (hd ps, List.last ps)),
       (2, fn hs => times_closed (hd hs) (List.last hs), fn ps => use_times (hd ps, List.last ps))]
    fun closed_term_induction (x, p) use_zero use_succ use_plus use_times =
      induction ("isClosedTermClosed", closed_terms, x, p) (term_cases use_zero use_succ use_plus use_times)
    val zero_numeral = A.in_least (A.pa_zero, numerals) (is_set [] A.pa_zero) (fn (cs, _) => hd cs)
    fun succ_numeral h = let val u = succ (A.element h) in A.in_least (u, numerals) (is_set [A.member_set h] u) (fn (cs, lift) => allInE (List.last cs) (lift h)) end
    fun numeral_induction (x, p) use_zero use_succ =
      induction ("isNumeralClosed", numerals, x, p) [(0, fn _ => zero_numeral, fn _ => use_zero), (1, succ_numeral o hd, use_succ o hd)]

    (* closed terms are terms, and no variable is free in them *)
    val closed_terms_are_terms =
      closed_term_induction (t, fn u => mem u terms) A.zero_term (A.succ_term o #2)
        (fn (p, q) => A.plus_term (#2 p) (#2 q)) (fn (p, q) => A.times_term (#2 p) (#2 q))
    val closed_terms_have_no_variables =
      let
        fun free u = sy "NotFreeIn" [vy, u]
        fun p u = all_set y (free u)
        val sy_ = assume (set vy)
        fun composed f hs =
          let val u = f (List.map (A.element o #1) hs)
              val {not_free, ...} = MKTDSSideConditions.prover (sy_ :: List.map (fn (_, h) => allSetE h sy_) hs @ List.map (A.member_set o #1) hs)
          in allSetI y (given (List.map (A.member_set o #1) hs) (up_to A.language (free u) (not_free vy (A.raw_term u)))) end
      in closed_term_induction (t, p) (composed (fn _ => A.pa_zero) []) (fn h => composed (succ o hd) [h])
           (fn (h, k) => composed (fn ts => plus (hd ts) (List.last ts)) [h, k]) (fn (h, k) => composed (fn ts => times (hd ts) (List.last ts)) [h, k]) end
    val numerals_are_closed = numeral_induction (n, fn u => mem u closed_terms) zero_closed (succ_closed o #2)

    (* ---- equations between closed terms, in PA ----
       hs: |- u in closed_terms for the variables in the terms *)
    fun term_of h = allInE closed_terms_are_terms h
    fun sets_of hs = List.map A.member_set hs
    fun not_free_in name h = allSetE (allInE closed_terms_have_no_variables h) name       (* name: |- isSet y *)
    val no_variable = not_free_in (is_set [] zero)
    (* context u is a formula. From PA |- s = t and PA |- context(s): PA |- context(t) *)
    fun rewrite hs (h_s, h_t) context e th =
      let
        val (s, t) = (A.element h_s, A.element h_t)
        val (facts, sets) = (List.map no_variable hs, sets_of hs)
        fun put_in u = given sets (A.substituted_with (facts, []) sets (context u) (context open_variable) zero u)
        val rule = A.replacement A.empty_name (term_of h_s) (term_of h_t) (put_in s) (put_in t)
      in A.in_pa sets (context t) (App (App (Known rule, Known e), Known th)) end
    fun reflexive h = A.reflexivity (term_of h)
    fun symmetric hs (h_s, h_t) e = rewrite hs (h_s, h_t) (fn u => equal u (A.element h_s)) e (reflexive h_s)
    (* s = t and t = u give s = u *)
    fun transitive hs (h_s, h_t, h_u) e1 e2 = rewrite hs (h_t, h_u) (fn w => equal (A.element h_s) w) e2 e1
    (* s = t gives f(s) = f(t), where close makes |- f(s) in closed_terms *)
    fun congruent hs (h_s, h_t) f close e = rewrite hs (h_s, h_t) (fn u => equal (f (A.element h_s)) (f u)) e (reflexive (close h_s))

    (* ---- sums and products of numerals ---- *)
    fun closed_numeral h = allInE numerals_are_closed h
    fun has_value t = ex_in k numerals (shows (equal t vk))
    fun value_intro t h e = exInI k (shows (equal t vk)) h e
    val hn = assume (mem vn numerals)
    val cn = closed_numeral hn
    (* PA |- s = f(u) and PA |- u = v give s = f(v) *)
    fun through hs (h_s, h_u, h_v) f close e1 e2 = transitive hs (h_s, close h_u, close h_v) e1 (congruent hs (h_u, h_v) f close e2)
    val sums_have_values =      (* all n, m in numerals. PA proves n + m = k for some numeral k *)
      let
        val use_zero = value_intro (plus vn A.pa_zero) hn (A.arithmetic ("addition_axioms", 0) (term_of cn) A.zero_term)
        fun use_succ (hm, ih) = obtain ih (fn (_, h) =>
          let
            val (hk, e) = (andE1 h, andE2 h)
            val (cm, ck) = (closed_numeral hm, closed_numeral hk)
            val s = succ_closed cm
            val whole = through [cn, cm, ck] (plus_closed cn s, plus_closed cn cm, ck) succ succ_closed
                          (A.arithmetic ("addition_axioms", 1) (term_of cn) (term_of cm)) e
          in value_intro (plus vn (A.element s)) (succ_numeral hk) whole end)
      in allInI n numerals (numeral_induction (m, fn u => has_value (plus vn u)) use_zero use_succ) end
    fun sum_value h1 h2 = allInE (allInE sums_have_values h1) h2
    val products_have_values =
      let
        val use_zero = value_intro (times vn A.pa_zero) zero_numeral (A.arithmetic ("multiplication_axioms", 0) (term_of cn) A.zero_term)
        fun use_succ (hm, ih) = obtain ih (fn (_, h) => obtain (sum_value (andE1 h) hn) (fn (_, h') =>
          let
            val (hk, e, hl, e') = (andE1 h, andE2 h, andE1 h', andE2 h')
            val (cm, ck, cl) = (closed_numeral hm, closed_numeral hk, closed_numeral hl)
            val hs = [cn, cm, ck, cl]
            val (s, u) = (times_closed cn (succ_closed cm), times_closed cn cm)
            fun f w = plus w vn
            fun close h = plus_closed h cn
            val e1 = through hs (s, u, ck) f close (A.arithmetic ("multiplication_axioms", 1) (term_of cn) (term_of cm)) e
          in value_intro (A.element s) hl (transitive hs (s, close ck, cl) e1 e') end))
      in allInI n numerals (numeral_induction (m, fn u => has_value (times vn u)) use_zero use_succ) end
    fun product_value h1 h2 = allInE (allInE products_have_values h1) h2
    (* each closed term has a value *)
    val closed_terms_have_values =
      let
        fun binary (f, close, value) ((h1, p1), (h2, p2)) =
          obtain p1 (fn (_, h) => obtain p2 (fn (_, h') =>
            let val (n1, e1, n2, e2) = (andE1 h, andE2 h, andE1 h', andE2 h')
            in obtain (value n1 n2) (fn (_, h'') =>
                 let
                   val (nk, e) = (andE1 h'', andE2 h'')
                   val (c1, c2, ck) = (closed_numeral n1, closed_numeral n2, closed_numeral nk)
                   val hs = [h1, h2, c1, c2, ck]
                   val (s1, s2, v2) = (A.element h1, A.element h2, A.element c2)
                   val whole = close h1 h2
                   val a1 = congruent hs (h2, c2) (fn w => f s1 w) (close h1) e2
                   val a2 = congruent hs (h1, c1) (fn w => f w v2) (fn h => close h c2) e1
                 in value_intro (f s1 s2) nk (transitive hs (whole, close h1 c2, ck) a1 (transitive hs (close h1 c2, close c1 c2, ck) a2 e)) end) end))
      in closed_term_induction (t, has_value) (value_intro A.pa_zero zero_numeral (reflexive zero_closed))
           (fn (h, p) => obtain p (fn (_, hk) => value_intro (succ (A.element h)) (succ_numeral (andE1 hk))
              (congruent [h, closed_numeral (andE1 hk)] (h, closed_numeral (andE1 hk)) succ succ_closed (andE2 hk))))
           (binary (plus, plus_closed, sum_value)) (binary (times, times_closed, product_value)) end

    (* ---- different numerals ---- *)
    fun refutes s t = shows (oneg (equal s t))
    fun not_symmetric hs (h_s, h_t) no =       (* PA |- not s = t gives not t = s *)
      let val (s, t) = (A.element h_s, A.element h_t)
          val sets = sets_of hs
          val facts = List.map no_variable hs
          fun context u = equal u t
          fun put_in u = given sets (A.substituted_with (facts, []) sets (context u) (context open_variable) zero u)
          val rule = A.replacement A.empty_name (term_of h_t) (term_of h_s) (put_in t) (put_in s)
          val e = equal t s
      in A.in_pa sets (oneg e) (Lam (e, App (Known no, App (App (Known rule, Hyp e), Known (reflexive h_t))))) end
    val different_numerals_refuted =    (* all n, m in numerals. n = m, or PA proves not n = m *)
      let
        fun q u v = disj (eq u v) (refutes u v)
        fun no_zero h = A.arithmetic ("successor_axioms", 0) (term_of h) A.zero_term        (* PA |- not S(h) = 0 *)
        val hm = assume (mem vm numerals)
        val zero_case = numeral_induction (m, q A.pa_zero) (orI1 (refutes A.pa_zero A.pa_zero) (refl A.pa_zero))
          (fn (h, _) => let val c = closed_numeral h val s = succ_closed c
                        in orI2 (eq A.pa_zero (A.element s)) (not_symmetric [c, zero_closed] (s, zero_closed) (no_zero c)) end)
        fun next_case (h, ih) =
          let
            val c = closed_numeral h
            val su = succ (A.element h)
          in numeral_induction (m, q su) (orI2 (eq su A.pa_zero) (no_zero c))
               (fn (h', _) =>
                  let
                    val (u, v) = (A.element h, A.element h')
                    val c' = closed_numeral h'
                    val (same, no) = (eq u v, refutes u v)
                    val sv = succ v
                    val injective = A.arithmetic ("successor_axioms", 1) (term_of c) (term_of c')
                    val apart = A.in_pa (sets_of [c, c']) (oneg (equal su sv))
                                  (Lam (equal su sv, App (Known (assume no), App (Known injective, Hyp (equal su sv)))))
                  in orE2 (allInE ih h') (orI1 (refutes su sv) (move (fn w => eq su (succ w)) (assume same) (refl su))) (orI2 (eq su sv) apart) end) end
      in numeral_induction (n, fn u => all_in m numerals (q u vm)) zero_case next_case end

    (* PA proves or refutes each equation between closed terms. *)
    val arithmetic_decides_equations =
      let
        val (hs_, ht) = (assume (mem vs closed_terms), assume (mem vt closed_terms))
        val goal = disj (shows (equal vs vt)) (refutes vs vt)
        val th = obtain (allInE closed_terms_have_values hs_) (fn (_, h) => obtain (allInE closed_terms_have_values ht) (fn (_, h') =>
          let
            val (n1, e1, n2, e2) = (andE1 h, andE2 h, andE1 h', andE2 h')
            val (c1, c2) = (closed_numeral n1, closed_numeral n2)
            val (v1, v2) = (A.element n1, A.element n2)
            val hs = [hs_, ht, c1, c2]
            val back = symmetric hs (ht, c2) e2                                  (* v2 = t *)
            val yes = transitive hs (hs_, c2, ht) (move (fn w => shows (equal vs w)) (assume (eq v1 v2)) e1) back
            (* s = t gives v1 = v2: v1 = s = t = v2 *)
            val e = equal vs vt
            val sets = sets_of hs
            val facts = List.map no_variable hs
            fun rule (h_a, h_b) context =
              let fun put_in u = given sets (A.substituted_with (facts, []) sets (context u) (context open_variable) zero u)
              in Known (A.replacement A.empty_name (term_of h_a) (term_of h_b) (put_in (A.element h_a)) (put_in (A.element h_b))) end
            val first = symmetric hs (hs_, c1) e1                                (* v1 = s *)
            val v1_t = App (App (rule (hs_, ht) (fn w => equal v1 w), Hyp e), Known first)
            val v1_v2 = App (App (rule (ht, c2) (fn w => equal v1 w), Known e2), v1_t)
            val no = A.in_pa sets (oneg e) (Lam (e, App (Known (assume (refutes v1 v2)), v1_v2)))
          in orE2 (allInE (allInE different_numerals_refuted n1) n2) (orI1 (refutes vs vt) yes) (orI2 (shows e) no) end))
      in allInI s closed_terms (allInI t closed_terms th) end

    (* what most libraries about numbers in PA speak of; they write: open MKTDSArithmeticEquations.Numbers *)
    structure Numbers =
    struct
      val (succ, plus, times, equal, numerals, shows, closed_terms) = (succ, plus, times, equal, numerals, shows, closed_terms)
      fun is s t = shows (equal s t)                                (* PA |- s = t *)
      fun closed_ x = assume (mem (Var x) closed_terms)
      fun number x = assume (mem (Var x) numerals)
      val number_closed = closed_numeral
      fun contradiction hs no e = A.in_pa (List.map A.member_set hs) code_bot (App (Known no, Known e))    (* PA |- not p, PA |- p *)
    end
  end
end;
