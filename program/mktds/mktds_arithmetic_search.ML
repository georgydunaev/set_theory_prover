(* program/mktds/mktds_arithmetic_search.ML: PA decides "the least number with the property r has the property q". Load after
   mktds_arithmetic_sets.ML. Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_selector_proofs.ML.dev.md.

   The quantifier over that number has no bound. PA needs only that a number is one of 0, ..., n or greater than n, for a numeral n. *)
structure MKTDSArithmeticSearch =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure K = MKTDSArithmeticBounds
    structure L = MKTDSArithmeticLaws
    val [e, k, l, n] = List.map V ["e", "k", "l", "n"]
    val [ve, vk, vl, vn] = List.map Var [e, k, l, n]
    val (succ, plus, equal, shows, numerals) = (A.succ, A.plus, A.equal, E.shows, A.numerals)
    val p0 = A.pa_zero
    val number_closed = E.closed_numeral
    fun is s t = shows (equal s t)
    val sub_ = A.substitution
    fun members (th, k) = obtain th (fn (_, h) => k (andE1 h, andE2 h))
    (* the names y, z and the code c, with z not free in c *)
    val (hy, hz, apart, hc, absent) = (K.hy, K.hz, K.apart, K.hc, K.absent)
    val (y_, z_, term_y, term_z) = (K.x_, K.z_, K.term_x, K.term_z)
  in
    (* What the derivations below use, for a third name w and closed terms with the theorems cs *)
    fun tools (hw, no_y, no_z) cs =
      let
        val w_ = A.variable (A.element hw)
        val sets = A.member_set hw :: K.name_sets @ List.map A.member_set cs
        val facts = [no_y, no_z, apart, absent] @ List.concat (List.map (fn h => K.no_variables h sets) cs)
        fun put_in q = K.put_with facts [] sets q
        fun term u = if u = y_ then term_y else if u = z_ then term_z else
          case List.find (fn h => A.element h = u) cs of
            SOME h => E.term_of h
          | NONE => (case u of
              Node ("pa_zero", _, _) => A.zero_term | Node ("pa_succ", _, [s]) => A.succ_term (term s)
            | Node ("pa_plus", _, [s, t]) => A.plus_term (term s) (term t) | _ => raise MKTDS "tools: term")
        fun prove q t = A.in_pa sets q t
        (* from s = t and context(s): context(t) *)
        fun rewrite (s, t) context e th =
          let fun at u = put_in (context u, context w_, A.element hw, u)
          in App (App (Known (A.replacement hw (term s) (term t) (at s) (at t)), e), th) end
        fun reflexive u = Known (A.reflexivity (term u))
        fun symmetric (s, t) e = rewrite (s, t) (fn u => equal u s) e (reflexive s)
        fun transitive (s, t, u) e1 e2 = rewrite (t, u) (fn w => equal s w) e2 e1
        fun axiom_ i (s, t) = Known (A.arithmetic ("addition_axioms", i) (term s) (term t))
        (* |- PA proves context(x) --> context(t) under "for all x": the instance at t, for a context that is not an unknown code *)
        fun instance_ hx context t =
          let val x = A.element hx in Known (K.instance_of hx (term t) (put_in (context t, context (A.variable x), x, t))) end
        (* |- PA proves "for all x, context(x)", by induction: at0 proves context(0), and next context(S x) from context(x) *)
        fun by_induction hx context at0 next =
          let
            val x = A.element hx
            val x_ = A.variable x
            val q = context x_
            val (h0, h1) = (put_in (context p0, q, x, p0), put_in (context (succ x_), q, x, succ x_))
            val step = prove (oimp q (context (succ x_))) (Lam (q, next (Hyp q)))
          in prove (A.forall x q) (App (App (Known (A.induction_axiom hx h0 h1), at0), Known (A.generalised hx step))) end
      in {sets = sets, facts = facts, prove = prove, rewrite = rewrite, reflexive = reflexive, symmetric = symmetric, axiom_ = axiom_,
          instance_ = instance_, by_induction = by_induction} end
    fun no a = oimp a code_bot

    (* ---- a number is one of 0, ..., n or greater ----
       If PA proves c(k) for k = 0, ..., n and "for all y, for all z, n + S(z) = y --> c", it proves "for all y, c". By induction on n. *)
    fun beyond n = shows (A.forall vy (A.forall vz (oimp (equal (plus n (succ z_)) y_) vc)))
    val numerals_split =
      let
        fun claim n = imps [K.all_proved n, beyond n] (shows (A.forall vy vc))
        fun opened_c (sets, facts) h =       (* beyond n gives PA |- n + S(z) = y --> c, and the same with "for all z" *)
          let
            val body = case concl h of Node (_, _, [_, Node ("code_forall", _, [_, Node ("code_forall", _, [_, b])])]) => b | _ => raise MKTDS "opened_c"
            val whole = A.forall vz body
            val th1 = A.in_pa sets whole (App (Known (K.instance_of hy term_y (K.put_with facts [K.itself] sets (whole, whole, vy, y_))), Known h))
          in (th1, A.in_pa sets body (App (Known (K.instance_of hz term_z (K.put_with facts [] sets (body, body, vz, z_))), Known th1))) end
        (* c(t) for a numeral t up to n, and the instance e of c at t *)
        fun at_numeral h_all ht some k_ = obtain (allInE (allInE (at_with K.name_sets [vy] K.closed_terms_can_be_put) (number_closed ht)) hc) (fn (_, s1) =>
          let val e' = case concl s1 of Node (_, _, [e, _, _, _]) => e | _ => raise MKTDS "at_numeral"
              val set_e = hd (parts 3 (open_def s1))
          in E.given [set_e] (k_ (s1, impEs (allE e' (allInE (open_def_with [k, e, l] h_all) ht)) [some, s1])) end)
        fun use_zero names3 =
          let
            val {sets, facts, prove, rewrite, reflexive, symmetric, axiom_, instance_, by_induction} = tools names3 []
            val (h1, h2) = (assume (K.all_proved p0), assume (beyond p0))
            val some = exInI l (is (plus p0 vl) p0) E.zero_numeral (A.arithmetic ("addition_axioms", 0) A.zero_term A.zero_term)
            fun sum u = equal (plus p0 u) u
            val zero_plus = by_induction hy sum (axiom_ 0 (p0, p0)) (fn h => rewrite (plus p0 y_, y_) (fn u => equal (plus p0 (succ y_)) (succ u)) h (axiom_ 1 (p0, y_)))
            val zero_plus_succ = rewrite (plus p0 y_, y_) (fn u => equal (plus p0 (succ y_)) (succ u)) (App (instance_ hy sum y_, Known zero_plus)) (axiom_ 1 (p0, y_))
            (* a number that is no 0 + S(z) is 0 *)
            fun none u = A.forall vz (no (equal (plus p0 (succ z_)) u))
            fun is_zero u = oimp (none u) (equal p0 u)
            val zero_or_next = by_induction hy is_zero (Lam (none p0, reflexive p0)) (fn _ =>
              let val goal = equal p0 (succ y_)
              in Lam (none (succ y_), App (Classical goal, Lam (no goal,
                   App (App (instance_ hz (fn u => no (equal (plus p0 (succ u)) (succ y_))) y_, Hyp (none (succ y_))), zero_plus_succ)))) end)
            val (all_z, _) = opened_c (sets, facts) h2
            val sum_is = equal (plus p0 (succ z_)) y_
            val body = oimp sum_is vc
            val turned = prove (oimp body (oimp (no vc) (no sum_is))) (Lam (body, Lam (no vc, Lam (sum_is, App (Hyp (no vc), App (Hyp body, Hyp sum_is))))))
            val absent_no = up_to A.language (sy "NotFreeIn" [vz, no vc]) (#not_free (MKTDSSideConditions.prover (absent :: sets)) vz (A.raw_term (no vc)))
            val constant = A.axiom_proved "vacuous_axioms" (oimp (no vc) (A.forall vz (no vc))) sets [vz, no vc] [hz, is_set sets (no vc), absent_no]
            val none_y = App (App (Known (A.distribution sets hz (no vc, no sum_is)),
                                   App (App (Known (A.distribution sets hz (body, oimp (no vc) (no sum_is))), Known (A.generalised hz turned)), Known all_z)),
                              App (Known constant, Hyp (no vc)))
            val y_is_zero = App (App (instance_ hy is_zero y_, Known zero_or_next), none_y)
          in impIs [concl h1, concl h2] (at_numeral h1 E.zero_numeral some (fn (s1, th) =>
               A.generalised hy (A.in_pa sets vc (App (Classical vc, Lam (no vc, App (Hyp (no vc),
                 App (App (Known (A.replacement hy A.zero_term term_y s1 K.itself), y_is_zero), Known th)))))))) end
        fun use_succ names3 (hm, ih) =
          let
            val cm = number_closed hm
            val m = A.element hm
            val sm = succ m
            val {sets, facts, prove, rewrite, reflexive, symmetric, axiom_, instance_, by_induction} = tools names3 [cm]
            val (h1, h2) = (assume (K.all_proved sm), assume (beyond sm))
            val hs = [cm]
            (* S(m) + z = S(m + z), and m + S(S(z)) = S(m) + S(z) *)
            fun moves u = equal (plus sm u) (succ (plus m u))
            fun up h =      (* S(m) + S(z) = S(S(m + z)) *)
              rewrite (plus sm z_, succ (plus m z_)) (fn u => equal (plus sm (succ z_)) (succ u)) h (axiom_ 1 (sm, z_))
            val back = symmetric (plus m (succ z_), succ (plus m z_)) (axiom_ 1 (m, z_))
            val succ_moves = by_induction hz moves (Known (L.calculate hs (plus sm p0) (succ (plus m p0)))) (fn h =>
              rewrite (succ (plus m z_), plus m (succ z_)) (fn u => equal (plus sm (succ z_)) (succ u)) back (up h))
            val twice = succ (succ (plus m z_))
            val left = plus m (succ (succ z_))
            val sums_agree = prove (equal left (plus sm (succ z_)))
              (rewrite (twice, plus sm (succ z_)) (fn u => equal left u) (symmetric (plus sm (succ z_), twice) (up (App (instance_ hz moves z_, Known succ_moves))))
                (rewrite (plus m (succ z_), succ (plus m z_)) (fn u => equal left (succ u)) (axiom_ 1 (m, z_)) (axiom_ 1 (m, succ z_))))
            val (_, open_c) = opened_c (sets, facts) h2
            val some = exInI l (is (plus sm vl) sm) E.zero_numeral (L.law_at L.plus_zero hs [sm] [])
            val beyond_m = at_numeral h1 (E.succ_numeral hm) some (fn (s1, th) =>
              let
                fun context u = oimp (equal (plus m (succ u)) y_) vc
                val first = plus m (succ p0)
                val at0 = Lam (equal first y_, App (App (Known (A.replacement hy (E.term_of (E.succ_closed cm)) term_y s1 K.itself),
                            rewrite (first, sm) (fn u => equal u y_) (Known (L.calculate hs first sm)) (Hyp (equal first y_))), Known th))
                val next = Lam (equal left y_, App (Known open_c, rewrite (left, plus sm (succ z_)) (fn u => equal u y_) (Known sums_agree) (Hyp (equal left y_))))
              in A.generalised hy (by_induction hz context at0 (fn _ => next)) end)
            val shorter =
              let
                val (hk, hb, hs_) = (assume (mem vk numerals), assume (K.below m), assume (sub_ ve vc vy vk))
                val more = members (hb, fn (hl, e1) =>
                  let val hs = [number_closed hk, number_closed hl, cm] val l' = A.element hl
                  in exInI l (is (plus vk vl) sm) (E.succ_numeral hl) (L.chain hs [L.law_at L.plus_succ hs [vk, l'] [], L.rewritten hs [e1] (succ (plus vk l'))]) end)
                val th = impEs (allE ve (allInE (open_def_with [k, e, l] h1) hk)) [more, hs_]
              in close_def_with [k, e, l] (K.all_proved m) (allInI k numerals (allI e (impIs [K.below m, sub_ ve vc vy vk] th))) end
          in impIs [concl h1, concl h2] (impEs ih [shorter, beyond_m]) end
        val th = K.third_name (fn names3 => E.numeral_induction (n, claim) (use_zero names3) (use_succ names3))
      in allIs [y, z, c] (impIs K.given_names th) end
  end
end;
