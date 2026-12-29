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
    structure N = MKTDSArithmeticSets
    structure L = MKTDSArithmeticLaws
    structure V = MKTDSMetalemmaVerifier
    structure U = MKTDSSubstitutionValues
    fun move f e th = let val z = fresh () in impE (replace z (f (Var z)) e) th end        (* f s, s = t: f t *)
    val [e, k, l, n] = List.map MKTDSLanguage.V ["e", "k", "l", "n"]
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
    val numerals_are_different = MKTDSArithmeticNumbers.numerals_are_different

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

    (* ---- the least number with r has q ----
       r and q are codes with the variable y, and s is r with the variable u for y. The formula says: some y has r and q, and no smaller u
       has s. The formula for "no smaller u": for all u, for all z, u + S(z) = y --> not s. *)
    val q = V "q"
    val vq = Var q
    fun none_below t = A.forall vu (A.forall vz (oimp (equal (plus (A.variable vu) (succ z_)) t) (no vs)))
    fun fails t (r, q) = oimp r (oimp (none_below t) (no q))
    val () = define_term ("code_least", ["y", "z", "u", "r", "s", "q"], no (A.forall vy (fails y_ (vr, vq))))
    val least = sy "code_least" [vy, vz, vu, vr, vs, vq]
    fun both_put e t = conj (sub_ e vr vy t) (sub_ e vs vu t)
    (* refutedBelow(n, y, u, r, s): PA refutes r(k) for each numeral k < n; s(k) is the same code *)
    fun smaller k n = ex_in l numerals (is (plus k (succ vl)) n)
    fun refuted n = all_in k numerals (imp (smaller vk n) (ex e (conj (both_put ve vk) (shows (no ve)))))
    val () = define_form ("refutedBelow", ["n", "y", "u", "r", "s"], refuted vn)
    fun refuted_below n = sy "refutedBelow" [n, vy, vu, vr, vs]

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

    val hu = assume (mem vu A.names)
    val term_u = A.variable_term hu
    fun free x t = sy "NotFreeIn" [x, t]
    val conditions = [mem vy A.names, mem vz A.names, mem vu A.names, neg (eq vy vz), neg (eq vu vy), neg (eq vu vz)] @
      List.map (fn t => mem t V.codes) [vr, vs, vq] @ [free vz vr, free vz vs, free vz vq, free vu vr, free vu vq, free vy vs]
    val given_ = List.map assume conditions
    val code_facts = List.map assume [mem vr V.codes, mem vs V.codes, mem vq V.codes]
    val conditions_sets = List.take (K.name_sets, 2) @ [A.member_set hu] @ List.map A.member_set code_facts
    val conditions_facts = List.drop (given_, 3)
    fun closed_facts sets h = List.map (fn s => E.not_free_in s h) sets
    fun put_in facts subs sets q = K.put_with facts subs sets q
    (* the code e is t, if both are results of one substitution *)
    fun same_result sets h1 h2 = case (concl h1, concl h2) of
        (Node (_, _, [r', c', x', t']), Node (_, _, [e', _, _, _])) =>
          impEs (at_with sets [x', t', e', c', r'] U.substitution_is_unique) [h2, h1]          (* r' = e' *)
      | _ => raise MKTDS "same_result"
    (* [WHY] The prover of side conditions takes it as a hypothesis that a variable is a set; given proves that. *)
    fun absent_in facts sets x t = E.given sets (up_to A.language (free x t) (#not_free (MKTDSSideConditions.prover (facts @ sets)) x (A.raw_term t)))

    (* PA proves "for all u, for all z, u + S(z) = n --> not s", if it refutes s(k) for each k < n *)
    val none_below_proved =
      let
        fun claim n = imp (refuted_below n) (shows (none_below n))
        val sets0 = conditions_sets
        val refute_sum = plus (A.variable vu) z_
        val succ_sum = A.arithmetic ("addition_axioms", 1) term_u term_z           (* u + S(z) = S(u + z) *)
        val left = plus (A.variable vu) (succ z_)
        (* S(u + z) = n, from u + S(z) = n *)
        fun moved names3 cs n e =
          let val (hw, no_u, no_z) = names3
              val sets = A.member_set hw :: sets0 @ List.map A.member_set cs
              val facts = [no_u, no_z] @ conditions_facts @ List.concat (List.map (closed_facts sets) cs)
              fun context t = equal t n
              val w = A.element hw
              fun at t = put_in facts [] sets (context t, context (A.variable w), w, t)
          in App (App (Known (A.replacement hw (A.plus_term term_u (A.succ_term term_z)) (A.succ_term (A.plus_term term_u term_z)) (at left) (at (succ refute_sum))), Known succ_sum), e) end
        fun whole_ sets n th = A.generalised hu (A.generalised hz (A.in_pa sets (oimp (equal left n) (no vs)) th))
        fun use_zero names3 =
          let val e = equal left p0
          in impI (refuted_below p0) (whole_ sets0 p0 (Lam (e, App (Classical (no vs), Lam (no (no vs),
               App (Known (A.arithmetic ("successor_axioms", 0) (A.plus_term term_u term_z) A.zero_term), moved names3 [] p0 (Hyp e))))))) end
        fun use_succ names3 (hm, _) =
          let
            val cm = number_closed hm
            val m = A.element hm
            val h = assume (refuted_below (succ m))
            val e' = V "e"
            val bounded =          (* for all u, for all z, u + z = m --> not s *)
              let
                val (hk, hb, hs) = (assume (mem vk numerals), assume (ex_in l numerals (is (plus vk vl) m)), assume (sub_ ve (no vs) vu vk))
                val below_ = members (hb, fn (hl, e1) =>
                  let val hs = [number_closed hk, number_closed hl, cm] val l' = A.element hl
                  in exInI l (is (plus vk (succ vl)) (succ m)) hl (L.chain hs [L.law_at L.plus_succ hs [vk, l'] [], L.rewritten hs [e1] (succ (plus vk l'))]) end)
                val th = obtain (impE (allInE (open_def_with [k, l, V "e"] h) hk) below_) (fn (_, th) =>
                  let
                    val s1 = andE2 (andE1 th)
                    val sets = hd (parts 3 (open_def s1)) :: A.member_set hk :: sets0
                    val s2 = put_in (conditions_facts @ closed_facts sets (number_closed hk)) [s1] sets
                               (no (case concl s1 of Node (_, _, [a, _, _, _]) => a | _ => raise MKTDS "bounded"), no vs, vu, vk)
                  in E.given [hd (parts 3 (open_def s1))] (move shows (sym (same_result sets hs s2)) (andE2 th)) end)
                val goal = sy "instancesProved" [vu, m, no vs]
                val each = close_def_with [k, e, l] goal (allInI k numerals (allI e (impIs [concl hb, concl hs] th)))
                val not_free = absent_in conditions_facts sets0 vz (no vs)
              in impEs (at_with (is_set sets0 (no vs) :: A.member_set cm :: sets0) [vu, vz, no vs, m] K.bounded_all_proved)
                   [hu, hz, assume (neg (eq vu vz)), code code_facts (no vs), not_free, cm, each] end
            val inner =
              let
                val body = oimp (equal refute_sum m) (no vs)
                val sets = A.member_set cm :: sets0
                val all_ = up_to ["bounded_all"] (shows (A.forall vu (A.forall vz body))) bounded
                val facts = conditions_facts @ closed_facts sets cm
                fun itself x subs q = put_in facts subs sets (q, q, x, A.variable x)
                val s_itself = E.given sets0 (allInE (at_with sets0 [vu] K.substitution_of_itself) (hd (tl code_facts)))
                val one_ = A.in_pa sets (A.forall vz body) (App (Known (K.instance_of hu term_u (itself vu [s_itself] (A.forall vz body))), Known all_))
              in A.in_pa sets body (App (Known (K.instance_of hz term_z (itself vz [] body)), Known one_)) end
            val e = equal left (succ m)
          in impI (concl h) (whole_ (A.member_set cm :: sets0) (succ m) (Lam (e, App (Known inner,
               App (Known (A.arithmetic ("successor_axioms", 1) (A.plus_term term_u term_z) (E.term_of cm)), moved names3 [cm] (succ m) (Hyp e)))))) end
        val th = K.third_name_of (vu, vz) (fn names3 => E.numeral_induction (n, claim) (use_zero names3) (use_succ names3))
      in allIs [y, z, u, r, s, q] (impIs conditions th) end

    (* If n is the least number with r, then PA proves "the least y with r has q" if it proves q(n), and refutes it if it refutes q(n). *)
    val () = define_form ("canSearch", ["y", "z", "u", "r", "s", "q"], conjs conditions)
    (* isLeastWith(n, a, y, u, r, s): PA proves a, which is r(n), and refutes r(k) for each k < n *)
    val () = define_form ("isLeastWith", ["n", "a", "y", "u", "r", "s"], conjs [both_put va vn, shows va, refuted_below vn])
    val first_with_r = sy "isLeastWith" [vn, va, vy, vu, vr, vs]
    val least_is_decided =
      let
        val e' = V "e"
        val (hn, cn) = let val h = assume (mem vn numerals) in (h, number_closed h) end
        val (rn, qn) = (Var (V "a"), Var (V "b"))
        val hs_ = [first_with_r, sub_ qn vq vy vn]
        val [first_, put_q] = List.map assume hs_
        val [puts, yes_r, below_] = parts 3 (open_def first_)
        val (put_r, put_s) = (andE1 puts, andE2 puts)
        val first_set = fn h => hd (parts 3 (open_def h))
        val sets = first_set put_r :: first_set put_q :: A.member_set cn :: conditions_sets
        val facts = conditions_facts @ closed_facts sets cn
        val none_n = impE (allInE (impEs (at_with conditions_sets [vy, vz, vu, vr, vs, vq] none_below_proved) given_) hn) below_
        val g = fails y_ (vr, vq)
        fun g_at t (r, q) = fails t (r, q)
        (* g(k), for the numeral k with the theorem ck, from r(k) and q(k) *)
        fun put_g more ck (p1, p2) =
          let val t = A.element ck
              val sets = first_set p1 :: first_set p2 :: A.member_set ck :: more @ conditions_sets
              fun code_of h = case concl h of Node (_, _, [e, _, _, _]) => e | _ => raise MKTDS "code_of"
          in put_in (conditions_facts @ closed_facts sets ck) [p1, p2] sets (g_at t (code_of p1, code_of p2), g, vy, t) end
        (* yes *)
        val gn = put_g [] cn (put_r, put_q)
        val whole = A.forall vy g
        val yes = A.in_pa sets (no whole) (Lam (whole, App (App (App (App (Known (K.instance_of hy (E.term_of cn) gn), Hyp whole), Known yes_r), Known none_n), Known (assume (shows qn)))))
        (* no: PA proves "for all y, g", by numerals_split *)
        val no_q = assume (shows (no qn))
        val g_code = code (List.take (given_, 3) @ code_facts) g
        val g_absent = absent_in conditions_facts conditions_sets vz g
        val up_to_n =
          let
            val (hk, hb, hs) = (assume (mem vk numerals), assume (ex_in l numerals (is (plus vk vl) vn)), assume (sub_ ve g vy vk))
            val ck = number_closed hk
            val goal = shows ve
            fun result h th = move shows (sym (same_result (is_set conditions_sets g :: A.member_set ck :: conditions_sets) hs h)) th
            val g_n = A.in_pa sets (g_at vn (rn, qn)) (Lam (rn, Lam (none_below vn, Known no_q)))
            val at_n =     (* k = n *)
              let val e1 = assume (eq vk vn)
              in result (move (fn w => sub_ (g_at w (rn, qn)) g vy w) (sym e1) gn) (move (fn w => shows (g_at w (rn, qn))) (sym e1) g_n) end
            val smaller_ =
              obtain (impE (allInE (open_def_with [k, l, e'] below_) hk) (assume (smaller vk vn))) (fn (rk, th) =>
                obtain (allInE (allInE (at_with conditions_sets [vy] K.closed_terms_can_be_put) ck) (List.last code_facts)) (fn (qk, h2) =>
                  let
                    val (h1, refuted_) = (andE1 (andE1 th), andE2 th)
                    val (r, q) = (Var rk, Var qk)
                    val more = [first_set h1, first_set h2]
                    val sets = more @ A.member_set ck :: conditions_sets
                    val shown = A.in_pa sets (g_at vk (r, q)) (Lam (r, Lam (none_below vk, App (Classical (no q), Lam (no (no q), App (Known refuted_, Hyp r))))))
                  in E.given more (result (put_g [] ck (h1, h2)) shown) end))
            val split = members (hb, fn (hl, e1) =>
              let
                fun claim l = imp (is (plus vk l) vn) goal
                fun given l = assume (is (plus vk l) vn)
                val hs = [ck, cn]
                val same = impE (allInE (allInE (impE numerals_are_different N.hc) hk) hn) (L.chain hs [L.symmetric hs (L.law_at L.plus_zero hs [vk] []), given p0])
              in impE (allInE (N.numeral_cases l claim (impI (concl (given p0)) (impE (impI (eq vk vn) at_n) same))
                   (fn h => impI (concl (given (succ (A.element h)))) (impE (impI (smaller vk vn) smaller_) (exInI l (is (plus vk (succ vl)) vn) h (given (succ (A.element h))))))) hl) e1 end)
            val all_ = sy "instancesProved" [vy, vn, g]
          in close_def_with [k, e', l] all_ (allInI k numerals (allI e' (impIs [concl hb, concl hs] split))) end
        val above_n =       (* n + S(z) = y, and no smaller u has s: but n has it *)
          let
            val e1 = equal (plus vn (succ z_)) y_
            val body = oimp e1 (no rn)
            val rn_absent = impEs (at_with sets [vu, vz, vn, rn, vs] K.substitution_keeps_absence) [E.not_free_in (A.member_set hz) cn, put_s, assume (free vz vs)]
            val facts = rn_absent :: facts
            val first_ = put_in facts [put_s] sets (A.forall vz body, A.forall vz (oimp (equal (plus (A.variable vu) (succ z_)) y_) (no vs)), vu, vn)
            val second = put_in facts [] sets (body, body, vz, z_)
            val contra = App (App (App (Known (K.instance_of hz term_z second), App (Known (K.instance_of hu (E.term_of cn) first_), Hyp (none_below y_))), Hyp e1), Known yes_r)
          in A.generalised hy (A.generalised hz (A.in_pa sets (oimp e1 g)
               (Lam (e1, Lam (vr, Lam (none_below y_, App (Classical (no vq), Lam (no (no vq), contra)))))))) end
        val all_g = impEs (allInE (impEs (at_with (is_set conditions_sets g :: conditions_sets) [vy, vz, g] numerals_split)
                      [hy, hz, apart, g_code, g_absent]) hn) [up_to_n, above_n]
        val no_ = A.in_pa sets (no (no whole)) (Lam (no whole, App (Hyp (no whole), Known all_g)))
        fun named q th = up_to ["code_least", "code_neg"] q th
        val th = andI2 (impI (shows qn) (named (shows least) yes)) (impI (shows (oneg qn)) (named (shows (oneg least)) (impE (impI (concl no_q) no_) (named (concl no_q) (assume (shows (oneg qn)))))))
        val able = sy "canSearch" [vy, vz, vu, vr, vs, vq]
        val opened_ = parts (length conditions) (open_def (assume able))
        val th = List.foldl (fn (h, th) => impE (impI (concl h) th) h) th opened_
      in impI (concl N.hc) (allIs [y, z, u, r, s, q] (impI able (allInI n numerals (allIs [a, b] (impIs hs_ th))))) end
  end
end;
