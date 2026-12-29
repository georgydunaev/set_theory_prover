(* program/mktds/mktds_arithmetic_bounds.ML: PA decides a formula with a bounded quantifier, if it decides the instances. Untrusted: every
   theorem is a value of MKTDSPedestal.thm. Choices: mktds_selector_proofs.ML.dev.md.

   "For all y up to t, c" is coded as "for all y, for all z, y + z = t --> c", where z is not free in c: bounded_all(y, z, t, c). *)
use "mktds/mktds_arithmetic_equations.ML";
use "mktds/mktds_metalemma_verifier.ML";
structure MKTDSArithmeticBounds =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure S = MKTDSSelectorProofs
    structure V = MKTDSMetalemmaVerifier
    val [e, k, l, n, t, w] = List.map V ["e", "k", "l", "n", "t", "w"]
    val [ve, vk, vl, vn, vt, vw] = List.map Var [e, k, l, n, t, w]
    fun move f e th = let val z = fresh () in impE (replace z (f (Var z)) e) th end        (* f s, s = t: f t *)
    fun not_free x c = sy "NotFreeIn" [x, c]
    val sub_ = A.substitution
    val variable = A.variable
    val (succ, plus, equal, shows) = (A.succ, A.plus, A.equal, E.shows)
    val numerals = A.numerals
    val names = A.names
  in
    (* ---- substitution in codes ---- *)
    (* |- all x in the least class. p(x). cases: for each clause, from the facts about its variables; a fact about the least class
       comes with p *)
    fun least_induction (closed_name, least) p cases =
      let
        val (x, x') = (fresh (), c)
        val body = conj (mem (Var x) least) (p (Var x))
        val whole = class x body
        val goal = sy closed_name [whole]
        val ys = body_variables goal
        fun members (Node ("And", _, [p, q])) = p :: members q | members p = [p]
        fun walk i g facts =
          case g of
            Node ("AllIn", [y], [k, g]) =>
              let val h = assume (mem (Var y) k)
                  val fact = if k = whole then let val th = impE (class_elim x body (Var y)) h in (andE1 th, SOME (andE2 th)) end else (h, NONE)
              in allInI y k (walk i g (facts @ [fact])) end
          | Node ("In", _, [u, _]) =>
              let
                val su = is_set (List.map (A.member_set o #1) facts) u
                val own = A.in_least (u, least) su (fn (cs, lift) =>
                  List.foldl (fn ((h, SOME _), c) => allInE c (lift h) | ((h, NONE), c) => allInE c h) (List.nth (cs, i)) facts)
              in impEs (class_intro x body u) [su, andI2 own (List.nth (cases, i) facts)] end
          | _ => raise MKTDS "least_induction"
        val closed_ = close_def_with ys goal (andIs (List.map (fn (i, g) => walk (i - 1) g []) (numbered (members (definiens (unfold ys goal))))))
        val h = assume (mem (Var x') least)
      in allInI x' least (andE2 (impE (class_elim x body (Var x')) (A.least_in h closed_))) end
    val code_induction = least_induction ("isCodeClosed", V.codes)
    (* th from the hypothesis s = t, and from its negation *)
    fun by_cases s t yes no = orE2 (by [] (disj (eq s t) (neg (eq s t)))) (yes (assume (eq s t))) (no (assume (neg (eq s t))))
    fun first (h, _) = h
    fun binary f [(h1, SOME p1), (h2, SOME p2)] = f (h1, p1) (h2, p2) | binary _ _ = raise MKTDS "binary"
    fun binder f [(h, _), (ha, SOME p)] = f h (ha, p) | binder _ _ = raise MKTDS "binder"
    (* |- all c in codes. p(c), where p(c) says that c has a result of the substitution of r for y. claim makes p(c) from a theorem
       isSubstitution(e, c, y, r), and use gives the theorem to its last argument. free y' no: |- NotFreeIn(y', r) for y' in names,
       from |- not y = y'. *)
    fun substitution_claim p (y, r) sets free (claim, use) =
      let
        fun run facts subs sets' c = claim (E.given (sets @ sets') (S.substitution_theorem_with (facts, subs) (sets @ sets') y (A.raw_term r) c))
        fun set_of h = A.member_set h
        fun var_case facts =
          let val h = first (hd facts) val u = A.element h
          in by_cases y u (fn e => move (p o variable) e (run [] [] [set_of h] (variable y))) (fn no => run [no] [] [set_of h] (variable u)) end
        fun const_case facts = let val h = first (hd facts) in run [] [] [set_of h] (sy "code_const" [A.element h]) end
        val app_case = binary (fn (h1, p1) => fn (h2, p2) => use p1 (fn s1 => use p2 (fn s2 =>
          run [] [s1, s2] [set_of h1, set_of h2, hd (parts 3 (open_def s1)), hd (parts 3 (open_def s2))] (code_app (A.element h1) (A.element h2)))))
        val bind_case = binder (fn h => fn (ha, p1) =>
          let val (u, a) = (A.element h, A.element ha)
              val s = [set_of h, set_of ha]
          in by_cases y u (fn e => move (fn w => p (code_bind w a)) e (run [] [] s (code_bind y a)))
               (fn no => use p1 (fn s1 => run [no, free h no] [s1] (hd (parts 3 (open_def s1)) :: s) (code_bind u a))) end)
      in code_induction p [var_case, const_case, app_case, bind_case] end

    val (sy_, sz_) = (assume (set vy), assume (set vz))
    (* a variable put for itself changes nothing *)
    val substitution_of_itself =
      let
        fun p c = sub_ c c vy (variable vy)
        fun free h no = #not_free (MKTDSSideConditions.prover [no, sy_, A.member_set h]) (A.element h) (variable vy)
        val th = substitution_claim p (vy, variable vy) [sy_] (fn h => fn no => E.given [sy_, A.member_set h] (free h no)) (fn th => th, fn th => fn k => k th)
      in allSetI y th end
    (* a closed term can be put for each variable in each code *)
    val closed_terms_can_be_put =
      let
        val ht = assume (mem vt E.closed_terms)
        fun q c = sub_ ve c vy vt
        val th = substitution_claim (fn c => ex e (q c)) (vy, vt) [sy_, A.member_set ht] (fn h => fn _ => E.not_free_in (A.member_set h) ht)
                   (fn th => case concl th of Node (_, _, [e', c, _, _]) => exI e (q c) e' th | _ => raise MKTDS "claim",
                    fn th => fn k => obtain th (fn (_, h) => k h))
      in allSetI y (allInI t E.closed_terms th) end

    (* a variable that is free neither in c nor in t is not free in c with t put for y *)
    val substitution_keeps_absence =
      let
        val h = assume (sub_ ve vc vy vt)
        val [se, sc, each] = parts 3 (open_def h)
        val in_t = assume (not_free vz vt)
        val spec = (V "@c", V "@e", imp (not_free vz (Var (V "@c"))) (not_free vz (Var (V "@e"))))
        val whole = pairs_with (#1 spec) (#2 spec) (#3 spec)
        fun into sets (c, e) th = impE (#1 (in_pairs sets spec (c, e))) th
        fun out sets (c, e) = impE (#2 (in_pairs sets spec (c, e))) (assume (mem (pair c e) whole))
        fun absent facts x c = #not_free (MKTDSSideConditions.prover facts) x c
        val st = assume (set vt)
        val (h1, h2, h3, h4) = (fresh (), fresh (), fresh (), fresh ())
        val [a1, b1, a2, b2] = List.map Var [h1, h2, h3, h4]
        val sets = sy_ :: sz_ :: st :: List.map (assume o set) [a1, b1, a2, b2]
        val c1 = into sets (variable vy, vt) (impI (not_free vz (variable vy)) in_t)
        val c2 = allSetI h1 (impI (not_free vy a1) (into sets (a1, a1) (impI (not_free vz a1) (assume (not_free vz a1)))))
        val c3 =
          let val (m1, m2) = (mem (pair a1 b1) whole, mem (pair a2 b2) whole)
              val (u, v) = (code_app a1 a2, code_app b1 b2)
              val both = V.part_of V.not_free_parts [vz] 1 V.built_app sets [a1, a2] (assume (not_free vz u))
              val no = absent (sets @ [impE (out sets (a1, b1)) (andE1 both), impE (out sets (a2, b2)) (andE2 both)]) vz v
          in close_def_with [h1, h2, h3, h4] (sy "isApplicationClosed" [whole])
               (allSetIs [h1, h2, h3, h4] (impIs [m1, m2] (into sets (u, v) (impI (not_free vz u) no)))) end
        val c4 =
          let val m1 = mem (pair a2 b2) whole
              val (u, v) = (code_bind a1 a2, code_bind a1 b2)
              val cases = V.part_of V.not_free_parts [vz] 2 V.built_bind sets [a1, a2] (assume (not_free vz u))
              val same = move (fn w => not_free vz (code_bind w b2)) (assume (eq vz a1)) (absent sets vz (code_bind vz b2))
              val inside = impE (out sets (a2, b2)) (assume (not_free vz a2))
              (* the prover needs that the names differ; the clause itself does not *)
              val other = MKTDSSideConditions.closure (not_free vz v) 5 (fn (q, belongs) => impE (at_with sets [a1, b2] q) (belongs inside))
          in close_def_with [h1, h3, h4] (sy "isBindingClosed" [whole, vy, vt])
               (allSetIs [h1, h3, h4] (impIs [neg (eq a1 vy), not_free a1 vt, m1] (into sets (u, v) (impI (not_free vz u) (orE2 cases same other))))) end
        val closed_ = close_def_with [h1] (sy "isSubstitutionClosed" [whole, vy, vt]) (andIs [c1, c2, c3, c4])
        val th = impE (#2 (in_pairs [sc, se] spec (vc, ve))) (impE (allE whole each) closed_)
      in allSetIs [y, z, t] (allIs [e, c] (impIs [concl in_t, concl h] th)) end

    (* ---- bounded quantifiers ---- *)
    val () = define_term ("bounded_all", ["y", "z", "t", "c"],
      A.forall vy (A.forall vz (oimp (equal (plus (variable vy) (variable vz)) vt) vc)))
    fun bounded t = sy "bounded_all" [vy, vz, t, vc]
    (* the instances of c at the numerals k that are not greater than t *)
    fun below t = ex_in l numerals (shows (equal (plus vk vl) t))
    fun instances_proved t = all_in k numerals (all e (imps [below t, sub_ ve vc vy vk] (shows ve)))
    val () = define_form ("instancesProved", ["y", "t", "c"], instances_proved vt)
    val () = define_form ("instancesDecided", ["y", "c"],
      all_in k numerals (all e (imp (sub_ ve vc vy vk) (disj (shows ve) (shows (oneg ve))))))
    fun all_proved t = sy "instancesProved" [vy, t, vc]

    (* the hypotheses about y, z and c *)
    val given_names = [mem vy names, mem vz names, neg (eq vy vz), mem vc V.codes, not_free vz vc]
    val [hy, hz, apart, hc, absent] = List.map assume given_names
    val (x_, z_) = (variable vy, variable vz)
    val (term_x, term_z) = (A.variable_term hy, A.variable_term hz)
    val name_sets = List.map A.member_set [hy, hz, hc]
    fun body u t = oimp (equal (plus x_ u) t) vc
    val itself = E.given name_sets (allInE (at_with name_sets [vy] substitution_of_itself) hc)
    (* some name w is neither y nor z *)
    fun third_name_of (vy, vz) k =
      let
        val candidates = [A.empty_name, A.name_bit0 A.empty_name, A.name_bit1 A.empty_name]
        val us = List.map A.element candidates
        fun distinct_ (u, v) t =     (* not (u = t and v = t) *)
          let val h = conj (eq u t) (eq v t)
          in notI h (notE (MKTDSSideConditions.different u v) (trans (andE1 (assume h)) (sym (andE2 (assume h))))) end
        val [u0, u1, u2] = us
        val facts = List.concat (List.map (fn p => [distinct_ p vy, distinct_ p vz]) [(u0, u1), (u0, u2), (u1, u2)])
        fun q u = conj (neg (eq u vy)) (neg (eq u vz))
        val one = by facts (Node ("Or", [], List.map q us))
        val some = orE (ex_in w names (q vw)) one (List.map (fn h => exInI w (q vw) h (assume (q (A.element h)))) candidates)
      in obtain some (fn (_, h) => let val [hw, no_y, no_z] = parts 3 h in k (hw, no_y, no_z) end) end
    fun third_name k = third_name_of (vy, vz) k
    fun no_variables h names_ = List.map (fn s => E.not_free_in s h) names_
    (* |- isSubstitution(e, c, y, t); closed: theorems |- u in closed_terms about the variables for closed terms *)
    fun put_with facts subs sets (e, c, y, t) = E.given sets (A.substituted_with (facts, subs) sets e c y t)
    fun instance_of hy ht hs = A.proved (A.instantiation_member hy ht hs)

    (* If PA proves c(k) for each numeral k up to the numeral n, it proves "for all z, y + z = n --> c". By induction on n; in PA by
       the cases z = 0 and z = S(z). *)
    val open_bound =
      let
        fun claim n = imp (all_proved n) (shows (A.forall vz (body z_ n)))
        (* parts_: |- m in closed_terms for the variables m in n; step_case: PA |- S(y + z) = n --> c, as a derivation from its
           premise *)
        fun cases (hw, no_y, no_z) parts_ hn step_case =
          let
            val cn = E.closed_numeral hn
            val n = A.element hn
            val sets = A.member_set hw :: A.member_set hn :: name_sets @ List.map A.member_set parts_
            val facts = [no_y, no_z, apart, absent] @ List.concat (List.map (fn h => no_variables h sets) parts_)
            val term_n = E.term_of cn
            fun rule (ha, hb) context =
              let fun put_in u = put_with facts [] sets (context u, context (variable (A.element hw)), A.element hw, u)
              in Known (A.replacement hw ha hb (put_in (A.element ha)) (put_in (A.element hb))) end
            val hp = open_def_with [k, e, l] (assume (all_proved n))
            val zero_sum = plus x_ A.pa_zero
            val at_zero = obtain (allInE (allInE (at_with name_sets [vy] closed_terms_can_be_put) cn) hc) (fn (_, s1) =>
              let
                val e' = case concl s1 of Node (_, _, [e, _, _, _]) => e | _ => raise MKTDS "open_bound"
                val some = exInI l (shows (equal (plus n vl) n)) E.zero_numeral (A.arithmetic ("addition_axioms", 0) term_n A.zero_term)
                val proved_e = impEs (allE e' (allInE hp hn)) [some, s1]
                val sets = hd (parts 3 (open_def s1)) :: sets
                val h = equal zero_sum n
                val n_is_x = App (App (rule (A.plus_term term_x A.zero_term, term_n) (fn u => equal u x_), Hyp h),
                                  Known (A.arithmetic ("addition_axioms", 0) term_x A.zero_term))
                val th = Lam (h, App (App (Known (A.replacement hy term_n term_x s1 itself), n_is_x), Known proved_e))
              in A.in_pa sets (body A.pa_zero n) th end)
            val next_z = succ z_
            val h = equal (plus x_ next_z) n
            val moved = App (App (rule (A.plus_term term_x (A.succ_term term_z), A.succ_term (A.plus_term term_x term_z)) (fn u => equal u n),
                                  Known (A.arithmetic ("addition_axioms", 1) term_x term_z)), Hyp h)
            val at_next = A.in_pa sets (oimp (body z_ n) (body next_z n)) (Lam (body z_ n, Lam (h, step_case facts sets moved)))
            val c' = body z_ n
            val h0 = put_with facts [] sets (body A.pa_zero n, c', vz, A.pa_zero)
            val h1 = put_with facts [] sets (body next_z n, c', vz, next_z)
          in impI (all_proved n) (A.in_pa sets (A.forall vz c') (App (App (Known (A.induction_axiom hz h0 h1), Known at_zero), Known (A.generalised hz at_next)))) end
        val sum_term = A.plus_term term_x term_z
        fun use_zero names_ = cases names_ [] E.zero_numeral (fn _ => fn _ => fn moved =>
          App (Classical vc, Lam (oneg vc, App (Known (A.arithmetic ("successor_axioms", 0) sum_term A.zero_term), moved))))
        fun use_succ names_ (hm, ih) = cases names_ [E.closed_numeral hm] (E.succ_numeral hm) (fn facts => fn sets => fn moved =>
          let
            val m = A.element hm
            val cm = E.closed_numeral hm
            val sm = E.succ_closed cm
            (* what is proved up to S(m) is proved up to m *)
            val shorter =
              let
                val (hk, hb, hs) = (assume (mem vk numerals), assume (below m), assume (sub_ ve vc vy vk))
                val ck = E.closed_numeral hk
                val some = obtain hb (fn (_, h) =>
                  let val (hl, e1) = (andE1 h, andE2 h) val cl = E.closed_numeral hl
                      val whole = E.through [ck, cl, cm] (E.plus_closed ck (E.succ_closed cl), E.plus_closed ck cl, cm) succ E.succ_closed
                                    (A.arithmetic ("addition_axioms", 1) (E.term_of ck) (E.term_of cl)) e1
                  in exInI l (shows (equal (plus vk vl) (succ m))) (E.succ_numeral hl) whole end)
                val th = impEs (allE ve (allInE (open_def_with [k, e, l] (assume (all_proved (succ m)))) hk)) [some, hs]
              in close_def_with [k, e, l] (all_proved m) (allInI k numerals (allI e (impIs [below m, sub_ ve vc vy vk] th))) end
            val known = impE ih shorter
            val same = put_with facts [] sets (body z_ m, body z_ m, vz, z_)
            val at_z = App (Known (instance_of hz term_z same), Known known)
          in App (at_z, App (Known (A.arithmetic ("successor_axioms", 1) sum_term (E.term_of cm)), moved)) end)
        val th = third_name (fn names_ => E.numeral_induction (n, claim) (use_zero names_) (use_succ names_))
      in allIs [y, z, c] (impIs given_names th) end

    val e' = e                                        (* the variable e; below, e is also an equation *)
    val ht = assume (mem vt E.closed_terms)
    val from_names = List.map assume given_names
    val with_names = name_sets @ [A.member_set ht]
    fun unfolded q th = up_to ["bounded_all"] q th
    (* the same for a closed term t as the bound, and with both quantifiers *)
    val bounded_all_proved =
      let
        val h = all_proved vt
        val th = third_name (fn (hw, no_y, no_z) => obtain (allInE E.closed_terms_have_values ht) (fn (_, hv) =>
          let
            val (hn, e) = (andE1 hv, andE2 hv)                     (* PA |- t = n *)
            val n = A.element hn
            val cn = E.closed_numeral hn
            val for_n =
              let
                val (hk, hb, hs) = (assume (mem vk numerals), assume (below n), assume (sub_ ve vc vy vk))
                val ck = E.closed_numeral hk
                val some = obtain hb (fn (_, h) =>
                  let val (hl, e1) = (andE1 h, andE2 h) val cl = E.closed_numeral hl
                      val back = E.symmetric [ht, cn] (ht, cn) e
                  in exInI l (shows (equal (plus vk vl) vt)) hl (E.transitive [ck, cl, cn, ht] (E.plus_closed ck cl, cn, ht) e1 back) end)
                val th = impEs (allE ve (allInE (open_def_with [k, e', l] (assume h)) hk)) [some, hs]
              in close_def_with [k, e', l] (all_proved n) (allInI k numerals (allI e' (impIs [below n, sub_ ve vc vy vk] th))) end
            val known = impE (allInE (impEs (at_with name_sets [vy, vz, vc] open_bound) from_names) hn) for_n
            val sets = A.member_set hw :: A.member_set hn :: with_names
            val facts = [no_y, no_z, apart, absent] @ no_variables cn sets @ no_variables ht sets
            val same = put_with facts [] sets (body z_ n, body z_ n, vz, z_)
            val w_ = A.element hw
            fun context u = equal (plus x_ z_) u
            fun put_in u = put_with facts [] sets (context u, context (variable w_), w_, u)
            val rule = A.replacement hw (E.term_of ht) (E.term_of cn) (put_in vt) (put_in n)
            val h1 = equal (plus x_ z_) vt
            val inner = A.in_pa sets (body z_ vt) (Lam (h1, App (App (Known (instance_of hz term_z same), Known known),
                          App (App (Known rule, Known e), Hyp h1))))
          in unfolded (shows (bounded vt)) (A.generalised hy (A.generalised hz inner)) end))
      in allIs [y, z, c, t] (impIs (given_names @ [concl ht, h]) th) end
    (* one instance that PA refutes *)
    val bounded_all_refuted =
      let
        val hs_ = [mem vk numerals, mem vl numerals, shows (equal (plus vk vl) vt), sub_ ve vc vy vk, shows (oneg ve)]
        val [hk, hl, sum, s1, no] = List.map assume hs_
        val (ck, cl) = (E.closed_numeral hk, E.closed_numeral hl)
        val sets = hd (parts 3 (open_def s1)) :: List.map A.member_set [hk, hl] @ with_names
        val facts = [apart, absent] @ List.concat (List.map (fn h => no_variables h sets) [ck, cl, ht])
        val absent_e = impEs (at_with sets [vy, vz, vk, ve, vc] substitution_keeps_absence) [E.not_free_in (A.member_set hz) ck, s1, absent]
        val step1 = oimp (equal (plus vk z_) vt) ve
        val first_ = put_with facts [s1] sets (A.forall vz step1, A.forall vz (body z_ vt), vy, vk)
        val second = put_with (absent_e :: facts) [] sets (oimp (equal (plus vk vl) vt) ve, step1, vz, vl)
        val whole = A.forall vy (A.forall vz (body z_ vt))
        val th = A.in_pa sets (oneg whole) (Lam (whole, App (Known no, App (App (Known (instance_of hz (E.term_of cl) second),
                   App (Known (instance_of hy (E.term_of ck) first_), Hyp whole)), Known sum))))
      in allIs [y, z, c, t] (impIs (given_names @ [concl ht]) (allIs [k, l, e'] (impIs hs_ (unfolded (shows (oneg (bounded vt))) th)))) end
    (* PA decides the formula with a bounded quantifier, if it decides each instance at a numeral. *)
    val bounded_all_decided =
      let
        val h = sy "instancesDecided" [vy, vc]
        val goal = disj (shows (bounded vt)) (shows (oneg (bounded vt)))
        val open_goal = assume (neg goal)
        fun instance_ th = impEs (at [vy, vz, vc, vt] th) (from_names @ [ht])
        val each =
          let
            val (hk, hb, hs) = (assume (mem vk numerals), assume (below vt), assume (sub_ ve vc vy vk))
            val decided = impE (allE ve (allInE (open_def_with [k, e'] (assume h)) hk)) hs
            val no = shows (oneg ve)
            val refuted = obtain hb (fn (l', hl) => impEs (at [vk, Var l', ve] (instance_ bounded_all_refuted)) [hk, andE1 hl, andE2 hl, hs, assume no])
            val absurd = raa (shows ve) (notE open_goal (orI2 (shows (bounded vt)) refuted))
          in close_def_with [k, e', l] (all_proved vt) (allInI k numerals (allI e' (impIs [below vt, sub_ ve vc vy vk] (orE2 decided (assume (shows ve)) absurd)))) end
        val yes = impE (instance_ bounded_all_proved) each
        val th = raa_not goal (notE open_goal (orI1 (shows (oneg (bounded vt))) yes))
      in allIs [y, z, c, t] (impIs (given_names @ [concl ht, h]) th) end
  end
end;
