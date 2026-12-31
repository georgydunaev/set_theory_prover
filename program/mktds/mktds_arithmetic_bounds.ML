(* program/mktds/mktds_arithmetic_bounds.ML: PA decides a formula with a bounded quantifier, if it decides the instances. Untrusted: every
   theorem is a value of MKTDSPedestal.thm. Choices: mktds_selector_proofs.ML.dev.md.

   "For all y up to t, c" is coded as "for all y, for all z, y + z = t --> c", where z is not free in c: bounded_all(y, z, t, c). In the
   same way strictly_bounded_all(y, z, t, c) with y + S(z) = t is "for all y below t, c". *)
use "mktds/mktds_arithmetic_equations.ML";
use "mktds/mktds_metalemma_verifier.ML";
structure MKTDSArithmeticBounds =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure S = MKTDSSelectorProofs
    structure V = MKTDSMetalemmaVerifier
    val [e, k, l, n, t, w] = List.map V ["e", "k", "l", "n", "t", "w"]
    val [ve, vk, vl, vn, vt, vw] = List.map Var [e, k, l, n, t, w]
    val sub_ = A.substitution
    val variable = A.variable
    val (succ, plus, equal, shows) = (A.succ, A.plus, A.equal, E.shows)
    val numerals = A.numerals
    val names = A.names
  in
    (* ---- substitution in codes ---- *)
    (* |- all x in the least class. p(x), where closed(k) is the formula "k is closed under the clauses". cases: for
       each clause, from the facts about its variables; a fact about the least class comes with p *)
    fun least_induction_of (closed, least) p cases =
      let
        val (x, x') = (fresh (), c)
        val body = conj (mem (Var x) least) (p (Var x))
        val whole = class x body
        val goal = closed whole
        val ys = body_variables goal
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
        val closed_ = close_def_with ys goal (andIs (List.map (fn (i, g) => walk (i - 1) g []) (numbered (conjuncts (definiens (unfold ys goal))))))
        val h = assume (mem (Var x') least)
      in allInI x' least (andE2 (impE (class_elim x body (Var x')) (A.least_in h closed_))) end
    fun least_induction (closed_name, least) = least_induction_of (fn k => sy closed_name [k], least)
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
    fun above_t s = A.forall vy (A.forall vz (oimp (equal (plus (variable vy) s) vt) vc))
    val () = List.app define_term
      [("bounded_all", ["y", "z", "t", "c"], above_t (variable vz)), ("strictly_bounded_all", ["y", "z", "t", "c"], above_t (succ (variable vz)))]
    fun bounded t = sy "bounded_all" [vy, vz, t, vc]
    fun strictly_bounded t = sy "strictly_bounded_all" [vy, vz, t, vc]
    val quantifiers = ["bounded_all", "strictly_bounded_all"]
    val () = constructors := !constructors @ quantifiers
    (* the instances of c at the numerals k that are not greater than t *)
    fun below t = ex_in l numerals (shows (equal (plus vk vl) t))
    fun rest_of k t (hl, e1) = exInI l (shows (equal (plus k vl) t)) hl e1
    fun instances_proved t = all_in k numerals (all e (imps [below t, sub_ ve vc vy vk] (shows ve)))
    val () = define_form ("instancesProved", ["y", "t", "c"], instances_proved vt)
    val () = define_form ("instancesDecided", ["y", "c"],
      all_in k numerals (all e (imp (sub_ ve vc vy vk) (disj (shows ve) (shows (oneg ve))))))
    fun all_proved t = sy "instancesProved" [vy, t, vc]

    (* what each theorem on a bounded quantifier assumes of y, z and c *)
    val () = define_form ("isAuxiliary", ["z", "y", "c"], conjs [mem vy names, mem vz names, neg (eq vy vz), mem vc V.codes, not_free vz vc])
    fun auxiliary z y c = sy "isAuxiliary" [z, y, c]
    fun auxiliary_parts h = parts 5 (open_def h)
    val given_ = assume (auxiliary vz vy vc)
    val [hy, hz, apart, hc, absent] = auxiliary_parts given_
    val (y_, z_) = (variable vy, variable vz)
    val (term_y, term_z) = (A.variable_term hy, A.variable_term hz)
    val name_sets = List.map A.member_set [hy, hz, hc]
    fun body u t = oimp (equal (plus y_ u) t) vc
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
    (* |- isSubstitution(e, c, y, t) *)
    fun put_with facts subs sets (e, c, y, t) =
      let fun open_ u = let val (q, _, _) = opened quantifiers (eq u u) in case q of Node (_, _, [v, _]) => v | _ => raise MKTDS "put_with" end
      in E.given sets (up_to quantifiers (sub_ e c y t) (A.substituted_with (facts, subs) sets (open_ e) (open_ c) y t)) end
    fun instance_of hy ht hs = A.proved (A.instantiation_member hy ht hs)

    (* ---- derivations in PA with the variables y and z ----
       w is a third name, and cs are theorems |- u in closed_terms, for the terms that are not opened *)
    fun tools (hw, no_y, no_z) cs =
      let
        val w_ = variable (A.element hw)
        val sets = A.member_set hw :: name_sets @ List.map A.member_set cs
        val facts = [no_y, no_z, apart, absent] @ List.concat (List.map (fn h => no_variables h sets) cs)
        fun put_in q = put_with facts [] sets q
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
        fun axiom_of name i (s, t) = Known (A.arithmetic (name, i) (term s) (term t))
        val (sum_axiom, succ_axiom) = (axiom_of "addition_axioms", axiom_of "successor_axioms")
        (* |- PA proves context(x) --> context(t) under "for all x": the instance at t, for a context that is not an unknown code *)
        fun instance_ hx context t =
          let val x = A.element hx in Known (instance_of hx (term t) (put_in (context t, context (variable x), x, t))) end
        (* |- PA proves "for all x, context(x)", by induction: at0 proves context(0), and next context(S x) from context(x) *)
        fun by_induction hx context at0 next =
          let
            val x = A.element hx
            val x_ = variable x
            val q = context x_
            val (h0, h1) = (put_in (context A.pa_zero, q, x, A.pa_zero), put_in (context (succ x_), q, x, succ x_))
            val step = prove (oimp q (context (succ x_))) (Lam (q, next (Hyp q)))
          in prove (A.forall x q) (App (App (Known (A.induction_axiom hx h0 h1), at0), Known (A.generalised hx step))) end
      in {sets = sets, facts = facts, put_in = put_in, prove = prove, rewrite = rewrite, reflexive = reflexive, symmetric = symmetric,
          sum_axiom = sum_axiom, succ_axiom = succ_axiom, instance_ = instance_, by_induction = by_induction} end

    (* ---- the instances of c ----
       |- instancesProved(y, s, c) from th: |- instancesProved(y, t, c); grow k makes |- k <= t from |- k <= s *)
    fun fewer_instances grow s th =
      let
        val (hk, small, put_) = (assume (mem vk numerals), assume (below s), assume (sub_ ve vc vy vk))
        val each = impEs (allE ve (allInE (open_def_with [k, e, l] th) hk)) [members (small, grow (E.closed_numeral hk)), put_]
      in close_def_with [k, e, l] (all_proved s) (allInI k numerals (allI e (impIs [below s, concl put_] each))) end
    (* n = S(m): what is proved up to S(m) is proved up to m *)
    fun up_to_smaller hm th =
      let val cm = E.closed_numeral hm
      in fewer_instances (fn ck => fn (hl, e1) =>
           let val cl = E.closed_numeral hl
           in rest_of vk (succ (A.element hm)) (E.succ_numeral hl, E.through [ck, cl, cm] (E.plus_closed ck (E.succ_closed cl), E.plus_closed ck cl, cm)
                succ E.succ_closed (A.arithmetic ("addition_axioms", 1) (E.term_of ck) (E.term_of cl)) e1) end) (A.element hm) th end
    (* If PA proves c(n) for a numeral n, it proves n = y --> c. *)
    fun at_last hn th =
      let val cn = E.closed_numeral hn val n = A.element hn
      in obtain (allInE (allInE (at_with name_sets [vy] closed_terms_can_be_put) cn) hc) (fn (e', s1) =>
           let
             val last = rest_of n n (E.zero_numeral, A.arithmetic ("addition_axioms", 0) (E.term_of cn) A.zero_term)
             val at_n = impEs (allE (Var e') (allInE (open_def_with [k, e, l] th) hn)) [last, s1]
             val sets = hd (parts 3 (open_def s1)) :: A.member_set hn :: name_sets
             val q = equal n y_
           in E.given sets (A.in_pa sets (oimp q vc) (Lam (q, App (App (Known (A.replacement hy (E.term_of cn) term_y s1 itself), Hyp q), Known at_n)))) end) end

    (* If PA proves c(k) for each numeral k up to the numeral n, it proves "for all z, y + z = n --> c". By induction on n; in PA by
       the cases z = 0, where y = n, and z = S(z), where S(y + z) = n. *)
    val open_bound =
      let
        fun claim n = imp (all_proved n) (shows (A.forall vz (body z_ n)))
        (* step_case: a derivation of c from S(y + z) = n *)
        fun cases names_ parts_ hn step_case =
          let
            val n = A.element hn
            val t as {rewrite, sum_axiom, by_induction, ...} = tools names_ (E.closed_numeral hn :: parts_)
            val all_ = assume (all_proved n)
            fun sum u = equal (plus y_ u) n
            val at_zero = Lam (sum A.pa_zero, App (Known (at_last hn all_),
              rewrite (plus y_ A.pa_zero, n) (fn u => equal u y_) (Hyp (sum A.pa_zero)) (sum_axiom 0 (y_, A.pa_zero))))
            val at_next = Lam (sum (succ z_), step_case t (rewrite (plus y_ (succ z_), succ (plus y_ z_)) (fn u => equal u n) (sum_axiom 1 (y_, z_)) (Hyp (sum (succ z_)))))
          in impI (concl all_) (by_induction hz (fn u => body u n) at_zero (fn _ => at_next)) end
        fun use_zero names_ = cases names_ [] E.zero_numeral (fn {succ_axiom, ...} => fn moved =>
          App (Classical vc, Lam (oneg vc, App (succ_axiom 0 (plus y_ z_, A.pa_zero), moved))))
        fun use_succ names_ (hm, ih) = cases names_ [E.closed_numeral hm] (E.succ_numeral hm) (fn {succ_axiom, instance_, ...} => fn moved =>
          let
            val m = A.element hm
            val known = impE ih (up_to_smaller hm (assume (all_proved (succ m))))
          in App (App (instance_ hz (fn u => body u m) z_, Known known), App (succ_axiom 1 (plus y_ z_, m), moved)) end)
        val th = third_name (fn names_ => E.numeral_induction (n, claim) (use_zero names_) (use_succ names_))
      in allIs [y, z, c] (impI (concl given_) th) end

    val e' = e                                        (* the variable e; below, e is also an equation *)
    val ht = assume (mem vt E.closed_terms)
    val with_names = name_sets @ [A.member_set ht]
    fun unfolded q th = up_to quantifiers q th
    (* the same for a closed term t as the bound, and with both quantifiers: PA proves t = n for a numeral n *)
    val bounded_all_proved =
      let
        val all_ = assume (all_proved vt)
        val th = third_name (fn names_ => members (allInE E.closed_terms_have_values ht, fn (hn, e) =>
          let
            val n = A.element hn
            val cn = E.closed_numeral hn
            val back = E.symmetric [ht, cn] (ht, cn) e
            val for_n = fewer_instances (fn ck => fn (hl, e1) => let val cl = E.closed_numeral hl
              in rest_of vk vt (hl, E.transitive [ck, cl, cn, ht] (E.plus_closed ck cl, cn, ht) e1 back) end) n all_
            val known = impE (allInE (impE (at_with name_sets [vy, vz, vc] open_bound) given_) hn) for_n
            val {prove, rewrite, instance_, ...} = tools names_ [ht, cn]
            val sum = equal (plus y_ z_) vt
            val inner = prove (body z_ vt) (Lam (sum, App (App (instance_ hz (fn u => body u n) z_, Known known),
                          rewrite (vt, n) (fn u => equal (plus y_ z_) u) (Known e) (Hyp sum))))
          in unfolded (shows (bounded vt)) (A.generalised hy (A.generalised hz inner)) end))
      in allIs [y, z, c, t] (impIs [concl given_, concl ht, concl all_] th) end
    (* "For all y below n, c": no number is below 0, and y + S(z) = S(m) is y + z = m. *)
    fun all_below names_ cs n use =
      let
        val {prove, rewrite, sum_axiom, succ_axiom, ...} = tools names_ cs
        val sum = equal (plus y_ (succ z_)) n
        val moved = rewrite (plus y_ (succ z_), succ (plus y_ z_)) (fn u => equal u n) (sum_axiom 1 (y_, z_)) (Hyp sum)
      in unfolded (shows (strictly_bounded n)) (A.generalised hy (A.generalised hz (prove (oimp sum vc) (Lam (sum, use succ_axiom moved))))) end
    val nothing_below_zero = allIs [y, z, c] (impI (concl given_) (third_name (fn names_ => all_below names_ [] A.pa_zero (fn succ_axiom => fn moved =>
      App (Classical vc, Lam (oneg vc, App (succ_axiom 0 (plus y_ z_, A.pa_zero), moved)))))))
    val all_below_next =
      let
        val hn = assume (mem vn numerals)
        val all_ = assume (all_proved vn)
        val known = impE (allInE (impE (at_with name_sets [vy, vz, vc] open_bound) given_) hn) all_
        val th = third_name (fn names_ =>
          let val cn = E.closed_numeral hn val {instance_, ...} = tools names_ [cn]
          in all_below names_ [cn] (succ vn) (fn succ_axiom => fn moved =>
               App (App (instance_ hz (fn u => body u vn) z_, Known known), App (succ_axiom 1 (plus y_ z_, vn), moved))) end)
      in allIs [y, z, c] (impI (concl given_) (allInI n numerals (impI (concl all_) th))) end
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
      in allIs [y, z, c, t] (impIs [concl given_, concl ht] (allIs [k, l, e'] (impIs hs_ (unfolded (shows (oneg (bounded vt))) th)))) end
    (* PA decides the formula with a bounded quantifier, if it decides each instance at a numeral: a refuted instance refutes it. *)
    val bounded_all_decided =
      let
        val h = sy "instancesDecided" [vy, vc]
        val goal = disj (shows (bounded vt)) (shows (oneg (bounded vt)))
        val open_goal = assume (neg goal)
        fun instance_ th = impEs (at [vy, vz, vc, vt] th) [given_, ht]
        val each =
          let
            val (hk, hb, hs) = (assume (mem vk numerals), assume (below vt), assume (sub_ ve vc vy vk))
            val decided = impE (allE ve (allInE (open_def_with [k, e'] (assume h)) hk)) hs
            val no = shows (oneg ve)
            val refuted = members (hb, fn (hl, e1) => impEs (at [vk, A.element hl, ve] (instance_ bounded_all_refuted)) [hk, hl, e1, hs, assume no])
            val absurd = raa (shows ve) (notE open_goal (orI2 (shows (bounded vt)) refuted))
          in close_def_with [k, e', l] (all_proved vt) (allInI k numerals (allI e' (impIs [below vt, sub_ ve vc vy vk] (orE2 decided (assume (shows ve)) absurd)))) end
        val yes = impE (instance_ bounded_all_proved) each
        val th = raa_not goal (notE open_goal (orI1 (shows (oneg (bounded vt))) yes))
      in allIs [y, z, c, t] (impIs [concl given_, concl ht, h] th) end
  end
end;
