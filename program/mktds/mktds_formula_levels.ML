(* program/mktds/mktds_formula_levels.ML: the levels of the arithmetical hierarchy: bounded formulas, and for each n the formulas Sigma_n and Pi_n of Peano
   arithmetic, as classes of codes. Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_formula_levels.ML.dev.md. *)
use "mktds/mktds_two_sequences.ML";
use "mktds/mktds_extension_truth.ML";
structure MKTDSFormulaLevels =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure F = MKTDSArithmeticFormulas
    structure Fr = MKTDSFreshNames
    structure K = MKTDSArithmeticBounds
    structure N = MKTDSArithmeticModel
    structure R = MKTDSExtensionTruth
    structure T = MKTDSTruthClasses
    structure Two = MKTDSTwoSequences
    structure W = MKTDSTheoryTowers
    val [d, l, m, n, q, t] = List.map V ["d", "l", "m", "n", "q", "t"]
    val [vd, vl, vm, vn, vq, vt] = List.map Var [d, l, m, n, q, t]
    val (element, set_of, omega, next) = (A.element, A.member_set, W.omega, N.next)
    val (plain, plain_codes, terms) = (R.plain, R.plain_codes, A.terms)
    val out = A.out_of
    val (some_, forall) = (R.exists, A.forall)
    fun bounded_all (y, z, t, c) = sy F.bounded_all [y, z, t, c]
    fun is p e th = move p (sym e) th
  in
    (* ---- the definitions ---- *)
    val () = List.app define_term
      [("plain_terms", [], class x (conj (mem vx terms) (mem vx plain_codes))),
       ("bounds_for", ["y", "z"], class t (conjs [mem vt (sy "plain_terms" []), neg (eq vy vz), not_free vy vt, not_free vz vt]))]
    val plain_terms = sy "plain_terms" []
    fun bounds_for y z = sy "bounds_for" [y, z]
    val () = List.app define_form
      [("isBoundedClosed", ["r"], conjs
          [inr code_bot, all_in a plain_terms (all_in b plain_terms (inr (A.equal va vb))), all_in a vr (all_in b vr (inr (oimp va vb))),
           all_in y plain (all_in z plain (all_in t (bounds_for vy vz) (all_in c vr (inr (bounded_all (vy, vz, vt, vc))))))]),
       ("isSomeClosed", ["r", "l"], conj (all_in c vl (inr vc)) (all_in y plain (all_in c vr (inr (some_ vy vc))))),
       ("isAllClosed", ["r", "l"], conj (all_in c vl (inr vc)) (all_in y plain (all_in c vr (inr (forall vy vc)))))]
    val () = List.app define_term
      [("bounded_formulas", [], least "isBoundedClosed"),
       ("formulas_by_some", ["l"], class x (all r (imp (sy "isSomeClosed" [vr, vl]) (mem vx vr)))),
       ("formulas_by_all", ["l"], class x (all r (imp (sy "isAllClosed" [vr, vl]) (mem vx vr))))]
    val bounded = sy "bounded_formulas" []
    fun by_some l = sy "formulas_by_some" [l]
    fun by_all l = sy "formulas_by_all" [l]
    val levels = Two.two_sequences {some = "sigma_formulas", all = "pi_formulas", both = "formula_levels", parameter = NONE}
                   (fn _ => bounded, fn _ => bounded) (fn (_, _, x) => by_some x, fn (_, _, x) => by_all x) (is_set [] zero)
    fun sigma n = sy "sigma_formulas" [n]
    fun pi n = sy "pi_formulas" [n]
    val sigma_begins = #some_begins levels                      (* |- sigma_formulas(0) = bounded_formulas *)
    val pi_begins = #all_begins levels
    val sigma_goes_on = #some_goes_on levels                    (* |- all n in omega. sigma_formulas(n + 1) = formulas_by_some(pi_formulas(n)) *)
    val pi_goes_on = #all_goes_on levels

    (* ---- members ---- *)
    fun with_ (u, t) sets facts = A.into_class (u, t) (is_set sets u) (fn goal => by facts goal)
    fun plain_term ht hc = with_ (element ht, plain_terms) [set_of ht] [ht, hc]            (* from |- u in pa_terms and |- u in plain_codes *)
    fun plain_term_parts h = let val th = out h in (andE1 th, andE2 th) end
    fun bound (hy, hz, apart, ht, no_y, no_z) = with_ (element ht, bounds_for (element hy) (element hz)) [set_of ht] [ht, apart, no_y, no_z]
    fun bounded_clause i u hs = A.in_least (u, bounded) (is_set (List.map set_of hs) u) (fn (cs, lift) =>
      List.foldl (fn (h, c) => allInE c (case concl h of Node (_, _, [_, t]) => if t = bounded then lift h else h | _ => h)) (List.nth (cs, i)) hs)
    val bot_is_bounded = bounded_clause 0 code_bot []
    fun equation_is_bounded (ha, hb) = bounded_clause 1 (A.equal (element ha) (element hb)) [ha, hb]
    fun implication_is_bounded (ha, hb) = bounded_clause 2 (oimp (element ha) (element hb)) [ha, hb]
    fun bounded_all_is_bounded (hy, hz, ht, hc) = bounded_clause 3 (bounded_all (element hy, element hz, element ht, element hc)) [hy, hz, ht, hc]
    fun by_clause (closure, make) l i hs = let val u = (if i = 0 then hd else fn us => make (hd us) (List.last us)) (List.map element hs) in
      A.in_least (u, closure l) (is_set (List.map set_of hs) u) (fn (cs, lift) =>
        List.foldl (fn (h, c) => allInE c (case concl h of Node (_, _, [_, t]) => if t = closure l then lift h else h | _ => h)) (List.nth (cs, i)) hs) end
    fun from_some l h = by_clause (by_some, some_) l 0 [h]                                 (* |- c in formulas_by_some(l), from |- c in l *)
    fun some_more l (hy, h) = by_clause (by_some, some_) l 1 [hy, h]
    fun from_all l h = by_clause (by_all, forall) l 0 [h]
    fun all_more l (hy, h) = by_clause (by_all, forall) l 1 [hy, h]
    (* |- all c in the class. p(c); a fact about the class comes with p, as in K.least_induction *)
    fun bounded_induction p cases = K.least_induction ("isBoundedClosed", bounded) p cases
    fun some_induction l = K.least_induction_of (fn k => sy "isSomeClosed" [k, l], by_some l)
    fun all_induction l = K.least_induction_of (fn k => sy "isAllClosed" [k, l], by_all l)

    (* ---- codes of different forms ---- *)
    val symbols = ["code_exists", "code_neg", F.bounded_all, F.bounded_ex, "code_and", "code_or", "code_var",
                   "code_const", "code_app", "code_bind"] @ A.language
    exception Different of thm                                       (* |- Bot *)
    (* from |- s = t for two codes the equations of their parts that are variables; Different if there can be none. sets: |- isSet for the variables *)
    fun equal_parts sets e =
      let
        fun go e = case concl e of
            Node (_, _, [Node ("pair", _, _), Node ("pair", _, _)]) => let val (e1, e2) = pair_parts sets e in go e1 @ go e2 end
          | Node (_, _, [s, t]) =>
              if s = t then []
              else (case (s, t) of
                  (Var _, _) => [e] | (_, Var _) => [e]
                | (Node ("singleton", _, _), _) => raise Different (T.tags_differ e)
                | (_, Node ("singleton", _, _)) => raise Different (T.tags_differ e)
                | _ => raise Different (notE (MKTDSSideConditions.different s t) e))
          | _ => raise MKTDS "equal_parts"
      in go (impE (#2 (opened symbols (concl e))) e) end
    fun never sets s t = let val e = eq s t in notI e ((ignore (equal_parts sets (assume e)); raise MKTDS "never") handle Different th => th) end
    val () = List.app define_form
      [("isSomeFormula", ["c"], ex y (ex d (conjs [set vy, set vd, eq vc (some_ vy vd)]))),
       ("isAllFormula", ["c"], ex y (ex d (conjs [set vy, set vd, eq vc (forall vy vd)])))]
    fun some_formula c = sy "isSomeFormula" [c]
    fun all_formula c = sy "isAllFormula" [c]
    fun of_form (goal, make) (sy_, sd) = close_def_with [y, d] goal
          (give [sy_, sd, refl (make (set_name sy_) (set_name sd))] [set_name sy_, set_name sd]
            (ex y (ex d (conjs [set vy, set vd, eq (case goal of Node (_, _, [c]) => c | _ => vc) (make vy vd)]))))
    (* |- c is not of the form, from a proof of Bot from the equation; absurd gets |- isSet y, |- isSet d and |- c = make(y, d) *)
    fun not_of_form p absurd = notI p (obtain (open_def (assume p)) (fn (_, h) => obtain h (fn (_, h) => case parts 3 h of
          [s1, s2, e] => absurd (s1, s2, e) | _ => raise MKTDS "not_of_form")))
    fun clash sets p = not_of_form p (fn (s1, s2, e) => (ignore (equal_parts (s1 :: s2 :: sets) e); raise MKTDS "clash") handle Different th => th)
    val () = List.app define_term
      [("without_some", ["l"], class c (conj (mem vc vl) (neg (some_formula vc)))),
       ("without_all", ["l"], class c (conj (mem vc vl) (neg (all_formula vc))))]
    fun no_some l = sy "without_some" [l]
    fun no_all l = sy "without_all" [l]
    fun is_core (f, l) h no = with_ (element h, f l) [set_of h] [h, no]

    (* ---- inclusions ---- *)
    fun included s t f = close_def_with [c] (sub s t) (allInI c s (f (assume (mem vc s))))
    fun up s h = allInE (open_def s) h
    fun closure_goes_up (induct, from, more, closure) s =         (* |- s: l in l'; |- closure(l) in closure(l') *)
      let val (l, l') = case concl s of Node (_, _, [l, l']) => (l, l') | _ => raise MKTDS "closure_goes_up"
          val th = induct l (fn u => mem u (closure l')) [fn [(h, _)] => from l' (up s h) | _ => raise MKTDS "closure_goes_up",
                fn [(hy, _), (_, SOME h)] => more l' (hy, h) | _ => raise MKTDS "closure_goes_up"]
      in included (closure l) (closure l') (allInE th) end
    fun some_goes_up s = closure_goes_up (some_induction, from_some, some_more, by_some) s
    fun all_goes_up s = closure_goes_up (all_induction, from_all, all_more, by_all) s
    (* |- u in closure(l), for each u in closure(closure(l)): the closure of the same kind adds nothing *)
    fun absorbed (induct, more, closure) s =          (* s: |- k in closure(l); |- closure(k) in closure(l) *)
      let val (k, l) = case concl s of Node (_, _, [k, Node (_, _, [l])]) => (k, l) | _ => raise MKTDS "absorbed"
          val th = induct k (fn u => mem u (closure l)) [fn [(h, _)] => up s h | _ => raise MKTDS "absorbed",
                fn [(hy, _), (_, SOME h)] => more l (hy, h) | _ => raise MKTDS "absorbed"]
      in included (closure k) (closure l) (allInE th) end
    fun some_absorbed s = absorbed (some_induction, some_more, by_some) s
    fun all_absorbed s = absorbed (all_induction, all_more, by_all) s
    fun chain_sub s1 s2 = case (concl s1, concl s2) of (Node (_, _, [s, _]), Node (_, _, [_, t])) => included s t (fn h => up s2 (up s1 h))
      | _ => raise MKTDS "chain_sub"
    fun moved_sub (e1, e2) s = case concl s of           (* |- s' in t', from |- s in t, |- s' = s and |- t' = t *)
        Node (_, _, [_, t]) => move (sub (left_side e1)) (sym e2) (move (fn w => sub w t) (sym e1) s) | _ => raise MKTDS "moved_sub"
    val itself = fn t => included t t (fn h => h)

    (* ---- the formulas of the levels are formulas over the plain names ---- *)
    fun plain_variable hy = Fr.over_clause plain 0 (A.variable (element hy)) [hy]
    fun codes hs u = R.over hs u
    val bounded_are_plain =
      let
        val th = bounded_induction (fn u => mem u plain_codes)
          [fn _ => R.over [] code_bot,
           fn [(ha, _), (hb, _)] => R.over [#2 (plain_term_parts ha), #2 (plain_term_parts hb)] (A.equal (element ha) (element hb))
             | _ => raise MKTDS "bounded_are_plain",
           fn [(_, SOME ha), (_, SOME hb)] => R.over [ha, hb] (oimp (element ha) (element hb)) | _ => raise MKTDS "bounded_are_plain",
           fn [(hy, _), (hz, _), (ht, _), (_, SOME hc)] =>
                let val u = bounded_all (element hy, element hz, element ht, element hc)
                    val e = unfold [] u
                    val ht' = #2 (plain_term_parts (hd (parts 4 (out ht))))
                in move (fn w => mem w plain_codes) (sym e) (R.over [hy, hz, plain_variable hy, plain_variable hz, ht', hc] (definiens e)) end
             | _ => raise MKTDS "bounded_are_plain"]
      in included bounded plain_codes (allInE th) end
    fun closed_plain (induct, make) s =
      let val l = case concl s of Node (_, _, [l, _]) => l | _ => raise MKTDS "closed_plain"
      in induct l (fn u => mem u plain_codes) [fn [(h, _)] => up s h | _ => raise MKTDS "closed_plain",
           fn [(hy, _), (_, SOME h)] => let val u = make (element hy) (element h) in
                (case u of Node ("code_exists", _, _) => let val e = unfold [] u in move (fn w => mem w plain_codes) (sym e) (R.over [hy, h] (definiens e)) end
                 | _ => R.over [hy, h] u) end | _ => raise MKTDS "closed_plain"] end
    fun both_kinds p base step = allInI n omega (W.natural_induction (n, p vn) base step (assume (mem vn omega)))
    val levels_are_plain =                           (* all n in omega. sigma_formulas(n) and pi_formulas(n) are included in plain_codes *)
      let
        fun p n = conj (sub (sigma n) plain_codes) (sub (pi n) plain_codes)
        fun at_ e s = move (fn w => sub w plain_codes) (sym e) s
        fun step hn h =
          let val (hs, hp) = (andE1 h, andE2 h) val k = element hn
          in andI2 (at_ (allInE sigma_goes_on hn) (included (by_some (pi k)) plain_codes (allInE (closed_plain (some_induction, some_) hp))))
                   (at_ (allInE pi_goes_on hn) (included (by_all (sigma k)) plain_codes (allInE (closed_plain (all_induction, forall) hs)))) end
      in both_kinds p (andI2 (at_ sigma_begins bounded_are_plain) (at_ pi_begins bounded_are_plain)) step end

    (* ---- Sigma_n and Pi_n are included in Sigma_(n + 1) and Pi_(n + 1) ---- *)
    val levels_grow =
      let
        fun p n = conj (sub (sigma n) (sigma (next n))) (sub (pi n) (pi (next n)))
        val z0 = W.zero_natural
        fun first (goes, begins, begins', closure, from) =
          moved_sub (begins, trans (allInE goes z0) (cong closure begins')) (included bounded (closure bounded) (from bounded))
        fun step hn h =
          let val hn' = W.next_natural hn
          in andI2 (moved_sub (allInE sigma_goes_on hn, allInE sigma_goes_on hn') (some_goes_up (andE2 h)))
                   (moved_sub (allInE pi_goes_on hn, allInE pi_goes_on hn') (all_goes_up (andE1 h))) end
      in both_kinds p (andI2 (first (sigma_goes_on, sigma_begins, pi_begins, by_some, from_some))
                             (first (pi_goes_on, pi_begins, sigma_begins, by_all, from_all))) step end
    val levels_alternate =                 (* all n in omega. sigma_formulas(n) in pi_formulas(n + 1), and pi_formulas(n) in sigma_formulas(n + 1) *)
      let val hn = assume (mem vn omega)
      in allInI n omega (andI2 (moved_sub (refl (sigma vn), allInE pi_goes_on hn) (included (sigma vn) (by_all (sigma vn)) (from_all (sigma vn))))
           (moved_sub (refl (pi vn), allInE sigma_goes_on hn) (included (pi vn) (by_some (pi vn)) (from_some (pi vn))))) end

    (* ---- the formulas that begin with "for some", or with "for all" ----
       [WHY] A formula "for some y, d" of Pi_n is a formula of a lower level, and then d is one too. So a block of quantifiers of one kind can be taken
       off a formula until another symbol comes, and what is left is a formula of the other kind. *)
    val bounded_begin_without_some =
      let
        fun negated c = all y (all d (imps [set vy, set vd] (neg (eq c (forall vy (oneg vd))))))
        fun p c = conj (neg (some_formula c)) (negated c)
        fun no_negated sets c = let val (s1, s2) = (set_ vy, set_ vd)
                                  in allIs [y, d] (impIs [set vy, set vd] (never (s1 :: s2 :: sets) c (forall vy (oneg vd)))) end
        fun simple sets c = andI2 (clash sets (some_formula c)) (no_negated sets c)
        val bot_case = simple [] code_bot
        fun wrong _ = raise MKTDS "bounded_begin_without_some"
        fun implication (ha, pa) hb =
          let val (a, b) = (element ha, element hb) val sets = [set_of ha, set_of hb] val c = oimp a b
              val no = not_of_form (some_formula c) (fn (s1, s2, e) =>
                    let val e' = up_to ["code_exists", "code_neg"] (eq c (oimp (forall (set_name s1) (oimp (set_name s2) code_bot)) code_bot)) e
                        val sets = s1 :: s2 :: sets
                        val e1 = andE1 (impE (at_with (List.map (is_set sets) [a, b, forall (set_name s1) (oimp (set_name s2) code_bot), code_bot])
                              [a, b, forall (set_name s1) (oimp (set_name s2) code_bot), code_bot] T.implication_injective) e')
                    in notE (impEs (alls [set_name s1, set_name s2] (andE2 pa)) [s1, s2])
                         (up_to ["code_neg"] (eq a (forall (set_name s1) (oneg (set_name s2)))) e1) end)
          in andI2 no (no_negated sets c) end
        val th = bounded_induction p
          [fn _ => bot_case, fn [(ha, _), (hb, _)] => simple [set_of ha, set_of hb] (A.equal (element ha) (element hb)) | _ => wrong (),
           fn [(ha, SOME pa), (hb, _)] => implication (ha, pa) hb | _ => wrong (),
           fn [(hy, _), (hz, _), (ht, _), (hc, _)] =>
              simple (List.map set_of [hy, hz, ht, hc]) (bounded_all (element hy, element hz, element ht, element hc)) | _ => wrong ()]
        val h = assume (mem vc bounded)
      in allInI c bounded (andE1 (allInE th h)) end
    val bounded_from_without_all =          (* each bounded formula comes by "for all" from bounded formulas that do not begin with it *)
      let
        val l = no_all bounded
        fun core h sets = from_all l (is_core (no_all, bounded) h (clash sets (all_formula (element h))))
        fun wrong _ = raise MKTDS "bounded_from_without_all"
        val th = bounded_induction (fn u => mem u (by_all l))
          [fn _ => core bot_is_bounded [], fn [(ha, _), (hb, _)] => core (equation_is_bounded (ha, hb)) [set_of ha, set_of hb] | _ => wrong (),
           fn [(ha, _), (hb, _)] => core (implication_is_bounded (ha, hb)) [set_of ha, set_of hb] | _ => wrong (),
           fn [(hy, _), (hz, _), (ht, _), (hc, _)] =>
             let val ht' = hd (parts 4 (out ht))
                 fun variable_ h = (A.variable_term (#1 (R.plain_name h)), plain_variable h)
                 val ((t1, p1), (t2, p2)) = (variable_ hy, variable_ hz)
                 val sum = plain_term (A.plus_term t1 t2) (R.over [p1, p2] (A.plus (element t1) (element t2)))
                 val body = implication_is_bounded (equation_is_bounded (sum, ht'), hc)
                 val th = all_more l (hy, all_more l (hz, core body (List.map set_of [hy, hz, ht, hc])))
                 val u = bounded_all (element hy, element hz, element ht, element hc)
             in move (fn w => mem w (by_all l)) (sym (unfold [] u)) th end | _ => wrong ()]
      in included bounded (by_all l) (allInE th) end
    fun core_goes_up name s = case concl s of        (* |- l in l'; |- without(l) in without(l') *)
        Node (_, _, [l, l']) => included (sy name [l]) (sy name [l'])
          (fn h => let val th = out h in with_ (vc, sy name [l']) [set_of h] [up s (andE1 th), andE2 th] end)
      | _ => raise MKTDS "core_goes_up"
    (* own, other: Sigma and Pi, or Pi and Sigma. For each n both levels n are included in closure(without(other(n))) *)
    fun without_first (name, form, closure, other_closure, other_make, own_goes, other_goes, goes_up, absorbed, from, other_induction, own, other, begins,
                       grows) base =
      let
        fun goal n = closure (sy name [other n])
        fun p n = conj (sub (own n) (goal n)) (sub (other n) (goal n))
        val (own_begins, other_begins) = begins
        val base' = move (fn w => sub bounded (closure (sy name [w]))) (sym other_begins) base
        val start = andI2 (move (fn w => sub w (goal zero)) (sym own_begins) base') (move (fn w => sub w (goal zero)) (sym other_begins) base')
        fun step hn h =
          let
            val k = element hn
            val (h1, h2) = (andE1 h, andE2 h)
            val more = goes_up (core_goes_up name (grows (allInE levels_grow hn)))      (* goal(n) in goal(n + 1) *)
            val e_own = allInE own_goes hn
            val e_other = allInE other_goes hn
            val part1 = move (fn w => sub w (goal (next k))) (sym e_own) (absorbed (chain_sub h2 more))
            val l = sy name [other (next k)]
            val inner = own k                       (* other(n + 1) is the other closure of own(n) *)
            val all_ = chain_sub h1 more
            val th = other_induction inner (fn u => mem u (closure l))
              [fn [(h, _)] => up all_ h | _ => raise MKTDS "without_first",
               fn [(hy, _), (hc, _)] =>
                 let val u = other_make (element hy) (element hc)
                     val hu = (if name = "without_some" then all_more else some_more) inner (hy, hc)
                     val hu' = move (mem u) (sym e_other) hu
                 in from l (is_core (fn l => sy name [l], other (next k)) hu' (clash [set_of hy, set_of hc] (form u))) end | _ => raise MKTDS "without_first"]
            val part2 = move (fn w => sub w (goal (next k))) (sym e_other) (included (other_closure inner) (closure l) (allInE th))
          in andI2 part1 part2 end
      in both_kinds p start step end
    val sigma_without_some = without_first ("without_some", some_formula, by_some, by_all, forall, sigma_goes_on, pi_goes_on, some_goes_up, some_absorbed,
          from_some, all_induction, sigma, pi, (sigma_begins, pi_begins), andE2)
      (included bounded (by_some (no_some bounded)) (fn h => from_some (no_some bounded) (is_core (no_some, bounded) h (allInE bounded_begin_without_some h))))
    val pi_without_all = without_first ("without_all", all_formula, by_all, by_some, some_, pi_goes_on, sigma_goes_on, all_goes_up, all_absorbed,
          from_all, some_induction, pi, sigma, (pi_begins, sigma_begins), andE1) bounded_from_without_all

    fun equal_classes s1 s2 = case concl s1 of
        Node (_, _, [s, t]) => same_class s t (up s1) (up s2) | _ => raise MKTDS "equal_classes"
    (* all n in omega. sigma_formulas(n + 1) = formulas_by_some(without_some(pi_formulas(n))), and the same for Pi *)
    val sigma_by_blocks =
      let val hn = assume (mem vn omega) val l = no_some (pi vn)
          val s = some_absorbed (andE2 (allInE sigma_without_some hn))
          val s' = some_goes_up (included l (pi vn) (fn h => andE1 (out h)))
      in allInI n omega (trans (allInE sigma_goes_on hn) (equal_classes s s')) end
    val pi_by_blocks =
      let val hn = assume (mem vn omega) val l = no_all (sigma vn)
          val s = all_absorbed (andE2 (allInE pi_without_all hn))
          val s' = all_goes_up (included l (sigma vn) (fn h => andE1 (out h)))
      in allInI n omega (trans (allInE pi_goes_on hn) (equal_classes s s')) end
    (* |- all c in the level n + 1. p(c), for |- n in omega. on_core gets |- c in the other level n and |- c does not begin with the quantifier;
       on_more gets |- y in plain_names, |- d in the level n + 1 and |- p(d) *)
    fun blocks_induction (theorem, induct, level) hn p on_core on_more =
      let
        val e = allInE theorem hn
        val l = case concl e of Node (_, _, [_, Node (_, _, [l])]) => l | _ => raise MKTDS "blocks_induction"
        val th = induct l p [fn [(h, _)] => let val th = out h in on_core (andE1 th) (andE2 th) end | _ => raise MKTDS "blocks_induction",
              fn [(hy, _), (hd_, SOME ph)] => on_more hy (move (mem (element hd_)) (sym e) hd_) ph | _ => raise MKTDS "blocks_induction"]
        val (x', _) = case concl th of Node (_, [x], [_, q]) => (x, q) | _ => raise MKTDS "blocks_induction"
        val whole = level (next (element hn))
        val h = assume (mem (Var x') whole)
      in allInI x' whole (allInE th (move (mem (Var x')) e h)) end
    fun sigma_induction hn p on_core on_more = blocks_induction (sigma_by_blocks, some_induction, sigma) hn p on_core on_more
    fun pi_induction hn p on_core on_more = blocks_induction (pi_by_blocks, all_induction, pi) hn p on_core on_more

    (* ---- given formulas ----
       hs: theorems for the parts that are not opened: |- y in plain_names, |- t in plain_terms, |- c in bounded_formulas, |- not y = z, |- NotFreeIn(y, t).
       [WHY] A theorem without hypotheses is kept: the same parts come again and again in a large formula. *)
    val kept = ref [] : (expr * thm) list ref
    fun found hs p = List.find (fn h => concl h = p) hs
    fun once hs p prove = case found hs p of
        SOME h => h
      | NONE => (case List.find (fn (q, _) => q = p) (!kept) of
          SOME (_, th) => th
        | NONE => let val th = prove () in (if null (hyps th) then kept := (p, th) :: !kept else (); th) end)
    fun plain_name_of hs y = case found hs (mem y plain) of SOME h => h | NONE => R.is_plain y
    fun names_apart hs (y, z) = case (found hs (neg (eq y z)), found hs (neg (eq z y))) of
        (SOME h, _) => h | (_, SOME h) => notI (eq y z) (notE h (sym (assume (eq y z)))) | _ => F.apart y z
    fun by_its_definition p u prove = let val e = R.definition u in move p (sym e) (prove (definiens e)) end
    fun plain_term_of hs t = once hs (mem t plain_terms) (fn () =>
      let
        fun two make (a, b) =
          let val ((ta, pa), (tb, pb)) = (plain_term_parts (plain_term_of hs a), plain_term_parts (plain_term_of hs b))
          in plain_term (make ta tb) (R.over [pa, pb] t) end
      in case t of
          Node ("code_var", _, [y]) => let val hy = plain_name_of hs y in plain_term (A.variable_term (#1 (R.plain_name hy))) (plain_variable hy) end
        | Node ("pa_zero", _, _) => plain_term A.zero_term (R.over [] t)
        | Node ("pa_succ", _, [a]) => let val (ta, pa) = plain_term_parts (plain_term_of hs a) in plain_term (A.succ_term ta) (R.over [pa] t) end
        | Node ("pa_plus", _, [a, b]) => two A.plus_term (a, b)
        | Node ("pa_times", _, [a, b]) => two A.times_term (a, b)
        | Node _ => by_its_definition (fn w => mem w plain_terms) t (plain_term_of hs)
        | _ => raise MKTDS "plain_term_of" end)
    fun absent_from hs z t = once hs (not_free z t) (fn () =>
      let val sets = List.mapPartial (fn h => case concl h of Node ("In", _, _) => SOME (set_of h) | _ => NONE) hs
      in case t of
          Node ("code_var", _, [y]) => MKTDSArithmeticEquations.given sets (#not_free (MKTDSSideConditions.prover [names_apart hs (z, y)]) z t)
        | Node (f, _, us) => (case SOME (#2 (F.lemma f)) handle MKTDS _ => NONE of
              SOME th => impEs (at_with (List.map (is_set sets) (z :: us)) (z :: us) th) (List.map (absent_from hs z) us)
            | NONE => by_its_definition (not_free z) t (absent_from hs z))
        | _ => raise MKTDS "absent_from" end)
    (* |- u in bounded_formulas: a symbol other than those of the clauses is opened *)
    fun bounded_of hs u = once hs (mem u bounded) (fn () => case u of
        Node ("code_bot", _, _) => bot_is_bounded
      | Node ("pa_eq", _, [a, b]) => equation_is_bounded (plain_term_of hs a, plain_term_of hs b)
      | Node ("code_imp", _, [a, b]) => implication_is_bounded (bounded_of hs a, bounded_of hs b)
      | Node ("bounded_all", _, [y, z, t, c]) =>
          let val (hy, hz) = (plain_name_of hs y, plain_name_of hs z)
              val ht = bound (hy, hz, names_apart hs (y, z), plain_term_of hs t, absent_from hs y t, absent_from hs z t)
          in bounded_all_is_bounded (hy, hz, ht, bounded_of hs c) end
      | Node ("code_forall", _, _) => raise MKTDS "bounded_of: a quantifier without a bound"
      | Node _ => by_its_definition (fn w => mem w bounded) u (bounded_of hs)
      | _ => raise MKTDS "bounded_of")
    (* |- u in sigma_formulas(1): quantifiers "for some" before a bounded formula *)
    fun sigma_one_of hs u =
      let
        val l = pi zero
        val e = allInE sigma_goes_on W.zero_natural
        fun bounded_part u = from_some l (move (mem u) (sym pi_begins) (bounded_of hs u))
        fun go u = case found hs (mem u (sigma (next zero))) of
            SOME h => move (mem u) e h
          | NONE => (case u of
              Node ("code_exists", _, [y, c]) => some_more l (plain_name_of hs y, go c)
            | Node (f, _, _) =>
                if member f [F.bounded_all, F.bounded_ex, "code_imp", "code_neg", "code_and", "code_or", "code_bot", "pa_eq"] then bounded_part u
                else by_its_definition (fn w => mem w (by_some l)) u go
            | _ => bounded_part u)
      in move (mem u) (sym e) (go u) end
  end
end;
