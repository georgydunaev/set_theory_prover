(* program/mktds/mktds_diagonal_lemma.ML: fixed points of formulas of PA. Untrusted: every theorem is a
   value of MKTDSPedestal.thm. Choices: mktds_selector_proofs.ML.dev.md.

   For a code c with the variable x_, a diagonal pair of c is (g, r), where r is a quotation of c and g is c with r put for x_. The formula
   searched(q) says of x_: the least number w of a diagonal pair of the code with the number x_ has the property q. With c = searched(q) --> a,
   the first part g of the least diagonal pair of c is a fixed point: PA proves g <-> (q(w) --> a), where w is the number of the pair (g, r). *)
use "mktds/mktds_diagonal_predicate.ML";
structure MKTDSDiagonalLemma =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSJudgements
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure L = MKTDSArithmeticLaws
    structure K = MKTDSArithmeticBounds
    structure N = MKTDSArithmeticSets
    structure M = MKTDSArithmeticNumbers
    structure O = MKTDSTreeOrder
    structure S = MKTDSArithmeticSearch
    structure U = MKTDSSubstitutionValues
    structure V' = MKTDSMetalemmaVerifier
    structure F = MKTDSArithmeticFormulas
    structure T = MKTDSArithmeticTruth
    structure W = MKTDSArithmeticValues
    structure C = MKTDSTreeCodes
    structure D = MKTDSTrueNumbers
    structure P = MKTDSCertificates
    structure P1 = MKTDSDiagonalFormula
    structure P2 = MKTDSDiagonalCopy
    structure R1 = MKTDSDiagonalPredicate
    structure R2 = MKTDSDiagonalCopyPredicate
    val (numerals, shows, trees, has, codes) = (A.numerals, E.shows, M.trees, M.has, V'.codes)
    val (element, closed) = (A.element, E.closed_numeral)
    val sub_ = A.substitution
    fun move f e th = let val z = fresh () in impE (replace z (f (Var z)) e) th end
    fun members (th, k) = obtain th (fn (_, h) => k (andE1 h, andE2 h))
    fun not_free x c = sy "NotFreeIn" [x, c]
    val [e_, k, l, n_] = List.map V ["e", "k", "l", "n"]
    val [vk, vl, vn_] = List.map Var [k, l, n_]
    fun result_of' h = case h of Node (_, _, [e, _, _, _]) => e | _ => raise MKTDS "result_of"
    val result_of = result_of' o concl
    fun result_set h = hd (parts 3 (open_def h))
    val (x_, z_, w_, t_) = (P.x_, P.z_, P.w_, P.t_)
    val name = F.name_of
    val names_ = List.map name [w_, z_, t_]
    (* the variables of the theorems of MKTDSDiagonalPredicate: c' is a tree with the number i, and k' a numeral *)
    val [c', i, k'] = List.map V ["c'", "i", "k'"]
    val [vc', vi, vk'] = List.map Var [c', i, k']
    val h_name = assume (has vc' vi)
    val (hc', hi) = M.numbered h_name
    val hk = assume (mem vk' numerals)
    val fact = R1.fact                                    (* k' is the number of a diagonal pair of c' *)
    val least_number = MKTDSCertificateLaws.least_number
    val consistent = MKTDSArithmeticModel.arithmetic_is_consistent
  in
    (* ---- the formula for the diagonal is a code, and some variables are not free in it ---- *)
    fun code_of_least (codes_, least) = S.code codes_ least
    fun named_as (def : thm) p th = move p (sym def) th
    val definitions as [def1, def2] = [unfold [] P1.predicate, unfold [] P2.predicate]
    val [code1, code2] = List.map (fn (def, hs) => named_as def (fn w => mem w codes) (S.code hs (definiens def)))
                           [(def1, [P1.r_code, P1.s_code, P1.q_code]), (def2, [P2.r_code, P2.s_code, P2.q_code])]
    (* [WHY] first with variables for the three parts: the prover of side conditions knows no names for formulas *)
    fun least_absent (absent, parts_) x def =
      let
        val vs = List.map (fn _ => Var (fresh ())) parts_
        fun least codes_ = sy "code_least" ([P.y_, P.z_, P.u_] @ codes_)
        val hs = List.map (fn v => assume (not_free x v)) vs
        val inner = unfold (body_variables (least vs)) (least vs)
        val th = named_as inner (not_free x) (S.absent_in hs (List.map (assume o set) vs) x (definiens inner))
        val lemma_ = allSetIs (List.map (fn Var v => v | _ => raise MKTDS "least_absent") vs) (impIs (List.map concl hs) th)
        val codes_ = List.map #1 parts_
      in named_as def (not_free x) (impEs (at_with (List.map (is_set []) codes_) codes_ lemma_) (List.map (absent x) parts_)) end
    val absent1 = fn x => least_absent (P1.absent, P1.parts_of) x def1
    val absent2 = fn x => least_absent (P2.absent, P2.parts_of) x def2

    (* ---- quotations ---- *)
    val quotation_is_number =
      let
        val h = assume (quotes vu vv)
        val th = V'.pair_induction ("isTreeQuotationClosed", quotations) (u, v, C.is_number vu vv)
                   [fn _ => C.number_zero, fn _ => C.number_one,
                    fn ([p, a, q, b], _, [(_, SOME h1), (_, SOME h2)]) => impEs (at_with [] [p, q, a, b] C.number_pair) [h1, h2]
                     | _ => raise MKTDS "quotation_is_number"] h
      in allSetIs [u, v] (impI (concl h) th) end
    val trees_have_quotations =
      let
        val r = V "r"
        fun some c = ex r (conj (set (Var r)) (quotes (Var r) c))
        fun intro sets h c = let val q = (case A.element h of Node (_, _, [q, _]) => q | _ => raise MKTDS "trees_have_quotations")
          in exI r (conj (set (Var r)) (quotes (Var r) c)) q (andI2 (is_set sets q) h) end
      in K.least_induction ("isTreeClosed", trees) some
           [fn _ => intro [] quotation_of_zero zero, fn _ => intro [] quotation_of_one (one zero),
            K.binary (fn (ha, i1) => fn (hb, i2) => members (i1, fn (s1, q1) => members (i2, fn (s2, q2) =>
              let val sets = [s1, s2, A.member_set ha, A.member_set hb]
              in intro sets (quotation_of_pair sets (q1, q2)) (pair (A.element ha) (A.element hb)) end)))] end

    (* ---- the formula with the numerals i and k' ---- *)
    fun given sets th = E.given sets th
    fun put_closed x ct hc use = obtain (allInE (allInE (at_with [is_set [] x] [x] K.closed_terms_can_be_put) ct) hc) (fn (_, h) => use h)
    fun result_is_code x ct hc h =
      impE (allE (result_of h) (allInE (allInE (at_with [is_set [] x] [x] S.results_are_codes) (allInE S.closed_terms_are_codes ct)) hc)) h
    val [d1, d2] = List.map V ["d1'", "d2'"]
    val [vd1, vd2] = List.map Var [d1, d2]
    fun put_i d code_ = sub_ d code_ x_ vi
    val (h1, h2) = (assume (put_i vd1 P1.predicate), assume (put_i vd2 P2.predicate))
    val [c1, c2] = [result_is_code x_ (closed hi) code1 h1, result_is_code x_ (closed hi) code2 h2]
    (* some a is d1 with k' for w_ and d2 with k' for t_, and PA decides it *)
    val a' = V "a'"
    fun instance_ (a, n) = conj (sub_ a vd1 w_ n) (sub_ a vd2 t_ n)
    fun decided_ (a, n) p = conjs [instance_ (a, n), imp p (shows a), imp (neg p) (shows (oneg a))]
    val instances_are_decided =
      put_closed w_ (closed hk) c1 (fn g1 => put_closed t_ (closed hk) c2 (fn g2 =>
        let
          val a = result_of g1
          fun closing predicate x (h, g) =
            let val sets = [is_set [] predicate, A.member_set hi, A.member_set hk]
            in W.closes_more sets (W.closes_more sets (W.closes_nothing (is_set [] predicate), name x_, hi, h), name x, hk, g) end
          val (own1, own2) = (closing P1.predicate w_ (h1, g1), closing P2.predicate t_ (h2, g2))
          fun same place (own, explicit) =
            let val (c, s, e) = W.ends explicit
                val sets = [result_set g1, result_set g2, is_set [] c, A.member_set hi, A.member_set hk]
                val se = P1.least_is_set sets e
            in T.one_value (se :: sets) place own explicit end                                      (* a = the code that is written out *)
          val (e1, e2) = (same (R1.place1 P.y_) (own1, R1.explicit_closing), same (R2.place1 P.y_) (own2, R2.explicit_closing))
          val g2' = move (fn w => sub_ w vd2 t_ vk') (move (fn w => eq (result_of g2) w) (sym e1) e2) g2
          val th = impE (impI (concl own1) (impE (allSetE (allSetI (V "e'") (impI (W.closes (Var (V "e'")) P1.predicate R1.s1) R1.instance_is_decided)) (result_set g1)) own1)) own1
        in given [A.member_set hk] (exI a' (decided_ (Var a', vk') fact) a (andIs [andI2 g1 g2', andE1 th, andE2 th])) end))

    (* ---- the least diagonal pair ----
       For a code c' with the number i: numbers n of the pair (g, r), where r is a quotation of c' and g is c' with r put for x_, and PA knows that
       n is the least number with d1. *)
    fun at_number n p = put [] n k' p
    fun first_ (n, a) = sy "isLeastWith" [n, a, w_, t_, vd1, vd2]
    val refutation_opened = let val h = assume (shows (oneg va)) in allI a (impI (concl h) (up_to ["code_neg"] (shows (oimp va code_bot)) h)) end
    val code_c = assume (mem vc' codes)
    fun decided_at hn = allInE (allInI k' numerals instances_are_decided) hn
    (* use gets |- n in numerals, |- isNumberOf(n, (g, r)), |- quotes r c', |- isSubstitution(g, c', x_, r) and |- isLeastWith(n, a, ...) *)
    fun with_least use =
      let
        val some_pair =
          members (allInE trees_have_quotations hc', fn (sr, hr) =>
            let val r = (case A.element hr of Node (_, _, [r, _]) => r | _ => raise MKTDS "with_least")
                val number_r = impE (at_with [sr, A.member_set hc'] [r, vc'] quotation_is_number) hr
                val (cr) = #2 (C.number_parts number_r)
            in put_closed x_ cr code_c (fn hg =>
                 let val g = result_of hg
                     val g_code = result_is_code x_ cr code_c hg
                     (* r is a tree: a closed term *)
                     val tr = allInE M.codes_are_trees (allInE S.closed_terms_are_codes cr)
                     val tg = allInE M.codes_are_trees g_code
                 in O.with_number (M.tree [tg, tr] (pair g r)) (fn pn =>
                      let
                        val n = A.element (#1 pn)
                        val d = pair g r
                        val own =
                          let val goal = sy "isDiagonal" [d, vc'] val ys = body_variables goal
                          in case definiens (unfold ys goal) of
                               Node (_, [e'], [Node (_, [q'], [p])]) =>
                                 close_def_with ys goal (exI e' (ex q' p) g (exI q' (put [] g e' p) r (andIs [refl d, sr, hr, hg])))
                             | _ => raise MKTDS "with_least" end
                        val p = case fact of Node (_, _, [p]) => p | _ => raise MKTDS "with_least"
                        val d' = case fact of Node (_, [x], _) => x | _ => raise MKTDS "with_least"
                      in exInI n_ (at_number vn_ fact) (#1 pn) (exI d' (at_number n p) d (andI2 (C.numeral_number pn) own)) end) end) end)
      in members (some_pair, fn (hn, h) => members (least_number (fn k => at_number k fact) (hn, h), fn (hn, th) =>
           let
             val n = A.element hn
             val (yes, none) = (andE1 th, andE2 th)
           in members (yes, fn (number_d, dia) => obtain (open_def_with [fresh (), fresh ()] dia) (fn (_, th) => obtain th (fn (_, th) =>
                let val [e, sr, hr, hg] = parts 4 th
                    val number_ = move (fn w => C.is_number n w) e number_d
                    val at_n = decided_at hn
                in obtain at_n (fn (_, th) =>
                     let
                       val a = (case concl th of Node (_, _, [Node (_, _, [h, _]), _]) => result_of' h | _ => raise MKTDS "with_least")
                       val hk = assume (mem vk numerals)
                       val small = assume (ex_in l numerals (shows (A.equal (A.plus vk (A.succ vl)) n)))
                       val refuted = obtain (decided_at hk) (fn (e, th) =>
                         let val no = impE (andE2 (andE2 th)) (impE (allInE none hk) small)
                             fun p e = conj (instance_ (e, vk)) (shows (oimp e code_bot))
                         in exI e_ (p (Var e_)) (Var e) (andI2 (andE1 th) (impE (allE (Var e) refutation_opened) no)) end)
                       val below_ = close_def_with [k, l, e_] (sy "refutedBelow" [n, w_, t_, vd1, vd2]) (allInI k numerals (impI (concl small) refuted))
                       val least = close_def_with [] (first_ (n, a)) (andIs [andE1 th, impE (andE1 (andE2 th)) yes, below_])
                     in use (hn, number_, sr, hr, hg, least) end) end))) end)) end

    (* ---- fixed points ---- *)
    (* the formula "the least number w_ of a diagonal pair of x_ has the property f" *)
    fun searched f = sy "code_least" [w_, z_, t_, P1.predicate, P2.predicate, f]
    val [f, g, n', r', b'] = List.map V ["f", "g", "n", "r", "b"]
    val [vf, vg, vn', vr', vb'] = List.map Var [f, g, n', r', b']
    (* isFixedPoint(g, n, f, a): n is the number of the pair of g and a tree, and PA proves g <-> (f(n) --> a) *)
    val fixed_ = conjs [C.is_number vn' (pair vg vr'), set vr', sub_ vb' vf w_ vn', shows (oimp vg (oimp vb' va)), shows (oimp (oimp vb' va) vg)]
    val () = define_form ("isFixedPoint", ["g", "n", "f", "a"], ex r' (ex b' fixed_))
    (* in PA: from b --> l, not b --> not l and l <-> t: (t --> a) <-> (b --> a) *)
    val replaced_under_implication =
      let
        val [b, l, t] = List.map V ["b", "l", "t"]
        val [vb, vl, vt] = List.map Var [b, l, t]
        val sets = List.map (fn v => assume (set v)) [va, vb, vl, vt]
        fun no c = oimp c code_bot
        val hs = List.map (assume o shows) [oimp vb vl, oimp (oneg vb) (oneg vl), oimp vt vl, oimp vl vt]
        val [e1, e2, tl_, lt] = hs
        val e2 = up_to ["code_neg"] (shows (oimp (no vb) (no vl))) e2
        val (p, q) = (oimp vt va, oimp vb va)
        val out = A.in_pa sets (oimp p q) (Lam (p, Lam (vb, App (Hyp p, App (Known lt, App (Known e1, Hyp vb))))))
        val into = A.in_pa sets (oimp q p) (Lam (q, Lam (vt, App (Hyp q, App (Classical vb, Lam (no vb, App (App (Known e2, Hyp (no vb)), App (Known tl_, Hyp vt))))))))
      in allSetIs [a, b, l, t] (impIs (List.map concl hs) (andI2 out into)) end
    val fixed_points_exist =
      let
        val (hf, ha) = (assume (mem vf codes), assume (mem va codes))
        val absent as [fx, fz, ft, ax] = List.map assume [not_free x_ vf, not_free z_ vf, not_free t_ vf, not_free x_ va]
        val theta = searched vf
        val theta_code = S.code [code1, code2, hf] theta
        val whole = oimp theta va
        val whole_code = S.code [theta_code, ha] whole
        val g_ = g
        fun some_goal (g, n) = conjs [mem g codes, mem n numerals, sy "isFixedPoint" [g, n, vf, va]]
        fun instance_of_fixed (g, n) (r, b) = conjs [C.is_number n (pair g r), set r, sub_ b vf w_ n, shows (oimp g (oimp b va)), shows (oimp (oimp b va) g)]
        val same_c = assume (eq vc' whole)
        val low = sy "code_least" [w_, z_, t_, vd1, vd2, vf]
        val inner = with_least (fn (hn, number_, sr, hr, hg, least) =>
          let
            val sets0 = [A.member_set hf, A.member_set ha, result_set h1, result_set h2, A.member_set hi, A.member_set hn, sr]
            val (g, r) = (case concl number_ of Node (_, _, [_, Node (_, _, [g, r])]) => (g, r) | _ => raise MKTDS "fixed_points_exist")
            fun in_low (hd_, absent_) x = impEs (at_with (is_set [] x :: is_set [] x_ :: sets0) [x_, x, vi, result_of hd_, #1 absent_] K.substitution_keeps_absence)
                                             [E.not_free_in (is_set [] x) (closed hi), hd_, #2 absent_ x]
            val low1 = in_low (h1, (P1.predicate, absent1))
            val low2 = in_low (h2, (P2.predicate, absent2))
            val able = close_def_with [] (sy "canSearch" [w_, z_, t_, vd1, vd2, vf])
              (andIs (List.map name [w_, z_, t_] @ [F.apart w_ z_, F.apart t_ w_, F.apart t_ z_, c1, c2, hf, low1 z_, low2 z_, fz, low1 t_, ft, low2 w_]))
          in put_closed w_ (closed hn) hf (fn hb => 
             let
               val number_r = impE (at_with [sr, A.member_set hc'] [r, vc'] quotation_is_number) hr
               val cr = #2 (C.number_parts number_r)
               val equivalent = impEs (List.foldl (fn (v, th) => allE v th) (allInE (impE (at_with [] [w_, z_, t_, vd1, vd2, vf]
                                  (impE S.least_is_equivalent consistent)) able) hn) [(case concl least of Node (_, _, _ :: a :: _) => a | _ => raise MKTDS "fixed"), result_of hb]) [least, hb]
             in put_closed x_ cr theta_code (fn ht =>
                let
                  val t = result_of ht
                  val sets = result_set ht :: result_set hb :: sets0
                  val sets = P1.least_is_set sets low :: sets
                  (* the formula at the numeral i, and at the quotation r *)
                  val opened = definiens o (fn u => unfold (body_variables u) u)
                  (* [WHY] first with variables p1 and p2 for the two formulas, as in least_absent *)
                  val at_i =
                    let
                      val (p1, p2) = (fresh (), fresh ())
                      val formula = sy "code_least" [w_, z_, t_, Var p1, Var p2, vf]
                      val (k1, k2) = (assume (put_i vd1 (Var p1)), assume (put_i vd2 (Var p2)))
                      val names_ = List.map (fn x => E.not_free_in (is_set [] x) (closed hi)) [w_, z_, t_]
                      val th = K.put_with (fx :: names_) [k1, k2] (assume (set (Var p1)) :: assume (set (Var p2)) :: sets) (opened low, opened formula, x_, vi)
                      val th = named_as (unfold (body_variables low) low) (fn w => sub_ w formula x_ vi)
                                 (named_as (unfold (body_variables formula) formula) (fn w => sub_ (opened low) w x_ vi) th)
                      val ps = [P1.predicate, P2.predicate]
                    in impEs (at_with (List.map (is_set []) ps) ps (allSetIs [p1, p2] (impIs [concl k1, concl k2] th))) [h1, h2] end
                  val same = impEs (at_with [] [r, vi, vc'] D.equal_numbers) [number_r, C.numeral_number (hi, h_name, hc')]
                  val term_r = E.term_of cr val term_i = E.term_of (closed hi)
                  fun way (s, t) (hs, ht) e = A.in_pa sets (oimp (result_of hs) (result_of ht)) (App (Known (A.replacement (name x_) s t hs ht), Known e))
                  val up = way (term_r, term_i) (ht, at_i) same
                  val down = way (term_i, term_r) (at_i, ht) (L.symmetric [cr, closed hi] same)
                  val both = impEs (at_with sets [va, result_of hb, low, t] replaced_under_implication) [andE1 equivalent, andE2 equivalent, up, down]
                  (* g is t --> a *)
                  val own =
                    let val p = fresh () val h = assume (sub_ t (Var p) x_ r)
                        val th = K.put_with [ax] [h] (assume (set (Var p)) :: sets) (oimp t va, oimp (Var p) va, x_, r)
                    in impE (at_with [P1.least_is_set sets theta] [theta] (allSetI p (impI (concl h) th))) ht end
                  val e = impEs (at_with sets [x_, r, g, whole, oimp t va] U.substitution_is_unique) [move (fn w => sub_ g w x_ r) same_c hg, own]
                  val g_code = result_is_code x_ cr whole_code (move (fn w => sub_ g w x_ r) same_c hg)
                  val n = A.element hn
                  val fixed = close_def_with [r', b'] (sy "isFixedPoint" [g, n, vf, va])
                    (exI r' (ex b' (instance_of_fixed (g, n) (vr', vb'))) r (exI b' (instance_of_fixed (g, n) (r, vb')) (result_of hb) (andIs
                      [number_, sr, hb, move (fn w => shows (oimp w (oimp (result_of hb) va))) e (andE1 both), move (fn w => shows (oimp (oimp (result_of hb) va) w)) e (andE2 both)])))
                in exI g_ (ex n' (some_goal (Var g_, vn'))) g (exI n' (some_goal (g, vn')) n (andIs [g_code, hn, fixed])) end) end) end)
        (* the formulas with the numeral i, the number of the code *)
        fun with_i (d, code_) h th = put_closed x_ (closed hi) code_ (fn k => impE (allE (result_of k) (allI d (impI (concl h) th))) k)
        val inner = with_i (d1, code1) h1 (with_i (d2, code2) h2 (given [result_set h1, result_set h2, A.member_set hi, A.member_set hf, A.member_set ha, is_set [] zero] inner))
        (* the number of the code *)
        val tree_c = allInE M.codes_are_trees whole_code
        val th = O.with_number tree_c (fn (hn, h, _) =>
          let val n = (case A.element h of Node (_, _, [_, n]) => n | _ => raise MKTDS "fixed_points_exist")
              val th = allSetIs [c', i] (impIs [concl same_c, concl code_c, concl h_name] inner)
          in impEs (at_with [A.member_set whole_code, A.member_set hn] [whole, n] th) [refl whole, whole_code, h] end)
        val th = impE (impI (concl N.hc) th) consistent
      in allInI f codes (allInI a codes (impIs (List.map concl absent) th)) end

  end
end;
