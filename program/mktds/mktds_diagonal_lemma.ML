(* program/mktds/mktds_diagonal_lemma.ML: fixed points of formulas of PA. Untrusted: every theorem is a
   value of MKTDSPedestal.thm. Choices: mktds_selector_proofs.ML.dev.md.

   For a code c with the variable x_, a diagonal pair of c is (g, r), where r is a quotation of c and g is c with r put for x_. The formula
   searched(q) says of x_: the least number w of a diagonal pair of the code with the number x_ has the property q. With c = searched(q) --> a,
   the first part g of the least diagonal pair of c is a fixed point: PA proves g <-> (q(w) --> a), where w is the number of the pair (g, r). *)
use "mktds/mktds_diagonal_predicate.ML";
structure MKTDSDiagonalLemma =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSJudgements
    val least_represented = MKTDSCertificateLaws.least_represented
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
    val [e_, k, l, n_] = List.map V ["e", "k", "l", "n"]
    val [vk, vl, vn_] = List.map Var [k, l, n_]
    fun result_of h = case concl h of Node (_, _, [e, _, _, _]) => e | _ => raise MKTDS "result_of"
    fun result_set h = hd (A.substitution_sets h)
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
       For a code c' with the number i: numbers n of a pair (g, r), where r is a quotation of c' and g is c' with r put for x_. PA represents them by d1. *)
    fun is_diagonal_number n = put [] n k' fact
    val code_c = assume (mem vc' codes)
    fun parts_of_quotation (sr, hr) =         (* r, |- isNumberOf(r, c') and |- r in closed_terms, for a quotation r of c' *)
      let val r = (case concl hr of Node (_, _, [Node (_, _, [r, _]), _]) => r | _ => raise MKTDS "parts_of_quotation")
          val number_r = impE (at_with [sr, A.member_set hc'] [r, vc'] quotation_is_number) hr
      in (r, number_r, #2 (C.number_parts number_r)) end
    val diagonal_pair_exists = members (allInE trees_have_quotations hc', fn (sr, hr) =>
      let val (r, _, cr) = parts_of_quotation (sr, hr)
      in put_closed x_ cr code_c (fn hg =>
           let
             val g = result_of hg
             val hd_ = M.tree [M.code_tree (result_is_code x_ cr code_c hg), M.code_tree (allInE S.closed_terms_are_codes cr)] (pair g r)
           in O.with_number hd_ (fn pn =>
                let val (d', p) = case is_diagonal_number (element (#1 pn)) of Node (_, [d'], [p]) => (d', p) | _ => raise MKTDS "diagonal_pair_exists"
                in exInI n_ (is_diagonal_number vn_) (#1 pn) (exI d' p (pair g r) (andI2 (C.numeral_number pn) (diagonal_intro (g, r, vc') [sr, hr, hg]))) end) end) end)
    (* use gets |- n in numerals, |- isNumberOf(n, (g, r)), |- isSet r, |- quotes r c', |- isSubstitution(g, c', x_, r) and |- isLeastWith(n, a, ...) *)
    fun with_least use =
      members (diagonal_pair_exists, fn pair_ =>
        least_represented is_diagonal_number (w_, t_, vd1, vd2)
          (fn hk => fn done => obtain (allInE (allInI k' numerals instances_are_decided) hk) (fn (e, th) => done (Var e, parts 3 th))) pair_
          (fn (hn, yes, least) => obtain yes (fn (_, th) => obtain (open_def_with [fresh (), fresh ()] (andE2 th)) (fn (_, dia) => obtain dia (fn (_, dia) =>
            let val [e, sr, hr, hg] = parts 4 dia
            in use (hn, move (C.is_number (element hn)) e (andE1 th), sr, hr, hg, least) end)))))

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
    (* f and a are codes in which some names are not free. theta(x) is the formula "f holds for the least number of a diagonal pair of x", and whole is theta --> a.
       low is theta at the numeral i, where i will be the number of whole. *)
    val (hf, ha) = (assume (mem vf codes), assume (mem va codes))
    val absent as [fx, fz, ft, ax] = List.map assume [not_free x_ vf, not_free z_ vf, not_free t_ vf, not_free x_ va]
    val theta = searched vf
    val theta_code = S.code [code1, code2, hf] theta
    val whole = oimp theta va
    val whole_code = S.code [theta_code, ha] whole
    val low = sy "code_least" [w_, z_, t_, vd1, vd2, vf]
    val sets0 = [A.member_set hf, A.member_set ha, result_set h1, result_set h2, A.member_set hi]
    val search_conditions =
      let
        fun in_low (put_, (code_, absent)) x = impEs (at_with (is_set [] x :: is_set [] x_ :: sets0) [x_, x, vi, result_of put_, code_] K.substitution_keeps_absence)
                                         [E.not_free_in (is_set [] x) (closed hi), put_, absent x]
        val (low1, low2) = (in_low (h1, (P1.predicate, absent1)), in_low (h2, (P2.predicate, absent2)))
        fun beside z y c absent = close_def_with [] (sy "isAuxiliary" [z, y, element c]) (andIs [name y, name z, F.apart y z, c, absent])
      in close_def_with [] (sy "canSearch" [w_, z_, t_, vd1, vd2, vf])
           (andIs [beside z_ w_ c1 (low1 z_), beside t_ w_ c1 (low1 t_), beside z_ t_ c2 (low2 z_), beside w_ t_ c2 (low2 w_), beside z_ w_ hf fz, beside t_ w_ hf ft]) end
    fun opened_least u = definiens (unfold (body_variables u) u)
    val theta_at_numeral =       (* isSubstitution(low, theta, x_, i). [WHY] first with variables p1 and p2 for the two formulas, as in least_absent *)
      let
        val (p1, p2) = (fresh (), fresh ())
        val formula = sy "code_least" [w_, z_, t_, Var p1, Var p2, vf]
        val (k1, k2) = (assume (put_i vd1 (Var p1)), assume (put_i vd2 (Var p2)))
        val absent_ = List.map (fn x => E.not_free_in (is_set [] x) (closed hi)) [w_, z_, t_]
        val sets = P1.least_is_set sets0 low :: sets0
        val th = K.put_with (fx :: absent_) [k1, k2] (assume (set (Var p1)) :: assume (set (Var p2)) :: sets) (opened_least low, opened_least formula, x_, vi)
        val th = named_as (unfold (body_variables low) low) (fn w => sub_ w formula x_ vi)
                   (named_as (unfold (body_variables formula) formula) (fn w => sub_ (opened_least low) w x_ vi) th)
        val ps = [P1.predicate, P2.predicate]
      in impEs (at_with (List.map (is_set []) ps) ps (allSetIs [p1, p2] (impIs [concl k1, concl k2] th))) [h1, h2] end
    fun put_in_whole cr ht =     (* isSubstitution(t --> a, whole, x_, r), from |- isSubstitution(t, theta, x_, r) *)
      let val (p, t, r) = (fresh (), result_of ht, element cr)
          val h = assume (sub_ t (Var p) x_ r)
          val th = K.put_with [ax] [h] (assume (set (Var p)) :: result_set ht :: A.member_set cr :: sets0) (oimp t va, oimp (Var p) va, x_, r)
      in impE (at_with [P1.least_is_set sets0 theta] [theta] (allSetI p (impI (concl h) th))) ht end
    (* The fixed point is g = whole(r), where (g, r) is the least diagonal pair of whole, and n its number. In PA:
         g is theta(r) --> a; theta(r) <-> theta(i), since r and i are the number of whole; and theta(i) <-> f(n), since the search finds n. *)
    fun fixed_goal (g, n) = conjs [mem g codes, mem n numerals, sy "isFixedPoint" [g, n, vf, va]]
    val same_c = assume (eq vc' whole)
    val g_ = g
    val least_pair_is_fixed = with_least (fn (hn, number_, sr, hr, hg, least) =>
      let
        val n = element hn
        val (g, (r, number_r, cr)) = (result_of hg, parts_of_quotation (sr, hr))
        val hg = move (fn w => sub_ g w x_ r) same_c hg
        val same = impEs (at_with [] [r, vi, vc'] D.equal_numbers) [number_r, C.numeral_number (hi, h_name, hc')]      (* PA proves r = i *)
      in put_closed w_ (closed hn) hf (fn hb => put_closed x_ cr theta_code (fn ht =>
           let
             val (b, t) = (result_of hb, result_of ht)
             val sets = [result_set ht, result_set hb, A.member_set hn, sr] @ P1.least_is_set sets0 low :: sets0
             val a' = case concl least of Node (_, _, _ :: a' :: _) => a' | _ => raise MKTDS "least_pair_is_fixed"
             val found = impEs (at_with [] [a', b] (allInE (impE (at_with [] [w_, z_, t_, vd1, vd2, vf] S.least_is_equivalent) search_conditions) hn)) [least, hb]
             fun moved (hs, cs) (ht, ct) e =
               A.in_pa sets (oimp (result_of hs) (result_of ht)) (App (Known (A.replacement (name x_) (E.term_of cs) (E.term_of ct) hs ht), Known e))
             val (at_r, at_i) = ((ht, cr), (theta_at_numeral, closed hi))
             val equivalent = impEs (at_with sets [va, b, low, t] replaced_under_implication)
                                [andE1 found, andE2 found, moved at_r at_i same, moved at_i at_r (L.symmetric [cr, closed hi] same)]
             val g_is = impEs (at_with sets [x_, r, g, whole, oimp t va] U.substitution_is_unique) [hg, put_in_whole cr ht]
             val equivalent = move (fn w => conj (shows (oimp w (oimp b va))) (shows (oimp (oimp b va) w))) g_is equivalent
             fun fixed_at (r, b) = conjs [C.is_number n (pair g r), set r, sub_ b vf w_ n, shows (oimp g (oimp b va)), shows (oimp (oimp b va) g)]
             val fixed = close_def_with [r', b'] (sy "isFixedPoint" [g, n, vf, va])
               (exI r' (ex b' (fixed_at (vr', vb'))) r (exI b' (fixed_at (r, vb')) b (andIs [number_, sr, hb, equivalent])))
           in exI g_ (ex n' (fixed_goal (Var g_, vn'))) g (exI n' (fixed_goal (g, vn')) n (andIs [result_is_code x_ cr whole_code hg, hn, fixed])) end)) end)
    val fixed_points_exist =
      let
        (* the formulas with the numeral i *)
        fun with_i (d, code_) h th = put_closed x_ (closed hi) code_ (fn k => impE (allE (result_of k) (allI d (impI (concl h) th))) k)
        val th = with_i (d1, code1) h1 (with_i (d2, code2) h2 (given (is_set [] zero :: sets0) least_pair_is_fixed))
        (* i is the number of whole *)
        val th = O.with_number (M.code_tree whole_code) (fn (hn, h, _) =>
          impEs (at_with [A.member_set whole_code, A.member_set hn] [whole, element hn] (allSetIs [c', i] (impIs [concl same_c, concl code_c, concl h_name] th)))
            [refl whole, whole_code, h])
      in allInI f codes (allInI a codes (impIs (List.map concl absent) th)) end
  end
end;
