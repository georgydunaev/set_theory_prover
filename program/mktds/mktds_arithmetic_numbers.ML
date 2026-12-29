(* program/mktds/mktds_arithmetic_numbers.ML: the number of a formula and of a proof.
   Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_selector_proofs.ML.dev.md.

   Codes, and proofs of coded formulas, are built from the empty set and {the empty set} by ordered pairs. Such a set is called a tree here.
   The number of the empty set is 0, of {the empty set} 1, and of (x, y) it is (m + n) * (m + n) + m + 2 for the numbers m and n of x
   and y. *)
use "mktds/mktds_arithmetic_bounds.ML";
use "mktds/mktds_arithmetic_sets.ML";
structure MKTDSArithmeticNumbers =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure L = MKTDSArithmeticLaws
    structure N = MKTDSArithmeticSets
    structure V = MKTDSMetalemmaVerifier
    structure K = MKTDSArithmeticBounds
    val [k, l, m, n, w] = List.map V ["k", "l", "m", "n", "w"]
    val [vk, vl, vm, vn, vw] = List.map Var [k, l, m, n, w]
    val (succ, plus, times, equal, shows, closed_terms, numerals) = (A.succ, A.plus, A.times, A.equal, E.shows, E.closed_terms, A.numerals)
    val p0 = A.pa_zero
    val number_closed = E.closed_numeral
    fun is s t = shows (equal s t)
    fun closed_ x = assume (mem (Var x) closed_terms)
    fun number x = assume (mem (Var x) numerals)
    fun move f e th = let val z = fresh () in impE (replace z (f (Var z)) e) th end        (* f s, s = t: f t *)
    fun members (th, k) = obtain th (fn (_, h) => k (andE1 h, andE2 h))
    fun contradiction hs no e = A.in_pa (List.map A.member_set hs) code_bot (App (Known no, Known e))    (* PA |- not p, PA |- p *)
    val (bit0, bit1) = (fn t => sy "bit0" [t], fn t => sy "bit1" [t])
    val hc = N.hc
    val absurd = N.absurd
  in
    (* ---- pairs of numbers ---- *)
    fun number_pair s t = plus (times (plus s t) (plus s t)) s
    val numerals_are_different =      (* if PA is consistent and proves n = m for numerals, then n = m *)
      let
        val (hn, hm) = (number n, number m)
        val e = assume (is vn vm)
        val no = contradiction [number_closed hn, number_closed hm] (assume (E.refutes vn vm)) e
      in impI (concl hc) (allInI n numerals (allInI m numerals (impI (concl e)
           (orE2 (allInE (allInE E.different_numerals_refuted hn) hm) (assume (eq vn vm)) (absurd (eq vn vm) no))))) end
    fun same_numeral (hn, hm) e = impE (allInE (allInE (impE numerals_are_different hc) hn) hm) e
    (* a + b < c + d makes the numbers of the pairs different *)
    val larger_sum =
      let
        val hs = [closed_ a, closed_ b, closed_ c, closed_ d, closed_ r]
        val (s, t) = (plus va vb, plus vc vd)
        val (e1, e2) = (assume (is (plus s (succ vr)) t), assume (is (number_pair va vb) (number_pair vc vd)))
        val rest = List.foldl (fn (x, y) => plus y x) va [vb, vb, times s vr, times s vr, vr, vr, times vr vr, vc]
        val ss = times s s
        val e3 = L.chain hs [e2, L.symmetric hs (L.rewritten hs [e1] (plus (times (plus s (succ vr)) (plus s (succ vr))) vc)),
                   L.calculate hs (plus (times (plus s (succ vr)) (plus s (succ vr))) vc) (plus (plus ss va) (succ rest))]
        val e4 = L.law_at N.plus_cancels hs [plus ss va, p0, succ rest] [L.chain hs [L.law_at L.plus_zero hs [plus ss va] [], e3]]
      in L.law [a, b, c, d, r] [concl e1, concl e2] (L.law_at N.succ_not_zero hs [rest] [L.symmetric hs e4]) end
    val number_pair_injective =
      let
        val hs = [closed_ a, closed_ b, closed_ c, closed_ d]
        val (s, t) = (plus va vb, plus vc vd)
        val e = assume (is (number_pair va vb) (number_pair vc vd))
        val goal = conj (is va vc) (is vb vd)
        val th = members (allInE E.closed_terms_have_values (L.closed hs s), fn (hi, ei) => members (allInE E.closed_terms_have_values (L.closed hs t), fn (hj, ej) =>
          let
            val (i, j) = (A.element hi, A.element hj)
            val hs = number_closed hi :: number_closed hj :: hs
            (* i + r = j or j + S(r) = i *)
            fun no hs (x, y, x', y') (r, e1) e2 = absurd goal (L.law_at larger_sum hs [x, y, x', y', r] [e1, e2])
            fun smaller hs (s, e_i, i, e_j) r e = (* s = i, t = j, i + r = j: s + r = t *)
              L.chain hs [L.law_at L.plus_equal hs [s, i, r, r] [e_i, L.reflexive hs r], e, L.symmetric hs e_j]
            val c1 = members (assume (ex_in y numerals (is (plus i vy) j)), fn (hr, er) =>
              let
                fun claim r = imp (is (plus i r) j) goal
                fun given r = assume (is (plus i r) j)
                val same = impI (concl (given p0))
                  let
                    val st = L.chain hs [ei, L.symmetric hs (L.law_at L.plus_zero hs [i] []), given p0, L.symmetric hs ej]
                    val e1 = L.chain hs [e, L.symmetric hs (L.rewritten hs [st] (plus (times s s) vc))]
                    val ac = L.law_at N.plus_cancels hs [times s s, va, vc] [e1]
                    val bd = L.law_at N.plus_cancels hs [va, vb, vd] [L.chain hs [st, L.symmetric hs (L.rewritten hs [ac] (plus va vd))]]
                  in andI2 ac bd end
                fun next h = let val r = A.element h val hs = number_closed h :: hs
                             in impI (concl (given (succ r))) (no hs (va, vb, vc, vd) (r, smaller hs (s, ei, i, ej) (succ r) (given (succ r))) e) end
              in impE (allInE (N.numeral_cases l claim same next) hr) er end)
            val c2 = members (assume (ex_in z numerals (is (plus j (succ vz)) i)), fn (hr, er) =>
              let val r = A.element hr val hs = number_closed hr :: hs
              in no hs (vc, vd, va, vb) (r, smaller hs (t, ej, j, ei) (succ r) er) (L.symmetric hs e) end)
          in orE2 (allInE (allInE N.numerals_compare hj) hi) c1 c2 end))
      in impI (concl hc) (L.law [a, b, c, d] [concl e] th) end


    (* ---- trees ---- *)
    val sign_one = one zero
    val trees = sy "trees" []
    val tree_numbers = sy "tree_numbers" []
    fun inr t = mem t vr
    fun least closed = class x (all r (imp (sy closed [vr]) (mem vx vr)))
    val () = define_form ("isTreeClosed", ["r"], conjs [inr zero, inr sign_one, all_in a vr (all_in b vr (inr (pair va vb)))])
    val () = define_term ("trees", [], least "isTreeClosed")
    fun step i u sets hs = A.in_least (u, trees) (is_set sets u) (fn (cs, lift) =>
      List.foldl (fn (h, c) => allInE c (lift h)) (List.nth (cs, i)) hs)
    (* [WHY] {{0}} is the pair (0, 0), and {{{0}}} is the pair ({0}, {0}), since a pair is a Kuratowski pair. So these signs of
       applications and binders are no trees of a new kind. *)
    fun doubled t = up_to ["singleton", "pair"] (eq (pair t t) (one (one t))) (refl (pair t t))
    (* |- u in trees; hs: such theorems for the parts that are not opened *)
    fun tree hs u =
      case List.find (fn h => A.element h = u) hs of
        SOME h => h
      | NONE =>
          if u = zero then step 0 u [] [] else if u = sign_one then step 1 u [] []
          else case u of
              Node ("pair", _, [s, t]) => let val (h1, h2) = (tree hs s, tree hs t)
                                          in step 2 u [A.member_set h1, A.member_set h2] [h1, h2] end
            | Node ("singleton", _, [Node ("singleton", _, [t])]) => move (fn w => mem w trees) (doubled t) (tree hs (pair t t))
            | Node (_, [], _) => let val def = unfold (body_variables u) u
                                 in move (fn w => mem w trees) (sym def) (tree hs (definiens def)) end
            | _ => raise MKTDS "tree"
    val names_are_trees = K.least_induction ("isNameClosed", A.names) (fn u => mem u trees)
      [fn _ => tree [] zero, fn hs => tree [valOf (#2 (hd hs))] (bit0 (A.element (#1 (hd hs)))), fn hs => tree [valOf (#2 (hd hs))] (bit1 (A.element (#1 (hd hs))))]
    fun name_tree h = allInE names_are_trees h
    val codes_are_trees = K.code_induction (fn u => mem u trees)
      [fn hs => tree [name_tree (#1 (hd hs))] (A.variable (A.element (#1 (hd hs)))),
       fn hs => tree [name_tree (#1 (hd hs))] (sy "code_const" [A.element (#1 (hd hs))]),
       K.binary (fn (h1, p1) => fn (h2, p2) => tree [p1, p2] (code_app (A.element h1) (A.element h2))),
       K.binder (fn h => fn (ha, p) => tree [name_tree h, p] (code_bind (A.element h) (A.element ha)))]
    (* a proof of a coded formula, if its axioms are trees *)
    val proofs_are_trees =
      let val [hu, hv, ha] = List.map (fn v => assume (mem v trees)) [vu, vv, va]
      in andI2 (allInI a trees (tree [ha] (by_axiom va))) (allInI u trees (allInI v trees (tree [hu, hv] (by_mp vu vv)))) end

    (* ---- the numbers of trees ---- *)
    fun has t k = mem (pair t k) tree_numbers
    fun code_pair s t = succ (succ (number_pair s t))
    val () = define_form ("isPairNumbered", ["r"], all_sets [a, b, m, n, k]
      (imps [inr (pair va vm), inr (pair vb vn), mem vk numerals, is (code_pair vm vn) vk] (inr (pair (pair va vb) vk))))
    val () = define_form ("isTreeNumberClosed", ["r"], conjs [inr (pair zero p0), inr (pair sign_one (succ p0)), sy "isPairNumbered" [vr]])
    val () = define_term ("tree_numbers", [], least "isTreeNumberClosed")

    val tree_induction = V.pair_induction ("isTreeNumberClosed", tree_numbers)
    fun clause i z sets vs ths = V.clause tree_numbers i z sets vs ths
    fun ends h = case A.element h of Node (_, _, [t, k]) => (t, k) | _ => raise MKTDS "ends"
    (* only trees have numbers, and these are numerals *)
    val numbers_are_numerals =
      let
        fun both (t, k) = conj (mem t trees) (mem k numerals)
        val h = assume (has vx vn)
        fun pair_case (vs, _, [(_, SOME p1), (_, SOME p2), (hk, _), _]) = andI2 (tree [andE1 p1, andE1 p2] (pair (hd vs) (List.nth (vs, 1)))) hk
          | pair_case _ = raise MKTDS "pair_case"
      in allSetIs [x, n] (impI (concl h) (tree_induction (x, n, both (vx, vn))
           [fn _ => andI2 (tree [] zero) E.zero_numeral, fn _ => andI2 (tree [] sign_one) (E.succ_numeral E.zero_numeral), pair_case] h)) end
    fun numbered h =      (* |- t in trees, |- k in numerals, for h: |- has t k *)
      let val (t, k) = ends h
          val sets = List.map (assume o set) [t, k]
          val both = impE (at_with sets [t, k] numbers_are_numerals) h
      in (andE1 both, andE2 both) end
    val trees_have_numbers =
      let
        fun claim t = ex_in k numerals (has t vk)
        val number_0 = clause 0 (pair zero p0) [] [] []
        val number_1 = clause 1 (pair sign_one (succ p0)) [] [] []
        fun pair_case [(ha, p1), (hb, p2)] = members (p1, fn (hm, h1) => members (p2, fn (hn, h2) =>
              let
                val hs = [number_closed hm, number_closed hn]
                val (s, t, i, j) = (A.element ha, A.element hb, A.element hm, A.element hn)
                val u = code_pair i j
              in members (allInE E.closed_terms_have_values (L.closed hs u), fn (hk, e) =>
                   exInI k (has (pair s t) vk) hk (clause 2 (pair (pair s t) (A.element hk)) (List.map A.member_set [ha, hb, hm, hn, hk])
                     [s, t, i, j, A.element hk] [h1, h2, hk, e])) end))
          | pair_case _ = raise MKTDS "pair_case"
      in E.induction ("isTreeClosed", trees, x, claim)
           [(0, fn _ => tree [] zero, fn _ => exInI k (has zero vk) E.zero_numeral number_0),
            (0, fn _ => tree [] sign_one, fn _ => exInI k (has sign_one vk) (E.succ_numeral E.zero_numeral) number_1),
            (2, fn hs => tree hs (pair (A.element (hd hs)) (A.element (List.last hs))), pair_case)] end

    (* ---- different trees have different numbers ---- *)
    (* {0} is no pair *)
    val pair_is_not_one =
      let
        val (sa, sb) = (assume (set va), assume (set vb))
        val sets = [sa, sb]
        fun in_upair u (s, t) su e = A.into_class (u, sy "upair" [s, t]) su (fn goal => by [e] goal)
        val a_in = up_to ["singleton"] (mem va (one va)) (in_upair va (va, va) sa (refl va))
        val s_in = up_to ["pair"] (mem (one va) (pair va vb)) (in_upair (one va) (one va, sy "upair" [va, vb]) (is_set sets (one va)) (refl (one va)))
        val e = eq (pair va vb) sign_one
        val s_zero = by [A.out_of (up_to ["singleton"] (mem (one va) (sy "upair" [zero, zero])) (move (fn w => mem (one va) w) (assume e) s_in))] (eq (one va) zero)
        val none = A.out_of (move (fn w => mem va w) s_zero a_in)
      in allSetIs [a, b] (notI e (by [none, refl va] (bot ()))) end

    (* PA is consistent: hc *)
    val number_is_unique =
      let
        fun says (s, i) (t, j) = iff (eq s t) (eq i j)
        fun whole (s, i) = all_sets [y, l] (imp (has vy vl) (says (s, i) (vy, vl)))
        (* what a case of the induction gives: the tree, its number, a closed term c, |- c = the number, and the members *)
        fun case_of 0 _ = (zero, p0, p0, fn hs => L.reflexive hs p0, [])
          | case_of 1 _ = (sign_one, succ p0, succ p0, fn hs => L.reflexive hs (succ p0), [])
          | case_of _ ([s, t, i, j, k], _, [(h1, _), (h2, _), (hk, _), (e, _)]) =
              (pair s t, k, code_pair i j, fn _ => e, number_closed hk :: List.map (number_closed o #2 o numbered) [h1, h2])
          | case_of _ _ = raise MKTDS "case_of"
        val more = L.law_at N.succ_not_zero
        fun trees_differ sets (i, j) (s, t) e =       (* s = t for two trees of different kinds i < j *)
          if i > j then trees_differ sets (j, i) (t, s) (sym e)
          else case (i, j) of
              (0, 1) => notE zero_is_not_one e
            | (_, _) =>
                let val (a', b') = case t of Node (_, _, [a', b']) => (a', b') | _ => raise MKTDS "trees_differ"
                in if i = 0 then notE (impE (at_with sets [a', b'] MKTDSSideConditions.pair_is_not_empty) (is_set sets a')) (sym e)
                   else notE (at_with (List.map (is_set sets) [a', b']) [a', b'] pair_is_not_one) (sym e) end
        fun numbers_differ hs (i, j) (c, d) e =       (* PA |- c = d for their numbers *)
          if i > j then numbers_differ hs (j, i) (d, c) (L.symmetric hs e)
          else
            let val down = case d of Node (_, _, [r]) => r | _ => raise MKTDS "numbers_differ"
            in if i = 0 then more hs [down] [L.symmetric hs e]
               else let val r = case down of Node ("pa_succ", _, [r]) => r | _ => raise MKTDS "numbers_differ"
                    in more hs [r] [L.symmetric hs (L.law_at N.plus_cancels hs [succ p0, p0, succ r] [L.chain hs [L.calculate hs (plus (succ p0) p0) c, e, L.calculate hs d (plus (succ p0) (succ r))]])] end end
        fun outer i (k1 as (vs1, sets1, facts1)) =
          let
            val (s, n1, c1, e1, hs1) = case_of i k1
            fun inner j (k2 as (vs2, sets2, facts2)) =
              let
                val sets = sets1 @ sets2
                val (t, n2, c2, e2, hs2) = case_of j k2
                val hs = hs1 @ hs2
                val same_tree = eq s t
                val same_number = eq n1 n2
                (* n1 = n2 gives PA |- c1 = c2 *)
                val proved_same = L.chain hs [e1 hs, move (fn w => is n1 w) (assume same_number) (L.reflexive hs n1), L.symmetric hs (e2 hs)]
              in
                if i <> j then
                  by [notI same_tree (trees_differ sets (i, j) (s, t) (assume same_tree)),
                      notI same_number (absurd (bot ()) (numbers_differ hs (i, j) (c1, c2) proved_same))] (says (s, n1) (t, n2))
                else if i < 2 then by [refl s, refl n1] (says (s, n1) (t, n2))
                else
                  let
                    val (h1, h2) = (#1 (hd facts2), #1 (List.nth (facts2, 1)))
                    val (known1, known2) = (valOf (#2 (hd facts1)), valOf (#2 (List.nth (facts1, 1))))
                    fun use known h = let val (t, k) = ends h in impE (at_with sets [t, k] known) h end
                    val (i1, i2) = (use known1 h1, use known2 h2)       (* s1 = t1 iff m1 = m2, and s2 = t2 iff n1 = n2 *)
                    val (hn1, hn2) = (#1 (List.nth (facts1, 2)), #1 (List.nth (facts2, 2)))
                    val nums = fn facts => List.map (#2 o numbered o #1) (List.take (facts, 2))
                    val ([m1, k1], [m2, k2]) = (nums facts1, nums facts2)
                    val (x1, y1, x2, y2) = (A.element m1, A.element k1, A.element m2, A.element k2)
                    (* equal trees *)
                    val (q1, q2) = pair_parts sets (assume same_tree)
                    val (r1, r2) = (impE (iffE1 i1) q1, impE (iffE1 i2) q2)
                    val e2' = move (fn w => is (code_pair x1 w) n2) (sym r2) (move (fn w => is (code_pair w y2) n2) (sym r1) (e2 hs))
                    val way1 = same_numeral (hn1, hn2) (L.chain hs [L.symmetric hs (e1 hs), e2'])
                    (* equal numbers *)
                    val two = succ (succ p0)
                    val (u1, u2) = (number_pair x1 y1, number_pair x2 y2)
                    val inside = L.law_at N.plus_cancels hs [two, u1, u2] [L.chain hs [L.calculate hs (plus two u1) c1, proved_same, L.calculate hs c2 (plus two u2)]]
                    val both = L.law_at (impE number_pair_injective hc) hs [x1, y1, x2, y2] [inside]
                    val (s1, s2) = (impE (iffE2 i1) (same_numeral (m1, m2) (andE1 both)), impE (iffE2 i2) (same_numeral (k1, k2) (andE2 both)))
                    val (a1, b1) = (hd vs1, List.nth (vs1, 1))
                    val way2 = move (fn w => eq s (pair (hd vs2) w)) s2 (move (fn w => eq s (pair w b1)) s1 (refl s))
                  in iffI (impI same_tree way1) (impI same_number way2) end
              end
            val h = assume (has vy vl)
          in allSetIs [y, l] (impI (concl h) (tree_induction (y, l, says (s, n1) (vy, vl)) (List.map inner [0, 1, 2]) h)) end
        val h = assume (has vx vk)
        val th = tree_induction (x, k, whole (vx, vk)) (List.map outer [0, 1, 2]) h
      in impI (concl hc) (allSetIs [x, k] (impI (concl h) th)) end

    (* ---- the names of proofs: the relation m of isProofPredicate(p, m, d) ----
       proof_names holds (k, (u, a)) if k is the number of the tree (u, a) *)
    val proof_names = sy "proof_names" []
    val () = define_term ("proof_names", [], class z (ex k (ex y (conjs [set vk, set vy, eq vz (pair vk vy), has vy vk]))))
    val each_pair_has_a_name =       (* u, a trees: some numeral is the name of (u, a) *)
      let
        val (hu, ha) = (assume (mem vu trees), assume (mem va trees))
        val t = pair vu va
        val ht = tree [hu, ha] t
        val th = members (allInE trees_have_numbers ht, fn (hk, h) =>
          let
            val k' = A.element hk
            val sets = List.map A.member_set [hk, ht]
            val facts = h :: refl (pair k' t) :: sets
            fun some p [] = by facts p
              | some (Node ("Ex", [y], [r])) (w :: ws) = exI y r w (some (put [] w y r) ws)
              | some _ _ = raise MKTDS "each_pair_has_a_name"
          in exInI k (mem (pair vk t) proof_names) hk (A.into_class (pair k' t, proof_names) (is_set sets (pair k' t)) (fn goal => some goal [k', t])) end)
      in allInI u trees (allInI a trees th) end
  end
end;
