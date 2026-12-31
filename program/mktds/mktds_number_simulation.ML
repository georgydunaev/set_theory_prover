(* program/mktds/mktds_number_simulation.ML: each program on trees is a primitive recursive function on the numbers of the trees.
   Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_number_programs.ML.dev.md.

   Recursion on trees asks for the results of both parts of a tree, whose numbers are any smaller numbers. So the function on numbers makes the table of
   the results for n, n - 1, ..., 0, and finds the two results in it. *)
use "mktds/mktds_number_tables.ML";
structure MKTDSNumberSimulation =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    open MKTDSNumberPrograms MKTDSNumberCalculus MKTDSNumberParts MKTDSNumberTables
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure D = MKTDSArithmeticDivisibility
    structure K = MKTDSArithmeticBounds
    structure L = MKTDSArithmeticLaws
    structure N = MKTDSArithmeticSets
    structure M = MKTDSArithmeticNumbers
    structure T = MKTDSTreePrograms
    val (element, member_set, numerals, plus, succ) = (A.element, A.member_set, A.numerals, A.plus, A.succ)
    val (trees, tree, sign_one, has, computes, programs) = (M.trees, M.tree, M.sign_one, M.has, T.computes, T.programs)
    val [i1, d1, v1, x1, t1, y1, p1, q1] = List.map V ["i1", "d1", "v1", "x1", "t1", "y1", "p1", "q1"]
    val [vi1, vd1, vv1, vx1, vt1, vy1, vp1, vq1] = List.map Var [i1, d1, v1, x1, t1, y1, p1, q1]
    val [j, n, p] = List.map V ["j", "n", "p"]
    val [vj, vn, vp] = List.map Var [j, n, p]
    val [sx, st, sy_] = List.map (assume o set) [vx1, vt1, vy1]
    val h1 = hS h0
    fun wrong _ = raise MKTDS "number_simulation"
    fun no_successor goal hs r e = N.absurd goal (L.law_at D.succ_not_zero hs [r] [e])       (* from S(r) = 0 *)
    fun ends h = case A.element h of Node (_, _, [t, k]) => (t, k) | _ => wrong ()
  in
    (* ---- trees and their numbers ---- *)
    val zero_number = M.clause 0 (pair zero n0) [] [] []
    val one_number = M.clause 1 (pair sign_one (succ n0)) [] [] []
    (* |- t in trees, from |- t has the number k; sets: |- the parts of the terms are sets *)
    fun tree_with_number sets h = let val (t, k) = ends h in E.given (List.map (is_set sets) [t, k]) (#1 (M.numbered h)) end
    (* |- s = t iff m = n, from |- s has the number m and |- t has the number n *)
    fun compared sets (h, h') =
      let val ((s, m), (t, n)) = (ends h, ends h')
      in impE (at_with (List.map (is_set sets) [t, n]) [t, n] (impE (at_with (List.map (is_set sets) [s, m]) [s, m] (impE M.number_is_unique hc)) h)) h' end
    fun same_number sets (h, h') = impE (iffE1 (compared sets (h, h'))) (refl (#1 (ends h)))          (* |- m = n, for two numbers of a tree *)
    fun same_tree sets (h, h') = impE (iffE2 (compared sets (h, h'))) (refl (#2 (ends h)))            (* |- s = t, for two trees with a number *)
    (* |- (s, t) has the number k, for |- PA proves code(m, n) = k *)
    fun number_of_pair sets (h, h') (hk, e) =
      let val ((s, m), (t, n)) = (ends h, ends h')
      in M.clause 2 (pair (pair s t) (element hk)) (member_set hk :: List.map (is_set sets) [s, t, m, n]) [s, t, m, n, element hk] [h, h', hk, e] end
    (* the numbers m and n of the parts of (s, t), and |- PA proves code(m, n) = k, from |- (s, t) has the number k *)
    fun with_numbers sets (hs, ht) h use = members (allInE M.trees_have_numbers hs, fn (hm, h1) => members (allInE M.trees_have_numbers ht, fn (hn, h2) =>
      has_value [hm, hn] (M.code_pair (element hm) (element hn)) (fn (hk, e) =>
        let val sets = List.map member_set [hs, ht, hm, hn, hk] @ sets val e_k = same_number sets (number_of_pair sets (h1, h2) (hk, e), h)
        in use (hm, h1) (hn, h2) (move (fn w => is (M.code_pair (element hm) (element hn)) w) e_k e) end)))
    (* |- k = S(S(m)) for a numeral m, from |- PA proves code(a, b) = k *)
    fun with_successors (ha, hb, hk) e use =
      let val u = M.number_pair (element ha) (element hb)
      in has_value [ha, hb] u (fn (hm, e_m) => let val hs = closed_of [ha, hb, hk, hm]
           in use (hm, same_numeral (hk, hS (hS hm)) (L.chain hs [L.symmetric hs e, L.rewritten hs [e_m] (succ (succ u))])) end) end

    (* ---- what a program on trees gives ---- *)
    fun shape i sets es c = case concl c of
        Node (_, _, [Node (_, _, [u, Node (_, _, [x, y])]), _]) =>
          let val th = List.nth (parts 7 (impE (at_with (List.map (is_set sets) [u, x, y]) [u, x, y] T.result_shapes) c), i)
          in impE (at_with (List.map (is_set sets) es) es th) (refl u) end
      | _ => wrong ()
    fun simulated j [m] w = all_sets [x1, y1] (imps [computes j vx1 vy1, has vx1 m] (has vy1 w)) | simulated _ _ _ = wrong ()
    fun use_simulated sets th (c, h) = case concl c of
        Node (_, _, [Node (_, _, [_, Node (_, _, [x, y])]), _]) => impEs (at_with (List.map (is_set sets) [x, y]) [x, y] th) [c, h] | _ => wrong ()
    fun simulation j = ex_in p1 number_programs (value_form 1 (simulated j) vp1)
    (* the function of the expression e does what j does *)
    fun simulated_by j e prove =
      let val f = defined 1 (simulated j) e (fn hs => fn (hw, _, calls) =>
            let val (c, h) = (assume (computes j vx1 vy1), assume (has vx1 (element (hd hs))))
            in allSetIs [x1, y1] (impIs [concl c, concl h] (prove (hd hs, hw, calls) (c, h))) end)
      in exInI p1 (value_form 1 (simulated j) vp1) (#program f) (#law f) end
    fun fact_of (c : call) = #fact c
    val own_sets = [sx, sy_, st]

    fun at_constant ha = members (allInE M.trees_have_numbers ha, fn (hk, h_a) => with_constant hk (fn f =>
          simulated_by (T.form 0 [element ha]) (Call (f, [Arg 0])) (fn (_, hw, calls) => fn (c, _) =>
            let val e = shape 0 (member_set ha :: own_sets) [element ha] c
            in move (fn w => has w (element hw)) (sym e) (move (has (element ha)) (sym (fact_of (hd calls))) h_a) end)))
    val at_identity = simulated_by (T.form 1 []) (Arg 0) (fn (hm, _, _) => fn (c, h) => move (fn w => has w (element hm)) (sym (shape 1 own_sets [] c)) h)
    fun at_part i which part_exists_ = with_function (1, part_exists_) (fn part => simulated_by (T.form i []) (Call (part, [Arg 0])) (fn (hm, hw, calls) =>
        fn (c, h) =>
          let
            val (m, w) = (element hm, element hw)
            val [at_0, at_1, at_pair] = parts 3 (fact_of (hd calls))
            fun goal x = imps [computes (T.form i []) x vy1, has x m] (has vy1 w)
            val sets_ = member_set hm :: own_sets val hx = tree_with_number sets_ h
            fun on_leaf l = let val x = vx1 val (c, h) = (assume (computes (T.form i []) x vy1), assume (has x m))
                  val e_y = impE (andE1 (shape i own_sets [] c)) l
                  fun leaf known law e = let val h' = move (fn w => has w m) e h
                    in move (fn u => has u w) (sym (trans e_y e)) (move (has (#1 (ends known))) (sym (impE law (sym (same_number sets_ (known, h'))))) known)
                        end
                in impIs [concl c, concl h] (T.leaf_cases l (leaf zero_number at_0) (leaf one_number at_1)) end
            fun on_pair (ha, hb) = let val (a, b) = (element ha, element hb) val x = pair a b
                  val (c, h) = (assume (computes (T.form i []) x vy1), assume (has x m)) val sets = member_set ha :: member_set hb :: own_sets
                  val e_y = impE (at_with [member_set ha, member_set hb] [a, b] (andE2 (shape i sets [] c))) (refl x)
                in impIs [concl c, concl h] (with_numbers sets_ (ha, hb) h (fn (hma, h_a) => fn (hmb, h_b) => fn e =>
                     let val e_w = use_numbers at_pair [hma, hmb] [e] val h' = which (h_a, h_b)
                     in move (fn u => has u w) (sym e_y) (move (has (#1 (ends h'))) (sym e_w) h') end)) end
          in impEs (T.by_tree_cases goal hx on_leaf on_pair) [c, h] end))
    fun two_results h use = obtain h (fn (_, h) => obtain h (fn (_, h) => use h))
    fun at_pairing ((hj, ih1), (hk, ih2)) = with_function (1, ih1) (fn f => with_function (1, ih2) (fn g => with_function (2, pair_exists) (fn pair_ =>
          simulated_by (T.form 4 [element hj, element hk]) (Call (pair_, [Call (f, [Arg 0]), Call (g, [Arg 0])])) (fn (hm, hw, calls) => fn (c, h) =>
            let val [c1, c2, c3] = calls val sets = member_set hm :: [member_set hj, member_set hk]
            in two_results (shape 4 (sets @ own_sets) [element hj, element hk] c) (fn h' =>
                 let val [s1, s2, k1, k2, e] = parts 5 h' val sets = s1 :: s2 :: own_sets
                     val both = number_of_pair (List.map (member_set o #value) calls @ sets) (use_simulated sets (fact_of c1) (k1, h),
                         use_simulated sets (fact_of c2) (k2, h)) (hw, fact_of c3)
                 in move (fn u => has u (element hw)) (sym e) both end) end))))
    fun at_after ((hj, ih1), (hk, ih2)) = with_function (1, ih1) (fn f => with_function (1, ih2) (fn g =>
          simulated_by (T.form 5 [element hj, element hk]) (Call (f, [Call (g, [Arg 0])])) (fn (_, _, calls) => fn (c, h) =>
            let val [c1, c2] = calls val sets = [member_set hj, member_set hk]
            in obtain (shape 5 (sets @ own_sets) [element hj, element hk] c) (fn (_, h') =>
                 let val [s1, k1, k2] = parts 3 h' val sets = s1 :: own_sets
                 in use_simulated sets (fact_of c2) (k2, use_simulated sets (fact_of c1) (k1, h)) end) end)))

    (* ---- recursion ----
       is_table j n q w: w is the table of the numbers of the results of j for (x, t), where q is the number of x and the trees t have the numbers
       n, n - 1, ..., 0. lookup: |- the program p finds the entries *)
    fun is_table p j [n, q] w = all_in i1 numerals (all_in d1 numerals (all_in v1 numerals (all_sets [x1, t1, y1]
          (imps [is (plus vi1 vd1) n, has vx1 q, has vt1 vi1, computes j (pair vx1 vt1) vy1, finds p vd1 w vv1] (has vy1 vv1))))) | is_table _ _ _ _ = wrong ()
    fun use_table sets th (hs, us) premises =
      impEs (at_with (List.map (is_set sets) us) us (List.foldl (fn (h, th) => allInE th h) (L.renamed th) hs)) premises
    fun with_lookup use = members (lookup_exists, fn (hp, h) =>
      let val [total, first, next] = parts 3 (open_def h) val p = element hp
          val look = value_law 2 (fn [d, n] => (fn v => finds p d n v) | _ => wrong ()) hp (fn hs => fn use =>
                members (use_numbers total hs [], fn (hv, c) => use (hv, c, c)))
      in use (look, first, next) end)
    (* |- (q, t) is a base input, for |- t is a leaf *)
    fun base_input sets (q, t) l =
      let val [p', t'] = [fresh (), fresh ()] val x = pair q t
          fun inside q1 t1 = conjs [set q1, T.leaf t1, eq x (pair q1 t1)]
          val some = exI p' (ex t' (inside (Var p') (Var t'))) q (exI t' (inside q (Var t')) t (andIs [is_set sets q, l, refl x]))
      in close_def_with [p', t'] (T.base_input x) (orI2 (T.leaf x) some) end
    val [zi, zd, zv] = List.map (assume o is_number) [vi1, vd1, vv1]
    fun at_recursion ((hj, ih1), (hk, ih2)) = with_function (1, ih1) (fn f => with_function (1, ih2) (fn g => with_function (2, pair_exists) (fn pair_ =>
      with_function (1, left_exists) (fn left_ => with_function (1, right_exists) (fn right_ => with_function (2, difference_exists) (fn difference =>
      with_function (1, before_exists) (fn before_ => with_function (3, choice_exists) (fn choice => with_lookup (fn (look, first, next) =>
      let
        val (j, k, p) = (element hj, element hk, element (#program look))
        val rec_ = T.form 6 [j, k]
        val sets_ = [member_set hj, member_set hk] @ own_sets
        fun code_ (e1, e2) = Call (pair_, [e1, e2])
        fun one_found hs cs = one_value (#program look :: no_numbers :: hs) cs
        fun table [n, q] w = is_table p rec_ [n, q] w | table _ _ = wrong ()
        (* prove gets |- i + d = n, |- x has the number q, |- t has the number i, |- the recursion gives y for (x, t), and |- entry d of w is v *)
        fun is_table_by (n, q, w) prove =
          let val hs = [is (plus vi1 vd1) n, has vx1 q, has vt1 vi1, computes rec_ (pair vx1 vt1) vy1, finds p vd1 w vv1]
              val [h1, h2, h3, h4, h5] = List.map assume hs
          in all_numbers [i1, d1, v1] (allSetIs [x1, t1, y1] (impIs hs (prove (h1, h2, h3, h4, h5)))) end
        (* the entry that comes first in the table (v, w) = z *)
        fun first_entry (hv, hw, hz) e c = sym (one_found [h0, hv, hw, hz, zv] (use_numbers first [hv, hw, hz] [e], c))      (* |- v1 = v *)
        (* the value of the recursion at the leaf t, whose number is n, is what f gives at the number m of (x, t) *)
        fun at_leaf sets (hm, e) known fact l (h2, h4) =
          let val t = #1 (ends known)
              val c = impE (andE1 (shape 6 (sets @ sets_) [j, k] h4)) (base_input sets_ (vx1, t) l)
          in use_simulated sets_ fact (c, number_of_pair (sets @ sets_) (h2, known) (hm, e)) end

        val start = code_ (Call (f, [code_ (Arg 0, Zero)]), Zero)
        val next_value = Call (choice, [Arg 0, Call (f, [code_ (Arg 2, Succ Zero)]),
              Call (g, [code_ (code_ (Arg 2, Succ (Arg 0)),
                code_ (Call (look, [Call (difference, [Call (left_, [Succ (Arg 0)]), Arg 0]), Arg 1]),
                       Call (look, [Call (difference, [Call (right_, [Succ (Arg 0)]), Arg 0]), Arg 1])))])])
        val results = recursion 1 table (start, code_ (next_value, Arg 1))
          (fn hs => fn (hw, _, [c1, c2, c3]) =>
             let val (q, w) = (element (hd hs), element hw)
             in is_table_by (n0, q, w) (fn (h1, h2, h3, h4, h5) => by_numeral_cases (has vy1 vv1) zd
                  (fn e_d =>
                     let val hs' = closed_of [zi, zd, zv]
                         val e_i = same_numeral (zi, h0) (L.chain hs' [L.symmetric hs' (L.law_at L.plus_zero hs' [vi1] []), move (fn u =>
                             is (plus vi1 u) n0) e_d h1])
                         val sets = List.map member_set ([zi, zd, zv, hw] @ hs)
                         val e_t = same_tree (sets @ sets_) (move (has vt1) e_i h3, zero_number)
                         val h4 = move (fn u => computes rec_ (pair vx1 u) vy1) e_t h4
                         val e_v = first_entry (#value c2, h0, hw) (#fact c3) (move (fn u => finds p u w vv1) e_d h5)
                     in move (has vy1) (sym e_v) (at_leaf sets (#value c1, #fact c1) zero_number (#fact c2) T.zero_leaf (h2, h4)) end)
                  (fn (he, e_d) => let val hs' = closed_of [zi, he] val e = element he
                     in no_successor (has vy1 vv1) hs' (plus vi1 e) (L.chain hs' [L.symmetric hs' (L.law_at L.plus_succ hs' [vi1, e] []),
                          move (fn u => is (plus vi1 u) n0) e_d h1]) end)) end)
          (fn hs => fn hn => fn (hz, ih) => fn (hw, _, calls) =>
             let
               val [p1_, f_, p2_, l_, d1_, e1_, r_, d2_, e2_, p3_, p4_, g_, c_, p5_] = calls
               val (q, n, z, w) = (element (hd hs), element hn, element hz, element hw)
               val sn = succ n
               val hv' = #value c_ val v' = element hv'                (* the new entry *)
               val numbers = zi :: zd :: zv :: hn :: hz :: hw :: hS hn :: hd hs :: List.map #value calls
               val sets = List.map member_set numbers @ sets_
             in is_table_by (sn, q, w) (fn (h1, h2, h3, h4, h5) => by_numeral_cases (has vy1 vv1) zd
                  (fn e_d =>
                     let
                       val hs' = closed_of [zi, hn]
                       val e_i = same_numeral (zi, hS hn) (L.chain hs' [L.symmetric hs' (L.law_at L.plus_zero hs' [vi1] []), move (fn u =>
                           is (plus vi1 u) sn) e_d h1])
                       val h3 = move (has vt1) e_i h3
                       val e_v = first_entry (hv', hz, hw) (#fact p5_) (move (fn u => finds p u w vv1) e_d h5)
                       fun goal t = imps [has t sn, computes rec_ (pair vx1 t) vy1] (has vy1 v')
                       fun on t prove = let val (h, c) = (assume (has t sn), assume (computes rec_ (pair vx1 t) vy1)) in impIs [concl h, concl c] (prove (h,
                           c)) end
                       fun on_leaf l =
                         let val th = orE2 (open_def l)
                                   (let val e = assume (eq vt1 zero) in move goal (sym e) (on zero (fn (h, _) => raa (has vy1 v')
                                      (zero_is_no_next sets (same_number sets (zero_number, h))))) end)
                                   (let val e = assume (eq vt1 sign_one) in move goal (sym e) (on sign_one (fn (h, c) =>
                                      let val e_n = next_parts sets (same_number sets (h, one_number))          (* n = 0 *)
                                          val e_v = impE (andE1 (#fact c_)) e_n
                                      in move (has vy1) (sym e_v) (at_leaf sets (#value p1_, #fact p1_) one_number (#fact f_) T.one_leaf (h2, c)) end)) end)
                         in th end
                       fun on_pair (ha, hb) = let val (a, b) = (element ha, element hb) in on (pair a b) (fn (h, c) =>
                         with_numbers sets (ha, hb) h (fn (hma, h_a) => fn (hmb, h_b) => fn e =>
                           let
                             val smaller = use_numbers parts_are_smaller [hma, hmb, hn] [e]
                             val sets = member_set ha :: member_set hb :: sets
                             (* the result z' for a part of the tree is the entry of the table *)
                             fun entry (part : call, minus : call, look_ : call) (hm, h_m) below (sz, c') =
                               let val m = element (#value part) val hd_ = #value minus val d = element hd_
                                   val e_m = use_numbers (andE2 (andE2 (#fact part))) [hma, hmb] [e]            (* the part has the number m *)
                                   val (s, _) = ends h_m
                                   val e_n = members (below, fn (hr, e_r) =>
                                         let val e_r = move (fn u => is (plus u (element hr)) n) (sym e_m) e_r
                                         in move (fn u => is (plus m u) n) (sym (use_numbers (andE1 (#fact minus)) [hr] [e_r])) e_r end)
                                   val y' = case concl c' of Node (_, _, [Node (_, _, [_, Node (_, _, [_, y'])]), _]) => y' | _ => wrong ()
                               in use_table (sz :: sets) ih ([#value part, hd_, #value look_], [vx1, s, y']) [e_n, h2, move (has s) (sym e_m) h_m, c',
                                   #computes look_] end
                             val step = impE (at_with (List.map (is_set sets) [vx1, a, b]) [vx1, a, b] (andE2 (shape 6 sets [j,
                                 k] c))) (refl (pair vx1 (pair a b)))
                             val has_y = two_results step (fn h' =>
                               let val [s1, s2, k1, k2, k3] = parts 5 h' val sets = s1 :: s2 :: sets
                                   val both = number_of_pair sets (entry (l_, d1_, e1_) (hma, h_a) (andE1 smaller) (s1, k1),
                                                entry (r_, d2_, e2_) (hmb, h_b) (andE2 smaller) (s2, k2)) (#value p3_, #fact p3_)
                                   val input = number_of_pair sets (number_of_pair sets (h2, h) (#value p2_, #fact p2_), both) (#value p4_, #fact p4_)
                               in use_simulated sets (#fact g_) (k3, input) end)
                             val e_v = with_successors (hma, hmb, hS hn) e (fn (hm, e_n) => use_numbers (andE2 (#fact c_)) [hm]
                                 [next_parts (member_set hm :: sets) e_n])
                           in move (has vy1) (sym e_v) has_y end)) end
                       val ht = tree_with_number sets h3
                     in move (has vy1) (sym e_v) (impEs (T.by_tree_cases goal ht on_leaf on_pair) [h3, h4]) end)
                  (fn (he, e_d) => apply look [he, hz] (fn (hu, c, _) =>
                     let val hs' = closed_of [zi, he, hn] val e = element he
                         val one = succ n0
                         val e_n = L.law_at D.plus_cancels hs' [one, plus vi1 e, n] [L.chain hs' [L.calculate hs' (plus one (plus vi1 e)) (plus vi1 (succ e)),
                                     move (fn u => is (plus vi1 u) sn) e_d h1, L.calculate hs' sn (plus one n)]]
                         val c' = use_numbers next [he, hv', hz, hw, hu] [#fact p5_, c]
                         val e_v = sym (one_found [hS he, hu, hw, zv] (c', move (fn u => finds p u w vv1) e_d h5))      (* v1 = u *)
                     in move (has vy1) (sym e_v) (use_table sets ih ([zi, he, hu], [vx1, vt1, vy1]) [e_n, h2, h3, h4, c]) end))) end)

        val whole = Call (choice, [Call (before_, [Arg 0]), Call (f, [Arg 0]), Call (look, [Zero, Call (results, [Call (right_, [Arg 0]), Call (left_,
            [Arg 0])])])])
      in simulated_by rec_ whole (fn (hm, hw, [b_, f_, r_, l_, t_, e_, c_]) => fn (c, h) =>
           let
             val (m, w) = (element hm, element hw)
             val sets = List.map member_set (hm :: hw :: List.map #value [b_, f_, r_, l_, t_, e_, c_]) @ sets_
             fun goal x = imps [computes rec_ x vy1, has x m] (has vy1 w)
             fun on x prove = let val (c, h) = (assume (computes rec_ x vy1), assume (has x m)) in impIs [concl c, concl h] (prove (c, h)) end
             fun on_leaf l = on vx1 (fn (c, h) =>
               let val [p', t'] = [fresh (), fresh ()]
                   val base = close_def_with [p', t'] (T.base_input vx1) (orI1 (ex p' (ex t' (conjs [set (Var p'), T.leaf (Var t'),
                       eq vx1 (pair (Var p') (Var t'))]))) l)
                   val has_y = use_simulated sets (#fact f_) (impE (andE1 (shape 6 sets [j, k] c)) base, h)
                   fun number known e = same_number sets (move (fn u => has u m) e h, known)
                   val b_0 = T.leaf_cases l (fn e => impE (andE1 (#fact b_)) (number zero_number e))
                               (fn e => use_numbers (andE2 (#fact b_)) [h0] [number one_number e])
               in move (has vy1) (sym (impE (andE1 (#fact c_)) b_0)) has_y end)
             fun on_pair (ha, hb) = let val (a, b) = (element ha, element hb) in on (pair a b) (fn (c, h) =>
               with_numbers sets (ha, hb) h (fn (hma, h_a) => fn (hmb, h_b) => fn e =>
                 let
                   val sets = member_set ha :: member_set hb :: sets
                   fun is_part part = use_numbers (andE2 (andE2 (#fact part))) [hma, hmb] [e]
                   val i = element (#value r_)
                   val has_y = use_table sets (#fact t_) ([#value r_, h0, #value e_], [a, b, vy1])
                         [L.law_at L.plus_zero (closed_of [#value r_]) [i] [], move (has a) (sym (is_part l_)) h_a, move (has b) (sym (is_part r_)) h_b, c,
                             #computes e_]
                   val e_w = with_successors (hma, hmb, hm) e (fn (hm', e_m) =>
                         use_numbers (andE2 (#fact c_)) [hm'] [use_numbers (andE2 (#fact b_)) [hS hm'] [e_m]])
                 in move (has vy1) (sym e_w) has_y end)) end
           in impEs (T.by_tree_cases goal (tree_with_number sets h) on_leaf on_pair) [c, h] end) end)))))))))

    (* ---- each program on trees ---- *)
    val () = define_form ("agreesOnTreeNumbers", ["j", "p"], all_sets [x1, y1] (all_in i1 numerals (all_in d1 numerals
          (imps [computes vj vx1 vy1, has vx1 vi1, has vy1 vd1] (ncomputes vp (pair vi1 zero) vd1)))))
    val simulations = MKTDSFreshNames.given_consistency
      let fun two f [(h1, SOME p1), (h2, SOME p2)] = f ((h1, p1), (h2, p2)) | two _ _ = wrong ()
      in K.least_induction ("isProgramClosed", programs) simulation
           [fn hs => at_constant (#1 (hd hs)), fn _ => at_identity, fn _ => at_part 2 #1 left_exists, fn _ => at_part 3 #2 right_exists,
            two at_pairing, two at_after, two at_recursion] end
    val tree_programs_are_number_programs =
      let val hj = assume (mem vj programs)
          val th = with_function (1, allInE simulations hj) (fn f =>
            let val p' = element (#program f)
                val hs = [computes vj vx1 vy1, has vx1 vi1, has vy1 vd1]
                val [c, h, h'] = List.map assume hs
                val body = apply f [zi] (fn (hw, c', fact) =>
                      let val sets = member_set zi :: member_set zd :: member_set hw :: own_sets
                      in move (ncomputes p' (pair vi1 zero)) (same_number sets (use_simulated sets fact (c, h), h')) c' end)
            in exInI p (sy "agreesOnTreeNumbers" [vj, vp]) (#program f)
                 (close_def_with [x1, y1, i1, d1] (sy "agreesOnTreeNumbers" [vj, p']) (allSetIs [x1, y1] (all_numbers [i1, d1] (impIs hs body)))) end)
      in MKTDSFreshNames.given_consistency (allInI j programs th) end
  end
end;
