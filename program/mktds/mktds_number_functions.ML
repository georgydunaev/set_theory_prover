(* program/mktds/mktds_number_functions.ML: a function from numerals to numerals is primitive recursive as a function on trees exactly if it is one of the usual
   primitive recursive functions of numbers. Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_number_programs.ML.dev.md. *)
use "mktds/mktds_number_tree_programs.ML";
use "mktds/mktds_number_simulation.ML";
use "mktds/mktds_recursive_selector.ML";
structure MKTDSNumberFunctions =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    open MKTDSNumberPrograms MKTDSNumberCalculus MKTDSNumberParts MKTDSNumberTables MKTDSNumberSimulation
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure D = MKTDSArithmeticDivisibility
    structure L = MKTDSArithmeticLaws
    structure N = MKTDSArithmeticSets
    structure M = MKTDSArithmeticNumbers
    structure P = MKTDSProgramSteps
    structure T = MKTDSTreePrograms
    val (element, member_set, numerals, plus, succ, has) = (A.element, A.member_set, A.numerals, A.plus, A.succ, M.has)
    val [m1, n1, r1, p1, g, j] = List.map V ["m9", "n1", "r1", "p1", "g", "j"]
    val [vm1, vn1, vr1, vp1, vg, vj] = List.map Var [m1, n1, r1, p1, g, j]
    val [zm, zn, zr] = List.map (assume o is_number) [vm1, vn1, vr1]
    fun wrong _ = raise MKTDS "number_functions"
    fun no_successor goal hs r e = N.absurd goal (L.law_at D.succ_not_zero hs [r] [e])       (* from S(r) = 0 *)
    fun sets_of hs = List.map member_set hs
    val h1 = hS h0
  in
    (* ---- 0 exactly if the two numbers are equal ---- *)
    fun equal_fact [a, b] w = conj (imp (eq a b) (eq w n0)) (imp (eq w n0) (eq a b)) | equal_fact _ _ = wrong ()
    val equal_exists = with_sum (fn plus_ => with_function (2, difference_exists) (fn difference =>
      exists_function 2 equal_fact (defined 2 equal_fact (plus_ (Call (difference, [Arg 0, Arg 1]), Call (difference, [Arg 1, Arg 0])))
        (fn hs => fn (hw, e, [c1, c2]) =>
          let
            val (ha, hb) = (hd hs, List.last hs) val (a, b, w) = (element ha, element hb, element hw)
            val (hx, hy) = (#value c1, #value c2) val (x, y) = (element hx, element hy)
            val all = [ha, hb, hw, hx, hy] val hs = closed_of all
            val (e1, e2) = (assume (eq a b), assume (eq w n0))
            val self = L.law_at L.plus_zero hs [a] []                       (* a + 0 = a *)
            val x_0 = use_numbers (andE1 (#fact c1)) [h0] [move (fn u => is (plus a n0) u) e1 self]
            val y_0 = use_numbers (andE1 (#fact c2)) [h0] [move (fn u => is (plus u n0) a) e1 self]
            val w_0 = same_numeral (hw, h0) (L.chain hs [L.symmetric hs e, move (fn u => is (plus x u) n0) (sym y_0)
                        (move (fn u => is (plus u n0) n0) (sym x_0) (L.law_at L.plus_zero hs [n0] []))])
            val sum_0 = move (fn u => is (plus x y) u) e2 e
            (* a + k = b makes the first difference k, and b + S(k) = a the second one S(k) *)
            val compared = allInE (allInE (L.renamed D.numerals_compare) hb) ha
            fun case_ i = case concl compared of Node ("Or", _, ps) => List.nth (ps, i) | _ => wrong ()
            fun zero_or_not (hk, e_k) on_zero = by_numeral_cases (eq a b) hk on_zero (fn (hi, e_i) => let val hs = closed_of (hi :: hk :: all)
                  in no_successor (eq a b) hs (plus (element hi) y) (L.chain hs [L.symmetric hs (L.law_at L.succ_plus hs [element hi, y] []),
                       move (fn u => is (plus u y) n0) (trans e_k e_i) sum_0]) end)
            val th1 = members (assume (case_ 0), fn (hk, e_k) => zero_or_not (hk, use_numbers (andE1 (#fact c1)) [hk] [e_k]) (fn e_0 =>
                  same_numeral (ha, hb) (L.chain hs [L.symmetric hs self, move (fn u => is (plus a u) b) e_0 e_k])))
            val th2 = members (assume (case_ 1), fn (hk, e_k) =>
                  let val e_y = use_numbers (andE1 (#fact c2)) [hS hk] [e_k] val hs = closed_of (hk :: all) val k = element hk
                  in no_successor (eq a b) hs (plus x k) (L.chain hs [L.symmetric hs (L.law_at L.plus_succ hs [x, k] []), move (fn u =>
                      is (plus x u) n0) e_y sum_0]) end)
          in andI2 (impI (concl e1) w_0) (impI (concl e2) (orE2 compared th1 th2)) end))))

    (* ---- the number of the numeral n, as a tree ---- *)
    fun numeral_fact [n] w = conj (has n w) (at_most n w) | numeral_fact _ _ = wrong ()
    val numeral_exists =
      let val zero_tree = M.tree [] A.pa_zero
          val (left_part, sign) = case definiens (P.succ_parts vn1) of Node (_, _, [s, Node (_, _, [t, _])]) => (s, t) | _ => wrong ()
          fun with_known u use = members (allInE M.trees_have_numbers (M.tree [] u), fn (hk, h) => with_constant hk (fn f => use (hk, h, f)))
      in with_function (2, pair_exists) (fn pair_ => with_known A.pa_zero (fn (hz, h_z, zero_) => with_known left_part (fn (ha, h_a, a_) => with_known sign
          (fn (hb, h_b, b_) =>
           exists_function 1 numeral_fact (recursion 0 numeral_fact (Call (zero_, [Zero]), Call (pair_, [Call (a_, [Arg 0]), Call (pair_, [Call (b_,
               [Arg 0]), Arg 1])]))
             (fn _ => fn (hw, _, [c]) => let val e = sym (#fact c)
                in move (numeral_fact [n0]) e (andI2 h_z (exInI r1 (is (plus n0 vr1) (element hz)) hz (L.law_at L.zero_plus (closed_of [hz]) [element hz]
                    []))) end)
             (fn _ => fn hn => fn (hz, ih) => fn (hw, _, [c1, c2, c3, c4]) =>
                let
                  val (n, z, w) = (element hn, element hz, element hw)
                  val h_a = move (has left_part) (sym (#fact c1)) h_a
                  val h_b = move (has sign) (sym (#fact c2)) h_b
                  val sets = sets_of [hn, hz, hw, #value c1, #value c2, #value c3]
                  val h_in = number_of_pair sets (h_b, andE1 ih) (#value c3, #fact c3)
                  val h_n = move (fn u => has u w) (sym (P.succ_parts n)) (number_of_pair sets (h_a, h_in) (hw, #fact c4))
                  (* n <= z < c3 < w, for the number c3 of the right part *)
                  fun below (hs, e) (hx, ex_) goal prove = with_successors (hd hs, List.nth (hs, 1), hx) e (fn (hk, e_k) =>     (* x = S(S(k)) *)
                        members (andE2 (use_numbers parts_are_smaller [hd hs, List.nth (hs, 1), hS hk] [move (fn u =>
                            is (M.code_pair (element (hd hs)) (element (List.nth (hs, 1)))) u) e_k e]),
                          fn (hr, e_r) => prove (hS hk, e_k, hr, e_r)))
                  val goal = at_most (succ n) w
                  val c3v = #value c3
                  val bound = members (andE2 ih, fn (hr, e_r) => below ([#value c2, hz], #fact c3) (c3v, ()) goal (fn (hk, e_k, hs_, e_s) =>
                        below ([#value c1, c3v], #fact c4) (hw, ()) goal (fn (hl, e_l, ht, e_t) =>
                          let
                            val [r, k, s, l, t] = List.map element [hr, hk, hs_, hl, ht]
                            val hs = closed_of [hn, hz, hw, c3v, hr, hk, hs_, hl, ht]
                            val e_t = move (fn u => is (plus u t) l) e_k e_t                 (* S(k) + t = l, and w = S(l) *)
                            val rest = plus (plus r s) (succ t)
                            val e = L.chain hs [L.calculate hs (plus (succ n) rest) (succ (plus (succ (plus (plus n r) s)) t)),
                                      L.rewritten hs [e_r] (succ (plus (succ (plus (plus n r) s)) t)), L.rewritten hs [e_s] (succ (plus (succ (plus z s)) t)),
                                      L.rewritten hs [e_t] (succ (plus (succ k) t))]
                          in has_value [hr, hs_, ht] rest (fn (hx, e_x) => let val hs = closed_of [hx, hn, hz, hw, c3v, hr, hk, hs_, hl, ht]
                               in exInI r1 (is (plus (succ n) vr1) w) hx (move (is (plus (succ n) (element hx))) (sym e_l)
                                    (L.chain hs [L.symmetric hs (L.rewritten hs [e_x] (plus (succ n) rest)), e])) end) end)))
                in andI2 h_n bound end))))))
      end

    (* ---- the numeral with a given number, by a search below n ---- *)
    fun search_fact [n, k] w = all_in m1 numerals (all_in r1 numerals (imps [has vm1 k, is (plus vm1 (succ vr1)) n] (eq w vm1))) | search_fact _ _ = wrong ()
    val search_exists = with_function (1, numeral_exists) (fn number_ => with_function (2, equal_exists) (fn equal_ => with_function (3, choice_exists)
        (fn choice =>
      let fun prove n k body = let val (h, e) = (assume (has vm1 k), assume (is (plus vm1 (succ vr1)) n)) in all_numbers [m1, r1] (impIs [concl h,
          concl e] (body (h, e))) end
      in exists_function 2 search_fact (recursion 1 search_fact (Zero, Call (choice, [Call (equal_, [Call (number_, [Arg 0]), Arg 2]), Arg 0, Arg 1]))
        (fn hs => fn (hw, _, _) => prove n0 (element (hd hs)) (fn (_, e) => let val hs = closed_of [zm, zr]
           in no_successor (eq (element hw) vm1) hs (plus vm1 vr1) (L.chain hs [L.symmetric hs (L.law_at L.plus_succ hs [vm1, vr1] []), e]) end))
        (fn hs => fn hn => fn (hz, ih) => fn (hw, _, [c1, c2, c3]) =>
           let val hk = hd hs val [n, z, w, k, x] = List.map element [hn, hz, hw, hk, #value c1]
               val sets = sets_of [zm, zr, hn, hz, hw, hk, #value c1, #value c2]
               val h_n = andE1 (#fact c1)                       (* n has the number x *)
               val goal = eq w vm1
           in prove (succ n) k (fn (h, e) =>
                let
                  val hs = closed_of [zm, zr, hn]
                  val one = succ n0
                  val e = L.law_at D.plus_cancels hs [one, plus vm1 vr1, n] [L.chain hs [L.calculate hs (plus one (plus vm1 vr1)) (plus vm1 (succ vr1)), e,
                            L.calculate hs (succ n) (plus one n)]]
                in by_numeral_cases goal zr
                     (fn e_0 =>
                        let val e_n = same_numeral (hn, zm) (L.chain hs [L.symmetric hs (move (fn u => is (plus vm1 u) n) e_0 e), L.law_at L.plus_zero hs
                            [vm1] []])
                            val e_x = same_number sets (h_n, move (fn u => has u k) (sym e_n) h)                    (* x = k *)
                        in trans (impE (andE1 (#fact c3)) (impE (andE1 (#fact c2)) e_x)) e_n end)
                     (fn (hs_, e_s) =>
                        let val e_z = use_numbers ih [zm, hs_] [h, move (fn u => is (plus vm1 u) n) e_s e]            (* z = m *)
                        in by_numeral_cases goal (#value c2)
                             (fn t_0 => let val e_x = impE (andE2 (#fact c2)) t_0
                                        in trans (impE (andE1 (#fact c3)) t_0) (same_tree sets (move (has n) e_x h_n, h)) end)
                             (fn (hr, e_r) => trans (use_numbers (andE2 (#fact c3)) [hr] [e_r]) e_z) end) end) end)) end)))

    (* ---- functions from numerals to numerals ---- *)
    val () = List.app define_form
      [("isNumberRecursive", ["g"], ex_in p1 number_programs (all_in n1 numerals (ncomputes vp1 (pair vn1 zero) (sy "value" [vg, vn1])))),
       ("isNumeralFunction", ["g"], all_in n1 numerals (is_number (sy "value" [vg, vn1])))]
    fun number_recursive g = sy "isNumberRecursive" [g]
    fun primitive_recursive g = sy "isPrimitiveRecursive" [g, numerals]
    val primitive_recursion_on_numbers =
      let
        val v = sy "value" [vg, vn1]
        val h = assume (sy "isNumeralFunction" [vg])
        val hv = allInE (open_def h) zn
        val tn = allInE T.numerals_are_trees zn
        val (h1, h2) = (assume (primitive_recursive vg), assume (number_recursive vg))
        fun goal p = all_in n1 numerals (ncomputes p (pair vn1 zero) v)
        val first = members (open_def_with [fresh (), fresh ()] h1, fn (hj, c) => with_function (1, allInE simulations hj) (fn f =>
          with_function (1, numeral_exists) (fn number_ => with_function (2, search_exists) (fn search =>
            (* the number k of the value is found, and then the value itself below k + 1 *)
            let val inner = Call (f, [Call (number_, [Arg 0])])
                val again = value_law 2 (fn [n, k] => search_fact [n, k] | _ => wrong ()) (#program search) (fn hs => fn use => apply search hs use)
                val twice = defined 1 (fn [k] => search_fact [succ k, k] | _ => wrong ()) (Call (again, [Succ (Arg 0), Arg 0])) (fn _ => fn (_, _, calls) =>
                    #fact (hd calls))
                val e = Call (twice, [inner])
                val body = eval [zn] e (fn (hw, c_w, _, [c1, c2, c3]) =>
                  let val sets = sets_of [zn, hw, hv, #value c1, #value c2]
                      val (x, k) = (element (#value c1), element (#value c2))
                      val h_k = impEs (at_with (List.map (is_set sets) [vn1, v]) [vn1, v] (#fact c2)) [allInE c zn,
                          andE1 (#fact c1)]     (* the value has the number k *)
                      val e_v = apply number_ [hv] (fn (hy, _, fact) =>
                            let val e_k = same_number (member_set hy :: sets) (andE1 fact, h_k)
                            in members (move (at_most v) e_k (andE2 fact), fn (hr, e_r) =>
                                 let val hs = closed_of [hv, hr, #value c2] val r = element hr
                                 in use_numbers (#fact c3) [hv, hr] [h_k, L.chain hs [L.law_at L.plus_succ hs [v, r] [], L.rewritten hs
                                     [e_r] (succ (plus v r))]] end) end)
                  in move (ncomputes (element (program_of e)) (pair vn1 zero)) e_v c_w end)
            in close_def_with [p1, n1] (number_recursive vg) (exInI p1 (goal vp1) (program_of e) (all_numbers [n1] body)) end))))
        val second = members (open_def_with [fresh (), fresh ()] h2, fn (hp, c) =>
            members (allInE MKTDSNumberTreePrograms.number_programs_are_tree_programs hp, fn (hq, law) =>
            let val c' = impE (at_with (sets_of [zn, hv] @ [is_set (sets_of [zn]) (pair vn1 zero)]) [pair vn1 zero, v] law) (allInE c zn)
                val hx = M.tree [tn] (pair vn1 zero)
                val r = P.after tn (P.both tn (P.input tn) (P.constant tn (M.tree [] zero))) (hq, allInE T.numerals_are_trees hv, c')
            in close_def_with [j, n1] (primitive_recursive vg) (exInI j (all_in n1 numerals (T.computes vj vn1 v)) (#program r) (all_numbers
                [n1] (#computes r))) end))
      in MKTDSFreshNames.given_consistency (allI g (impI (concl h) (iffI (impI (concl h1) first) (impI (concl h2) second)))) end

    (* ---- the selector for the consistency of PA ---- *)
    val selector = sy "least_proof_selector" []
    val selector_is_number_recursive =
      let val h = close_def_with [n1] (sy "isNumeralFunction" [selector])
                    (all_numbers [n1] (andE1 (allInE (L.renamed MKTDSRecursiveSelector.selector_gives_least_proofs) zn)))
      in impE (iffE1 (impE (allE selector primitive_recursion_on_numbers) h)) MKTDSRecursiveSelector.selector_is_primitive_recursive end
  end
end;
