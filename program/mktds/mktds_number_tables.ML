(* program/mktds/mktds_number_tables.ML: the number of a pair as a primitive recursive function, and tables of numbers, in which an entry is found.
   Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_number_programs.ML.dev.md.

   A table with the first entry v and the rest w is the number of the pair (v, w). Entry d + 1 of it is entry d of w. *)
use "mktds/mktds_number_parts.ML";
structure MKTDSNumberTables =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSNumberPrograms MKTDSNumberCalculus MKTDSNumberParts
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure D = MKTDSArithmeticDivisibility
    structure L = MKTDSArithmeticLaws
    structure N = MKTDSArithmeticSets
    structure M = MKTDSArithmeticNumbers
    val (element, member_set, numerals, plus, times, succ) = (A.element, A.member_set, A.numerals, A.plus, A.times, A.succ)
    val [d1, v1, w1, n1, u1, r1, p1] = List.map V ["d1", "v1", "w3", "n1", "u1", "r1", "p1"]
    val [vd1, vv1, vw1, vn1, vu1, vr1, vp1] = List.map Var [d1, v1, w1, n1, u1, r1, p1]
    val vp = Var (V "p")
    val [hd1, hv1, hw1, hn1, hu1] = List.map (assume o is_number) [vd1, vv1, vw1, vn1, vu1]
    val code = M.code_pair
  in
    fun all_numbers xs th = List.foldr (fn (x, th) => allInI x numerals th) th xs
    fun use_numbers th hs premises = impEs (List.foldl (fn (h, th) => allInE th h) (L.renamed th) hs) premises
    fun has_value hs u use = members (allInE E.closed_terms_have_values (L.closed (closed_of hs) u), use)      (* a numeral k with |- PA proves u = k *)

    (* ---- the numbers of a pair and of its parts ---- *)
    val pair_fact = binary code
    val pair_exists = with_arithmetic (fn (plus_, times_) => 
      let val [a, b, s] = [Arg 0, Arg 1, Arg 2]
          (* [WHY] for a, b and s = a + b, so that the sum is not computed twice *)
          val inner = defined 3 (fn [a, _, s] => (fn w => is (succ (succ (plus (times s s) a))) w) | _ => raise MKTDS "pair_exists")
                (Succ (Succ (plus_ (times_ (s, s), a)))) (fn _ => fn (_, e, _) => e)
      in exists_function 2 pair_fact (defined 2 pair_fact (Call (inner, [a, b, plus_ (a, b)])) (fn hs => fn (hw, _, calls) =>
           let val {arguments, equations, fact, ...} = List.last calls val hs = closed_of (hw :: arguments @ hs)
           in L.chain hs [L.rewritten hs [List.last equations] (code (element (hd arguments)) (element (List.nth (arguments, 1)))), fact] end)) end)
    (* a and b are at most n, if n + 1 is the number of (a, b) *)
    fun at_most a n = ex_in r1 numerals (is (plus a vr1) n)
    val parts_are_smaller =
      let
        val (a, b, n) = (vv1, vw1, vn1)
        val hs0 = [hv1, hw1, hn1]
        val h = assume (is (code a b) (succ n))
        val (one, u, s) = (succ n0, M.number_pair a b, plus a b)
        val hs = closed_of hs0
        val e = L.law_at D.plus_cancels hs [one, succ u, n] [L.chain hs [L.calculate hs (plus one (succ u)) (code a b), h,
            L.calculate hs (succ n) (plus one n)]]
        (* |- some r. c + r = n, from |- PA proves S(u) = c + t, for a closed term t *)
        fun at hs c t e' = has_value hs t (fn (hr, er) => let val hs = closed_of (hr :: hs)
              in exInI r1 (is (plus c vr1) n) hr (L.chain hs [L.symmetric hs (L.rewritten hs [er] (plus c t)), L.symmetric hs e', e]) end)
        val first = at hs0 a (succ (times s s)) (L.calculate hs (succ u) (plus a (succ (times s s))))
        val second = has_value hs0 s (fn (hk, ek) => by_numeral_cases (at_most b n) hk
          (fn e_0 => let val hs = closed_of (hk :: hs0) val s_0 = move (fn w => is s w) e_0 ek val rest = plus (times s s) (plus a a)
             in at (hk :: hs0) b (succ rest) (L.chain hs [L.calculate hs (succ u) (plus (succ u) n0),
                  L.symmetric hs (L.law_at L.plus_equal hs [succ u, succ u, s, n0] [L.reflexive hs (succ u), s_0]),
                      L.calculate hs (plus (succ u) s) (plus b (succ rest))]) end)
          (fn (hm, e_m) => let val hs = closed_of (hm :: hk :: hs0) val m = element hm val s_m = move (fn w => is s w) e_m ek
               val u' = plus (times s (succ m)) (succ a) val rest = plus (times s m) (plus a a)
             in at (hm :: hk :: hs0) b (succ rest) (L.chain hs [L.calculate hs (succ u) (plus (times s s) (succ a)),
                  L.law_at L.plus_equal hs [times s s, times s (succ m), succ a, succ a]
                    [L.law_at L.times_equal hs [s, s, s, succ m] [L.reflexive hs s, s_m], L.reflexive hs (succ a)], L.calculate hs u' (plus b (succ rest))])
                        end))
      in MKTDSFreshNames.given_consistency (all_numbers [v1, w1, n1] (impI (concl h) (andI2 first second))) end

    (* ---- a function with one value ---- *)
    fun constant_fact k [_] w = eq w k | constant_fact _ _ _ = raise MKTDS "constant_fact"
    val constant_exists =        (* all k in numerals. some program has the value k everywhere *)
      let fun claim k = ex_in p1 number_programs (value_form 1 (constant_fact k) vp1)
          fun known_ (f : known) k = exInI p1 (value_form 1 (constant_fact k) vp1) (#program f) (#law f)
      in E.numeral_induction (n1, claim) (known_ (defined 1 (constant_fact n0) Zero (fn _ => fn _ => refl n0)) n0)
           (fn (hk, ih) => with_function (1, ih) (fn f => let val k = succ (element hk)
              in known_ (defined 1 (constant_fact k) (Succ (Call (f, [Arg 0]))) (fn _ => fn (_, _, calls) => cong succ (#fact (hd calls)))) k end)) end
    fun with_constant hk use = with_function (1, allInE (L.renamed constant_exists) hk) use

    (* ---- the entry d of a table ---- *)
    fun finds p d n v = ncomputes p (pair d (pair n zero)) v
    val () = define_form ("isNumberLookup", ["p"], conjs
      [all_in d1 numerals (all_in n1 numerals (ex_in v1 numerals (finds vp vd1 vn1 vv1))),
       all_in v1 numerals (all_in w1 numerals (all_in n1 numerals (imp (is (code vv1 vw1) vn1) (finds vp n0 vn1 vv1)))),
       all_in d1 numerals (all_in v1 numerals (all_in w1 numerals (all_in n1 numerals (all_in u1 numerals
         (imps [is (code vv1 vw1) vn1, finds vp vd1 vw1 vu1] (finds vp (succ vd1) vn1 vu1))))))])
    val lookup_exists = with_function (1, left_exists) (fn left_ => with_function (1, right_exists) (fn right_ =>
      let
        val gh = (Arg 0, Call (right_, [Arg 1]))
        val rests = recursion 1 (fn _ => fn _ => eq zero zero) gh (fn _ => fn _ => refl zero) (fn _ => fn _ => fn _ => fn _ => refl zero)
        val hp = #program rests val p = element hp
        val h = assume (is (code vv1 vw1) vn1)
        fun same hs cs = one_value (hp :: hs) cs
        (* the d-th rest of w is the rest d + 1 of n = (v, w) *)
        fun shifted d = all_in w1 numerals (all_in v1 numerals (all_in n1 numerals (all_in u1 numerals
              (imps [is (code vv1 vw1) vn1, finds p d vw1 vu1] (finds p (succ d) vn1 vu1)))))
        fun shift d prove = let val c = assume (finds p d vw1 vu1) in all_numbers [w1, v1, n1, u1] (impIs [concl h, concl c] (prove c)) end
        val at_zero = shift n0 (fn c => value_at_zero gh [hw1] (fn (_, c0, _, _) => value_at_zero gh [hn1] (fn (hz, c1, _, _) =>
          value_at_next gh [hn1] h0 (hz, c1) (fn (hx, c2, _, calls) =>
            (* the rest of n is w, and this is u *)
            let val e = use_numbers (andE2 (andE2 (#fact (hd calls)))) [hv1, hw1] [h]
            in move (finds p (succ n0) vn1) (trans e (same [h0, no_numbers, hw1, hu1, hn1] (c0, c))) c2 end))))
        fun at_next (hd_, ih) = shift (succ (element hd_)) (fn c => apply rests [hd_, hw1] (fn (hz, cz, _) =>
          let val c_n = use_numbers ih [hw1, hv1, hn1, hz] [h, cz]
          in value_at_next gh [hn1] (hS hd_) (hz, c_n) (fn (hy, c'', _, calls) => value_at_next gh [hw1] hd_ (hz, cz) (fn (hx', c3, _, calls') =>
               let val e1 = one_value [#program right_, hz, no_numbers, hy, hx'] (#computes (hd calls), #computes (hd calls'))
                   val e2 = same [hS hd_, no_numbers, hw1, hx', hu1] (c3, c)
               in move (finds p (succ (succ (element hd_))) vn1) (trans e1 e2) c'' end)) end))
        val shift_law = E.numeral_induction (d1, shifted) at_zero at_next
        val entry = Call (left_, [Call (rests, [Arg 0, Arg 1])])
        val hq = program_of entry val q = element hq
        val total = all_numbers [d1, n1] (eval [hd1, hn1] entry (fn (hv, c, _, _) => exInI v1 (finds q vd1 vn1 vv1) hv c))
        val first = all_numbers [v1, w1, n1] (impI (concl h) (eval [h0, hn1] entry (fn (hx, c, _, [c1, c2]) => value_at_zero gh [hn1] (fn (_, c0, _, _) =>
              let val e = same [h0, no_numbers, #value c1, hn1] (#computes c1, c0)          (* the rest 0 of n is n *)
                  val h' = move (fn w => is (code vv1 vw1) w) (sym e) h
              in move (finds q n0 vn1) (use_numbers (andE2 (andE2 (#fact c2))) [hv1, hw1] [h']) c end))))
        val next = let val c = assume (finds q vd1 vw1 vu1) in all_numbers [d1, v1, w1, n1, u1] (impIs [concl h, concl c]
              (eval [hd1, hw1] entry (fn (hx, cx, _, [c1, c2]) => eval [hS hd1, hn1] entry (fn (hy, cy, _, [c3, c4]) =>
                 let val all = [hd1, hS hd1, no_numbers, hw1, hn1, hx, hy, hu1, #value c1, #value c3]
                     val c_shift = use_numbers (allInE shift_law hd1) [hw1, hv1, hn1, #value c1] [h, #computes c1]
                     val e = same all (#computes c3, c_shift)
                     val c4' = move (fn w => ncomputes (element (#program left_)) (pair w zero) (element hy)) e (#computes c4)
                     val e1 = one_value (#program left_ :: all) (c4', #computes c2)
                 in move (finds q (succ vd1) vn1) (trans e1 (one_value (hq :: all) (cx, c))) cy end)))) end
      in MKTDSFreshNames.given_consistency (exInI p1 (sy "isNumberLookup" [vp1]) hq (close_def_with [d1, n1, v1, w1, u1] (sy "isNumberLookup" [q])
           (andIs [total, first, next]))) end))
  end
end;
