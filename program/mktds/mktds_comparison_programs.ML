(* program/mktds/mktds_comparison_programs.ML: programs that compare numerals, and so decide equations between terms with values. Untrusted: every theorem is a
   value of MKTDSPedestal.thm. Choices: mktds_decision_programs.ML.dev.md. *)
use "mktds/mktds_numeral_programs.ML";
structure MKTDSComparisonPrograms =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSProgramSteps MKTDSProofContexts MKTDSDecisionPrograms MKTDSNumeralPrograms
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure M = MKTDSArithmeticNumbers
    structure T = MKTDSTreePrograms
    structure X = MKTDSExtensionArithmetic
    structure Y = MKTDSExtensionNumeralSums
    val (element, member_set, trees, pa, programs, numerals) = (A.element, A.member_set, M.trees, A.pa, T.programs, A.numerals)
    val (plus, times, succ, equal, zero_) = (A.plus, A.times, A.succ, A.equal, A.pa_zero)
    val [m, n, k, d', w, t'] = List.map V ["m", "n", "k", "d'", "w", "t'"]
    val [vm, vn, vk, vd', vw, vt'] = List.map Var [m, n, k, d', w, t']
    fun tree_of h = allInE T.numerals_are_trees h
  in
    (* ---- the two forms of a numeral ---- *)
    val numeral_cases =
      let fun q u = disj (eq u zero_) (ex_in k numerals (eq u (succ vk)))
      in E.numeral_induction (n, q) (orI1 (ex_in k numerals (eq zero_ (succ vk))) (refl zero_))
           (fn (hm, _) => let val u = succ (element hm) in orI2 (eq u zero_) (exInI k (eq u (succ vk)) hm (refl u)) end) end
    fun by_numeral_cases hn use_zero use_next =
      let val th = allInE (MKTDSArithmeticLaws.renamed numeral_cases) hn
      in case concl th of Node (_, _, [p, q]) => orE2 th (use_zero (assume p)) (members (assume q, use_next)) | _ => wrong () end

    (* ---- the comparison of k and n ----
       (∅, (d, u)): u proves k + d = n; ((∅, ∅), (d, u)): u proves n + S(d) = k *)
    fun compared (m, x, w) flag f = ex_in d' numerals (ex_in u trees (conj (eq w (pair flag (pair vd' vu))) (under m x (f vd') vu)))
    fun at_most_form (k, n) d = equal (plus k d) n
    fun more_form (k, n) d = equal (plus n (succ d)) k
    val () = define_form ("isComparisonUnder", ["m", "x", "k", "n", "w"],
      disj (compared (vm, vx, vw) yes (at_most_form (vk, vn))) (compared (vm, vx, vw) no (more_form (vk, vn))))
    fun comparison_under m x k n w = sy "isComparisonUnder" [m, x, k, n, w]
    fun comparison_result hi (m, x, k, n) flag (rd, hd_) (r : run, holds) =
      let val rw = both hi (constant hi (M.tree [] flag)) (both hi rd r) val w = result_of rw val (d0, u0) = (element hd_, result_of r)
          fun inner flag f d u = conj (eq w (pair flag (pair d u))) (under m x (f d) u)
          val (d, u) = (fresh (), fresh ())
          fun text flag f = ex_in d numerals (ex_in u trees (inner flag f (Var d) (Var u)))
          val (yes_, no_) = (text yes (at_most_form (k, n)), text no (more_form (k, n)))
          val f = if flag = yes then at_most_form (k, n) else more_form (k, n)
          val th = exInI d (ex_in u trees (inner flag f (Var d) (Var u))) hd_ (exInI u (inner flag f d0 (Var u)) (#result r) (andI2 (refl w) holds))
      in (rw, close_def_with [d, u] (comparison_under m x k n w) (if flag = yes then orI1 no_ th else orI2 yes_ th)) end
    (* An outcome is what a program does with (d, u) in one of three cases: real gets the runs of a numeral and of the proof, with the facts about them, and gives a run
       and a fact about its result to its last argument; other gives the same program where the case is another one.
       three_ways: for |- isComparisonUnder(m, x, k, n, w) and the run r of w: equal gets the proof of k + 0 = n, less gets d with k + S(d) = n, and more
       gets d with n + S(d) = k *)
    type outcome = {other : run -> run -> run, real : run * thm -> run * thm -> (run * thm -> thm) -> thm}
    fun three_ways hi (r : run) h (equal_ : outcome, less : outcome, more : outcome) done =
      let
        val (right_, left_) = (T.program 3 [], T.program 2 [])
        val zero_run = constant hi (M.tree [] zero_)
        fun case_ is_yes p = members (assume p, fn (hd_, h) => members (h, fn (hu, h) =>
          let
            val d = element hd_ val td = tree_of hd_
            val (flag, side) = if is_yes then (hyes, zero_side) else (hno, no_side)
            val hdu = M.tree [td, hu] (pair d (element hu))
            val r' = renamed_result (andE1 h) r
            val (rf, rdu) = (left hi r' (flag, hdu), right hi r' (flag, hdu))
            val (rd, ru) = (left hi rdu (td, hu), right hi rdu (td, hu))
            (* tag: the run of the first part of d, with its side; before_: the run of the numeral before d; which case it is *)
            fun finish (tag, side2) before_ real =
              let val (o1, o2, o3) = (fn () => #other equal_ zero_run ru, fn () => #other less before_ ru, fn () => #other more rd ru)
                  fun out (o1, o2, o3) = choose hi rf (choose hi tag (o1, o2) side2, o3) side
              in real (fn 1 => (fn (r, f) => done (out (r, o2 (), o3 ()), f)) | 2 => (fn (r, f) => done (out (o1 (), r, o3 ()), f)) | _ => (fn (r, f) => done (out (o1 (), o2 (), r), f))) end
            fun is_more k_ = #real more (rd, hd_) (ru, andE2 h) (k_ 3)
          in by_numeral_cases hd_
               (fn e =>
                 let
                   val e' = trans e zero_parts
                   val (t1, t2) = case definiens e' of Node (_, _, [a, b]) => (M.tree [] a, M.tree [] b) | _ => wrong ()
                   val rd' = renamed_result e' rd
                 in finish (left hi rd' (t1, t2), Leaf T.one_leaf) (guessed hi (right hi rd' (t1, t2)) right_)
                      (fn k_ => if is_yes then #real equal_ (zero_run, E.zero_numeral) (ru, move (fn u => under_of h u) e (andE2 h)) (k_ 1) else is_more k_) end)
               (fn (hb, e) =>
                 let
                   val e' = trans e (succ_parts (element hb))
                   val tb = tree_of hb
                   val (t1, t2, sign) = case definiens e' of Node (_, _, [a, b as Node (_, _, [s, _])]) => (M.tree [] a, M.tree [tb] b, M.tree [] s) | _ => wrong ()
                   val rd' = renamed_result e' rd
                 in finish (left hi rd' (t1, t2), no_side) (right hi (right hi rd' (t1, t2)) (sign, tb))
                      (fn k_ => if is_yes then #real less (right hi (right hi rd' (t1, t2)) (sign, tb), hb) (ru, move (fn u => under_of h u) e (andE2 h)) (k_ 2) else is_more k_) end)
          end))
        (* the fact of h with u for its numeral d *)
        and under_of h u = case concl (andE2 h) of
            Node (f, xs, [m, x, Node (g, _, [Node (g', _, [k, _]), n]), v]) => Node (f, xs, [m, x, Node (g, [], [Node (g', [], [k, u]), n]), v]) | _ => wrong ()
        val th = open_def h
      in case concl th of Node (_, _, [p, q]) => orE2 th (case_ true p) (case_ false q) | _ => wrong () end
    (* an outcome from a rule: input: the runs that the rule gets besides x and the proof, from the run of the numeral; after_: from the run of the proof *)
    fun rule_outcome hi rx (r as (hk, _) : thm * thm) (numbers : run * thm -> (run * thm) list) (output : run -> run -> run) fact : outcome =
      {other = fn rd => fn ru => output rd (guessed hi (rule_input hi rx (numbers (rd, refl zero)) [ru]) hk),
       real = fn (rd, hd_) => fn (ru, h) => fn use => use_rule_with hi r rx (numbers (rd, hd_)) [ru] [h] (fn (r, holds) => use (output rd r, fact (rd, hd_) (r, holds)))}

    (* ---- the program ---- *)
    val hx = assume (is_tree vx)
    val [hn, hk, hd_] = List.map (fn v => assume (mem v numerals)) [vn, vk, vd']
    val hm' = assume (mem (Var (V "m'")) numerals) val hv' = assume (is_tree (Var (V "v'")))
    val vm' = element hm' val vv' = element hv'
    val h_context = assume (context vm)
    val [compare_zero, compare_equal, compare_less, compare_more] =
      [equation 1 (equal (plus zero_ xw) xw),
       sentence 2 (oimp (equal (plus xw zero_) xt) (equal (plus xt (succ zero_)) (succ xw))) (fn (hs, eqs) => fn q => Y.ring_goal hs (List.map sym eqs) q),
       equation 3 (oimp (equal (plus xw (succ xu)) xt) (equal (plus (succ xw) xu) xt)),
       equation 3 (oimp (equal (plus xt (succ xu)) xw) (equal (plus xt (succ (succ xu))) (succ xw)))]
    fun arguments hs = List.map numeral_argument hs
    val comparison_program =           (* some p in programs. for all x in trees and n, k in numerals, p gives for ((x, n), k) the comparison of k and n *)
      for_contexts (open_context h_context (fn opened =>
        with_sentence opened compare_zero (fn z => with_sentence opened compare_equal (fn s1 => with_sentence opened compare_less (fn s2 => with_sentence opened compare_more (fn s3 =>
          let
            val phi = fn k => comparison_under vm vx k vn
            val base = exists_program [hx, hn] [] (tuple [vx, vn]) (phi zero_) (fn (hi, [rx, rn]) => (fn done =>
                  derive_in (place_of hi rx [rn] [] opened) (instantiated z (arguments [hn])) (fn j =>
                    done (comparison_result hi (vm, vx, zero_, vn) yes (rn, hn) (#proof j, #holds j)))) | _ => wrong)
            val S = succ
            fun rule_ hs p q s = rule_with opened hs [] [p] q (fn js => detached (instantiated s (arguments ([hm', hn] @ List.drop (hs, 2)))) js)
          in members (rule_ [hn, hm'] (at_most_form (vm', vn) zero_) (more_form (S vm', vn) zero_) s1, fn r1 =>
             members (rule_ [hn, hm', hd_] (at_most_form (vm', vn) (S vd')) (at_most_form (S vm', vn) vd') s2, fn r2 =>
             members (rule_ [hn, hm', hd_] (more_form (vm', vn) vd') (more_form (S vm', vn) (S vd')) s3, fn r3 =>
             let
               val ih = assume (phi vm' vv')
               val step = exists_program [hx, hn, hm', hv'] [concl ih] (step_input [hx, hn]) (phi (S vm')) (fn (hi, [rx, rn, rm, rv]) => (fn done =>
                 let
                   val at_ = (vm, vx, S vm', vn)
                   val two = [(rn, hn), (rm, hm')]
                   val zero_run = (constant hi (M.tree [] zero_), E.zero_numeral)
                   fun flagged flag rd r = both hi (constant hi (M.tree [] flag)) (both hi rd r)
                   fun fact flag number (rd, hd_) (r, holds) = #2 (comparison_result hi at_ flag (number (rd, hd_)) (r, holds))
                   fun S_run rd = run_for hi [rd] [] (S (result_of rd))
                 in three_ways hi rv ih
                      (rule_outcome hi rx r1 (fn _ => two) (fn _ => flagged no (#1 zero_run)) (fact no (fn _ => zero_run)),
                       rule_outcome hi rx r2 (fn d => two @ [d]) (flagged yes) (fact yes (fn d => d)),
                       rule_outcome hi rx r3 (fn d => two @ [d]) (fn rd => flagged no (S_run rd)) (fact no (fn (rd, h) => (S_run rd, E.succ_numeral h)))) done end) | _ => wrong)
             in loop [hx, hn] [] phi base step end))) end))))))

    (* ---- equations between terms with values ---- *)
    val x_domain = assume (mem vx vd) val h_domain = assume (sub vd trees)
    val tx = allInE (open_def h_domain) x_domain
    val [s1, s2] = List.map V ["s1", "s2"] val [vs1, vs2] = List.map Var [s1, s2]
    val [h1, h2] = List.map (assume o inner_term) [vs1, vs2]
    val [e1, e2] = List.map (assume o evaluable vm vd) [vs1, vs2]
    val by_equal = fn q => fn p => oimp (equal xw xu) (oimp (equal xt xy) (oimp p q))
    val [equal_values, less_values, more_values] =
      [sentence 4 (by_equal (equal xw xt) (equal (plus xu zero_) xy)) (fn (hs, [a, b, c]) => (fn q => Y.ring_goal hs [a, sym b, c] q) | _ => wrong),
       sentence 5 (by_equal (oneg (equal xw xt)) (equal (plus xu (succ xx)) xy)) (fn (hs, eqs) => (fn q => Y.not_ q (fn e =>
         (case (hs, eqs) of ([_, _, _, _, hx], [a, b, c]) => X.absurd (bot ()) hs [(X.one_, a), (X.one_, sym b), (X.one_, c), (X.one_, sym e)] (element hx) | _ => wrong ())))),
       sentence 5 (by_equal (oneg (equal xw xt)) (equal (plus xy (succ xx)) xu)) (fn (hs, eqs) => (fn q => Y.not_ q (fn e =>
         (case (hs, eqs) of ([_, _, _, _, hx], [a, b, c]) => X.absurd (bot ()) hs [(X.one_, sym a), (X.one_, b), (X.one_, c), (X.one_, e)] (element hx) | _ => wrong ()))))]
    val equation_is_decidable =
      let
        val q = equal vs1 vs2
        val ts = [term_tree h1, term_tree h2]
        val th = open_context h_context (fn opened =>
          with_sentence opened equal_values (fn l1 => with_sentence opened less_values (fn l2 => with_sentence opened more_values (fn l3 =>
          members (impE (allE vm comparison_program) h_context, fn (hc, c_law) =>
          members (open_def e1, fn e1 => members (open_def e2, fn e2 =>
          let fun rule_ hs p q s = rule_with opened ([hn, hm'] @ hs) ts [equal vs1 vm', equal vs2 vn, p] q
                    (fn js => detached (instantiated s ([term_argument h1, term_argument h2] @ arguments ([hm', hn] @ hs))) js)
          in members (rule_ [] (at_most_form (vm', vn) zero_) q l1, fn r1 =>
             members (rule_ [hd_] (at_most_form (vm', vn) (succ vd')) (oneg q) l2, fn r2 =>
             members (rule_ [hd_] (more_form (vm', vn) vd') (oneg q) l3, fn r3 =>
             some_decision q (fn hi => fn done =>
               let val rx = input hi
               in evaluate hi rx e1 (fn (n1, u1) => evaluate hi rx e2 (fn (n2, u2) =>
                    run_program hi (hc, c_law) (both hi (both hi rx (#1 n2)) (#1 n1)) [tx, #2 n2, #2 n1] [] (fn (r, h) =>
                      let
                        val at_ = (vm, vx, q, oneg q)
                        fun numbers more = [n2, n1] @ more
                        (* the two values come before the proof of the comparison *)
                        fun outcome_ (rl as (hk, _) : thm * thm) more flag result_ : outcome =
                          {other = fn rd => fn ru => choice_run hi flag (guessed hi (rule_input hi rx (numbers (more (rd, refl zero))) [#1 u1, #1 u2, ru]) hk),
                           real = fn d => fn (ru, h) => fn use => use_rule_with hi rl rx (numbers (more d)) [#1 u1, #1 u2, ru] [#2 u1, #2 u2, h] (fn (r, holds) =>
                             use (choice_run hi flag r, result_ at_ (r, holds)))}
                      in three_ways hi r h (outcome_ r1 (fn _ => []) hyes first_of, outcome_ r2 (fn d => [d]) hno second_of, outcome_ r3 (fn d => [d]) hno second_of) done end))) end))))
          end)))))))
      in allI m (allI d (impIs [concl h_context, concl h_domain] (allIs [s1, s2] (impIs (List.map concl [h1, h2, e1, e2]) th)))) end
  end
end;
