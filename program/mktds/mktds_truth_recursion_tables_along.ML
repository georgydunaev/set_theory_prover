(* program/mktds/mktds_truth_recursion_tables_along.ML: a program that goes along a table and makes a new table, entry by entry. Untrusted: every theorem is a
   value of MKTDSPedestal.thm. Choices: mktds_truth_recursion_statements.ML.dev.md. *)
use "mktds/mktds_truth_recursion_tables.ML";
structure MKTDSTablePrograms =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSProgramSteps MKTDSProofContexts MKTDSRecursionTables
    structure A = MKTDSArithmetic
    structure D = MKTDSDecisionPrograms
    structure LR = MKTDSListRecursion
    structure M = MKTDSArithmeticNumbers
    structure RS = MKTDSTruthRecursionStatements
    structure T = MKTDSTreePrograms
    structure W = MKTDSTheoryTowers
    val (element, omega, next, trees, table) = (A.element, W.omega, MKTDSArithmeticModel.next, M.trees, RS.table)
    fun two (h, k) = M.tree [h, k] (pair (element h) (element k))
    val h0 = M.tree [] zero
    val names_ as [k1, n1, s1, t1, v1, e1] = List.map V ["k1", "n1", "s1", "t1", "v1", "e1"]
    val [vk1, vn1, vs1, vt1, vv1, ve1] = List.map Var names_
    val [hs1, ht1, hv1, he1] = List.map (assume o is_tree) [vs1, vt1, vv1, ve1]
    val (hk1, hn1) = (assume (mem vk1 omega), assume (mem vn1 omega))
    val [left_, right_] = List.map (fn i => T.program i []) [2, 3]
  in
    (* ---- recursion along a table ----
       given is the class of entries of the given table, made that of the new table. typed: |- x in A for the inputs; ts: |- the parts of q are trees.
       base: |- some j in programs. for all typed and e1 in trees, if premises and (0, e1) in given, j gives for (q, e1) some w with (0, w) in made.
       step: |- some k in programs. for all typed, n1 in omega, v1 and e1 in trees, if premises, (n1, v1) in made and (n1 + 1, e1) in given, k gives for
       ((q, v1), e1) some w with (n1 + 1, w) in made: from the last entry of the new table and the next one of the given table the next entry.
       |- some p in programs. for all typed, n1 in omega and t1 in trees, if premises and t1 is a table for n1 and given, p gives for (q, t1) a table for
       n1 and made.
       [WHY] The result for (s, e) needs the last entry of the result for s. So the claim of the induction says that this result is a pair. *)
    fun entry r k e = mem (pair k e) r
    fun base_program (typed, ts, q) premises (given, made) body =
      LR.program_on (typed @ [he1]) (ts @ [he1]) (premises @ [entry given zero ve1]) (pair q ve1) (entry made zero) body
    fun step_program (typed, ts, q) premises (given, made) body =
      LR.program_on (typed @ [hn1, hv1, he1]) (ts @ [hv1, he1]) (premises @ [entry made vn1 vv1, entry given (next vn1) ve1]) (pair (pair q vv1) ve1)
        (entry made (next vn1)) body
    fun along_tables (typed, ts, q) premises (given, made) base step = members (base, fn (hj, j_law) => members (step, fn (hk, k_law) =>
      let
        val hq = M.tree ts q
        val facts = List.map assume premises
        (* the two programs of the recursion on trees. At (s, e) with the results r1 for s and r2 for e: the base, if s is a leaf, else the step *)
        fun first_run ht = let val hi = two (hq, ht) in left hi (input hi) (hq, ht) end
        fun step_run (hs, he, h1, h2) side (j_run, last_run, k_run) =
          let
            val (h_se, h_r) = (two (hs, he), two (h1, h2))
            val h_q = two (hq, h_se)
            val hw = two (h_q, h_r)
            val whole = left hw (input hw) (h_q, h_r)
            val (rq, r_se) = (left hw whole (hq, h_se), right hw whole (hq, h_se))
            val (rs, re) = (left hw r_se (hs, he), right hw r_se (hs, he))
            val own = left hw (right hw (input hw) (h_q, h_r)) (h1, h2)
          in choose hw rs (both hw (constant hw h0) (j_run hw (both hw rq re)), both hw own (k_run hw (both hw (both hw rq (last_run hw own)) re))) side end
        fun guess h hi r = guessed hi r h
        val guesses = List.map (fn _ => assume (is_tree (Var (fresh ())))) [1, 2, 3, 4]
        val (g1, g2, g3, g4) = case guesses of [a, b, c, d] => (a, b, c, d) | _ => raise MKTDS "along_tables"
        val jp = #program (first_run g1)
        val kp = #program (step_run (g1, g2, g3, g4) (Leaf (assume (T.leaf (element g1)))) (guess hj, guess right_, guess hk))
        val hp = T.program 6 [jp, kp]
        val p = element hp
        fun known_run h (hy, c) hi r = after hi r (h, hy, c)
        (* the claim for a table t: it is a pair, and p gives a table with a last entry *)
        fun is_pair t = ex_in s1 trees (ex_in e1 trees (eq t (pair vs1 ve1)))
        fun pair_intro (hs, he) = exInI s1 (ex_in e1 trees (eq (pair (element hs) (element he)) (pair vs1 ve1))) hs
              (exInI e1 (eq (pair (element hs) (element he)) (pair (element hs) ve1)) he (refl (pair (element hs) (element he))))
        fun last_entry n w = ex_in s1 trees (ex_in v1 trees (conj (eq w (pair vs1 vv1)) (entry made n vv1)))
        fun good n w = conj (table n w made) (last_entry n w)
        fun good_intro n (hs, hv) h h' =
          let val (s, v) = (element hs, element hv)
              val w = pair s v
          in andI2 h (exInI s1 (ex_in v1 trees (conj (eq w (pair vs1 vv1)) (entry made n vv1))) hs
               (exInI v1 (conj (eq w (pair s vv1)) (entry made n vv1)) hv (andI2 (refl w) h'))) end
        fun claim (n, t) = conj (is_pair t) (gives_w p (pair q t) (good n))
        fun base_case (he, h) = members (all_law j_law (typed @ [he]) (facts @ [h]), fn (hy, h1) =>
          with_total hp (two (hq, h0)) (fn (r1, c1) => with_total hp (two (hq, he)) (fn (r2, c2) =>
            let
              val r = step_run (h0, he, r1, r2) (Leaf T.zero_leaf) (known_run hj (hy, andE1 h1), guess right_, guess hk)
              val c = recursion_at_pair (jp, kp) (hq, h0, he) (r1, c1) (r2, c2) (#result r, #computes r)
            in andI2 (pair_intro (h0, he)) (gives_result p (pair q (pair zero (element he))) (good zero)
                 (#result r, c, good_intro zero (h0, hy) (begins made hy (andE2 h1)) (andE2 h1))) end)))
        fun step_case (hn, hs, he, _, h, ih) =
          let
            val (n, s, e) = (element hn, element hs, element he)
            val n' = next n
          in members (andE1 ih, fn (ha, th) => members (th, fn (hb, same) =>                              (* s = (a, b) *)
            members (andE2 ih, fn (h1, th) =>
              let val (c1, own, last) = case parts 3 th of [x, y, z] => (x, y, z) | _ => raise MKTDS "along_tables" in
              members (last, fn (ht, th) => members (th, fn (hv, th) =>                                    (* the result for s is (t, v) *)
                let val (e_own, hv_entry) = (andE1 th, andE2 th)
                in members (all_law k_law (typed @ [hn, hv, he]) (facts @ [hv_entry, h]), fn (hy, h3) => with_total hp (two (hq, he)) (fn (h2, c2) =>
                  let
                    val hab = two (ha, hb)
                    val c1 = move (fn s => computes p (pair q s) (element h1)) same c1
                    fun last_run hi own = right hi (renamed_result e_own own) (ht, hv)
                    val r = step_run (hab, he, h1, h2) (Pair (ha, hb)) (guess hj, last_run, known_run hk (hy, andE1 h3))
                    val c = recursion_at_pair (jp, kp) (hq, hab, he) (h1, c1) (h2, c2) (#result r, #computes r)
                    val w = result_of r
                    val c = move (fn s => computes p (pair q (pair s e)) w) (sym same) c
                  in andI2 (pair_intro (hs, he)) (gives_result p (pair q (pair s e)) (good n')
                       (#result r, c, good_intro n' (h1, hy) (goes_on made (hn, h1, hy) own (andE2 h3)) (andE2 h3))) end)) end)) end))) end
        val h = assume (table vn1 vt1 given)
        val th = members (andE2 (table_induction claim (base_case, step_case) (hn1, ht1) h), fn (hw, h) =>
              gives_result p (pair q vt1) (fn w => table vn1 w made) (hw, andE1 h, andE1 (andE2 h)))
        val (typed', premises') = (typed @ [hn1, ht1], premises @ [concl h])
      in exInI (V "k") (D.typed_all typed' (imps premises' (gives_w (Var (V "k")) (pair q vt1) (fn w => table vn1 w made)))) hp
           (all_trees typed' (impIs premises' th)) end))
  end
end;
