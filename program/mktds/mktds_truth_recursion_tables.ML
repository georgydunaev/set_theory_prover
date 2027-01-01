(* program/mktds/mktds_truth_recursion_tables.ML: tables with one entry for each level 0, ..., n: how they begin and go on, an induction along them, and a
   program that makes a first table. Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_truth_recursion_statements.ML.dev.md. *)
use "mktds/mktds_truth_recursion_statements.ML";
use "mktds/mktds_truth_prefix_loops.ML";
use "mktds/mktds_list_programs_recursion.ML";
structure MKTDSRecursionTables =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSProgramSteps
    structure A = MKTDSArithmetic
    structure D = MKTDSDecisionPrograms
    structure E = MKTDSArithmeticEquations
    structure LR = MKTDSListRecursion
    structure M = MKTDSArithmeticNumbers
    structure NN = MKTDSNaturalNumerals
    structure PL = MKTDSTruthPrefixLoops
    structure RS = MKTDSTruthRecursionStatements
    structure W = MKTDSTheoryTowers
    val (element, set_of, omega, next, trees) = (A.element, A.member_set, W.omega, MKTDSArithmeticModel.next, M.trees)
    val [e, g, k, m, n, s, t, r'] = List.map V ["e", "g", "k", "m", "n", "s", "t", "r'"]
    val [ve, vg, vk, vm, vn, vs, vt, vr'] = List.map Var [e, g, k, m, n, s, t, r']
    val (table, numbered, levels_of, stands) = (RS.table, RS.numbered, RS.levels_of, NN.stands)
    fun wrong x = raise MKTDS ("recursion_tables: " ^ x)
    fun tables r = sy "entry_tables" [r]
    fun two (h, k) = M.tree [h, k] (pair (element h) (element k))
    val h0 = M.tree [] zero
    fun four th = case parts 4 th of [a, b, c, d] => (a, b, c, d) | _ => wrong "four"
  in
    (* ---- tables for a class r of pairs (k, e) ---- *)
    val he = assume (mem ve trees) val hk = assume (mem vk omega) val hs = assume (mem vs trees)
    val table_begins =           (* all r. all e in trees. (0, e) in r --> (0, e) is a table for 0 *)
      let val h = assume (mem (pair zero ve) vr)
      in allI r (allInI e trees (impI (concl h) (A.in_least (pair zero (pair zero ve), tables vr) (is_set [set_of he] (pair zero (pair zero ve)))
           (fn (cs, _) => impE (allInE (hd cs) he) h)))) end
    val table_goes_on =          (* all r. all k in omega, s and e in trees. s is a table for k --> (k + 1, e) in r --> (s, e) is a table for k + 1 *)
      let val (h1, h2) = (assume (table vk vs vr), assume (mem (pair (next vk) ve) vr))
          val u = pair (next vk) (pair vs ve)
      in allI r (allInI k omega (allInI s trees (allInI e trees (impIs [concl h1, concl h2]
           (A.in_least (u, tables vr) (is_set [set_of (W.next_natural hk), set_of hs, set_of he] u)
             (fn (cs, lift) => impEs (at_typed (List.nth (cs, 1)) [hk, hs, he]) [lift h1, h2])))))) end
    fun begins r he h = impE (allInE (allE r table_begins) he) h
    fun goes_on r (hk, hs, he) h1 h2 = impEs (at_typed (allE r table_goes_on) [hk, hs, he]) [h1, h2]
    (* |- p(n, t) from h: |- t is a table for n, for |- n in omega and |- t in trees.
       base: from |- e in trees and |- (0, e) in r; step: from the facts that k is in omega, s and e are trees, s is a table for k, (k + 1, e) is in r,
       and p(k, s) *)
    fun table_induction p (base, step) (hn, ht) h =
      let
        val (n, t, r) = case concl h of Node (_, _, [Node (_, _, [n, t]), Node (_, _, [r])]) => (n, t, r) | _ => wrong "table_induction"
        val (x, y) = (fresh (), fresh ())
        val spec = (x, y, conj (table (Var x) (Var y) r) (p (Var x, Var y)))
        val whole = pairs_with x y (#3 spec)
        fun into sets u th = impE (#1 (in_pairs sets spec u)) th
        fun out sets u th = let val th = impE (#2 (in_pairs sets spec u)) th in (andE1 th, andE2 th) end
        val goal = sy "isTableClosed" [whole, r]
        val ys = body_variables goal
        val (e1, k1, s1, e2) = case definiens (unfold ys goal) of
            Node (_, _, [Node (_, [e1], _), Node (_, [k1], [_, Node (_, [s1], [_, Node (_, [e2], _)])])]) => (e1, k1, s1, e2) | _ => wrong "table_induction"
        val first =
          let val he = assume (mem (Var e1) trees) val h = assume (mem (pair zero (Var e1)) r)
          in allInI e1 trees (impI (concl h) (into [set_of he] (zero, pair zero (Var e1)) (andI2 (begins r he h) (base (he, h))))) end
        val second =
          let val (hk, hs, he) = (assume (mem (Var k1) omega), assume (mem (Var s1) trees), assume (mem (Var e2) trees))
              val sets = [set_of hk, set_of hs, set_of he, set_of (W.next_natural hk)]
              val (h1, h2) = (assume (mem (pair (Var k1) (Var s1)) whole), assume (mem (pair (next (Var k1)) (Var e2)) r))
              val (own, ih) = out sets (Var k1, Var s1) h1
              val th = into sets (next (Var k1), pair (Var s1) (Var e2)) (andI2 (goes_on r (hk, hs, he) own h2) (step (hk, hs, he, own, h2, ih)))
          in allInI k1 omega (allInI s1 trees (allInI e2 trees (impIs [concl h1, concl h2] th))) end
        val closed_ = close_def_with ys goal (andI2 first second)
      in #2 (out [set_of hn, set_of ht] (n, t) (A.least_in h closed_)) end
    val tables_go_up =           (* all r r'. if (k, e) in r gives (k, e) in r' for all k in omega and e in trees: a table for r is one for r' *)
      let
        val up = assume (all_in k omega (all_in e trees (imp (mem (pair vk ve) vr) (mem (pair vk ve) vr'))))
        fun raised hk he h = impE (at_typed up [hk, he]) h
        val (hn, ht, h) = (assume (mem vn omega), assume (mem vt trees), assume (table vn vt vr))
      in allIs [r, r'] (allInI n omega (allInI t trees (impIs [concl up, concl h] (table_induction (fn (n, t) => table n t vr')
           (fn (he, h) => begins vr' he (raised W.zero_natural he h),
            fn (hk, hs, he, _, h, ih) => goes_on vr' (hk, hs, he) ih (raised (W.next_natural hk) he h)) (hn, ht) h)))) end

    (* ---- the two classes of entries ----
       |- (k, e) in the class, from |- k in omega, |- e in trees and |- p(k, e), and the way back *)
    fun entry_in class_ (hk, he) h =
      let val u = pair (element hk) (element he)
      in A.into_class (u, class_) (is_set [set_of hk, set_of he] u) (give [refl u, hk, he, h] [element hk, element he]) end
    fun entry_out p (hk, he) h = obtain (A.out_of h) (fn (_, th) => obtain th (fn (_, th) =>
      let val (e, hk', he', th) = four th
          val (e1, e2) = pair_parts (List.map set_of [hk, he, hk', he']) e
      in move (fn k => p (k, element he)) (sym e1) (move (fn t => p (element hk', t)) (sym e2) th) end))
    fun numbered_entry (k, e) = sy "isNumberedEntry" [k, e]
    fun level_entry (g, c) (k, e) = sy "isLevelEntry" [g, c, k, e]
    (* for the class of entries of g and c: all k in omega, e in trees *)
    val level_entry_in = allIs [g, c] (allInI k omega (allInI e trees (let val h = assume (level_entry (vg, vc) (vk, ve))
          in impI (concl h) (entry_in (levels_of vg vc) (hk, he) h) end)))
    val level_entry_out = allIs [g, c] (allInI k omega (allInI e trees (let val h = assume (mem (pair vk ve) (levels_of vg vc))
          in impI (concl h) (entry_out (level_entry (vg, vc)) (hk, he) h) end)))
    (* m stands for k, and e = (m, (a, b)) for trees a and b *)
    fun whole_entry (hm, ha, hb) = two (M.tree [hm] (element hm), two (ha, hb))
    val numbered_entry_in =
      let val [hm, ha, hb] = List.map assume [mem vm A.numerals, mem va trees, mem vb trees]
          val tm = allInE MKTDSTreePrograms.numerals_are_trees hm
          val (st, u) = (assume (stands vm vk), pair vm (pair va vb))
          val whole = numbered_entry (vk, u)
          val ys = body_variables whole
          val th = close_def_with ys whole (give [hm, ha, hb, st, refl u] [vm, va, vb] (definiens (unfold ys whole)))
      in allInI k omega (allInI m A.numerals (allInI a trees (allInI b trees (impI (concl st)
           (entry_in numbered (hk, two (tm, two (ha, hb))) th))))) end
    val level_entries_are_numbered =
      let
        val [ht, hn] = List.map assume [mem vt trees, mem vn omega]
        val h = assume (table vn vt (levels_of vg vc))
        val up =
          let val h = assume (mem (pair vk ve) (levels_of vg vc))
              val opened = open_def (impE (at_typed (alls [vg, vc] level_entry_out) [hk, he]) h)
              val th = members (opened, fn (hm, th) => members (th, fn (ha, th) => members (th, fn (hb, th) =>
                    let val (st, e, _, _) = four th
                    in move (fn w => mem (pair vk w) numbered) (sym e) (impE (at_typed numbered_entry_in [hk, hm, ha, hb]) st) end)))
          in allInI k omega (allInI e trees (impI (concl h) th)) end
      in allInI n omega (allInI t trees (allIs [g, c] (impI (concl h)
           (impEs (at_typed (alls [levels_of vg vc, numbered] tables_go_up) [hn, ht]) [up, h])))) end

    (* ---- the first table: for the numeral m of n the table with the entries (numeral of k, (0, 0)) ---- *)
    val first_table =
      let
        fun phi m v = PL.for_number m (fn n => table n v numbered)
        fun entry_run hi rm = both hi rm (constant hi (two (h0, h0)))
        fun entry_fact (hn, hm) st = impE (at_typed numbered_entry_in [hn, hm, h0, h0]) st
        val base = D.exists_program [] [] (tuple []) (phi A.pa_zero) (fn (hi, _) => fn done =>
              let val hz = E.zero_numeral
                  val r = both hi (constant hi h0) (entry_run hi (constant hi (tree_of hz)))
                  val he = M.tree [tree_of hz] (pair A.pa_zero (pair zero zero))
              in done (r, PL.at_number [set_of hz] W.zero_natural NN.zero_stands (fn n => table n (result_of r) numbered)
                   (begins numbered he (entry_fact (W.zero_natural, hz) NN.zero_stands))) end)
        val (hm, hv) = (D.hm', D.hv')
        val (m', v') = (element hm, element hv)
        val step = D.exists_program [hm, hv] [phi m' v'] (D.step_input []) (phi (A.succ m')) (fn (hi, rs) => fn done =>
              members (allInE NN.each_numeral_has_a_value hm, fn (hn, st) =>
                let
                  val own = impE (allInE (assume (phi m' v')) hn) st
                  val (hm1, hn1, st1) = (E.succ_numeral hm, W.next_natural hn, NN.succ_stands (hm, hn, st))
                  val r = both hi (run_for hi rs [] v') (entry_run hi (run_for hi rs [] (A.succ m')))
                  val he = M.tree [tree_of hm1] (pair (A.succ m') (pair zero zero))
                in done (r, PL.at_number [set_of hm, set_of hm1] hn1 st1 (fn n => table n (result_of r) numbered)
                     (goes_on numbered (hn, hv, he) own (entry_fact (hn1, hm1) st1))) end))
        val [hm, hn] = List.map assume [mem vm A.numerals, mem vn omega]
        val st = assume (stands vm vn)
      in members (D.loop [] [] phi base step, fn loop_ =>
           LR.program_on [hm, hn] [tree_of hm] [concl st] vm (fn t => table vn t numbered) (fn (hi, _) => fn done =>
             D.run_program hi loop_ (both hi (constant hi h0) (input hi)) [hm] [] (fn (r, h) => done (r, impE (allInE h hn) st)))) end
  end
end;
