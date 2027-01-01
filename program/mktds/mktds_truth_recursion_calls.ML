(* program/mktds/mktds_truth_recursion_calls.ML: programs for the inputs of the recursion along a formula: what such an input is made of, and the tables of a
   formula from what the input says of its parts. Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_truth_recursion.ML.dev.md. *)
use "mktds/mktds_truth_recursion_shapes.ML";
use "mktds/mktds_truth_recursion_laws.ML";
use "mktds/mktds_code_recursion_beginnings.ML";
use "mktds/mktds_list_programs_recursion.ML";
structure MKTDSTruthCalls =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSProgramSteps MKTDSProofContexts MKTDSTruthRecords
         MKTDSTruthShapes
    structure A = MKTDSArithmetic
    structure CB = MKTDSCodeBeginnings
    structure D = MKTDSDecisionPrograms
    structure L = MKTDSFormulaLevels
    structure M = MKTDSArithmeticNumbers
    structure RS = MKTDSTruthRecursionStatements
    structure T = MKTDSTruthProgramStatements
    structure TL = MKTDSTruthLaws
    val (element, set_of, trees) = (A.element, A.member_set, M.trees)
    fun wrong s = raise MKTDS ("truth_calls: " ^ s)
    val [vb, vc, vd, vg, vi, vj, vl, vn, vs, vt, vu, vx] = List.map (Var o V) ["b", "c", "d", "g", "i", "j", "l", "n", "s", "t", "u", "x"]
    val [b, c, d, g, l, n] = List.map V ["b", "c", "d", "g", "l", "n"]
    fun tree_ v = assume (is_tree v)
  in
    val h0 = M.tree [] zero
    fun quotation_tree h = MKTDSTreeEncodings.quotation_tree h
    fun quoted_tree h = M.tree [h, quotation_tree h] (RS.quoted (element h))
    fun expression_tree h = MKTDSCodeNames.expression_tree h
    fun name_tree h = MKTDSListMembers.name_tree h
    (* |- p(t1, ..., tn), from a law |- for all x1 in A1, ..., for all y1, ..., if ..., with new names for its variables *)
    fun new_names th = case concl th of
        Node ("AllIn", _, [t, _]) => let val x = fresh () in allInI x t (new_names (allInE th (assume (mem (Var x) t)))) end
      | Node ("All", _, _) => let val x = fresh () in allI x (new_names (allE (Var x) th)) end
      | _ => th
    fun at_law law hs ts facts = impEs (List.foldl (fn (t, th) => allE t th) (List.foldl (fn (h, th) => allInE th h) (new_names law) hs) ts) facts
    (* n theorems |- x in t, and |- p, from |- some x1 in t1. ... some xn in tn. p *)
    fun opened 0 th use = use ([], th)
      | opened n th use = members (th, fn (h, th) => opened (n - 1) th (fn (hs, th) => use (h :: hs, th)))

    (* ---- what an input is made of: the runs of its parts ---- *)
    (* the runs of the parts ts of the result of r, from |- result = u *)
    fun split hx ts e r = leaves hx ts (renamed_result e r)
    type setting_parts = {context : run, g : run, s : run, hs : thm list, facts : thm list, hn : thm, table : thm}
    (* hs: |- x in trees, l in name_lists, g in trees; facts: |- x decodes to l, |- g knows l *)
    fun open_setting hx ru h use = case parts 4 (open_def h) of
        [hl, hg, hn, th] => opened 2 th (fn ([h_x, h_s], th) => (case parts 4 th of
            [e, dx, kg, tab] =>
              (case split hx [M.tree [h_x, hg] (pair (element h_x) (element hg)), h_s] e ru of
                [rc, rs] => use {context = rc, g = right hx rc (h_x, hg), s = rs, hs = [h_x, hl, hg], facts = [dx, kg], hn = hn, table = tab} : thm
              | _ => wrong "setting")
          | _ => wrong "setting") | _ => wrong "setting")
      | _ => wrong "setting"
    (* of a part q, recorded for the expression a: the runs of its code, of (a, its quotation), of the proofs t and b and of the table s *)
    type part = {code : run, quoted : run, t : run, b : run, s : run, decoded : thm, value : thm, decided : thm, table : thm}
    fun open_recorded hx (ha, rq) h use = opened 2 (open_def h) (fn ([h_x, h_v], th) => (case parts 3 th of
        [e, d, rec_] => opened 4 (open_def rec_) (fn ([ht, hb, hs, hq], th) => (case parts 4 th of
            [e', f1, f2, f3] =>
              let val tq = quoted_tree ha
                  val (rx, rq, rv) = case split hx [h_x, tq, h_v] e rq of [r1, r2, r3] => (r1, r2, r3) | _ => wrong "recorded"
              in case split hx [ht, hb, hs, hq] e' rv of
                  [r1, r2, r3, _] => use {code = rx, quoted = rq, t = r1, b = r2, s = r3, decoded = d, value = f1, decided = f2, table = f3} : thm
                | _ => wrong "recorded" end
          | _ => wrong "recorded"))
      | _ => wrong "recorded") | _ => wrong "recorded")
    (* the run of the input i of the part q *)
    fun open_inside hx rq h use = opened 2 (open_def h) (fn ([h_k, h_w], th) => opened 3 (open_def (andE2 th)) (fn (hs, e) =>
          let val rw = List.nth (split hx [h_k, h_w] (andE1 th) rq, 1)
              val u = case concl e of Node (_, _, [_, u]) => u | _ => wrong "inside"
              fun last v = case v of Node ("pair", _, [_, Node ("pair", _, [_, Node ("pair", _, [_, i])])]) => i | _ => wrong "inside"
              val whole = move is_tree e h_w                      (* its last part is a tree *)
              fun down 0 h = h
                | down n h = down (n - 1) (andE2 (case element h of Node (_, _, [s, t]) =>
                    impE (at_with [is_set [set_of h] s, is_set [set_of h] t] [s, t] (allInE (MKTDSArithmeticLaws.renamed CB.parts_are_trees) h))
                      (refl (element h)) | _ => wrong "inside"))
          in use (List.last (split hx (hs @ [down 3 whole]) e rw)) end))

    (* ---- the tables of a formula ---- *)
    (* the run of the proof in an answer "no", and |- it proves the negation in PA; no: |- the formula is not of this form *)
    fun answered_no hx r no answer use =
      let val (p, q) = case concl answer of Node (_, _, [p, q]) => (p, q) | _ => wrong "answered_no"
          val th = orE2 answer (raa q (notE no (andE1 (assume p)))) (assume q)
      in members (andE2 th, fn (hu, th) => use (List.last (split hx [M.tree [] (pair zero zero), hu] (andE1 th) r), andE2 th)) end
    val [hx, hg, hs, hb, hi, hj, ht, hu] = List.map tree_ [vx, vg, vs, vb, vi, vj, vt, vu]
    val (hn, hc) = (assume (mem vn MKTDSTheoryTowers.omega), assume (mem vc T.expressions))
    val (is_some, is_all) = (L.some_formula, L.all_formula)
    fun program_on hs ts premises input_ q body = MKTDSListRecursion.program_on hs ts premises input_ q body
    (* x: a code of c, s: the first table for n, b: the decision, if c is bounded *)
    val plain_table =
      let
        val tc = expression_tree hc
        val facts as [d, no_some, no_all, decided, tab] = List.map assume
              [T.decodes vx vc, neg (is_some vc), neg (is_all vc), RS.if_bounded vg vc vb, RS.table vn vs RS.numbered]
      in members (MKTDSCodeSteps.program_of_reading, fn reading => members (CB.some_is_recognised, fn some_ => members (CB.all_is_recognised, fn all_ =>
         members (TL.table_without_quantifier, fn without =>
           program_on [hx, hg, hs, hb, hn, hc] [hx, hg, hs, hb] (List.map concl facts) (tuple [vx, vg, vs, vb]) (fn w => RS.table vn w (RS.levels_of vg vc))
             (fn (hi, [rx, rg, rs, rb]) => (fn done =>
               D.run_program hi reading rx [hx, tc] [d] (fn (r, e) =>
               let val rq = right hi (renamed_result (sym e) r) (hx, quoted_tree tc)
               in D.run_program hi some_ rx [hx, tc] [d] (fn (r1, w1) => answered_no hi r1 no_some w1 (fn (ru, pu) =>
                  D.run_program hi all_ rx [hx, tc] [d] (fn (r2, w2) => answered_no hi r2 no_all w2 (fn (rv, pv) =>
                  D.run_program hi without (tuple_run hi [rg, rq, ru, rv, rb, rs]) [hg, hn, hc, #result ru, #result rv, hb, hs]
                    [no_some, no_all, pu, pv, decided, tab] done)))) end)) | _ => wrong "plain_table"))))) end
    (* c = bind y d: x a code of the list l, i one of y, j one of c; t: the table of d *)
    fun quantified_table (law, bind, recognised, other) =
      let
        val (hl, hy, hd_) = (assume (mem vl T.name_lists), assume (mem vy T.object_names), assume (mem vd T.expressions))
        val c = bind vy vd
        val (ty, td) = (name_tree hy, expression_tree hd_)
        val tc = M.tree [ty, td] c
        val no_other = L.clash [set_of hy, set_of hd_] (other c)
        val context_ = pair vx vg
        val facts as [d1, kg, d2, hc, d3, decided, tab] = List.map assume [T.decodes vx vl, T.knows T.list_ (vl, vg), T.decodes vi vy, mem c T.expressions,
              T.decodes vj c, RS.if_bounded vg c vb, RS.table vn vt (RS.levels_of vg vd)]
        val trees_ = [M.tree [hx, hg] context_, M.tree [hi, quoted_tree ty] (T.reading (vi, vy)), quoted_tree td, hj, hb, ht]
      in members (recognised, fn recognised => members (law, fn law =>
           program_on [hx, hl, hg, hn, hi, hy, hd_, hj, hb, ht] trees_ (List.map concl facts) (tuple (List.map element trees_))
             (fn w => RS.table vn w (RS.levels_of vg c)) (fn (hx', [rc, ri, rd, rj, rb, rt]) => (fn done =>
               D.run_program hx' recognised rj [hj, tc] [d3] (fn (r, w) => answered_no hx' r no_other w (fn (rv, pv) =>
               D.run_program hx' law (tuple_run hx' [rc, ri, rd, rv, rb, rt]) [hx, hl, hg, hn, hi, hy, hd_, #result rv, hb, ht]
                 [d1, kg, d2, hc, pv, decided, tab] done))) | _ => wrong "quantified_table"))) end
    val some_table = quantified_table (TL.table_of_some, MKTDSExtensionTruth.exists, CB.all_is_recognised, is_all)
    val all_table = quantified_table (TL.table_of_all, A.forall, CB.some_is_recognised, is_some)
  end
end;
