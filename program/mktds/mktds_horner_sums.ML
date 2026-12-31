(* program/mktds/mktds_horner_sums.ML: a program that adds two polynomials in Horner form and proves in PA what it calculates. Untrusted: every theorem is a
   value of MKTDSPedestal.thm. Choices: mktds_polynomials.ML.dev.md.

   [WHY] A recursion takes one of the polynomials apart, while the other stays the same. So the recursion on s keeps a table with the sums s + t for all
   inner parts t of the other polynomial. The table for s * x + a needs only the one for s, since (s * x + a) + (t * x + b) = (s + t) * x + (a + b). *)
use "mktds/mktds_horner_programs.ML";
structure MKTDSHornerSums =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSProgramSteps MKTDSProofContexts MKTDSDecisionPrograms MKTDSNumeralPrograms
         MKTDSChainRecursion MKTDSPolynomials MKTDSHornerPrograms
    structure A = MKTDSArithmetic
    structure M = MKTDSArithmeticNumbers
    structure T = MKTDSTreePrograms
    val (element, member_set, trees, numerals, programs) = (A.element, A.member_set, M.trees, A.numerals, T.programs)
    val (plus, times, equal, zero_) = (A.plus, A.times, A.equal, A.pa_zero)
    val [m, s, t, w, k, e, y, v0, y0, ys] = List.map V ["m", "s", "t", "w", "k", "e", "y", "v0", "y0", "ys"]
    val [vm, vs, vt, vw, vk, ve, vy, vv0, vy0, vys] = List.map Var [m, s, t, w, k, e, y, v0, y0, ys]
    fun wrong _ = raise MKTDS "horner_sums"
    val [hx, hs, hys, hv, hv0, hy0, ht, hy] = List.map (assume o is_tree) [vx, vs, vys, vv, vv0, vy0, vt, vy]
    fun tree_of h = allInE T.numerals_are_trees h
    val X_ = variable_
  in
    (* ---- tables ----
       the pairs (t, e) of a Horner form t and a table e of the sums s + t' for t and its inner parts t'. The table is a chain with the labels
       (t', v), where v is a value of s + t' *)
    fun value_in (m, x, s) t v = conj (is_tree v) (horner_value m x (plus s t) v)
    val () = define_form ("isSumTablesClosed", ["r", "m", "x", "s"], conj
      (all_sets [a, v] (imps [mem va numerals, is_tree vv, horner_value vm vx (plus vs va) vv] (inr (pair va (pair (pair va vv) zero)))))
      (all_sets [t, e, b, v] (imps [inr (pair vt ve), mem vb numerals, is_tree vv, horner_value vm vx (plus vs (next_form vt vb)) vv]
         (inr (pair (next_form vt vb) (pair (pair (next_form vt vb) vv) (pair vb ve)))))))
    val _ = define_term ("sum_tables", ["m", "x", "s"], class w (all r (imp (sy "isSumTablesClosed" [vr, vm, vx, vs]) (mem vw vr))))
    fun tables m x s = sy "sum_tables" [m, x, s]
    fun in_table s t e = mem (pair t e) (tables vm vx s)
    fun table_induction s = relation_induction (fn k => sy "isSumTablesClosed" [k, vm, vx, s], tables vm vx s)
    (* |- the members of the class from their runs; ht': |- t is an inner term, hb: |- b in numerals, hv, h: |- v is a tree and a value *)
    fun table_base s ha hv h = relation_clause (tables vm vx s) 0 (pair (element ha) (pair (pair (element ha) (element hv)) zero)) [] [element ha, element hv] [ha, hv, h]
    fun table_next s sets h hb hv hv' = let val (t, e) = parts_of_pair h val t' = next_form t (element hb)
      in relation_clause (tables vm vx s) 1 (pair t' (pair (pair t' (element hv)) (pair (element hb) e))) (member_set (#term (term_argument inner_variable)) :: sets)
           [t, e, element hb, element hv] [h, hb, hv, hv'] end
    (* for (t, e) in a table of the sums with s: t is an inner term, e is a tree ((t, v), y), and v is a value of s + t *)
    fun head_body (m, x, s, t, e) (v0, y0) = conj (eq e (pair (pair t v0) y0)) (horner_value m x (plus s t) v0)
    val () = define_form ("isTableFor", ["m", "x", "s", "t", "e"], conjs [inner_term vt, is_tree ve, ex_in v0 trees (ex_in y0 trees (head_body (vm, vx, vs, vt, ve) (vv0, vy0)))])
    fun table_for s t e = sy "isTableFor" [vm, vx, s, t, e]
    fun table_for_intro s i he hv hy h =
      let val (t, e) = (case concl i of Node (_, _, [t]) => t | _ => wrong (), element he)
          val (v, y) = (fresh (), fresh ())
          fun body v y = head_body (vm, vx, s, t, e) (v, y)
      in close_def_with [v, y] (table_for s t e) (andIs [i, he, exInI v (ex_in y trees (body (Var v) (Var y))) hv (exInI y (body (element hv) (Var y)) hy (andI2 (refl e) h))]) end
    val table_facts =
      let val h = assume (in_table vs vt ve)
          val th = table_induction vs (t, e, table_for vs vt ve)
            [fn (_, _, [(ha, _), (hv, _), (h, _)]) => table_for_intro vs (inner_numeral ha) (M.tree [tree_of ha, hv] (pair (pair (element ha) (element hv)) zero)) hv h0 h | _ => wrong (),
             fn (_, _, [(_, SOME p), (hb, _), (hv, _), (h, _)]) =>
               let val [i, he, _] = parts 3 (open_def p) val i' = next_inner i hb
                   val e' = pair (element hb) (element he)
                   val hs = [term_tree i', tree_of hb, hv, he]
               in table_for_intro vs i' (M.tree hs (pair (pair (element (hd hs)) (element hv)) e')) hv (M.tree hs e') h end | _ => wrong ()] h
      in allSetI s (allSetI t (allSetI e (impI (concl h) (impE (impI (set vs) th) (assume (set vs)))))) end
    fun table_fact sets h =          (* use: the inner term, the tree, and the rest with ex_in *)
      let val (s, (t, e)) = (case concl h of Node (_, _, [_, Node (_, _, [_, _, s])]) => s | _ => wrong (), parts_of_pair h)
          val [i, he, h] = parts 3 (open_def (impE (at_with (List.map (is_set sets) [s, t, e]) [s, t, e] table_facts) h))
      in (i, he, h) end
    fun table_run hi rs u = run_for hi rs [] u
    (* the run of the table ((a, v), ∅) and ((t', v), (b, e)), from the runs of the parts *)
    fun entry hi (r1 : run) (r2 : run) (r3 : run) = both hi (both hi r1 r2) r3
  end
end;
