(* program/mktds/mktds_horner_sums.ML: a program that adds two polynomials in Horner form and proves in PA what it calculates. Untrusted: every theorem is a
   value of MKTDSPedestal.thm. Choices: mktds_polynomials.ML.dev.md.

   [WHY] A recursion takes one of the polynomials apart, while the other stays the same. So the recursion on s keeps a table with the sums s + t for all
   inner parts t of the other polynomial. The table for s * x + a needs only the one for s, since (s * x + a) + (t * x + b) = (s + t) * x + (a + b). *)
use "mktds/mktds_horner_programs.ML";
structure MKTDSHornerSums =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSProgramSteps MKTDSProofContexts MKTDSDecisionPrograms
        MKTDSNumeralPrograms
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
    val (X_, h0) = (variable_, M.tree [] zero)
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
    fun table_base s ha hv h = relation_clause (tables vm vx s) 0 (pair (element ha) (pair (pair (element ha) (element hv)) zero)) [] [element ha,
        element hv] [ha, hv, h]
    fun table_next s sets h hb hv hv' = let val (t, e) = parts_of_pair h val t' = next_form t (element hb)
      in relation_clause (tables vm vx s) 1 (pair t' (pair (pair t' (element hv)) (pair (element hb) e)))
          (member_set (#term (term_argument inner_variable)) :: sets)
           [t, e, element hb, element hv] [h, hb, hv, hv'] end
    (* for (t, e) in a table of the sums with s: t is an inner term, e is a tree ((t, v), y), and v is a value of s + t *)
    fun head_body (m, x, s, t, e) (v0, y0) = conj (eq e (pair (pair t v0) y0)) (horner_value m x (plus s t) v0)
    val () = define_form ("isTableFor", ["m", "x", "s", "t", "e"],
        conjs [inner_term vt, is_tree ve, ex_in v0 trees (ex_in y0 trees (head_body (vm, vx, vs, vt, ve) (vv0, vy0)))])
    fun table_for s t e = sy "isTableFor" [vm, vx, s, t, e]
    fun table_for_intro s i he hv hy h =
      let val (t, e) = (case concl i of Node (_, _, [t]) => t | _ => wrong (), element he)
          val (v, y) = (fresh (), fresh ())
          fun body v y = head_body (vm, vx, s, t, e) (v, y)
      in close_def_with [v, y] (table_for s t e) (andIs [i, he,
          exInI v (ex_in y trees (body (Var v) (Var y))) hv (exInI y (body (element hv) (Var y)) hy (andI2 (refl e) h))]) end
    val table_facts =
      let val h = assume (in_table vs vt ve)
          val th = table_induction vs (t, e, table_for vs vt ve)
            [fn (_, _, [(ha, _), (hv, _), (h, _)]) =>
                table_for_intro vs (inner_numeral ha) (M.tree [tree_of ha, hv] (pair (pair (element ha) (element hv)) zero)) hv h0 h | _ => wrong (),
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
    (* the run of a table with the label of the runs r1 and r2 and the rest of r3 *)
    fun entry hi (r1 : run) (r2 : run) (r3 : run) = both hi (both hi r1 r2) r3
    fun no_rest hi = constant hi h0

    (* ---- the laws ---- *)
    val first_law = law 5 [(equal (plus xw xu) xy, one__)] (equal (plus xw (plus (times xt xx) xu)) (plus (times xt xx) xy))
    val last_law = law 5 [(equal (plus xt xu) xy, one__)] (equal (plus (plus (times xw xx) xt) xu) (plus (times xw xx) xy))
    val sum_law = law 6 [(equal (plus xw xt) xu, variable_of 5)] (equal (plus (plus (times xw xc) xy) (plus (times xt xc) xx))
        (plus (times xu xc) (plus xy xx)))
    (* [WHY] A term that is put for a variable must not be taken apart by the next one. So the variable for a sum of known terms is the last one. *)
    val number_law = law 6 [(equal xc (plus (times xt xu) (plus xy xx)), one__), (equal (plus xy xx) xw, one__)] (equal xc (plus (times xt xu) xw))

    (* ---- the table for a numeral ---- *)
    val ha = assume (mem va numerals)
    val hb = assume (mem vb numerals)
    val number_table =           (* for x, a and (t, y): a table for t of the sums with a *)
      with_laws [first_law] (fn opened => fn [first_] => members (given_context any_context sum_program, fn sums =>
        horner_program [hx, ha] [] (fn t => fn w => in_table va t w)
          (fn hi => fn [rx, ra] => (fn (rb, hb) => fn done =>
             operate (place_of hi rx [ra, rb] [] opened) sums ((ra, ha), (rb, hb)) (fn (n, proof) =>
               let val (rv, h) = horner_result hi (vm, vx, plus va (element hb)) (number_form hi n) proof
               in done (entry hi rb rv (no_rest hi), table_base va hb (#result rv) h) end)) | _ => wrong)
          (fn hi => fn [rx, ra] => (fn (f, b as (rb, hb)) => fn (rz, ih) => fn done =>
             let val p = place_of hi rx ([ra, rb, rz] @ form_runs f) [] opened val t' = next_form (form_term f) (element hb)
             in operate p sums ((ra, ha), b) (fn (n, proof) =>
                  infer p [#1 n] first_ [inner_numeral ha, form_inner f, inner_numeral hb, inner_numeral (#2 n), inner_variable] [proof] (fn proof =>
                    let val (rv, h) = horner_result hi (vm, vx, plus va t') (next_form_of hi f n) proof
                    in done (entry hi (known_run hi [#term f, rb] t') rv (both hi rb rz),
                        table_next va (member_set (#result rz) :: form_sets f) ih hb (#result rv) h) end)) end) | _ => wrong)) | _ => wrong ())

    (* ---- the table for s * x + a from the table for s ---- *)
    val h_s = assume (mem (pair vs vys) horner)
    val s' = next_form vs va
    val [ht1, hz1] = List.map (assume o is_tree) [Var (V "t1"), Var (V "z1")]
    val (vt1, vz1) = (element ht1, element hz1)
    val next_table =             (* for x, s, its list, a and a table e of the sums with s *)
      with_laws [last_law, sum_law, number_law] (fn opened => fn [last_, sum_, number_] => members (given_context any_context sum_program, fn sums =>
        let
          val qs = [hx, hs, hys, ha]
          val q = tuple (List.map element qs)
          val tq = M.tree (List.map as_tree qs) q
          fun form_s rs rys : form = {term = rs, list = rys, member = h_s}
          val h_v = assume (horner_value vm vx (plus vs vb) vv)
          val base = exists_program (qs @ [hb, hv]) [concl h_s, concl h_v] (pair q (pair vb vv)) (in_table s' vb) (fn (hi, [rx, rs, rys, ra, rb, _]) =>
              (fn done =>
            let val f = form_s rs rys val p = place_of hi rx [rs, rys, ra, rb] [] opened
            in operate p sums ((ra, ha), (rb, hb)) (fn (n, proof) =>
                 infer p [#1 n] last_ [form_inner f, inner_numeral ha, inner_numeral hb, inner_numeral (#2 n), inner_variable] [proof] (fn proof =>
                   let val (rv, h) = horner_result hi (vm, vx, plus s' vb) (next_form_of hi f n) proof
                   in done (entry hi rb rv (no_rest hi), table_base s' hb (#result rv) h) end)) end) | _ => wrong)
          val e0 = pair (pair vt1 vv0) vy0
          val h_v0 = assume (horner_value vm vx (plus vs vt1) vv0)
          val h_e = assume (in_table vs vt1 e0)
          val h_z = assume (in_table s' vt1 vz1)
          val t' = next_form vt1 vb
          val step = exists_program (qs @ [hb, ht1, hv, hv0, hy0, hz1]) (List.map concl [h_s, h_e, h_v0, h_z])
              (pair (pair q (pair (pair t' vv) (pair vb e0))) vz1) (in_table s' t')
            (fn (hi, rx :: rs :: rys :: ra :: more) => (fn done => case more of [r_t', _, rb, rt, rv0, _, rz] =>
              let
                val f = form_s rs rys
                val (i_t, _, _) = table_fact (List.map member_set [hs, ht1, M.tree [ht1, hv0, hy0] e0]) h_e
                val (i_s, i_a, i_b) = (form_inner f, inner_numeral ha, inner_numeral hb)
              in with_horner hi rv0 h_v0 (fn (g, proof) =>
                   let val p = place_of hi rx ([rs, rys, ra, rb, rt] @ form_runs g) [] opened
                   in operate p sums ((ra, ha), (rb, hb)) (fn (n, proof') =>
                        infer p [] sum_ [i_s, i_t, form_inner g, i_a, i_b, inner_variable] [proof] (fn proof =>
                        infer p [#1 n] number_ [inner_numeral (#2 n), form_inner g, inner_variable, i_a, i_b,
                            inner_plus (next_inner i_s ha, next_inner i_t hb)] [proof, proof'] (fn proof =>
                          let val (rv, h) = horner_result hi (vm, vx, plus s' t') (next_form_of hi g n) proof
                          in done (entry hi r_t' rv (both hi rb rz), table_next s' [member_set ht1, member_set hz1] h_z hb (#result rv) h) end))) end) end
                              | _ => wrong ()) | _ => wrong)
        in with_chain base step (fn (hp, (j_law, at_base), (k_law, at_next)) =>
          let
            val p = element hp
            fun phi t w = in_table s' t w
            fun goal (t, e) = gives_w p (pair q e) (phi t)
            fun give (t, e) (hw, c, h) = gives_result p (pair q e) (phi t) (hw, c, h)
            val h = assume (in_table vs vt1 ve)
            val th = table_induction vs (V "t1", e, goal (vt1, ve))
              [fn (_, _, [(ha0, _), (hv, _), (h, _)]) => members (all_law j_law (qs @ [ha0, hv]) [h_s, h], fn (hw, h') =>
                 let val e = pair (element ha0) (element hv)
                 in give (element ha0, pair e zero) (hw, law_at at_base [tq, M.tree [tree_of ha0, hv] e, hw] [andE1 h'], andE2 h') end) | _ => wrong (),
               fn (_, sets, [(ht, SOME ih), (hb, _), (hv, _), (h, _)]) =>
                 let val (i, he, ex_) = table_fact (member_set hs :: sets) ht val (t, e) = parts_of_pair ht
                     val t' = next_form t (element hb) val ht' = term_tree (next_inner i hb)
                 in members (ex_, fn (hv0, ex_) => members (ex_, fn (hy0, both_) =>
                      let val e0 = pair (pair t (element hv0)) (element hy0)
                          val at_e = andE1 both_                                   (* e = ((t, v0), y0) *)
                          val he0 = M.tree [term_tree i, hv0, hy0] e0
                          val ih = move (fn w => gives_w p (pair q w) (phi t)) at_e ih
                          val ht0 = move (fn w => in_table vs t w) at_e ht
                          val label = pair t' (element hv)
                          fun whole w = pair label (pair (element hb) w)
                      in members (ih, fn (hz, h1) => members (all_law k_law (qs @ [hb, term_tree i, hv, hv0, hy0, hz]) [h_s, ht0, andE2 both_, andE2 h1],
                          fn (hw, h2) =>
                           move (fn w => gives_w p (pair q (whole w)) (phi t')) (sym at_e)
                             (give (t', whole e0) (hw, law_at at_next [tq, M.tree [ht', hv] label, tree_of hb, he0, hz, hw] [andE1 h1, andE1 h2],
                                 andE2 h2)))) end)) end | _ => wrong ()] h
            val th = List.foldl (fn (h, th) => impE (impI (set (element h)) th) (member_set h)) th [hs, ht1, assume (is_tree ve)]
            val hs_ = qs @ [ht1, assume (is_tree ve)] val premises = [concl h_s, concl h]
          in exInI k (typed_all hs_ (imps premises (gives_w vk (pair q ve) (phi vt1)))) hp (all_trees hs_ (impIs premises th)) end) end) | _ => wrong ())

    (* ---- the sum ---- *)
    val h_t = assume (mem (pair vt vy) horner)
    val form_t = fn (rt, ry) => {term = rt, list = ry, member = h_t} : form
    val table_program =          (* for x, (t, y) and (s, y'): a table for t of the sums with s *)
      members (number_table, fn first_ => members (next_table, fn next_ =>
        horner_program [hx, ht, hy] [concl h_t] (fn s => fn w => in_table s vt w)
          (fn hi => fn [rx, rt, ry] => (fn (ra, ha) => fn done =>
             use_horner hi first_ [(rx, hx), (ra, ha)] [] (form_t (rt, ry)) done) | _ => wrong)
          (fn hi => fn [rx, rt, ry] => (fn (f, (rb, hb)) => fn (rz, ih) => fn done =>
             run_program hi next_ (both hi (tuple_run hi [rx, #term f, #list f, rb]) rz) [hx, #result (#term f), #result (#list f), hb, ht,
                 #result rz] [#member f, ih] done) | _ => wrong)))
    val horner_sum_program =     (* for x, (s, y') and (t, y): a Horner form of s + t *)
      members (table_program, fn table_ =>
          exists_program [hx, hs, hys, ht, hy] [concl h_s, concl h_t] (tuple [vx, pair vs vys, pair vt vy]) (horner_value vm vx (plus vs vt))
        (fn (hi, [rx, rs, rys, rt, ry]) => (fn done =>
          use_horner hi table_ [(rx, hx), (rt, ht), (ry, hy)] [h_t] {term = rs, list = rys, member = h_s} (fn (rw, h) =>
            let val (i, _, ex_) = table_fact (List.map member_set [hs, ht, #result rw]) h
            in members (ex_, fn (hv, ex_) => members (ex_, fn (hy, both_) =>
                 let val parts_ = [term_tree i, hv, hy] in done (second_part parts_ hi (first_part parts_ hi (renamed_result (andE1 both_) rw)),
                     andE2 both_) end)) end)) | _ => wrong))
    (* its use: the form of the sum of two forms *)
    fun add_forms hi program_ (rx : run) (f : form, g : form) use =
      run_program hi program_ (tuple_run hi [rx, both hi (#term f) (#list f), both hi (#term g) (#list g)])
          (#result rx :: List.map #result (form_runs f @ form_runs g)) [#member f, #member g]
        (fn (r, h) => with_horner hi r h use)
  end
end;
