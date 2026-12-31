(* program/mktds/mktds_polynomial_forms.ML: programs that bring a polynomial to its Horner form and back, with proofs in PA that nothing changes.
   Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_polynomials.ML.dev.md. *)
use "mktds/mktds_horner_sums.ML";
structure MKTDSPolynomialForms =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSProgramSteps MKTDSProofContexts MKTDSDecisionPrograms
        MKTDSNumeralPrograms
         MKTDSChainRecursion MKTDSPolynomials MKTDSHornerPrograms
    structure A = MKTDSArithmetic
    structure M = MKTDSArithmeticNumbers
    structure T = MKTDSTreePrograms
    val (element, member_set, trees, numerals, programs) = (A.element, A.member_set, M.trees, A.numerals, T.programs)
    val (plus, times, equal) = (A.plus, A.times, A.equal)
    val [m, s, k, p', t', u', v'] = List.map V ["m", "s", "k", "p'", "t'", "u'", "v'"]
    val (y, f) = (V "y", V "f") val (vy, vf) = (Var y, Var f)
    val [vm, vs, vk, vp', vt', vu', vv'] = List.map Var [m, s, k, p', t', u', v']
    val [w1, s1, z1] = List.map V ["w1", "s1", "z1"]
    val [vw1, vs1, vz1] = List.map Var [w1, s1, z1]
    val [hx, hw1, hs1, hz1] = List.map (assume o is_tree) [vx, vw1, vs1, vz1]
    val (ha, hb) = (assume (mem va numerals), assume (mem vb numerals))
    fun tree_of h = allInE T.numerals_are_trees h
    fun wrong _ = raise MKTDS "polynomial_forms"
    val (X_, h0) = (variable_, M.tree [] zero)
  in
    (* ---- recursion on the higher part of a polynomial ----
       base: |- some j in programs. for all qs, a in numerals and trees w, if premises and w is a power, j gives for ((qs), a * w) a result with
       phi w (a * w); step: |- some k in programs. for all qs, b in numerals and trees w, s, z, if premises, w is a power, (w * x, s) is in higher_parts and
       phi (w * x) s z, k gives for (((qs), s + b * w), z) a result with phi w (s + b * w) *)
    val h_power = assume (mem vw1 powers)
    val h_part = assume (mem (pair vw1 vs1) higher)
    val h_inner = assume (mem (pair (times vw1 X_) vs1) higher)
    fun opened_term u = unfold (body_variables u) u               (* s + t = o(s, t) for the sign o *)
    fun numeral_leaf ha use = members (allInE (MKTDSArithmeticLaws.renamed numeral_flag) ha, fn (hl, h) => use (hl, andE1 h, andE2 h))
    fun higher_fact sets h = case parts 3 (at_pair higher_facts sets h) of [i, flag_, hw] => (i, flag_, hw) | _ => wrong ()
    fun higher_loop qs premises phi base step =
      let
        val q = tuple (List.map element qs)
        val tq = M.tree (List.map as_tree qs) q
        val facts = List.map assume premises
      in members (base, fn (hj, j_law) =>
          members (step, fn (hk, k_law) => members (allInE (allInE (MKTDSArithmeticLaws.renamed left_recursion) hj) hk, fn (hp, law) =>
        let
          val law = MKTDSArithmeticLaws.renamed (open_def_with (List.map (fn _ => fresh ()) [1, 2, 3, 4, 5, 6, 7]) law)
          val (at_base, at_next) = (andE1 law, andE2 law)
          val p = element hp
          fun goal (w, s) = gives_w p (pair q s) (phi w s)
          (* the result for the term u = o(s, t), from the law with the input made of o(s, t) *)
          fun give (w, u) e (hw, use_, c, h) =
            let val c = move (fn v => computes p (pair q v) (element hw)) (sym e) (use_ (move (fn v => c v) e))
            in gives_result p (pair q u) (phi w u) (hw, c, h) end
          val th = higher_induction (w1, s1, goal (vw1, vs1))
            [fn (_, _, [(hw, _), (ha, _)]) => members (all_law j_law (qs @ [ha, term_tree (inner_power hw)]) (facts @ [hw]), fn (hy, h) =>
                numeral_leaf ha (fn (hl, leaf_, flag_) =>
               let val u = times (element ha) (element hw) val e = opened_term u val tw = term_tree (inner_power hw)
                   val c = move (fn v => computes (element hj) (pair q v) (element hy)) e (andE1 h)
                   val c = law_at at_base [tq, M.tree [] (sy "times_sign" []), tree_of ha, tw, hl, hy] [leaf_, flag_, c]
               in gives_result p (pair q u) (phi (element hw) u) (hy, move (fn v => computes p (pair q v) (element hy)) (sym e) c, andE2 h) end)) | _ =>
                   wrong (),
             fn (_, sets, [(hw, _), (hs, SOME ih), (hb, _)]) => members (ih, fn (hz, h) =>
               let val (w, s) = (element hw, #2 (parts_of_pair hs))
                   val (i, flag_, _) = higher_fact (member_set (#term (term_argument (next_part_power hw))) :: sets) hs
                   val (ts, tw) = (term_tree i, term_tree (inner_power hw))
                   val bw = times (element hb) w
                   val u = plus s bw val e = opened_term u
               in members (all_law k_law (qs @ [hb, tw, ts, hz]) (facts @ [hw, hs, andE2 h]), fn (hy, h') =>
                    let val c = move (fn v => computes (element hk) (pair (pair q v) (element hz)) (element hy)) e (andE1 h')
                        val c = law_at at_next [tq, M.tree [] (sy "plus_sign" []), ts, M.tree [tree_of hb, tw] bw, hz, hy] [flag_, andE1 h, c]
                    in gives_result p (pair q u) (phi w u) (hy, move (fn v => computes p (pair q v) (element hy)) (sym e) c, andE2 h') end) end) | _ =>
                        wrong ()]
            h_part
          val th = List.foldl (fn (h, th) => impE (impI (set (element h)) th) (member_set h)) th [hw1, hs1]
          val hs_ = qs @ [hw1, hs1] val premises = premises @ [concl h_part]
        in exInI k (typed_all hs_ (imps premises (gives_w vk (pair q vs1) (phi vw1 vs1)))) hp (all_trees hs_ (impIs premises th)) end))) end
    and next_part_power hw = inner_times (inner_power hw, inner_variable)
    (* the runs of the parts of o(s, t), for the run of s + t or s * t; hs: |- s, t and what they are made of are trees *)
    fun operands hs hi (r : run) =
      let val u = result_of r val e = trans (opened_term u) (case definiens (opened_term u) of
                      Node ("code_app", _, [Node ("code_app", _, [o', s]), t]) => applied_parts (o', s, t) | _ => wrong ())
          val o_tree = case definiens (opened_term u) of Node (_, _, [Node (_, _, [o', _]), _]) => M.tree [] o' | _ => wrong ()
          val hs = h_tag :: o_tree :: hs
          val (r1, r2) = halves hs hi (second_part hs hi (renamed_result e r))
      in (second_part hs hi (second_part hs hi r1), r2) end
    fun higher_program qs premises phi base step =
      let val q = tuple (List.map element qs) val n = length qs
          val ih = assume (phi (times vw1 X_) vs1 vz1)
          val (at_a, at_b) = (times va vw1, plus vs1 (times vb vw1))
          val tq = List.map as_tree qs
      in higher_loop qs premises phi
           (exists_program (qs @ [ha, hw1]) (premises @ [concl h_power]) (pair q at_a) (phi vw1 at_a) (fn (hi, rs) => fn done =>
              let val (ra, rw) = operands [tree_of ha, hw1] hi (List.last rs) in base hi (List.take (rs, n)) ((ra, ha), rw, h_power) done end))
           (exists_program (qs @ [hb, hw1, hs1, hz1]) (premises @ [concl h_power, concl h_inner, concl ih]) (pair (pair q at_b) vz1) (phi vw1 at_b)
               (fn (hi, rs) => fn done =>
              case List.drop (rs, n) of [r, rz] =>
                let val hs = [hs1, M.tree [tree_of hb, hw1] (times vb vw1)]
                    val (rs1, rbw) = operands hs hi r
                    val (rb, rw) = operands [tree_of hb, hw1] hi rbw
                in step hi (List.take (rs, n)) (rs1, (rb, hb), rw, h_power, h_inner) (rz, ih) done end | _ => wrong ())) end
    fun use_higher hi program_ (rqs : (run * thm) list) hs (rs : run, hw, h) use =   (* hw: |- the power is a tree; h: |- (w, s) in higher_parts *)
      run_program hi program_ (both hi (tuple_run hi (List.map #1 rqs)) rs) (List.map #2 rqs @ [hw, #result rs]) (hs @ [h]) use

    (* ---- the values: a term with a proof ----
       isPartValue(m, x, p, t, v): v is (s, u), where (p, s) is in higher_parts and u proves t = s *)
    fun part_body member_ (m, x, t, v) (s, u) = conjs [eq v (pair s u), member_ s, under m x (equal t s) u]
    fun in_higher p s = mem (pair p s) higher
    fun in_polynomials s = mem s polynomials
    val () = List.app define_form
      [("isPartValue", ["m", "x", "p'", "t'", "v'"], ex_in s trees (ex_in u' trees (part_body (in_higher vp') (vm, vx, vt', vv') (vs, vu')))),
       ("isPolynomialValue", ["m", "x", "t'", "v'"], ex_in s trees (ex_in u' trees (part_body in_polynomials (vm, vx, vt', vv') (vs, vu'))))]
    fun part_value p t v = sy "isPartValue" [vm, vx, p, t, v]
    fun polynomial_value t v = sy "isPolynomialValue" [vm, vx, t, v]
    fun pair_result member_ value_ t hi (rs : run, hs) (ru : run, holds) =
      let val rv = both hi rs ru val v = result_of rv val (s0, u0) = (result_of rs, result_of ru)
          val (s, u) = (fresh (), fresh ())
          fun body s u = part_body member_ (vm, vx, t, v) (s, u)
      in (rv, close_def_with [s, u] (value_ t v) (exInI s (ex_in
          u trees (body (Var s) (Var u))) (#result rs) (exInI u (body s0 (Var u)) (#result ru) (andIs [refl v, hs, holds])))) end
    fun part_result p = pair_result (in_higher p) (part_value p)
    val polynomial_result = pair_result in_polynomials polynomial_value
    fun with_part hi (r : run) h use = members (open_def h, fn (hs, h) => members (h, fn (hu, h) => case parts 3 h of
        [e, h_member, holds] => let val (rs, ru) = halves [hs, hu] hi (renamed_result e r) in use ((rs, h_member), (ru, holds)) end | _ => wrong ()))
    fun part_base hw ha = relation_clause higher 0 (pair (element hw) (times (element ha) (element hw))) [] [element hw, element ha] [hw, ha]
    fun part_next sets hw hs hb = let val (w, s, b) = (element hw, #2 (parts_of_pair hs), element hb)
      in relation_clause higher 1 (pair w (plus s (times b w))) sets [w, s, b] [hw, hs, hb] end

    (* ---- from the Horner form to the polynomial ---- *)
    val same_law = law 1 [] (equal xw xw)
    val shift_first = law 3 [] (equal (times (times xw xt) xu) (times xw (times xt xu)))
    val shift_next = law 5 [(equal (times xw xx) xt, one__)] (equal (times (plus xw (times xu xy)) xx) (plus xt (times xu (times xy xx))))
    val shift_program =          (* for x and (w, s) in higher_parts: some s' with (w * x, s') there, and a proof of s * x = s' *)
      with_laws [shift_first, shift_next] (fn opened => fn [first_, next_] =>
        higher_program [hx] [] (fn w => fn s => part_value (times w X_) (times s X_))
          (fn hi => fn [rx] => (fn ((ra, ha), rw, hw) => fn done =>
             infer (place_of hi rx [ra, rw] [] opened) [] first_ [inner_numeral ha, inner_power hw, inner_variable] [] (fn proof =>
               let val hw' = next_power hw val (a, w) = (element ha, element hw)
               in done (part_result (element hw') (times (times a w) X_) hi (known_run hi [ra, rw] (times a (element hw')), part_base hw' ha) proof) end))
                   | _ => wrong)
          (fn hi => fn [rx] => (fn (rs, (rb, hb), rw, hw, hs) => fn (rz, ih) => fn done =>
             with_part hi rz ih (fn ((rs', hs'), proof) =>
               let val sets = [member_set (#result rs), member_set (#result rs')]
                   val hw' = next_power hw val w' = element hw' val sw = member_set (next_power hw')
                   val (i, _, _) = higher_fact (member_set hw' :: sets) hs val (i', _, _) = higher_fact (sw :: sets) hs'
                   val (s, s', b) = (result_of rs, result_of rs', element hb)
               in infer (place_of hi rx [rs, rs', rb, rw] [] opened) [] next_ [i, i', inner_numeral hb, inner_power hw, inner_variable] [proof] (fn proof =>
                    done (part_result w' (times (plus s (times b (element hw))) X_) hi (known_run hi [rs', rb, rw] (plus s' (times b w')),
                        part_next sets hw' hs' hb) proof)) end)) | _ => wrong)
        | _ => wrong ())
    val part_law = law 5 [(equal (times xw xx) xt, variable_of 4),
        (equal (times xt xx) xu, one__)] (equal (times (plus (times xw xx) xy) xx) (plus xu (times xy xx)))
    val hX = term_tree inner_variable
    val part_program =           (* for x and a Horner form t: some s with (x, s) in higher_parts, and a proof of t * x = s *)
      with_laws [same_law, part_law] (fn opened => fn [same_, next_] => members (shift_program, fn shift_ =>
        horner_program [hx] [] (fn t => part_value X_ (times t X_))
          (fn hi => fn [rx] => (fn (ra, ha) => fn done =>
             infer (place_of hi rx [ra] [] opened) [] same_ [inner_times (inner_numeral ha, inner_variable)] [] (fn proof =>
               let val u = times (element ha) X_ in done (part_result X_ u hi (known_run hi [ra] u, part_base first_power ha) proof) end)) | _ => wrong)
          (fn hi => fn [rx] => (fn (f, (rb, hb)) => fn (rz, ih) => fn done =>
             with_part hi rz ih (fn ((rs, hs), proof) => use_higher hi shift_ [(rx, hx)] [] (rs, hX, hs) (fn (rv, h) =>
                 with_part hi rv h (fn ((rs', hs'), proof') =>
               let val sets = [member_set (#result rs), member_set (#result rs')] val sw = member_set (next_power first_power)
                   val (i, _, _) = higher_fact sets hs val (i', _, _) = higher_fact (sw :: sets) hs'
                   val (s', b) = (result_of rs', element hb)
               in infer (place_of hi rx ([rs, rs', rb] @ form_runs f) [] opened) [] next_ [form_inner f, i, i', inner_numeral hb, inner_variable] [proof,
                   proof'] (fn proof =>
                    done (part_result X_ (times (next_form (form_term f) b) X_) hi (known_run hi [rs', rb] (plus s' (times b X_)),
                        part_next sets first_power hs' hb) proof)) end)))) | _ => wrong))
        | _ => wrong ())
    fun numeral_polynomial ha = let val a = element ha
      in in_class (unfold [fresh (), fresh (), fresh ()] polynomials) a [member_set ha] (fn (p, q) => orI1 q ha) end
    and in_class e u sets prove =
      let val (x, body) = case definiens e of Node ("Class", [x], [p]) => (x, p) | _ => wrong ()
          val (p, q) = case put [] u x body of Node (_, _, [p, q]) => (p, q) | _ => wrong ()
      in move (fn w => mem u w) (sym e) (impEs (class_intro x body u) [is_set sets u, prove (p, q)]) end
    fun sum_polynomial sets hs hb =          (* |- s + b is a polynomial, for |- (x, s) in higher_parts *)
      let val (s, b) = (#2 (parts_of_pair hs), element hb) val (i, _, _) = higher_fact sets hs val u = plus s b
          val (s', b') = (fresh (), fresh ())
          fun inner s b = conj (mem (pair X_ s) higher) (eq u (plus s b))
      in in_class (unfold [fresh (), s', b'] polynomials) u (member_set hb :: sets) (fn (p, _) =>
           orI2 p (exInI s' (ex_in b' numerals (inner (Var s') (Var b'))) (#term (term_argument i)) (exInI b' (inner s (Var b')) hb (andI2 hs (refl u))))) end
    val top_law = law 4 [(equal (times xw xy) xt, one__)] (equal (plus (times xw xy) xu) (plus xt xu))
    val polynomial_program =     (* for x and a Horner form t: a polynomial h, and a proof of t = h *)
      with_laws [same_law, top_law] (fn opened => fn [same_, top_] => members (part_program, fn part_ =>
        horner_program [hx] [] polynomial_value
          (fn hi => fn [rx] => (fn (ra, ha) => fn done =>
             infer (place_of hi rx [ra] [] opened) [] same_ [inner_numeral ha] [] (fn proof =>
                 done (polynomial_result (element ha) hi (ra, numeral_polynomial ha) proof))) | _ => wrong)
          (fn hi => fn [rx] => (fn (f, (rb, hb)) => fn _ => fn done =>
             use_horner hi part_ [(rx, hx)] [] f (fn (rv, h) => with_part hi rv h (fn ((rs, hs), proof) =>
               let val sets = [member_set (#result rs)] val (i, _, _) = higher_fact (member_set (next_power first_power) :: sets) hs
               in infer (place_of hi rx ([rs, rb] @ form_runs f) [] opened) [] top_ [form_inner f, i, inner_numeral hb, inner_variable] [proof] (fn proof =>
                    done (polynomial_result (next_form (form_term f) (element hb)) hi (known_run hi [rs, rb] (plus (result_of rs) (element hb)),
                        sum_polynomial sets hs hb) proof)) end)))
             | _ => wrong)) | _ => wrong ())

    (* ---- from the polynomial to the Horner form ----
       isHornerMultiple(m, x, p, s, v): v is ((t, y), u), where (t, y) is a Horner form and u proves s = t * p *)
    fun multiple_body (p, s) v (t, y, u) = conjs [eq v (pair (pair t y) u), mem (pair t y) horner, under vm vx (equal s (times t p)) u]
    val () = define_form ("isHornerMultiple", ["m", "x", "p'", "s", "v'"],
      ex_in t' trees (ex_in y trees (ex_in u' trees (multiple_body (vp', vs) vv' (vt', vy, vu')))))
    fun multiple p s v = sy "isHornerMultiple" [vm, vx, p, s, v]
    val collect_law = law 5 [(equal xw (times xt (times xu xy)), one__)] (equal (plus xw (times xx xu)) (times (plus (times xt xy) xx) xu))
    val multiple_program =       (* for x and (w, s) in higher_parts: a Horner form t, and a proof of s = t * w *)
      with_laws [same_law, collect_law] (fn opened => fn [same_, collect_] =>
        higher_program [hx] [] multiple
          (fn hi => fn [rx] => (fn ((ra, ha), rw, hw) => fn done =>
             infer (place_of hi rx [ra, rw] [] opened) [] same_ [inner_times (inner_numeral ha, inner_power hw)] [] (fn proof =>
               let val (w, u) = (element hw, times (element ha) (element hw))
               in done (form_result (multiple w u, multiple_body (w, u)) hi (number_form hi (ra, ha)) proof) end)) | _ => wrong)
          (fn hi => fn [rx] => (fn (rs, (rb, hb), rw, hw, hs) => fn (rz, ih) => fn done =>
             with_horner hi rz ih (fn (f, proof) =>
               let val (i, _, _) = higher_fact [member_set (next_power hw), member_set (#result rs)] hs
                   val (w, u) = (element hw, plus (result_of rs) (times (element hb) (element hw)))
               in infer (place_of hi rx ([rs, rb, rw] @ form_runs f) [] opened) [] collect_ [i, form_inner f, inner_power hw, inner_variable,
                   inner_numeral hb] [proof] (fn proof =>
                    done (form_result (multiple w u, multiple_body (w, u)) hi (next_form_of hi f (rb, hb)) proof)) end)) | _ => wrong)
        | _ => wrong ())
    val add_law = law 4 [(equal xw (times xt xy), one__)] (equal (plus xw xu) (plus (times xt xy) xu))
    val hs = assume (is_tree vs)
    val form_of_numeral =        (* for x and a numeral a: a Horner form of a *)
      with_laws [same_law] (fn opened => fn [same_] => exists_program [hx, ha] [] (pair vx va) (horner_value vm vx va) (fn (hi, [rx, ra]) => (fn done =>
        infer (place_of hi rx [ra] [] opened) [] same_ [inner_numeral ha] [] (fn proof =>
            done (horner_result hi (vm, vx, va) (number_form hi (ra, ha)) proof))) | _ => wrong)
        | _ => wrong ())
    val form_of_sum =            (* for x and s + b with (x, s) in higher_parts: a Horner form of s + b *)
      let val h = assume (mem (pair X_ vs) higher)
      in with_laws [add_law] (fn opened => fn [add_] => members (multiple_program, fn multiple_ =>
           exists_program [hx, hs, hb] [concl h] (pair vx (plus vs vb)) (horner_value vm vx (plus vs vb)) (fn (hi, [rx, r]) => (fn done =>
             let val (rs, rb) = operands [hs, tree_of hb] hi r val (i, _, _) = higher_fact [member_set hs] h
             in use_higher hi multiple_ [(rx, hx)] [] (rs, hX, h) (fn (rv, h') => with_horner hi rv h' (fn (f, proof) =>
                  infer (place_of hi rx ([rs, rb] @ form_runs f) [] opened) [] add_ [i, form_inner f, inner_numeral hb, inner_variable] [proof] (fn proof =>
                    done (horner_result hi (vm, vx, plus vs vb) (next_form_of hi f (rb, hb)) proof)))) end) | _ => wrong)) | _ => wrong ()) end
    (* the choice between the two programs by operand_flag *)
    val hf = assume (is_tree vf)
    val form_program =           (* for x and a polynomial f: a Horner form of f *)
      members (form_of_numeral, fn numeral_ => members (form_of_sum, fn sum_ =>
        exists_program [hx, hf] [in_polynomials vf] (pair vx vf) (horner_value vm vx vf) (fn (hi, [rx, rf]) => (fn done =>
          let
            val rin = input hi
            fun flagged (hl, c) = after hi rf (flag_is_program, hl, c)
            val e = unfold [fresh (), fresh (), fresh ()] polynomials
            val (x, body) = case definiens e of Node ("Class", [x], [p]) => (x, p) | _ => wrong ()
            val cases_ = impE (class_elim x body vf) (move (fn w => mem vf w) e (assume (in_polynomials vf)))
            val (p, q) = case concl cases_ of Node (_, _, [p, q]) => (p, q) | _ => wrong ()
            val at_numeral = let val ha = assume p in numeral_leaf ha (fn (hl, leaf_, c) =>
                  run_program hi numeral_ rin [hx, ha] [] (fn (r, h) => done (choose hi (flagged (hl, c)) (r, guessed hi rin (#1 sum_)) (Leaf leaf_), h))) end
            val at_sum = members (assume q, fn (hs, h) => members (h, fn (hb, h) =>
                  let val (hs', e) = (andE1 h, andE2 h) val s = element hs
                      val (i, flag_s, _) = higher_fact [member_set hs] hs'
                      val u = plus s (element hb)
                      val ts = term_tree i
                      val flag_u = move (fn w => flag_is w tag) (sym (opened_term u)) (law_at sum_flag [M.tree [] (sy "plus_sign" []), ts, tree_of hb] [])
                      val flag_f = move (fn w => flag_is w tag) (sym e) flag_u
                      val law_ = all_law (#2 sum_) [hx, ts, hb] [hs']
                      val law_ = move (fn w => gives_w (element (#1 sum_)) (pair vx w) (horner_value vm vx w)) (sym e) law_
                  in members (law_, fn (hw, h) =>
                       done (choose hi (flagged (h_tag, flag_f)) (guessed hi rin (#1 numeral_), after hi rin (#1 sum_, hw, andE1 h)) (Pair (h0, h0)),
                           andE2 h)) end))
          in orE2 cases_ at_numeral at_sum end) | _ => wrong)))
  end
end;
