(* program/mktds/mktds_polynomial_forms.ML: programs that bring a polynomial to its Horner form and back, with proofs in PA that nothing changes.
   Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_polynomials.ML.dev.md. *)
use "mktds/mktds_horner_sums.ML";
structure MKTDSPolynomialForms =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSProgramSteps MKTDSProofContexts MKTDSDecisionPrograms MKTDSNumeralPrograms
         MKTDSChainRecursion MKTDSPolynomials MKTDSHornerPrograms
    structure A = MKTDSArithmetic
    structure M = MKTDSArithmeticNumbers
    structure T = MKTDSTreePrograms
    val (element, member_set, trees, numerals, programs) = (A.element, A.member_set, M.trees, A.numerals, T.programs)
    val (plus, times, equal) = (A.plus, A.times, A.equal)
    val [m, s, k, p', t', u', v'] = List.map V ["m", "s", "k", "p'", "t'", "u'", "v'"]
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
      in members (base, fn (hj, j_law) => members (step, fn (hk, k_law) => members (allInE (allInE (MKTDSArithmeticLaws.renamed left_recursion) hj) hk, fn (hp, law) =>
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
            [fn (_, _, [(hw, _), (ha, _)]) => members (all_law j_law (qs @ [ha, term_tree (inner_power hw)]) (facts @ [hw]), fn (hy, h) => numeral_leaf ha (fn (hl, leaf_, flag_) =>
               let val u = times (element ha) (element hw) val e = opened_term u val tw = term_tree (inner_power hw)
                   val c = move (fn v => computes (element hj) (pair q v) (element hy)) e (andE1 h)
                   val c = law_at at_base [tq, M.tree [] (sy "times_sign" []), tree_of ha, tw, hl, hy] [leaf_, flag_, c]
               in gives_result p (pair q u) (phi (element hw) u) (hy, move (fn v => computes p (pair q v) (element hy)) (sym e) c, andE2 h) end)) | _ => wrong (),
             fn (_, sets, [(hw, _), (hs, SOME ih), (hb, _)]) => members (ih, fn (hz, h) =>
               let val (w, s) = (element hw, #2 (parts_of_pair hs))
                   val (i, flag_, _) = higher_fact (member_set (#term (term_argument (next_part_power hw))) :: sets) hs
                   val (ts, tw) = (term_tree i, term_tree (inner_power hw))
                   val bw = times (element hb) w
                   val u = plus s bw val e = opened_term u
               in members (all_law k_law (qs @ [hb, tw, ts, hz]) (facts @ [hw, hs, andE2 h]), fn (hy, h') =>
                    let val c = move (fn v => computes (element hk) (pair (pair q v) (element hz)) (element hy)) e (andE1 h')
                        val c = law_at at_next [tq, M.tree [] (sy "plus_sign" []), ts, M.tree [tree_of hb, tw] bw, hz, hy] [flag_, andE1 h, c]
                    in gives_result p (pair q u) (phi w u) (hy, move (fn v => computes p (pair q v) (element hy)) (sym e) c, andE2 h') end) end) | _ => wrong ()]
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
           (exists_program (qs @ [hb, hw1, hs1, hz1]) (premises @ [concl h_power, concl h_inner, concl ih]) (pair (pair q at_b) vz1) (phi vw1 at_b) (fn (hi, rs) => fn done =>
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
      in (rv, close_def_with [s, u] (value_ t v) (exInI s (ex_in u trees (body (Var s) (Var u))) (#result rs) (exInI u (body s0 (Var u)) (#result ru) (andIs [refl v, hs, holds])))) end
    fun part_result p = pair_result (in_higher p) (part_value p)
    val polynomial_result = pair_result in_polynomials polynomial_value
    fun with_part hi (r : run) h use = members (open_def h, fn (hs, h) => members (h, fn (hu, h) => case parts 3 h of
        [e, h_member, holds] => let val (rs, ru) = halves [hs, hu] hi (renamed_result e r) in use ((rs, h_member), (ru, holds)) end | _ => wrong ()))
  end
end;
