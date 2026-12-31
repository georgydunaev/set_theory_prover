(* program/mktds/mktds_code_recursion_values.ML: one program gives for a code of a tree the quotation of the tree, its number and a proof in PA that this is
   the value of the quotation; and one program compares two trees. Untrusted: every theorem is a value of MKTDSPedestal.thm.
   Choices: mktds_code_recursion.ML.dev.md. *)
use "mktds/mktds_truth_program_statements.ML";
use "mktds/mktds_sentence_programs.ML";
use "mktds/mktds_equation_programs.ML";
structure MKTDSCodeValues =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSProgramSteps MKTDSProofContexts MKTDSDecisionPrograms
        MKTDSNumeralPrograms
         MKTDSComparisonPrograms MKTDSTableContexts MKTDSClosedInstances
    structure A = MKTDSArithmetic
    structure C = MKTDSTreeEncodings
    structure E = MKTDSArithmeticEquations
    structure F = MKTDSArithmeticFormulas
    structure FP = MKTDSFunctionPrograms
    structure M = MKTDSArithmeticNumbers
    structure NS = MKTDSNumeralSentences
    structure Q = MKTDSEquationPrograms
    structure SP = MKTDSSentencePrograms
    structure T = MKTDSTruthProgramStatements
    structure Tr = MKTDSExtensionTrees
    val (element, member_set, trees, numerals, closed_terms) = (A.element, A.member_set, M.trees, A.numerals, E.closed_terms)
    val (equal, pa_pair, quotation) = (A.equal, F.pa_pair, T.quotation)
    fun wrong s = raise MKTDS ("code_values: " ^ s)
    val h0 = M.tree [] zero
    fun two (h, k) = M.tree [h, k] (pair (element h) (element k))
    val [n, u] = List.map V ["n", "u"]
    val closed_tree_ = allInE MKTDSJudgements.terms_are_trees o E.term_of                    (* |- t in trees, from |- t in closed_terms *)
  in
    (* ---- rules ----
       from a theorem of PA "for all ys: if p1, ..., then q": |- some k in programs. for all closed terms and numerals hs and u1, ..., un
           in trees, if ui proves pi,
       k gives for (hs, u1, ..., un) a proof of q. ts: the terms for ys *)
    val closed_terms_are_trees =
      close_def_with [x] (sub closed_terms trees) (allInI x closed_terms (closed_tree_ (assume (mem vx closed_terms))))
    fun without_domain th = impE (impI (sub closed_terms trees) th) closed_terms_are_trees
    fun shows_with c u = under base zero c u
    fun rule_for sentence_ hs ts ps q =
      open_context context0 (fn opened => with_sentence opened sentence_ (fn (s, c) =>
        let
          val s = closed_instance [] (s, c) ts
          val us = List.map (fn (i, _) => assume (is_tree (Var (V ("@u" ^ Int.toString i))))) (numbered ps)
          val constants = derivation_parts (q :: ps, s)
          val premises = ListPair.map (fn (p, u) => shows_with p (element u)) (ps, us)
        in without_domain (exists_program (hs @ us) premises (tuple (List.map element (hs @ us))) (shows_with q) (fn (hi, rs) => fn done =>
             let val rus = List.drop (rs, length hs) val tree_ = M.tree (List.map #result rs @ constants)
                 val js = ListPair.map (fn (r, p) => J {tree = tree_ p, proof = r, holds = assume (shows_with p (result_of r))}) (rus, ps)
             in derive_in (place_of hi (constant hi h0) rs constants opened) (detached s js) (fn j => done (#proof j, #holds j)) end)) end))
    (* the use of such a rule for the runs of its inputs, with |- what the last ones prove *)
    fun use_rule_for hi rule_ (rs : (run * thm) list) facts use = run_program hi rule_ (tuple_run hi (List.map #1 rs)) (List.map #2 rs) facts use
    fun shown_by hc h = proves_intro (nothing_out h0 hc h)                 (* |- PA proves c, from |- c in trees and the proof *)

    (* ---- the quotation with its value ----
       isQuotationValue(w, t): w = (q, (n, u)), where q is the quotation of the tree t and u proves q = n for the numeral n *)
    val w_ = V "w" val vw = Var w_ val t_ = V "t" val vt = Var t_
    val [vn, vu] = List.map Var [n, u]
    fun value_body w t = conj (eq w (pair (quotation t) (pair vn vu))) (shows_with (equal (quotation t) vn) vu)
    val () = define_form ("isQuotationValue", ["w", "t"], ex_in n numerals (ex_in u trees (value_body vw vt)))
    fun is_value_of w t = sy "isQuotationValue" [w, t]
    fun quotation_closed ht = Tr.quotation_closed ht
    fun value_intro ht (hn, hu, holds) =
      let val t = element ht val w = pair (quotation t) (pair (element hn) (element hu))
          val body = conj (eq w (pair (quotation t) (pair vn vu))) (shows_with (equal (quotation t) vn) vu)
      in close_def_with [n, u] (is_value_of w t) (exInI n (ex_in u trees body) hn (exInI u (put [] (element hn) n body) hu (andI2 (refl w) holds))) end
    (* use gets the runs of q, n and u with |- q in closed_terms, |- n in numerals, |- u in trees, and what u proves *)
    fun with_value_of hi ht (r : run) h use = members (open_def_with [fresh (), fresh ()] h, fn (hn, h) => members (h, fn (hu, h) =>
      let val r = renamed_result (andE1 h) r
          val hq = quotation_closed ht
          val (tq, tn) = (closed_tree_ hq, tree_of hn)
          val rest = right hi r (tq, two (tn, hu))
      in use {q = (left hi r (tq, two (tn, hu)), hq), n = (left hi rest (tn, hu), hn), u = (right hi rest (tn, hu), hu), holds = andE2 h} end))
    val [xw, xt, xu, xy, xx] = List.map A.variable (first_names 5)
    val pair_values = NS.by_values 5 (oimp (equal xw xu) (oimp (equal xt xy) (oimp (FP.value_is [xu, xy] NS.pair_term xx) (equal (pa_pair xw xt) xx))))
          (fn (hs, [e1, e2, e3]) => (fn q => MKTDSExtensionArithmetic.renamed_to q
               (trans (cong (fn z => MKTDSExtensionTruth.point_pair z (element (List.nth (hs, 1)))) e1) (trans (cong (MKTDSExtensionTruth.point_pair
                   (right_side e1)) e2) e3)))
            | _ => wrong "pair_values")
    val [hs_, ht_] = List.map (fn x => assume (mem (Var (V x)) closed_terms)) ["s", "t"]
    val [k1, k2, k3] = List.map (fn x => assume (mem (Var (V x)) numerals)) ["k1", "k2", "k3"]
    val (s0, t0, n1, n2, n3) = (element hs_, element ht_, element k1, element k2, element k3)
    val closed_ = E.closed_numeral
    val pair_rule = rule_for pair_values [hs_, ht_, k1, k2, k3] ([hs_, ht_] @ List.map closed_ [k1, k2, k3])
          [equal s0 n1, equal t0 n2, FP.value_is [n1, n2] NS.pair_term n3] (equal (pa_pair s0 t0) n3)
    val quotation_values =          (* some q in programs. for a tree e that decodes to t, q gives for (∅, e) the quotation of t with its value *)
      let
        fun constant_value ht use = open_context context0 (fn opened => members (allInE E.closed_terms_have_values (quotation_closed ht), fn (hn, h) =>
          let val c = equal (quotation (element ht)) (element hn)
              val hc = M.tree [closed_tree_ (quotation_closed ht), tree_of hn] c
          in with_sentence opened (hc, h) (fn (s, _) => derive_in (place_of h0 (input h0) [] [] opened) s (fn j =>
               let val (hu, holds) = (#result (#proof j), #holds j)
               in use (M.tree [closed_tree_ (quotation_closed ht), tree_of hn, hu] (pair (quotation (element ht)) (pair (element hn) (element hu))),
                   value_intro ht (hn, hu, holds)) end)) end))
        val [r1, q1, r2, q2] = List.map V ["@r1", "@q1", "@r2", "@q2"]
        val [hr1, hq1, hr2, hq2] = List.map (assume o is_tree o Var) [r1, q1, r2, q2]
        val hx = two (hr1, hr2)
        val [p1, p2] = [assume (is_value_of (element hr1) (element hq1)), assume (is_value_of (element hr2) (element hq2))]
        val hq = two (hq1, hq2)
        val ran : thm option ref = ref NONE
      in constant_value h0 (fn c0 => constant_value (M.tree [] (one zero)) (fn c1 =>
           members (FP.function_program [k1, k2] NS.pair_term, fn pair_program => members (pair_rule, fn rule_ =>
             C.along_trees is_value_of c0 c1
               (let
                  val (s1, s2) = case leaves hx [hr1, hr2] (input hx) of [s1, s2] => (s1, s2) | _ => wrong "leaves"
                  val th = with_value_of hx hq1 s1 p1 (fn {q = qa, n = na, u = ua, holds = a} => with_value_of hx hq2 s2 p2 (fn {q = qb, n = nb, u = ub,
                      holds = b} =>
                    SP.with_function_proof hx pair_program NS.pair_term [na, nb] (fn (nc, (ru, c)) =>
                    use_rule_for hx rule_ [qa, qb, na, nb, nc, ua, ub, (ru, #result ru)] [a, b, c] (fn (rp, h) =>
                      let
                        val e = sym (C.quoted_pair (hq1, hq2))
                        val rq = renamed_result e (run_for hx [#1 qa, #1 qb] [] (pa_pair (element (#2 qa)) (element (#2 qb))))
                        val r = tuple_run hx [rq, #1 nc, rp]
                        val h = move (fn w => shows_with (equal w (element (#2 nc))) (result_of rp)) e h
                        val () = ran := SOME (#program r)
                      in gives_result (program_of r) (element hx) (fn w => is_value_of w (element hq))
                           (#result r, #computes r, value_intro hq (#2 nc, #result rp, h)) end))))
                in exInI (V "j") (C.pair_step is_value_of (Var (V "j"))) (valOf (!ran))
                     (all_trees [hr1, hq1, hr2, hq2] (impIs [concl p1, concl p2] th)) end))))) end
    (* use gets the quotation of the tree c with its value, for the run r of a code of c and |- the code decodes to c *)
    fun with_quotation hi (hq, law) (r : run) (hc, d) use =
      members (impE (at_typed law [#result r, hc]) d, fn (hw, h) =>
        with_value_of hi hc (after hi (both hi (constant hi h0) r) (hq, hw, andE1 h)) (andE2 h) use)

    (* ---- two trees are compared: by their numbers ---- *)
    fun no_answer hi r = both hi (constant hi hno) r
    fun answer_yes hi (yes_, no_, c) h =
      let val whole = T.answer (result_of (constant hi h0)) yes_ no_ c
          val q = case whole of Node (_, _, [_, q]) => q | _ => wrong "answer"
      in (constant hi h0, orI1 q (andI2 h (refl zero))) end
    fun answer_no hi (yes_, no_, c) h (r, holds) =          (* holds: |- the result of r is a proof of c *)
      let val r' = no_answer hi r val w = result_of r'
          val (p, body) = case T.answer w yes_ no_ c of Node (_, _, [p, Node (_, _, [_, Node (_, _, [_, body])])]) => (p, body) | _ => wrong "answer"
      in (r', orI2 p (andI2 h (exInI (V "u") body (#result r) (andI2 (refl w) holds)))) end
    fun contradiction_ hc (yes, no) = notE MKTDSArithmeticModel.falsity_is_not_proved (A.in_pa [member_set hc] code_bot (App (Known no, Known yes)))
    val [equal_rule, less_rule, more_rule] =
      let val two_ = [hs_, ht_, k1, k2] val cs = [hs_, ht_] @ List.map closed_ [k1, k2] val given_ = [equal s0 n1, equal t0 n2]
          fun rule_ sentence_ p = rule_for sentence_ (two_ @ [k3]) (cs @ [closed_ k3]) (given_ @ [p]) (oneg (equal s0 t0))
      in [rule_for Q.equal_values two_ cs (given_ @ [at_most_form (n1, n2) A.pa_zero]) (equal s0 t0),
          rule_ Q.less_values (at_most_form (n1, n2) (A.succ n3)), rule_ Q.more_values (more_form (n1, n2) n3)] end
    val names_are_compared =
      members (quotation_values, fn values_ => members (given_context context0 comparison_program, fn compare_ => members (equal_rule, fn r1 =>
          members (less_rule, fn r2 => members (more_rule, fn r3 =>
        let
          val hs as [hx, hy, ha, hb] = List.map (assume o is_tree) [vx, vy, va, vb]
          val [dx, dy] = [assume (C.decodes vx va), assume (C.decodes vy vb)]
          val (qa, qb) = (quotation va, quotation vb)
          val no = oneg (equal qa qb)
          val parts_ = (eq va vb, neg (eq va vb), no)
          val [ca, cb] = List.map quotation_closed [ha, hb]
          val both_trees = [closed_tree_ ca, closed_tree_ cb]
          val (t_yes, t_no) = (M.tree both_trees (equal qa qb), M.tree both_trees no)
          (* a proof of a = b for the quotations gives a = b, and one of the negation refutes it *)
          fun same_ h = impEs (at_with [] [qa, qb, va, vb] MKTDSTrueNumbers.equal_trees) [Tr.quotation_number ha, Tr.quotation_number hb, h]
          fun apart_ h = let val e = assume (eq va vb)
                in notI (eq va vb) (contradiction_ t_yes (move (fn w => E.shows (equal qa (quotation w))) e (E.reflexive ca), h)) end
        in exists_program hs [concl dx, concl dy] (pair vx vy) (fn w => T.answer w (#1 parts_) (#2 parts_) no) (fn (hi, rs) => fn done =>
             case rs of
               [rx, ry] =>
                 with_quotation hi values_ rx (ha, dx) (fn {q = q1, n = m1, u = u1, holds = h1} => with_quotation hi values_ ry (hb, dy) (fn {q = q2,
                     n = m2, u = u2, holds = h2} =>
                 run_program hi compare_ (both hi (both hi (constant hi h0) (#1 m2)) (#1 m1)) [h0, #2 m2, #2 m1] [] (fn (r, h) =>
                   let
                     val known = [q1, q2, m1, m2]
                     val equal_ : comparison_outcome = {other = fn _ => fn _ => constant hi h0, real = fn _ => fn (ru, h3) => fn use =>
                           use_rule_for hi r1 (known @ [u1, u2, (ru, #result ru)]) [h1, h2, h3] (fn (_, k) => use (answer_yes hi parts_ (same_
                               (shown_by t_yes k))))}
                     fun different (r as (hk, _)) : comparison_outcome =
                       {other = fn rd => fn ru => no_answer hi (guessed hi (tuple_run hi (List.map #1 (known @ [(rd, #2 m1), u1, u2]) @ [ru])) hk),
                        real = fn d => fn (ru, h3) => fn use => use_rule_for hi r (known @ [d, u1, u2, (ru, #result ru)]) [h1, h2, h3] (fn (rp, k) =>
                          use (answer_no hi parts_ (apart_ (shown_by t_no k)) (rp, nothing_out h0 t_no k)))}
                   in three_ways hi r h (equal_, different r2, different r3) done end)))
             | _ => wrong "names_are_compared") end)))))
  end
end;
