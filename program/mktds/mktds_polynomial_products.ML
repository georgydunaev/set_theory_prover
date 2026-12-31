(* program/mktds/mktds_polynomial_products.ML: Example 2 of arXiv:2403.12272: the product of two polynomials is a polynomial, and one primitive recursive
   selector gives for all polynomials f and g a proof in PA of the equation. Untrusted: every theorem is a value of MKTDSPedestal.thm.
   Choices: mktds_polynomials.ML.dev.md. *)
use "mktds/mktds_polynomial_forms.ML";
structure MKTDSPolynomialProducts =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSProgramSteps MKTDSProofContexts MKTDSDecisionPrograms
        MKTDSNumeralPrograms
         MKTDSChainRecursion MKTDSPolynomials MKTDSHornerPrograms MKTDSHornerSums MKTDSPolynomialForms
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure M = MKTDSArithmeticNumbers
    structure SP = MKTDSSelectorProofs
    structure T = MKTDSTreePrograms
    val (element, member_set, trees, numerals, programs, pa) = (A.element, A.member_set, M.trees, A.numerals, T.programs, A.pa)
    val (plus, times, equal, zero_) = (A.plus, A.times, A.equal, A.pa_zero)
    val [m, f, g, h, i, j, k, n, p, s, t, y] = List.map V ["m", "f", "g", "h", "i", "j", "k", "n", "p", "s", "t", "y"]
    val [vm, vf, vg, vh, vi, vj, vk, vn, vp, vs, vt, vy] = List.map Var [m, f, g, h, i, j, k, n, p, s, t, y]
    val [hx, ht, hy, hn] = List.map (assume o is_tree) [vx, vt, vy, vn]
    fun wrong _ = raise MKTDS "polynomial_products"
    val (p', s') = (V "p", V "s")
    val (X_, h0) = (variable_, M.tree [] zero)
  in
    (* ---- the product of two Horner forms ---- *)
    val h_t = assume (mem (pair vt vy) horner)
    val next_law = law 6 [(equal (times xw xt) xu, variable_of 5), (equal (times xy xt) xx, one__)]
      (equal (times (plus (times xw xc) xy) xt) (plus (plus (times xu xc) zero_) xx))
    val move_law = law 5 [(equal xx (plus (plus (times xw xt) zero_) xu), one__), (equal (plus (plus (times xw xt) zero_) xu) xy, one__)] (equal xx xy)
    val horner_product_program = (* for x, (t, y) and a Horner form s: a Horner form of s * t *)
      with_laws [next_law, move_law] (fn opened => fn [next_, move_] => members (scale_program, fn scale_ => members (horner_sum_program, fn sum_ =>
        horner_program [hx, ht, hy] [concl h_t] (fn s => horner_value vm vx (times s vt))
          (fn hi => fn [rx, rt, ry] => (fn (ra, ha) => fn done => use_horner hi scale_ [(rx, hx), (ra, ha)] [] {term = rt, list = ry, member = h_t} done) |
              _ => wrong)
          (fn hi => fn [rx, rt, ry] => (fn (f, (rb, hb)) => fn (rz, ih) => fn done =>
             let val g = {term = rt, list = ry, member = h_t} : form
             in with_horner hi rz ih (fn (q, proof) => use_horner hi scale_ [(rx, hx), (rb, hb)] [] g (fn (rv, h) => with_horner hi rv h (fn (d, proof') =>
                  let val q' = next_form_of hi q (constant hi (M.tree [] zero_), E.zero_numeral)          (* s * t * x + 0 *)
                  in add_forms hi sum_ rx (q', d) (fn (e, proof'') =>
                       let val p = place_of hi rx ([rb] @ List.concat (List.map form_runs [f, g, q, d, e])) [] opened
                           val [i_f, i_g, i_q, i_d, i_e] = List.map form_inner [f, g, q, d, e]
                       in infer p [] next_ [i_f, i_g, i_q, inner_numeral hb, i_d, inner_variable] [proof, proof'] (fn proof =>
                          infer p [] move_ [i_q, inner_variable, i_d, i_e, inner_times (next_inner i_f hb, i_g)] [proof, proof''] (fn proof =>
                            done (horner_result hi (vm, vx, times (next_form (form_term f) (element hb)) vt) e proof))) end) end))) end) | _ => wrong)))
        | _ => wrong ())

    (* ---- the product of two polynomials ---- *)
    val opened_polynomials = unfold [fresh (), fresh (), fresh ()] polynomials
    val polynomials_are_inner =
      let val h = assume (in_polynomials vf)
          val (x, body) = case definiens opened_polynomials of Node ("Class", [x], [p]) => (x, p) | _ => wrong ()
          val th = impE (class_elim x body vf) (move (fn w => mem vf w) opened_polynomials h)
          val (p, q) = case concl th of Node (_, _, [p, q]) => (p, q) | _ => wrong ()
      in allInI f polynomials (orE2 th (inner_numeral (assume p)) (members (assume q, fn (hs, h) => members (h, fn (hb, h) =>
           let val (i, _, _) = higher_fact [member_set hs] (andE1 h) in move inner_term (sym (andE2 h)) (inner_plus (i, inner_numeral hb)) end)))) end
    fun inner_polynomial h = allInE polynomials_are_inner h
    fun polynomial_tree h = term_tree (inner_polynomial h)
    val [hf, hg] = List.map (assume o is_tree) [vf, vg]
    val [pf, pg] = List.map (assume o in_polynomials) [vf, vg]
    val factors_law = law 5 [(equal xw xu, variable_of 1), (equal xt xy, variable_of 2), (equal (times xu xy) xx, one__)] (equal (times xw xt) xx)
    val last_law = law 3 [(equal xu xw, one__), (equal xw xt, one__)] (equal xu xt)
    val polynomial_product_program =         (* for x, f and g: a polynomial h, and a proof of f * g = h *)
      with_laws [factors_law, last_law] (fn opened => fn [factors_, last_] =>
          members (form_program, fn form_ => members (horner_product_program, fn product_ =>
        members (polynomial_program, fn polynomial_ =>
          exists_program [hx, hf, hg] [concl pf, concl pg] (tuple [vx, vf, vg]) (polynomial_value (times vf vg)) (fn (hi, [rx, rf, rg]) => (fn done =>
            run_program hi form_ (both hi rx rf) [hx, hf] [pf] (fn (r1, h1) => with_horner hi r1 h1 (fn (f1, proof1) =>
            run_program hi form_ (both hi rx rg) [hx, hg] [pg] (fn (r2, h2) => with_horner hi r2 h2 (fn (f2, proof2) =>
            use_horner hi product_ [(rx, hx), (#term f2, #result (#term f2)), (#list f2, #result (#list f2))] [#member f2] f1 (fn (r3, h3) =>
                with_horner hi r3 h3 (fn (f3, proof3) =>
            use_horner hi polynomial_ [(rx, hx)] [] f3 (fn (r4, h4) => with_part hi r4 h4 (fn ((rh, hh), proof4) =>
              let val p = place_of hi rx ([rf, rg, rh] @ List.concat (List.map form_runs [f1, f2, f3])) [] opened
                  val [i1, i2, i3] = List.map form_inner [f1, f2, f3] val [i_f, i_g, i_h] = List.map inner_polynomial [pf, pg, hh]
              in infer p [] factors_ [i_f, i_g, i1, i2, i3] [proof1, proof2, proof3] (fn proof =>
                 infer p [] last_ [i3, i_h, inner_times (i_f, i_g)] [proof, proof4] (fn proof =>
                   done (polynomial_result (times vf vg) hi (rh, hh) proof))) end))))))))) | _ => wrong)))) | _ => wrong ())

    (* ---- the function of a program ----
       function_of_program(j, i): the class of the pairs (n, y), where n is in i and the program j has the result y for n *)
    val [n0, w0] = [V "@n", V "@w"]                  (* [WHY] unusual names, so that no term put for a variable is caught *)
    fun function_rule j i = (n0, w0, conjs [mem (Var n0) i, is_tree (Var w0), computes j (Var n0) (Var w0)])
    val _ = define_term ("function_of_program", ["j", "i"], let val (x, y, p) = function_rule vj vi in pairs_with x y p end)
    fun own_unfolding u = unfold (MKTDSArithmeticModel.own_names u) u          (* with the names of the definition *)
    fun function_of j i = sy "function_of_program" [j, i]
    (* |- value(function_of_program(j, i), n) = y, for |- n in i and |- the program j has the result y for n *)
    fun function_value hj (hn, hy, c) =
      let val i = case concl hn of Node (_, _, [_, i]) => i | _ => wrong ()
          val sets = List.map member_set [hj, hn, hy]
          val th = SP.value_of_pairs sets (function_rule (element hj) i) (element hn, element hy) (andIs [hn, hy, c]) (fn u => fn h =>
                case parts 3 h of [_, hu, c'] => unique (member_set hu :: sets) (c', c) | _ => wrong ())
      in move (fn w => eq (sy "value" [w, element hn]) (element hy)) (sym (own_unfolding (function_of (element hj) i))) th end

    (* ---- Example 2 ---- *)
    val _ = define_term ("polynomial_pairs", [], class n (ex_in f polynomials (ex_in g polynomials (eq vn (pair vf vg)))))
    val pairs_ = sy "polynomial_pairs" []
    fun value_ p n = sy "value" [p, n]
    fun equation_ p (f, g) n = equal (times f g) (value_ p n)
    fun equation_rule p = (n0, w0, ex_in f polynomials (ex_in g polynomials (conj (eq (Var n0) (pair vf vg)) (eq (Var w0) (equation_ p (vf, vg) (Var n0))))))
    val _ = define_term ("product_equations", ["p"], let val (x, y, q) = equation_rule vp in pairs_with x y q end)
    fun equations p = sy "product_equations" [p]
    fun selector_of s p = sy "isSelector" [s, equations p, pairs_, pa]
    (* use gets |- f and g in polynomials and |- n = (f, g) *)
    fun with_pair hn use =
      let val e = unfold [fresh (), fresh (), fresh ()] pairs_
          val (x, body) = case definiens e of Node ("Class", [x], [p]) => (x, p) | _ => wrong ()
      in members (impE (class_elim x body (element hn)) (move (fn w => mem (element hn) w) e hn), fn (hf, h) =>
          members (h, fn (hg, h) => use (hf, hg, h))) end
    (* |- value(product_equations(p), (f, g)) = the equation f * g = p(f, g), where s_value is |- the value of p is a set *)
    fun equation_value p (hf, hg) s_value =
      let
        val (vf, vg) = (element hf, element hg) val n = pair vf vg
        val sets = s_value :: List.map member_set [hf, hg]
        val c = equation_ p (vf, vg) n
        fun body (a, b) c' = conj (eq n (pair a b)) (eq c' (equation_ p (a, b) n))
        (* the names f and g of the rule *)
        val fact = exInI f (ex_in g polynomials (body (Var f, Var g) c)) hf (exInI g (body (vf, Var g) c) hg (andI2 (refl n) (refl c)))
        val th = SP.value_of_pairs sets (equation_rule p) (n, c) fact (fn u => fn h => members (h, fn (ha, h) => members (h, fn (hb, h) =>
              let val (e1, e2) = pair_parts (List.map member_set [ha, hb] @ sets) (andE1 h)          (* f = a, g = b *)
              in move (fn w => eq u (equation_ p (w, vg) n)) (sym e1) (move (fn w => eq u (equation_ p (element ha, w) n)) (sym e2) (andE2 h)) end)))
      in move (fn w => eq (value_ w n) c) (sym (own_unfolding (equations p))) th end

    (* the program without assumptions: for (f, g) it gives (h, u), where h is a polynomial and u a proof of f * g = h *)
    fun is_product (f, g) (h, u) w = conjs [eq w (pair h u), in_polynomials h, proof u (equal (times f g) h) pa]
    fun product_with_proof (f, g) w = ex_in h trees (ex_in s trees (is_product (f, g) (vh, vs) w))
    val product_and_proof =
      members (impE (allE identity_context (MKTDSArithmeticLaws.renamed (for_contexts polynomial_product_program))) identity_is_context, fn program_ =>
        exists_program [hf, hg] [concl pf, concl pg] (pair vf vg) (product_with_proof (vf, vg)) (fn (hi, _) => fn done =>
          run_program hi program_ (both hi (constant hi h0) (input hi)) [h0, hf, hg] [pf, pg] (fn (r, k) => with_part hi r k (fn ((rh, hh), (ru, holds)) =>
            let val (h0', u0) = (result_of rh, result_of ru)
                val proof_ = nothing_out h0 (M.tree [hf, hg, #result rh] (equal (times vf vg) h0')) holds
                val w = pair h0' u0
            in done (both hi rh ru, exInI h (ex_in s trees (is_product (vf, vg) (vh, vs) w)) (#result rh)
                 (exInI s (is_product (vf, vg) (h0', vs) w) (#result ru) (andIs [refl w, hh, proof_]))) end))))
    (* for f and g in polynomials: |- (f, g) is in polynomial_pairs *)
    fun pair_member (hf, hg) =
      let val (a, b) = (fresh (), fresh ()) val e = unfold [fresh (), a, b] pairs_ val u = pair (element hf) (element hg)
          val (x, body) = case definiens e of Node ("Class", [x], [p]) => (x, p) | _ => wrong ()
      in move (fn w => mem u w) (sym e) (impEs (class_intro x body u) [is_set (List.map member_set [hf, hg]) u,
           exInI a (ex_in b polynomials (eq u (pair (Var a) (Var b)))) hf (exInI b (eq u (pair (element hf) (Var b))) hg (refl u))]) end
    val product_is_polynomial =  (* all f, g in polynomials. PA proves f * g = h for some h in polynomials *)
      members (product_and_proof, fn (_, law) =>
          allInI f polynomials (allInI g polynomials (members (all_law law [polynomial_tree pf, polynomial_tree pg] [pf, pg], fn (_, h) =>
        members (andE2 h, fn (_, h) => members (h, fn (_, h) => case parts 3 h of
          [_, hh, p] => exInI k (E.shows (equal (times vf vg) vk)) hh (proves_intro p) | _ => wrong ()))))))
    val product_selector_is_primitive_recursive =
      members (product_and_proof, fn (hj, law) =>
        let
          val [first_, second_] = List.map (fn i => T.program 5 [T.program i [], hj]) [2, 3]
          val (p, s) = (function_of (element first_) pairs_, function_of (element second_) pairs_)
          val hn = assume (mem vn pairs_)
          (* for n in the class: the values of p and s, the theorems about them, and that the programs give them *)
          fun at_n goal prove = with_pair hn (fn (hf, hg, e) => move goal (sym e)
            (members (all_law law [polynomial_tree hf, polynomial_tree hg] [hf, hg], fn (hw, h) =>
                members (andE2 h, fn (hh, h') => members (h', fn (hu, h') => case parts 3 h' of
              [e', h_poly, proof_] =>
                let val hx = M.tree [polynomial_tree hf, polynomial_tree hg] (pair (element hf) (element hg))
                    val r0 = renamed_result e' {program = hj, result = hw, computes = andE1 h}
                    val hn' = pair_member (hf, hg)
                    val (r1, r2) = (left hx r0 (hh, hu), right hx r0 (hh, hu))
                    fun value_of hj r = function_value hj (hn', #result r, #computes r)
                in prove ((hf, hg), (value_of first_ r1, #computes r1, h_poly), (value_of second_ r2, #computes r2, proof_)) end
            | _ => wrong ())))))
          fun recursive function_ hj goal = close_def_with [j, n] (sy "isPrimitiveRecursive" [function_, pairs_])
                (exInI j (all_in n pairs_ (computes vj vn (value_ function_ vn))) hj (allInI n pairs_ goal))
          val p_recursive = recursive p first_ (at_n (fn n => computes (element first_) n (value_ p n)) (fn ((hf, hg), (e, c, _), _) =>
                move (computes (element first_) (pair (element hf) (element hg))) (sym e) c))
          val s_recursive = recursive s second_ (at_n (fn n => computes (element second_) n (value_ s n)) (fn ((hf, hg), _, (e, c, _)) =>
                move (computes (element second_) (pair (element hf) (element hg))) (sym e) c))
          val values_ = allInI n pairs_ (at_n (fn n => in_polynomials (value_ p n)) (fn (_, (e, _, h), _) => move in_polynomials (sym e) h))
          val selects = close_def_with [n] (selector_of s p) (allInI n pairs_ (at_n (fn n => proof (value_ s n) (value_ (equations p) n) pa)
                (fn ((hf, hg), (e, _, h), (e', _, proof_)) =>
                   let val n = pair (element hf) (element hg)
                       val proof_ = move (fn w => proof w (equal (times (element hf) (element hg)) (case concl h of Node (_, _, [t, _]) => t | _ =>
                           wrong ())) pa) (sym e') proof_
                       val proof_ = move (fn w => proof (value_ s n) (equal (times (element hf) (element hg)) w) pa) (sym e) proof_
                       val e'' = equation_value p (hf, hg) (move set (sym e) (member_set h))
                   in move (fn w => proof (value_ s n) w pa) (sym e'') proof_ end)))
          fun whole p s = conjs [sy "isPrimitiveRecursive" [p, pairs_], all_in n pairs_ (in_polynomials (value_ p vn)),
                sy "isPrimitiveRecursive" [s, pairs_], selector_of s p]
        in exI p' (ex s' (whole (Var p') (Var s'))) p (exI s' (whole p (Var s')) s (andIs [p_recursive, values_, s_recursive, selects])) end)
  end
end;
