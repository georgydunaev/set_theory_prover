(* program/mktds/mktds_truth_recursion_programs.ML: what the recursion along a formula computes at each symbol: the proof about the value of a term, the proof
   that decides a bounded formula, and the table. Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_truth_recursion_claim.ML.dev.md. *)
use "mktds/mktds_truth_recursion_calls.ML";
structure MKTDSTruthSymbolPrograms =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSProgramSteps MKTDSProofContexts MKTDSTruthRecords
         MKTDSTruthShapes MKTDSTruthCalls
    structure A = MKTDSArithmetic
    structure CB = MKTDSCodeBeginnings
    structure D = MKTDSDecisionPrograms
    structure L = MKTDSFormulaLevels
    structure M = MKTDSArithmeticNumbers
    structure PF = MKTDSTruthRecursionParts
    structure PC = MKTDSTruthRecursionCodes
    structure R = MKTDSExtensionTruth
    structure RS = MKTDSTruthRecursionStatements
    structure T = MKTDSTruthProgramStatements
    structure TL = MKTDSTruthLaws
    val (element, set_of, trees) = (A.element, A.member_set, M.trees)
    fun wrong s = raise MKTDS ("symbol_programs: " ^ s)
    val [vb, vc, vg, vi, vl, vn, vu] = List.map (Var o V) ["b", "c", "g", "i", "l", "n", "u"]
    val [hb, hi, hu] = List.map (fn v => assume (mem v trees)) [vb, vi, vu]
    val own_names = List.map V ["l", "g", "n", "c"]
  in
    (* ---- what the input i for c says of c and its parts ----
       e: |- c = f(x1, ..., xn); values: |- xi in trees; codes: the runs of their codes; decoded: |- they decode to the xi; typed: |- xi in the object names
       or the expressions; parts: the records; reading: the run of the reading of a name; more: what is said of deeper parts *)
    type input_parts = {e : thm, values : thm list, codes : run list, decoded : thm list, typed : thm list, parts : part list, reading : run option,
          more : thm option, whole : run}
    fun code_ (p : part) = #code p
    fun open_constant c hx ri h use = use {whole = ri, e = andE1 h, values = [], codes = [], decoded = [], typed = [], parts = [], reading = NONE,
          more = NONE} : thm
    fun open_variable hx ri h use = opened 2 (open_def h) (fn ([hz, hy], th) => (case parts 3 th of
          [e, ei, dz] =>
            let val ty = name_tree hy val r = renamed_result ei ri
            in use {whole = ri, e = e, values = [ty], codes = [hd (split hx [hz, quoted_tree ty] ei ri)], decoded = [dz], typed = [hy], parts = [],
                  reading = SOME r,
                    more = NONE} : thm end
        | _ => wrong "variable") | _ => wrong "variable")
    fun open_next hx ri h use = opened 1 (open_def h) (fn ([ha], th) =>
          let val ta = expression_tree ha
          in open_recorded hx (ta, ri) (andE2 th) (fn p => use {whole = ri, e = andE1 th, values = [ta], codes = [code_ p], decoded = [#decoded p],
                typed = [ha], parts = [p],
               reading = NONE, more = NONE} : thm) end | _ => wrong "next")
    fun open_two n hx ri h use = opened 4 (open_def h) (fn ([h1, h2, ha, hb], th) => (case parts n th of
          e :: ei :: k1 :: k2 :: more =>
            let val (ta, tb) = (expression_tree ha, expression_tree hb)
                val (r1, r2) = case split hx [h1, h2] ei ri of [r1, r2] => (r1, r2) | _ => wrong "two"
            in open_recorded hx (ta, r1) k1 (fn p => open_recorded hx (tb, r2) k2 (fn q =>
                 use {whole = ri, e = e, values = [ta, tb], codes = [code_ p, code_ q], decoded = [#decoded p, #decoded q], typed = [ha, hb], parts = [p,
                       q], reading = NONE,
                      more = case more of [th] => SOME th | _ => NONE} : thm)) end
        | _ => wrong "two") | _ => wrong "two")
    fun open_for_all hx ri h use = opened 4 (open_def h) (fn ([hz, hq, hy, ha], th) => (case parts 5 th of
          [e, ei, dz, k, more] =>
            let val (ty, ta) = (name_tree hy, expression_tree ha) val t_reading = M.tree [hz, quoted_tree ty] (T.reading (element hz, element hy))
                val (r1, r2) = case split hx [t_reading, hq] ei ri of [r1, r2] => (r1, r2) | _ => wrong "for all"
            in open_recorded hx (ta, r2) k (fn p =>
                 use {whole = ri, e = e, values = [ty, ta], codes = [left hx r1 (hz, quoted_tree ty), code_ p], decoded = [dz, #decoded p], typed = [hy,
                       ha], parts = [p],
                      reading = SOME r1, more = SOME more} : thm) end
        | _ => wrong "for all") | _ => wrong "for all")
    (* a symbol: does it have parts, the form of its input, how this is opened, the maker of its code, c from its parts *)
    type symbol = {constant : bool, form : expr * expr * expr * expr -> expr, maker : thm,
                   open_ : thm -> run -> thm -> (input_parts -> thm) -> thm}
    fun two_symbol name n maker = {constant = false, form = input_form name, maker = maker, open_ = open_two n} : symbol
    val variable_symbol = {constant = false, form = variable_input, maker = PC.make_variable, open_ = open_variable} : symbol
    val zero_symbol = {constant = true, form = zero_input, maker = PC.make_zero, open_ = open_constant T.zero_} : symbol
    val next_symbol = {constant = false, form = input_form "isNextInput", maker = PC.make_next, open_ = open_next} : symbol
    val sum_symbol = two_symbol "isSumInput" 4 PC.make_sum
    val product_symbol = two_symbol "isProductInput" 4 PC.make_product
    val equation_symbol = two_symbol "isEquationInput" 4 PC.make_equation
    val falsity_symbol = {constant = true, form = falsity_input, maker = PC.make_falsity, open_ = open_constant code_bot} : symbol
    val implication_symbol = two_symbol "isImplicationInput" 5 PC.make_implication
    val for_all_symbol = {constant = false, form = input_form "isForAllInput", maker = PC.make_for_all, open_ = open_for_all} : symbol

    (* ---- one program for the inputs of a symbol ----
       |- some k in programs. for all u, i (and b) in trees, l, g, n, c: if u is the setting for l, g and n, c is a listed expression, i is an input for c and
       the facts extra hold, k gives for (u, i) (or ((u, i), b)) a result w with q w. body gets the tree of the input,
             the parts of the setting and of the input,
       |- c in listed_expressions(l), |- the facts, the run of b, and the function for the end *)
    fun premises_of ({form, constant, ...} : symbol) = [setting (vu, vl, vg, vn), mem vc (listed vl), form (vg, vn, vc, if constant then zero else vi)]
    fun inputs_of ({constant, ...} : symbol) = if constant then ([hu], vu) else ([hu, hi], pair vu vi)
    fun symbol_program (symbol : symbol) with_b extra q body =
      let
        val (hs, at) = inputs_of symbol
        val (hs, at) = if with_b then (hs @ [hb], pair at vb) else (hs, at)
        val premises = premises_of symbol @ extra
        val hx = M.tree hs at
        val rs = leaves hx hs (input hx)
        val (h1, hc, h3, more) = case List.map assume premises of h1 :: h2 :: h3 :: more => (h1, h2, h3, more) | _ => wrong "symbol_program"
        val run_ = ref NONE
        val th = open_setting hx (hd rs) h1 (fn place => #open_ symbol hx (if #constant symbol then constant hx h0 else List.nth (rs, 1)) h3 (fn input_ =>
              body (hx, place, input_, hc, more, List.last rs) (fn (r, h) => (run_ := SOME r; result_is hx r q h))))
        fun text k = List.foldr (fn (h, p) => case concl h of Node (_, _, [Var x, t]) => all_in x t p | _ => wrong "text")
              (List.foldr (fn (x, p) => all x p) (imps premises (gives_w k at q)) own_names) hs
        val r = valOf (!run_)
        val whole = all_trees hs (allIs own_names (impIs premises th))
      in exInI (V "k") (text (Var (V "k"))) (#program r) whole end

    fun listed_at ({e, ...} : input_parts) hc = move (fn w => mem w (listed vl)) e hc              (* |- f(x1, ..., xn) in listed_expressions(l) *)
    fun in_term ({e, ...} : input_parts) h = move (fn w => mem w A.terms) e h
    fun in_bounded ({e, ...} : input_parts) h = move (fn w => mem w L.bounded) e h
    fun back ({e, ...} : input_parts) p (r, h) = (r, move (fn w => p w (result_of r)) (sym e) h)
    val value_ = RS.value_proof vg
    val decision_ = RS.decision vg
    fun fact_at hs law facts = impEs (at_with (List.map set_of hs) (List.map element hs) law) facts

    (* ---- the values of terms ---- *)
    fun term_program symbol law use_law = members (law, fn law => symbol_program symbol false [mem vc A.terms] (value_ vc)
          (fn (hx, place, input_, hc, more, _) => fn done => use_law (hx, place, input_, hc, hd more) (fn (r, hs, facts) =>
             D.run_program hx law r hs facts (done o back input_ value_))))
    fun reading_run ({reading = SOME r, ...} : input_parts) = r | reading_run _ = wrong "reading_run"
    val variable_value = term_program variable_symbol TL.value_of_variable (fn (hx, place : setting_parts, input_, hc, _) => fn use =>
          let val hy = hd (#typed input_)
              val own = #2 (part_of (listed_parts [set_of hy] (listed_at input_ hc)) (element hy))
          in use (both hx (#context place) (reading_run input_), #hs place @ [#result (hd (#codes input_)), hy], #facts place @ #decoded input_ @ [own]) end)
    fun g_tree (place : setting_parts) = List.last (#hs place)
    val zero_value = term_program zero_symbol TL.value_of_zero (fn (_, place, _, _, _) => fn use => use (#g place, [g_tree place], []))
    (* the input (g, (the quoted parts, the proofs that proof_of takes from their records)), with the typed theorems for it *)
    fun with_proofs hx (place : setting_parts) (input_ : input_parts) proof_of =
      let val rs = List.map proof_of (#parts input_)
      in (tuple_run hx (#g place :: List.map #quoted (#parts input_) @ rs), g_tree place :: #typed input_ @ List.map #result rs) end
    fun value_facts (input_ : input_parts) terms_ = List.concat (ListPair.map (fn (h, p : part) => [h, impE (#value p) h]) (terms_, #parts input_))
    val next_value = term_program next_symbol TL.value_of_next (fn (hx, place, input_, _, h) => fn use =>
          let val h_a = fact_at (#typed input_) PF.parts_of_next [in_term input_ h] val (r, hs) = with_proofs hx place input_ #t
          in use (r, hs, value_facts input_ [h_a]) end)
    fun two_value symbol law parts_ = term_program symbol law (fn (hx, place, input_, _, h) => fn use =>
          let val th = fact_at (#typed input_) parts_ [in_term input_ h] val (r, hs) = with_proofs hx place input_ #t
          in use (r, hs, value_facts input_ [andE1 th, andE2 th]) end)
    val sum_value = two_value sum_symbol TL.value_of_sum PF.parts_of_sum
    val product_value = two_value product_symbol TL.value_of_product PF.parts_of_product

    (* ---- the decisions of bounded formulas ---- *)
    fun bounded_program symbol law use_law = members (law, fn law => symbol_program symbol false [mem vc L.bounded] (decision_ vc)
          (fn (hx, place, input_, hc, more, _) => fn done => use_law (hx, place, input_, hc, hd more) (fn (r, hs, facts, e) =>
             D.run_program hx law r hs facts (fn (r, h) => done (r, move (fn w => decision_ w (result_of r)) (sym e) h)))))
    val equation_decision = bounded_program equation_symbol TL.decision_of_equation (fn (hx, place, input_, _, h) => fn use =>
          let val th = fact_at (#typed input_) PF.sides_of_bounded [in_bounded input_ h] val (r, hs) = with_proofs hx place input_ #t
              fun term_ h = #1 (L.plain_term_parts h)
          in use (r, hs, value_facts input_ [term_ (andE1 th), term_ (andE2 th)], #e input_) end)
    val falsity_decision = bounded_program falsity_symbol TL.decision_of_falsity (fn (_, place, input_, _, _) => fn use =>
          use (#g place, [g_tree place], [], #e input_))
    val implication_decision = bounded_program implication_symbol TL.decision_of_implication (fn (hx, place, input_, _, h) => fn use =>
          let val th = fact_at (#typed input_) PF.parts_of_bounded [in_bounded input_ h] val (r, hs) = with_proofs hx place input_ #b
          in use (r, hs, ListPair.map (fn (h, p : part) => impE (#decided p) h) ([andE1 th, andE2 th], #parts input_), #e input_) end)
    fun more_ ({more = SOME th, ...} : input_parts) = th | more_ _ = wrong "more_"
    (* "for all y, d" is bounded: then it is (for all y, for all z, (y + z = u --> a)), and the records of u and a are in the record of d *)
    val for_all_decision = bounded_program for_all_symbol TL.decision_of_bounded_all (fn (hx, place, input_, hc, h) => fn use =>
      opened 3 (fact_at (#typed input_) PF.bounded_after_all [in_bounded input_ h]) (fn ([hz, hu, ha], e) =>
        let
          val e = trans (#e input_) e
          val hy = hd (#typed input_)
          val sets = List.map set_of [hy, hz, hu, ha]
          val own = listed_parts sets (move (fn w => mem w (listed vl)) e hc)
          fun typed h = #1 (part_of own (element h))
          val (tu, ta) = (expression_tree (typed hu), expression_tree (typed ha)) val tz = name_tree (typed hz)
        in opened 8 (open_def (impE (at_with sets (List.map element [hz, hu, ha]) (more_ input_)) e)) (fn ([h_x, h1, h2, h3, h4, h5, h6, h_w], th) =>
             (case parts 7 th of
                [ei, dz, i1, i2, k4, i3, k6] =>
                  let val t_reading = M.tree [h_x, quoted_tree tz] (T.reading (element h_x, element hz))
                  in case split hx [h_w, h1] ei (#whole input_) of [_, r1] =>
                     open_inside hx r1 [t_reading, h2] i1 (fn [rz, r2] =>
                     open_inside hx r2 [h3, h4] i2 (fn [r3, r4] =>
                     open_inside hx r3 [h5, h6] i3 (fn [_, r6] =>
                     open_recorded hx (ta, r4) k4 (fn a_ => open_recorded hx (tu, r6) k6 (fn u_ =>
                       let
                         val u_term = #1 (L.plain_term_parts (hd (parts 4 (A.out_of hu))))
                         val input' = tuple_run hx [#context place, reading_run input_, rz, #quoted u_, #quoted a_, #t u_, #b a_]
                         val hs = #hs place @ [#result (hd (#codes input_)), hy, h_x, typed hz, typed hu, typed ha, #result (#t u_), #result (#b a_)]
                       in use (input', hs, #facts place @ [hd (#decoded input_), dz, hu, impE (#value u_) u_term, impE (#decided a_) ha], e) end))
                     | _ => wrong "bound") | _ => wrong "bound") | _ => wrong "bound") | _ => wrong "bound" end
              | _ => wrong "bound") | _ => wrong "bound") end | _ => wrong "bound"))
  end
end;
