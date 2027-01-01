(* program/mktds/mktds_truth_recursion_tables_of_parts.ML: the table of a term or formula from the input of the recursion along a formula, for each symbol.
   Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_truth_recursion_claim.ML.dev.md. *)
use "mktds/mktds_truth_recursion_programs.ML";
structure MKTDSTruthPartTables =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSProgramSteps MKTDSTruthRecords MKTDSTruthShapes MKTDSTruthCalls
         MKTDSTruthSymbolPrograms
    structure A = MKTDSArithmetic
    structure D = MKTDSDecisionPrograms
    structure L = MKTDSFormulaLevels
    structure M = MKTDSArithmeticNumbers
    structure R = MKTDSExtensionTruth
    structure RS = MKTDSTruthRecursionStatements
    structure T = MKTDSTruthProgramStatements
    val (element, set_of) = (A.element, A.member_set)
    fun wrong s = raise MKTDS ("part_tables: " ^ s)
    val [vb, vc, vg, vn] = List.map (Var o V) ["b", "c", "g", "n"]
    val hb = assume (mem vb M.trees)
  in
    (* the run of a code of c, made from the codes of its parts *)
    fun code_run hx maker (input_ : input_parts) use =
      let val codes = #codes input_ val r = if null codes then constant hx h0 else tuple_run hx codes
      in D.run_program hx maker r (#values input_ @ List.map #result codes) (#decoded input_) (fn (r, d) =>
           use (r, move (T.decodes (result_of r)) (sym (#e input_)) d)) end
    val table_ = fn w => RS.table vn w (RS.levels_of vg vc)
    val decided_ = RS.if_bounded vg vc vb
    (* |- c has not the form, for a symbol of another form *)
    fun other_form form (input_ : input_parts) = move (neg o form) (sym (#e input_)) (L.clash (List.map set_of (#typed input_)) (form (right_side (#e input_))))
    (* no_some: for an implication the first fact says that c does not begin with "for some" *)
    fun plain_part_table (symbol : symbol) extra no_some = members (#maker symbol, fn maker => members (plain_table, fn plain =>
          symbol_program symbol true (decided_ :: extra) table_ (fn (hx, place, input_, hc, more, rb) => fn done => code_run hx maker input_ (fn (rx, d) =>
            D.run_program hx plain (tuple_run hx [rx, #g place, #s place, rb]) [#result rx, List.last (#hs place), #result (#s place), hb, #hn place,
                listed_expression hc] [d, no_some (input_, tl more), other_form L.all_formula input_, hd more, #table place] done))))
    fun simple_table symbol = plain_part_table symbol [] (fn (input_, _) => other_form L.some_formula input_)
    val [variable_table, zero_table, next_table, sum_table, product_table, equation_table, falsity_table] = List.map simple_table
          [variable_symbol, zero_symbol, next_symbol, sum_symbol, product_symbol, equation_symbol, falsity_symbol]
    val implication_table = plain_part_table implication_symbol [neg (L.some_formula vc)] (fn (_, more) => hd more)

    (* does an implication begin with "for some"? *)
    val implication_is_some = members (#maker implication_symbol, fn maker => members (MKTDSCodeBeginnings.some_is_recognised, fn recognised =>
          symbol_program implication_symbol false [] (fn w => T.answer w (L.some_formula vc) (neg (L.some_formula vc)) (oneg
              (MKTDSEvaluationFormulas.code_begins "some" (T.quotation vc)))) (fn (hx, _, input_, hc, _, _) => fn done => code_run hx maker input_ (fn (rx,
                    d) =>
            D.run_program hx recognised rx [#result rx, expression_tree (listed_expression hc)] [d] done))))
    (* the table of bind y d: y with the run of its reading, d with its record p; code: |- i decodes to y, with |- i in trees *)
    fun table_by hx table_law (place : setting_parts) (hy, r_reading, (hi, dy)) (hd_, p : part) (rx, d) (hc, decided, rb) use =
          D.run_program hx table_law (tuple_run hx [#context place, r_reading, #quoted p, rx, rb, #s p])
            (#hs place @ [#hn place, hi, hy, hd_, #result rx, hb, #result (#s p)]) (#facts place @ [dy, hc, d, decided, #table p]) use
    (* from a fact about bind y d the same about c, for e: |- c = bind y d *)
    fun about e p h = move p e h
    val some_part_table = members (#maker implication_symbol, fn maker => members (some_table, fn table_law =>
          symbol_program implication_symbol true [decided_, L.some_formula vc] table_ (fn (hx, place, input_, hc, more, rb) => fn done =>
            code_run hx maker input_ (fn (rx, d) => obtain (open_def (List.nth (more, 1))) (fn (_, th) => obtain th (fn (_, th) => (case parts 3 th of
              [sy_, sd, e] =>
                let
                  val own = listed_parts [sy_, sd] (about e (fn w => mem w (listed (Var (V "l")))) hc)
                  val (hy, hd_) = (#1 (part_of own (set_name sy_)), #1 (part_of own (set_name sd)))
                  val ty = name_tree hy
                  val deep = impE (at_with [sy_, sd] [set_name sy_, set_name sd] (more_ input_)) e
                in opened 6 (open_def deep) (fn ([hz, h1, h2, h3, h4, h5], th) => (case parts 5 th of
                     [ei, dz, i1, i2, k3] =>
                       let val t_reading = M.tree [hz, quoted_tree ty] (T.reading (element hz, element hy))
                       in case split hx [h1, h5] ei (#whole input_) of [r1, _] =>
                            open_inside hx r1 [t_reading, h2] i1 (fn [rz, r2] => open_inside hx r2 [h3, h4] i2 (fn [r3, _] =>
                              open_recorded hx (expression_tree hd_, r3) k3 (fn p =>
                                table_by hx table_law place (hy, rz, (hz, dz)) (hd_, p) (rx, about e (T.decodes (result_of rx)) d)
                                  (about e (fn w => mem w T.expressions) (listed_expression hc), about e (fn w => RS.if_bounded vg w vb) (hd more), rb)
                                  (fn (r, h) => done (r, about (sym e) (fn w => RS.table vn (result_of r) (RS.levels_of vg w)) h)))
                              | _ => wrong "some") | _ => wrong "some") | _ => wrong "some" end
                   | _ => wrong "some") | _ => wrong "some") end
            | _ => wrong "some")))))))
    val for_all_table = members (#maker for_all_symbol, fn maker => members (all_table, fn table_law =>
          symbol_program for_all_symbol true [decided_] table_ (fn (hx, place, input_, hc, more, rb) => fn done => code_run hx maker input_ (fn (rx, d) =>
            let val e = #e input_ val (hy, ha) = case #typed input_ of [h1, h2] => (h1, h2) | _ => wrong "for all"
            in table_by hx table_law place (hy, reading_run input_, (#result (hd (#codes input_)), hd (#decoded input_))) (ha, hd (#parts input_))
                 (rx, about e (T.decodes (result_of rx)) d)
                 (about e (fn w => mem w T.expressions) (listed_expression hc), about e (fn w => RS.if_bounded vg w vb) (hd more), rb)
                 (fn (r, h) => done (r, about (sym e) (fn w => RS.table vn (result_of r) (RS.levels_of vg w)) h)) end))))
  end
end;
