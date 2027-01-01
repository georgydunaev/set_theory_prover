(* program/mktds/mktds_truth_recursion_nine_steps.ML: the nine programs of the recursion along a formula, one for each symbol: each gives for every input a
   record with this input, and the record is right if the input is right. Untrusted: every theorem is a value of MKTDSPedestal.thm.
   Choices: mktds_truth_recursion_claim.ML.dev.md. *)
use "mktds/mktds_truth_recursion_tables_of_parts.ML";
structure MKTDSTruthNineSteps =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSProgramSteps MKTDSProofContexts MKTDSTruthRecords
         MKTDSTruthShapes MKTDSTruthCalls MKTDSTruthSymbolPrograms MKTDSTruthPartTables
    structure A = MKTDSArithmetic
    structure L = MKTDSFormulaLevels
    structure M = MKTDSArithmeticNumbers
    structure RS = MKTDSTruthRecursionStatements
    structure T = MKTDSTruthProgramStatements
    val (element, set_of, trees) = (A.element, A.member_set, M.trees)
    fun wrong s = raise MKTDS ("nine_steps: " ^ s)
    val [vc, vg, vi, vl, vn, vu] = List.map (Var o V) ["c", "g", "i", "l", "n", "u"]
    val own_names = List.map V ["l", "g", "n", "c"]
    val own_variables = List.map Var own_names
    val [hi, hu] = List.map (fn v => assume (mem v trees)) [vi, vu]
  in
    (* ---- a program after a run, whatever its input is ----
       [WHY] The program of a step is fixed before its input, and what its parts prove holds only for right inputs. So each part is run without any condition,
       with an unknown result, and what it proves is taken from its law afterwards, since a program has one result for an input. *)
    type call = {run : run, k : thm, input : thm, c : thm}                (* c: |- k computes (the input) the result *)
    fun call hx (r : run) hk use = with_total hk (#result r) (fn (hw, c) => use {run = after hx r (hk, hw, c), k = hk, input = #result r, c = c})
    (* |- q of the result of the call, from |- some w in trees. k computes (the input) w and q(w), in a theorem for this input *)
    fun result_of_call ({run = r, k, input = hi, c} : call) q th = members (th, fn (hw, h) =>
          move q (sym (unique (List.map set_of [k, hi, #result r, hw]) (c, andE1 h))) (andE2 h))

    (* ---- a step from the programs for its parts ----
       value, decision: |- there is a program for it, or the reason why none is needed: |- Bot from |- c is a term, or from |- c is a bounded formula *)
    datatype proof_part = Program of thm | None of input_parts -> thm -> thm
    datatype table_part = Table of thm | Choice of thm * thm * thm        (* does c begin with "for some"? the table if so; the table if not *)
    fun with_programs [] use = use []
      | with_programs (th :: ths) use = members (th, fn p => with_programs ths (fn ps => use (p :: ps)))
    fun laws_of part = case part of Program th => [th] | None _ => []
    fun table_laws part = case part of Table th => [th] | Choice (q, t, t') => [q, t, t']
    val table_at = fn w => RS.table vn w (RS.levels_of vg vc)
    val answer_ = fn w => T.answer w (L.some_formula vc) (neg (L.some_formula vc)) (oneg (MKTDSEvaluationFormulas.code_begins "some" (T.quotation vc)))
    fun intro q hs th = MKTDSCodeRecursion.defined_ q (fn q => MKTDSCodeRecursion.some_members q hs (fn _ => th))
    fun step (symbol : symbol) (value, decision, table) = with_programs (laws_of value @ laws_of decision @ table_laws table) (fn programs_ =>
      let
        val (hs, at) = inputs_of symbol
        val hx = M.tree hs at
        val r0 = input hx
        val ri = if #constant symbol then constant hx h0 else List.last (leaves hx hs r0)
        val (value_programs, rest) = (List.take (programs_, length (laws_of value)), List.drop (programs_, length (laws_of value)))
        val (decision_programs, table_programs) = (List.take (rest, length (laws_of decision)), List.drop (rest, length (laws_of decision)))
        val facts = List.map assume (premises_of symbol)
        (* class_: the condition on c; q: what the result says. use gets the run and |- if c is in the class, then q *)
        fun proof_part part programs_ class_ q use =
          let val h = assume (mem vc class_)
          in case (part, programs_) of
              (Program _, [(hk, law)]) => call hx r0 hk (fn c => use (#run c, impI (concl h) (result_of_call c q (at_law law hs own_variables (facts @ [h])))))
            | (None refuted, _) => use (constant hx h0, impI (concl h) (raa (q zero) (#open_ symbol hx ri (List.nth (facts, 2))
                  (fn input_ => refuted input_ h))))
            | _ => wrong "proof_part" end
        (* use gets the run of the table for the decision b, and |- it is one *)
        fun table_part rb decided use =
          let val with_b = both hx r0 rb
              fun whole law more = at_law law (hs @ [#result rb]) own_variables (facts @ decided :: more)
          in case (table, table_programs) of
              (Table _, [(hk, law)]) => call hx with_b hk (fn c => use (#run c, result_of_call c table_at (whole law [])))
            | (Choice _, [(hq, question), (h1, law1), (h2, law2)]) =>
                call hx r0 hq (fn flag_ => call hx with_b h1 (fn c1 => call hx with_b h2 (fn c2 =>
                call hx (both hx r0 (#run flag_)) (at_typed choice_is_program [#program (#run c1), #program (#run c2)]) (fn chosen =>
                  let
                    val (flag, r1, r2, r) = (#run flag_, #run c1, #run c2, #run chosen)
                    val is = result_of_call flag_ answer_ (at_law question hs own_variables facts)
                    val (p, q) = case concl is of Node (_, _, [p, q]) => (p, q) | _ => wrong "answer"
                    (* the result is that of the program c' which is taken on this side; fact: |- it is a table *)
                    fun taken e side (r' : run) fact =
                      let val own = choose hx (renamed_result e flag) (r1, r2) side
                      in move table_at (unique (List.map set_of [#program r, hx, #result r', #result r]) (#computes own, #computes r)) fact end
                    val yes_ = let val k = assume p in taken (andE2 k) (Leaf MKTDSTreePrograms.zero_leaf) r1
                          (result_of_call c1 table_at (whole law1 [andE1 k])) end
                    val no_ = let val k = assume q in members (andE2 k, fn (hu, k') => taken (andE1 k') (Pair (M.tree [] (pair zero zero), hu)) r2
                          (result_of_call c2 table_at (whole law2 [andE1 k]))) end
                  in use (r, orE2 is yes_ no_) end))))
            | _ => wrong "table_part" end
        val run_ = ref NONE
        val th = proof_part value value_programs A.terms (RS.value_proof vg vc) (fn (rt, f1) =>
              proof_part decision decision_programs L.bounded (RS.decision vg vc) (fn (rb, f2) => table_part rb f2 (fn (rs, f3) =>
                let val r = both hx rt (both hx rb (both hx rs ri))
                    val w = result_of r
                    val parts_ = List.map #result [rt, rb, rs, ri]
                    val right = intro (record (vg, vn, vc, w)) parts_ (andIs [refl w, f1, f2, f3])
                    val all_ = allIs own_names (impIs (List.map concl facts) right)
                    val i = result_of ri
                    val () = run_ := SOME r
                in result_is hx r (step_result (#form symbol) (vu, i)) (andI2 (intro (has_input w i) (List.take (parts_, 3)) (refl w)) all_) end)))
        val k = V "k"
        val law = if #constant symbol then constant_law (#form symbol) else step_law (#form symbol)
      in exInI k (law (Var k)) (#program (valOf (!run_))) (all_trees hs th) end)

    (* ---- the nine steps ---- *)
    fun sets_of (input_ : input_parts) = List.map set_of (#typed input_)
    fun no_value k = None (fn input_ => fn h => no_term k (in_term input_ h) (sets_of input_))
    fun no_decision k = None (fn input_ => fn h => not_bounded k (in_bounded input_ h) (sets_of input_))
    val variable_step = step variable_symbol (Program variable_value, no_decision 0, Table variable_table)
    val zero_step = step zero_symbol (Program zero_value, no_decision 1, Table zero_table)
    val next_step = step next_symbol (Program next_value, no_decision 2, Table next_table)
    val sum_step = step sum_symbol (Program sum_value, no_decision 3, Table sum_table)
    val product_step = step product_symbol (Program product_value, no_decision 4, Table product_table)
    val equation_step = step equation_symbol (no_value 0, Program equation_decision, Table equation_table)
    val falsity_step = step falsity_symbol (no_value 1, Program falsity_decision, Table falsity_table)
    val implication_step = step implication_symbol (no_value 2, Program implication_decision, Choice (implication_is_some, some_part_table, implication_table))
    val for_all_step = step for_all_symbol (no_value 3, Program for_all_decision, Table for_all_table)
  end
end;
