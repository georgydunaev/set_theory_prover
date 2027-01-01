(* program/mktds/mktds_truth_recursion_steps_bounded.ML: the program for a bounded "for all": from proofs that the values 1 and 0 of a formula a say a and not
   a, and that the bound has its value, a proof of the same for "for all y up to the bound, a". Untrusted: every theorem is a value of MKTDSPedestal.thm.
   Choices: mktds_truth_recursion_statements.ML.dev.md.

   The formula is "for all y, for all z, if y + z = u, then a". The proof for a holds for each list, so the longer list with a value for z is put in, and
   then the one with a value for y. *)
use "mktds/mktds_truth_recursion_steps_quantifiers.ML";
structure MKTDSTruthStepBounded =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSProgramSteps MKTDSTruthStepTools MKTDSTruthStepLevels
         MKTDSTruthStepQuantifiers
    structure A = MKTDSArithmetic
    structure B = MKTDSTruthBounded
    structure F = MKTDSArithmeticFormulas
    structure L = MKTDSFormulaLevels
    structure LM = MKTDSListMembers
    structure PI = MKTDSProgramInstances
    structure RS = MKTDSTruthRecursionStatements
    structure RU = MKTDSTruthRules
    structure S = MKTDSTruthProgramStatements
    structure ST = MKTDSTruthStepStatements
    structure VL = MKTDSVariableLists
    val (element, set_of, quotation, variable, list_, list_name) = (A.element, A.member_set, S.quotation, A.variable, S.list_, S.list_name)
    val [va, vg, vi, vr, vs, vu, vv, vy, vz] = List.map (Var o V) ["a", "g", "i", "r", "s", "u", "v", "y", "z"]
    val (ny, nz) = (RS.ny, RS.nz)
    val (ty, tz, tu, ta) = (LM.name_tree ny, LM.name_tree nz, expression_tree RS.eu, expression_tree RS.ea)
    val (cy, cz, cu, ca) = (closed_quotation ty, closed_quotation tz, closed_quotation tu, closed_quotation ta)
    val (qy, qz, qu, qa) = (quotation_tree ty, quotation_tree tz, quotation_tree tu, quotation_tree ta)
    val in_bounds = assume (mem vu (L.bounds_for vy vz))
    val (plain_u, sides) = case parts 4 (A.out_of in_bounds) of h :: hs => (h, hs) | _ => raise MKTDS "truth step bounded"
    val term_u = term_expression RS.eu (#1 (L.plain_term_parts plain_u))
  in
    (* ---- what the proof for a says, for the lists with a value for z, and for z and y ---- *)
    fun decided_a e = S.decides (quotation va, e) va
    fun with_z e = S.longer (quotation vz, variable vz, e)
    val sets = List.map set_of [ny, nz, RS.ea, qy, qz, qa]
    (* [WHY] not PI.closed_argument: here y and z are inputs, and its theorem has such a name for a bound variable *)
    fun closed_argument h : PI.argument = {term = MKTDSArithmeticEquations.term_of h, absent = fn x => LM.closed_absent (is_set sets x) h}
    val closed_ = List.map closed_argument [ca, cy, cz] @ [expression_argument RS.ea]
    fun put_list facts (arg : PI.argument) c =
      let val sets = set_of (#term arg) :: sets in MKTDSArithmeticEquations.given sets (PI.put_for (facts @ sets, closed_) list_name arg c) end
    val longer_z = PI.free_argument (longer_term nz LM.list_is_truth_term)
    val longer_y = PI.free_argument (longer_term ny LM.list_is_truth_term)
    val apart_ = let val no = hd sides in [no, LM.turned no] end
    val put_z = put_list [] longer_z (decided_a list_)
    val put_y =
      let val facts = apart_ @ PI.apart_from_parameters nz
          val s_ = element (#term longer_y)
          val arg : PI.argument = {term = #term longer_y, absent = fn x =>
                if x = vz then PI.under_sets sets (PI.absent_from (facts @ sets, closed_) vz s_) else #absent longer_y x}
      in put_list facts arg (A.forall vz (decided_a (with_z list_))) end

    (* ---- the program ---- *)
    val decision_of_bounded_all =
      let
        val (di, dr) = (assume (S.decodes vi vy), assume (S.decodes vr vz))
        val (value_u, decision_a) = (RS.value_proof vg vu vv, RS.decision vg va vs)
        val u = sy F.bounded_all [vy, vz, vu, va]
        val same_formula = sym (unfold (body_variables u) u)
        val number = number_is_quotation [ty, tz, tu, ta] u
        val whole = left_side number
        val two_longer = with_z (S.longer (quotation vy, variable vy, list_))
        val decided = List.map (fn v => S.value_of (quotation va, two_longer, v)) [S.one_, S.zero_]
        val whole_values = List.map (fn v => S.value_of (whole, list_, v)) [S.one_, S.zero_]
        val bound_ = A.equal (A.plus (variable vy) (variable vz)) vu
        val inputs = [ny, nz, cy, cz, cu, ca, term_u]
      in program ST.decision_of_bounded_all [RS.tx, RS.hl, RS.tg, RS.ti, ny, RS.tr, nz, RS.eu, RS.ea, RS.tv, ST.tw]
           [RS.tx, RS.tg, RS.ti, ty, qy, RS.tr, tz, qz, tu, qu, ta, qa, RS.tv, ST.tw] [] [list_tree]
           (RS.in_context @ [concl di, concl dr, concl in_bounds, value_u, decision_a])
           (tuple [RS.context, S.reading (vi, vy), S.reading (vr, vz), RS.quoted vu, RS.quoted va, vv, vs]) (RS.decision vg u)
           ([B.true_bounded_all, B.false_bounded_all, RU.decided_bounded_all] @ longer_rules) (fn t as {run, tree, apply, ...} => fn rules => fn done =>
             let val longer_ = List.drop (rules, 3)
             in for_longer_list t longer_ (nz, RS.tr, dr) put_z (given_proof run vs decision_a) (fn p =>
                for_longer_list t longer_ (ny, RS.ti, di) put_y p (fn p =>
                apply (hd rules) inputs [] sides [] (fn e1 => apply (List.nth (rules, 1)) inputs [] sides [] (fn e0 =>
                apply (List.nth (rules, 2)) ([VL.name_of_listed ny, VL.name_of_listed nz, RS.tg] @
                    List.map tree ([S.value_of (quotation vu, list_, vu), bound_] @ decided @ [va] @ whole_values)) [] []
                  [p, given_proof run vv value_u, e1, e0]
                  (done o rewritten (fn c => oimp vg (S.decides (quotation u, list_) c)) same_formula o
                    rewritten (fn w => oimp vg (S.decides (w, list_) (definiens (unfold (body_variables u) u)))) number))))) end) end
  end
end;
