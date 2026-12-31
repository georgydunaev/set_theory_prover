(* program/mktds/mktds_truth_clauses.ML: programs that prove in PA how the evaluations treat variables, 0, S, +, * and falsity. Untrusted: every theorem is a
   value of MKTDSPedestal.thm. Choices: mktds_truth_program_statements.ML.dev.md.

   Each is made of one fixed theorem of PA with parameters, proved by completeness, and the program for its instances. The statements are in
   mktds_truth_program_statements.ML. *)
use "mktds/mktds_program_instances.ML";
structure MKTDSTruthClauses =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure F = MKTDSArithmeticFormulas
    structure R = MKTDSExtensionTruth
    structure S = MKTDSTruthProgramStatements
    open MKTDSExtensionArithmetic MKTDSExtensionRules MKTDSExtensionProofs MKTDSExtensionNumerals MKTDSExtensionSets
         MKTDSExtensionAssignments MKTDSEvaluationSteps MKTDSEvaluationValues MKTDSEvaluationConditions MKTDSProgramInstances
    val [e, m, p, q, u, v, x, y] = List.map (V o str) (String.explode "empquvxy")
    val [ve, vm, vp, vq, vu, vv, vx, vy] = List.map Var [e, m, p, q, u, v, x, y]
    fun wrong s = raise MKTDS ("truth_clauses: " ^ s)
    fun code f us = MKTDSExtensionProofs.number f us
    fun value0 (x, v) e = S.value_of (x, e, v)
  in
    (* ---- what "x has at e, with the moves s, the value v" says in a complete extension ---- *)
    fun points_of (env : R.environment) = List.map (#2 o #2) (#values env)
    fun of_symbol env c th = move (fn w => iff (R.holds w (R.assignment_name (#hs env))) (right_side th)) (sym (R.definition c)) th
    val () = R.atoms := ("code_value_is", fn env : R.environment => fn us =>
      let
        val c = sy "code_value_is" us
        val opened_ = definiens (R.definition c)
        val th = of_symbol env c (of_symbol env opened_ (R.reading env (definiens (R.definition opened_))))
        val said = right_side th
        val (x', e', s', v') = (case List.map (value_at env) us of [x, e, s, v] => (x, e, s, v) | _ => wrong "code_value_is")
        val n0 = MKTDSEvaluationFormulas.entry_number MKTDSEvaluationFormulas.in_points (x', e', s', v')
        val goal = evaluated (x', e', s', v')
        val out = impI said (folded_ goal (impE (allInE (assume said) (point (points_of env) n0)) (refl n0)))
        val back =
          let val z = fresh () val same = assume (eq (Var z) n0)
              val some = opened_fresh (assume goal)
              fun with_z w = (case said of Node (_, [m], [_, Node (_, _, [_, q])]) => put [] w m q | _ => wrong "code_value_is")
          in impI goal (renamed_to said (allInI z points (impI (concl same) (move with_z (sym same) (renamed_to (with_z n0) some))))) end
      in F.iff_trans th (iffI out back) end) :: !R.atoms

    (* ---- a fixed theorem for all points ----
       q is "for all points x1 ... xn, if p1, ..., pk, then c": prove gets the points and the |- pi, and gives c. |- q *)
    fun for_points prove q =
      let
        fun go hs q = case q of
            Node ("AllIn", [x], [_, q]) => let val z = fresh () in allInI z points (go (hs @ [point_of (Var z)]) (put [] (Var z) x q)) end
          | _ => premises hs [] q
        and premises hs ps q = case q of
            Node ("Imp", _, [p, q]) => impI p (premises hs (ps @ [assume p]) q)
          | _ => renamed_to q (prove (hs, ps) q)
      in renamed_to q (go [] q) end
    val entry_term = List.map (fn x => S.in_ x S.terms_)
    (* the statement for the variables xs, from the formula c of n terms and the proof for the points *)
    fun clause xs c prove =
      let val hs = entry_term xs
          val th = parameter_theorem (length xs) c (for_points prove)
      in instances hs [] [] th (List.map free_argument hs) (c (List.map Var xs)) end

    (* |- a value of a term or formula, by its condition i, for the points hs and facts *)
    fun shown_by i hs facts = impE (iffE2 i) (search hs facts (right_side i))
    fun at_code condition_ hs v = at_points condition_ (hs @ [point hs v])
    val entry_of_zero = exactly S.entry_of_zero (clause [e] (fn [e] => value0 (code "pa_zero" [], S.zero_) e | _ => wrong "0")
          (fn (hs, _) => fn _ => shown_by (at_code value_of_zero hs zero_) hs []))
    val entry_of_next = exactly S.entry_of_next (clause [x, e, m]
          (fn [x, e, m] => oimp (value0 (x, m) e) (value0 (code "pa_succ" [x], A.succ m) e) | _ => wrong "S")
          (fn ([hx, he, hm], hs) => (fn _ => shown_by (at_points value_of_next [hx, he, point [hm] (next (element hm))]) [hm] hs) | _ => wrong "S"))
    fun entry_of_two (f, condition_, code_op, op_) =
      clause [x, y, e, m, p] (fn [x, y, e, m, p] => oimp (value0 (x, m) e) (oimp (value0 (y, p) e) (value0 (code f [x, y], code_op m p) e)) | _ => wrong f)
        (fn ([hx, hy, he, hm, hp], hs) => (fn _ =>
           shown_by (at_points condition_ [hx, hy, he, point [hm, hp] (op_ (element hm) (element hp))]) [hm, hp] hs) | _ => wrong f)
    val entry_of_sum = exactly S.entry_of_sum (entry_of_two ("pa_plus", value_of_sum, A.plus, sum))
    val entry_of_product = exactly S.entry_of_product (entry_of_two ("pa_times", value_of_product, A.times, product))

    (* ---- the values 1 and 0 of a formula, of which the conditions on both values are known ---- *)
    val one_is_not_zero = allInE MKTDSExtensionPoints.next_not_zero zero_point
    val decided_falsity = exactly S.decided_falsity (clause [e] (fn [e] => S.decides (code "code_bot" [], e) code_bot | _ => wrong "falsity")
          (fn ([he], _) => (fn q => by [at_code value_of_falsity [he] one_, at_code value_of_falsity [he] zero_, one_is_not_zero,
             refl zero_] q) | _ => wrong "falsity"))
  end
end;
