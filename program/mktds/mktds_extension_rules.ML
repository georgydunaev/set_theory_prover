(* program/mktds/mktds_extension_rules.ML: each rule of MKTDSJudgements leads from true numbers of a complete extension to a true number, for all
   points. Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_complete_extensions.ML.dev.md. *)
use "mktds/mktds_extension_truths.ML";
use "mktds/mktds_extension_order.ML";
structure MKTDSExtensionRules =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes
    structure A = MKTDSArithmetic
    structure F = MKTDSArithmeticFormulas
    structure P = MKTDSExtensionPoints
    structure R = MKTDSExtensionTruth
    structure O = MKTDSExtensionOrder
    open MKTDSExtensionArithmetic MKTDSExtensionTruths
    val element = A.element
    val points = P.points
    fun point_of v = assume (mem v points)
    fun conjuncts q = case q of Node ("And", _, [p, q]) => p :: conjuncts q | _ => [q]
  in
    val vh_ = Var (V "h")
    fun number_says (s, us) = sy ("point_" ^ s) (vh_ :: us)            (* the number of the judgement (s, us) *)
    val leaves = List.map (fn i => V ("v" ^ Int.toString i)) (List.tabulate (12, fn i => i))
    (* the variables of a rule, the number of its conclusion, and the numbers that must be true *)
    fun content th =
      let
        val (x, body) = (case concl th of Node ("AllIn", [x], [_, Node (_, _, [body, _])]) => (x, body) | _ => raise MKTDS "content")
        fun go i q = case q of
            Node ("ExIn", [y], [_, Node (_, _, [_, rest])]) => let val (vs, ps) = go (i + 1) (put [] (Var (List.nth (leaves, i))) y rest) in (List.nth (leaves, i) :: vs, ps) end
          | _ => ([], conjuncts q)
        val (vs, ps) = go 0 body
        val c = (case hd ps of Node (_, _, [_, c]) => c | _ => raise MKTDS "content")
      in {variables = vs, conclusion = c, premises = List.map (fn Node (_, _, [_, p, _]) => p | _ => raise MKTDS "content") (tl ps)} end
    (* [WHY] Two rules have a variable that their conclusion does not show. What is needed of it is a hypothesis here, and is proved in
       mktds_extension_inversion.ML. *)
    fun extra name = case (name, List.map Var leaves) of
        ("axiom_instance", _ :: _ :: t :: e :: _) => [at_most t e]
      | ("proof_detachment", u :: v :: a :: c :: _) =>
          let val i = sy "point_code_imp" [vh_, c, a] in [at_most i u, at_most c v] end
      | _ => []
    fun closed_rule_at fixed (name, th) =        (* fixed: terms in place of some variables *)
      let
        val {variables, conclusion, premises} = content th
        fun in_place p = List.foldl (fn ((x, t), p) => put [] t x p) p fixed
        val hv = List.map (point [] o in_place o Var) variables
        val variables = List.filter (fn x => not (List.exists (fn (y, _) => x = y) fixed)) variables
        val (conclusion, premises) = (in_place conclusion, List.map in_place premises)
        val bounds = if null fixed then List.map assume (extra name) else []
        (* for a premise of proof_detachment: the pair of u and c --> a is less than that of (u, v) and a, and so for v and c *)
        val more = (case (name, hv, bounds) of
            ("proof_detachment", [hu, hv, ha, hc], [b1, b2]) =>
              let val [_, i, _] = (case concl b1 of Node (_, _, us) => us | _ => [])
                  fun most_ th = case concl th of Node (_, _, [_, Node (_, _, [_, s]), t]) => impE (at_points O.less_is_most [point [] s, point [] t]) th | _ => raise MKTDS "closed_rule"
              in [most_ (impE (at_points O.doubled_first [point [] i, ha, hu, hv]) b1), most_ (impE (at_points O.doubled_second [hc, ha, hv, hu]) b2)] end
          | _ => []) handle Bind => raise MKTDS "closed_rule"
        val () = O.answers := []
        val c_point = point [] conclusion
        val known = List.map (assume o is_true) premises
        fun build q hs = case (q, hs) of
            (Node (_, [x], [_, p]), h :: hs) =>
              let val v = element h in case put [] v x p of
                  Node (_, _, [_, rest]) => exInI x p h (andI2 (O.most_by bounds (v, conclusion)) (build rest hs)) | _ => raise MKTDS "closed_rule" end
          | _ => andIs (refl conclusion :: ListPair.map (fn (p, h) =>
                   close_def_with [] (reached p conclusion) (andI2 (O.less_by (bounds @ more) (p, conclusion)) h)) (premises, known))
        val at_c = allInE th c_point
        val th = impE at_c (build (#1 (case concl at_c of Node (_, _, [p, q]) => (p, q) | _ => raise MKTDS "closed_rule")) hv)
      in all_points variables (impIs (List.map concl (bounds @ known)) th) end
    fun closed_rule r = closed_rule_at [] r
    fun closed (name, th) = (name, closed_rule (name, th)) handle MKTDS m => raise MKTDS (name ^ ": " ^ m)
    val closed_rules = List.map closed rules_lead
    fun rule name = #2 (valOf (List.find (fn (s, _) => s = name) closed_rules)) handle Option => raise MKTDS ("no rule " ^ name)
    fun rule_content name = content (#2 (valOf (List.find (fn (s, _) => s = name) rules_lead)))
    (* axiom_instance for the term 0 *)
    val zero_code = case #conclusion (rule_content "term_zero") of Node (_, _, [_, u]) => u | _ => raise MKTDS "zero_code"
    val instance_with_zero = closed_rule_at [(List.nth (leaves, 2), zero_code)] (valOf (List.find (fn (s, _) => s = "axiom_instance") rules_lead))
  end
end;
