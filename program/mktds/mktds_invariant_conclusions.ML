(* program/mktds/mktds_invariant_conclusions.ML: Peano arithmetic proves: if a formula t meets Tarski's conditions for all numbers up to z, then z is no
   proof of falsity. Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_invariant_statements.ML.dev.md. *)
use "mktds/mktds_extension_arithmetic.ML";
use "mktds/mktds_extension_assignments.ML";
use "mktds/mktds_extension_inversion.ML";
use "mktds/mktds_extension_order.ML";
use "mktds/mktds_extension_points.ML";
use "mktds/mktds_extension_proofs.ML";
use "mktds/mktds_extension_provability.ML";
use "mktds/mktds_extension_rules.ML";
use "mktds/mktds_extension_sets.ML";
use "mktds/mktds_extension_trees.ML";
use "mktds/mktds_extension_truth.ML";
use "mktds/mktds_extension_truth_clauses.ML";
use "mktds/mktds_extension_truths.ML";
use "mktds/mktds_truth_definitions.ML";
use "mktds/mktds_invariant_statements.ML";
use "mktds/mktds_invariant_steps.ML";
use "mktds/mktds_invariant_assignments.ML";
use "mktds/mktds_invariant_formulas.ML";
use "mktds/mktds_invariant_axioms.ML";
structure MKTDSInvariantConclusions =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure F = MKTDSArithmeticFormulas
    structure M = MKTDSArithmeticNumbers
    structure O = MKTDSExtensionOrder
    structure P = MKTDSExtensionPoints
    structure R = MKTDSExtensionTruth
    structure S = MKTDSInvariantStatements
    open MKTDSExtensionArithmetic MKTDSExtensionTruths MKTDSExtensionRules MKTDSExtensionInversion MKTDSExtensionProofs MKTDSExtensionTrees MKTDSExtensionProvability
         MKTDSExtensionSets MKTDSExtensionAssignments MKTDSTruthDefinitions MKTDSExtensionTruthClauses
         MKTDSInvariantSteps MKTDSInvariantAssignments MKTDSInvariantFormulas MKTDSInvariantAxioms
    val names_ as [a, e, f, n] = List.map V ["a", "e'", "f'", "n'"]
    val [va, ve, vf, vn] = List.map Var names_
    val [ha, he, hf, hn] = List.map (point_of o Var) names_
    val vt = Var (V "t")
    val at_e = assume (functional ve)
    val bot_point = symbol "code_bot" []
  in
    val proofs_give_truths =         (* what a proof up to n proves is true, at each assignment with one value for each name *)
      let
        val [p0, p1] = List.take (F.places, 2)
        val [x_n, x_e, x_f, x_a] = List.map A.variable [F.z_, F.x_, p0, p1]
        fun says (f, u) = all_in n points (imps [concl h_agrees, at_most f vn] (all_in e points (imp (concl at_e) (true_of u ve))))
        val code = A.forall F.z_ (oimp (S.agrees_up_to vt x_n) (oimp (code_most x_f x_n) (A.forall F.x_ (oimp (code_functional x_e) (true_at vt (F.pa_pair x_a x_e))))))
        val th = rule_induction ("says_proof", [p0, p1], code) (fn (hxs as [hg, hq], h, ih) =>
              let
                val (g, q) = (element hg, element hq)
                val small = assume (at_most g vn)
                val th = by_rules hxs (true_of q ve) h (fn f =>
                      let
                        val e_g = equation_of (#equations f) g
                        val hs = #points f @ hxs @ [hn, he]
                        val small' = move (fn w => at_most w vn) e_g small
                        fun is_judgement s (_, th) = (case concl th of Node (_, _, [_, Node (s', _, _)]) => s' = "point_" ^ s | _ => false)
                      in case #rule f of
                          "proof_axiom" =>
                            let val (_, th) = valOf (List.find (is_judgement "says_axiom") (#premises f))
                                val a1 = hd (arguments_of th)
                                val e_q = equation_of (#equations f) q
                                val i = impEs (at_points axioms_are_true [hn, point hs a1, he]) [h_agrees, th, part_most hs small' a1, at_e]
                            in if a1 = q then i else move (fn w => true_of w ve) (sym e_q) i end
                        | _ =>
                            let
                              val proofs = List.filter (is_judgement "says_proof") (#premises f)
                              (* what a part of the proof proves *)
                              fun part (less_, th) =
                                let val [g1, a1] = List.map (point hs) (arguments_of th)
                                    val th' = renamed_to (says (element g1, element a1)) (ih ([g1, a1], less_, th))
                                    val small1 = part_most hs small' (element g1)
                                in (impE (allInE (impEs (allInE th' hn) [h_agrees, small1]) he) at_e,
                                    most_chain hs (impE (at_points formula_is_most [g1, a1]) th, small1)) end
                              val [(first, small1), (second, _)] = List.map part proofs
                              val i = arguments_of (#2 (hd proofs))
                              val (c1, q1) = (case List.last i of Node (_, _, [_, c1, q1]) => (c1, q1) | _ => raise MKTDS "proofs_give_truths")
                          in impE (impE (iffE1 (tarski 1 [point hs c1, point hs q1] he small1)) first) second end
                      end)
              in renamed_to (says (g, q)) (all_points [n] (impIs [concl h_agrees, concl small] (all_points [e] (impI (concl at_e) th)))) end
            | _ => raise MKTDS "proofs_give_truths")
        val h = assume (proves_point (vf, va))
        val small = assume (at_most vf vn)
        val th = (* [WHY] not at_points: it keeps a theorem for each statement, without a look at the hypotheses *)
              impEs (allInE (renamed_to (says (vf, va)) (impE (at_points th [hf, ha]) h)) hn) [h_agrees, small]
      in all_points [n, f, a, e] (impIs (List.map concl [h_agrees, h, small, at_e]) (impE (allInE th he) at_e)) end
    val no_proof_of_falsity =        (* since falsity is not true *)
      let
        val h = assume (proves_point (vf, bot_point))
        val small = assume (at_most vf vn)
        val (h0, hbot) = (point [] nothing_assigned, point [] bot_point)
        val yes = impEs (at_points proofs_give_truths [hn, hf, hbot, h0]) [h_agrees, h, small, nothing_assigned_is_functional]
        val small' = most_chain [hf, hn] (impE (at_points formula_is_most [hf, hbot]) h, small)
        val no = at_points falsity_is_not_true [h0]
      in all_points [n, f] (impIs [concl h_agrees, concl small] (notI (concl h) (notE no (impE (iffE1 (agreement h_agrees (hbot, h0, small'))) yes)))) end

    (* ---- in Peano arithmetic ---- *)
    (* t a formula that is uniform in each complete extension: PA proves the statement, where r_ is the quotation of falsity *)
    val invariant_ends_proved =
      let
        val ht = assume (mem vt R.plain_codes)
        val hu = assume (uniform_everywhere vt)
        val hbot = M.tree [] code_bot
        val r_ = A.element R.closed_variable
        val c = S.invariant_ends r_ vt
        (* [WHY] a variable for the quotation, which the reading would open *)
        fun at_quotation th = allInE (allInI (V "r") E.closed_terms (E.given [A.member_set R.closed_variable] th)) (closed_number (quotation_number hbot))
        val i = cut (uniform_here hu) (at_quotation (R.reading (R.environment_of []) c))
        val hc = at_quotation (R.over [ht] c)
        val e_bot = trans (sym (is_tree_point code_bot)) (point_of_tree_term [] code_bot)          (* |- the point of the quotation = the number of falsity *)
        val (hz, hx) = (new_point (), new_point ())
        val (z, x) = (element hz, element hx)
        val (h1, e_x) = (assume (agrees_up_to vt z), assume (eq x z))
        val h2 = assume (proves_point (x, P.point S.falsity_quoted))
        val no = impEs (at_points no_proof_of_falsity [hz, hx]) [h1, move (fn w => at_most x w) e_x (at_points O.most_itself [hx])]
        val none = notI (concl h2) (notE no (move (fn w => proves_point (x, w)) e_bot h2))
        val th = allInI (name_of hz) points (impI (concl h1) (allInI (name_of hx) points (impI (concl e_x) none)))
        val th = cut (uniform_here hu) (impE (iffE2 i) (renamed_to (#2 (F.sides i)) th))
      in allInI (V "t") R.plain_codes (impI (concl hu) (proved hc th)) end
    val letter_ends = impE (allInE invariant_ends_proved S.letter_is_plain) letter_is_uniform
  end
end;
