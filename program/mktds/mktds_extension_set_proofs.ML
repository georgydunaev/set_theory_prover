(* program/mktds/mktds_extension_set_proofs.ML: provability in ZF with the numbers of PA, set_theory, inside a complete extension of PA: what PA proves is
   provable in it, modus ponens, and from a proof of falsity each formula. Untrusted: every theorem is a value of MKTDSPedestal.thm.
   Choices: mktds_set_theory.ML.dev.md. *)
use "mktds/mktds_extension_derivations.ML";
structure MKTDSExtensionSetProofs =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure R = MKTDSExtensionTruth
    open MKTDSExtensionArithmetic MKTDSExtensionTruths MKTDSExtensionRules MKTDSExtensionInversion MKTDSExtensionProofs MKTDSExtensionQuotations MKTDSExtensionTrees
         MKTDSExtensionProvability MKTDSExtensionSubstitution MKTDSExtensionReflection MKTDSExtensionRulesProvable MKTDSExtensionNumerals MKTDSExtensionNumeralSums
         MKTDSExtensionNamed MKTDSExtensionTuples MKTDSExtensionSmaller MKTDSExtensionDerivations
    val (a, b, w) = (V "a", V "b", V "w")
    val [va, vb, vw] = List.map Var [a, b, w]
    val [ha, hb, hw] = List.map point_of [va, vb, vw]
    val [ta, tb] = List.map (assume o tree) [va, vb]
    open MKTDSExtensionTuples.Words
  in
    fun proves_set (w, a) = judgement ("says_set_proof", [w, a])
    fun is_assumption k = judgement ("says_assumption", [k])
    (* isSetProvableIn(h, a): some point w is a proof of a from the axioms for sets *)
    val () = define_form ("isSetProvableIn", ["h", "a"], ex_in w points (proves_set (vw, va)))
    fun set_provable a = sy "isSetProvableIn" [vh_, a]
    fun with_set_proof h use = cut_members (open_def_with [fresh ()] h, use)               (* use gets |- w in points and |- w is a proof of a *)
    fun set_provable_by hw h = case concl h of
        Node (_, _, [_, Node (_, _, [_, _, t])]) => let val z = fresh () in close_def_with [z] (set_provable t) (exInI z (proves_set (Var z, t)) hw h) end
      | _ => raise MKTDS "set_provable_by"
    fun is_known kind (_, th) = case concl th of Node (_, _, [_, Node (f, _, _)]) => f = "point_" ^ kind | _ => false
    (* goal, from |- w is a proof of a: use gets the points u and k, and |- k is a conjunction of axioms, |- u is a proof of k --> a in PA and |- k, a are trees *)
    fun set_proof_parts hs goal h use = by_rules hs goal h (fn {points = ps, premises, ...} =>
      let
        val facts = List.map #2 premises
        fun one kind = #2 (valOf (List.find (is_known kind) premises))
        val (hk, hu) = (one "says_assumption", one "says_proof")
        val k = hd (arguments_of hk)
        val u_a = arguments_of hu
        val hs = hs @ ps
      in use hs (hk, hu, k, hd u_a, facts) end)
    val set_proof_is_tree = all_points [w, a] (let val h = assume (proves_set (vw, va)) in impI (concl h)
          (by_rules [hw, ha] (conj (tree vw) (tree va)) h (fn {points = ps, premises, equations, ...} =>
             let val e = equation_of equations vw val facts = List.map #2 premises val hs = [hw, ha] @ ps
             in andI2 (move tree (sym e) (true_tree hs facts (definiens e))) (true_tree hs facts va) end)) end)
    (* |- a is provable from the axioms, from |- k is a conjunction of them and |- k --> a is provable in PA; ts: |- k and a are trees *)
    fun from_assumption hs ts (k, a) hk th = with_proof th (fn (hu, pu) =>
      let val i = point hs (p_imp k a)
          val (tu, _) = trees_of_proof hu i pu
          val hs = hu :: hs
      in set_provable_by (point hs (pair_ (element hu) k)) (use_rule "set_proof" hs (tu :: hk :: pu :: ts) (proves_set (pair_ (element hu) k, a))) end)
    val p_true = symbol "code_true" []
    val true_is_assumption = use_rule "assumption_true" [] [] (is_assumption p_true)
    val provable_is_set_provable = all_points [a] (            (* what PA proves is provable from the axioms for sets *)
      let val h = assume (provable_point va)
          val (ta, tt) = (provable_tree [ha] h, true_tree [ha] [] p_true)
      in impI (concl h) (from_assumption [ha] [ta, tt] (p_true, va) true_is_assumption (use_law weakened [ha] [p_true, va] [tt, h])) end)
    val falsity_gives_all = all_points [w, a] (                 (* from a proof w of falsity, each a *)
      let val h = assume (proves_set (vw, p_bot))
          val goal = set_provable va
          val th = set_proof_parts [hw, ha] goal h (fn hs => fn (hk, hu, k, u, facts) =>
            let val ts = ta :: facts
                val bot_ = true_tree hs ts p_bot
                val tk = true_tree hs ts k
            in from_assumption hs (tk :: ts) (k, va) hk (derived hs (tk :: bot_ :: ts)
                 (Under (k, By (Twice va, Under (no va, By (Proved (provable_by (point hs u) hu), Assumed k)))))) end)
      in impIs (List.map concl [ta, h]) th end)
    val set_detachment = all_points [a, b] (                    (* from a --> b and a: b *)
      let
        val hs = [ha, hb] val i = p_imp va vb
        val (h1, h2) = (assume (set_provable i), assume (set_provable va))
        val goal = set_provable vb
        fun both k k' = symbol "code_neg" [symbol "code_imp" [k, symbol "code_neg" [k']]]
      in impIs (List.map concl [h1, h2]) (with_set_proof h1 (fn (hw1, p1) => with_set_proof h2 (fn (hw2, p2) =>
           set_proof_parts (hw1 :: hw2 :: hs) goal p1 (fn hs => fn (hk1, hu1, k1, u1, facts1) => set_proof_parts hs goal p2 (fn hs => fn (hk2, hu2, k2, u2, facts2) =>
             let
               val i_tree = andE2 (impE (at_points set_proof_is_tree [hw1, point hs i]) p1)
               val tb = andE2 (impE (at_points implication_trees [ha, hb]) i_tree)
               val ts = tb :: facts1 @ facts2
               val (t1, t2) = (true_tree hs ts k1, true_tree hs ts k2)
               val ts = t1 :: t2 :: ts
               val k = both k1 k2
               val tk = true_tree hs ts k
               val hk = use_rule "assumption_two" hs (hk1 :: hk2 :: ts) (is_assumption k)
               val bot_ = true_tree hs ts p_bot
               (* k is not (k1 --> not k2) *)
               val e = trans (R.definition k) (cong (fn w => p_imp (p_imp k1 w) p_bot) (R.definition (p_not k2)))
               val k' = p_imp (p_imp k1 (no k2)) p_bot
               val first = By (Twice k1, Under (no k1, By (Assumed k', Under (k1, By (Twice (no k2), Under (no (no k2), By (Assumed (no k1), Assumed k1)))))))
               val second = By (Twice k2, Under (no k2, By (Assumed k', Under (k1, Assumed (no k2)))))
               fun proof (u, h) = Proved (provable_by (point hs u) h)
               val th = derived hs (bot_ :: ts) (Under (k', By (By (proof (u1, hu1), first), By (proof (u2, hu2), second))))
               val th = move (fn w => provable_point (p_imp w vb)) (sym e) th
             in from_assumption hs (tk :: ts) (k, vb) hk th end))))) end)
  end
end;
