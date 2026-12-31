(* program/mktds/mktds_extension_listed_proofs.ML: provability in PA with the axioms that a program p lists, inside a complete extension of PA: what PA proves
   is provable in it, modus ponens, and from a proof of falsity each formula. p is any number of a tree. Untrusted: every theorem is a value of
   MKTDSPedestal.thm. Choices: mktds_program_runs.ML.dev.md. *)
use "mktds/mktds_extension_derivations.ML";
structure MKTDSExtensionListedProofs =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure R = MKTDSExtensionTruth
    open MKTDSExtensionArithmetic MKTDSExtensionTruths MKTDSExtensionRules MKTDSExtensionInversion MKTDSExtensionProofs MKTDSExtensionQuotations MKTDSExtensionTrees
         MKTDSExtensionProvability MKTDSExtensionSubstitution MKTDSExtensionReflection MKTDSExtensionRulesProvable MKTDSExtensionNumerals MKTDSExtensionNumeralSums
         MKTDSExtensionNamed MKTDSExtensionTuples MKTDSExtensionSmaller MKTDSExtensionDerivations
    val (a, b, p, w) = (V "a", V "b", V "p", V "w")
    val [va, vb, vp, vw] = List.map Var [a, b, p, w]
    val [ha, hb, hp, hw] = List.map point_of [va, vb, vp, vw]
    val [ta, tb, tp] = List.map (assume o tree) [va, vb, vp]
    open MKTDSExtensionTuples.Words
  in
    fun proves_listed (w, p, a) = judgement ("says_listed_proof", [w, p, a])
    fun is_listed (v, p, k) = judgement ("says_listed", [v, p, k])
    (* isListedProvableIn(h, p, a): some point w is a proof of a from the axioms that p lists *)
    val () = define_form ("isListedProvableIn", ["h", "p", "a"], ex_in w points (proves_listed (vw, vp, va)))
    fun listed_provable (p, a) = sy "isListedProvableIn" [vh_, p, a]
    fun with_listed_proof h use = cut_members (open_def_with [fresh ()] h, use)               (* use gets |- w in points and |- w is a proof of a *)
    fun listed_provable_by hw h = case concl h of
        Node (_, _, [_, Node (_, _, [_, _, q, t])]) => let val z = fresh () in close_def_with [z] (listed_provable (q, t)) (exInI z (proves_listed (Var z, q, t)) hw h) end
      | _ => raise MKTDS "listed_provable_by"
    fun listing_point (v, q, k) = pair_ v (pair_ q k)
    fun is_known kind (_, th) = case concl th of Node (_, _, [_, Node (f, _, _)]) => f = "point_" ^ kind | _ => false
    (* goal, from |- w is a proof of a: use gets |- v lists k, |- u is a proof of k --> a in PA, the points v, k, u, |- that they and a are trees, and the equations for the parts of w *)
    fun listed_proof_parts hs goal h use = by_rules hs goal h (fn {points = ps, premises, equations, ...} =>
      let
        val facts = List.map #2 premises
        fun one kind = #2 (valOf (List.find (is_known kind) premises))
        val (hl, hu) = (one "says_listed", one "says_proof")
        val (v, k) = (case arguments_of hl of [v, _, k] => (v, k) | _ => raise MKTDS "listed_proof_parts")
      in use (hs @ ps) (hl, hu, (v, k, hd (arguments_of hu)), facts, equations) end)
    val listed_proof_is_tree = all_points [w, p, a] (let val h = assume (proves_listed (vw, vp, va)) in impI (concl h)
          (by_rules [hw, hp, ha] (conj (tree vw) (conj (tree vp) (tree va))) h (fn {points = ps, premises, equations, ...} =>
             let val e = equation_of equations vw val facts = List.map #2 premises val hs = [hw, hp, ha] @ ps
             in andIs [move tree (sym e) (true_tree hs facts (definiens e)), true_tree hs facts vp, true_tree hs facts va] end)) end)
    (* |- a is provable from the axioms, from |- v lists k and |- k --> a is provable in PA; ts: |- v, p, k and a are trees *)
    fun from_listing hs ts (v, q, k, a) hl th = with_proof th (fn (hu, pu) =>
      let val i = point hs (p_imp k a)
          val (tu, _) = trees_of_proof hu i pu
          val hs = hu :: hs
          val w = pair_ (listing_point (v, q, k)) (pair_ (element hu) k)
      in listed_provable_by (point hs w) (use_rule "listed_proof" hs (tu :: hl :: pu :: ts) (proves_listed (w, q, a))) end)
    val p_true = symbol "code_true" []
    val p_zero = A.element zero_point
    fun true_is_listed hs ts q = use_rule "listed_true" hs ts (is_listed (p_zero, q, p_true))
    val provable_is_listed_provable = all_points [p, a] (            (* what PA proves is provable from the axioms *)
      let val h = assume (provable_point va)
          val hs = [hp, ha]
          val tt = true_tree hs [ta] p_true
          val tz = true_tree hs [ta] p_zero
      in impIs (List.map concl [tp, ta, h]) (from_listing hs [tp, ta, tt, tz] (p_zero, vp, p_true, va) (true_is_listed hs [tp] vp) (use_law weakened hs [p_true, va] [tt, ta, h])) end)
    val falsity_gives_listed = all_points [w, p, a] (                 (* from a proof w of falsity, each a *)
      let val h = assume (proves_listed (vw, vp, p_bot))
          val goal = listed_provable (vp, va)
          val th = listed_proof_parts [hw, hp, ha] goal h (fn hs => fn (hl, hu, (v, k, u), facts, _) =>
            let val ts = ta :: facts
                val bot_ = true_tree hs ts p_bot
                val tk = true_tree hs ts k
            in from_listing hs (tk :: ts) (v, vp, k, va) hl (derived hs (tk :: bot_ :: ts)
                 (Under (k, By (Twice va, Under (no va, By (Proved (provable_by (point hs u) hu), Assumed k)))))) end)
      in impIs (List.map concl [ta, h]) th end)
    val listed_detachment = all_points [p, a, b] (                    (* from a --> b and a: b *)
      let
        val hs = [hp, ha, hb] val i = p_imp va vb
        val (h1, h2) = (assume (listed_provable (vp, i)), assume (listed_provable (vp, va)))
        val goal = listed_provable (vp, vb)
        fun both k k' = symbol "code_neg" [symbol "code_imp" [k, symbol "code_neg" [k']]]
      in impIs (List.map concl [ta, tb, h1, h2]) (with_listed_proof h1 (fn (hw1, p1) => with_listed_proof h2 (fn (hw2, p2) =>
           listed_proof_parts (hw1 :: hw2 :: hs) goal p1 (fn hs => fn (hl1, hu1, (v1, k1, u1), facts1, _) => listed_proof_parts hs goal p2 (fn hs => fn (hl2, hu2, (v2, k2, u2), facts2, _) =>
             let
               val ts = ta :: tb :: facts1 @ facts2
               val (t1, t2) = (true_tree hs ts k1, true_tree hs ts k2)
               val ts = t1 :: t2 :: ts
               val k = both k1 k2
               val tk = true_tree hs ts k
               val v = pair_ (listing_point (v1, vp, k1)) (listing_point (v2, vp, k2))
               val hl = use_rule "listed_two" hs (hl1 :: hl2 :: ts) (is_listed (v, vp, k))
               val bot_ = true_tree hs ts p_bot
               (* k is not (k1 --> not k2) *)
               val e = trans (R.definition k) (cong (fn w => p_imp (p_imp k1 w) p_bot) (R.definition (p_not k2)))
               val k' = p_imp (p_imp k1 (no k2)) p_bot
               val first = By (Twice k1, Under (no k1, By (Assumed k', Under (k1, By (Twice (no k2), Under (no (no k2), By (Assumed (no k1), Assumed k1)))))))
               val second = By (Twice k2, Under (no k2, By (Assumed k', Under (k1, Assumed (no k2)))))
               fun proof (u, h) = Proved (provable_by (point hs u) h)
               val th = derived hs (bot_ :: ts) (Under (k', By (By (proof (u1, hu1), first), By (proof (u2, hu2), second))))
               val th = move (fn w => provable_point (p_imp w vb)) (sym e) th
             in from_listing hs (tk :: ts) (v, vp, k, vb) hl th end))))) end)
  end
end;
