(* program/mktds/mktds_explicit_selectors.ML: the definitions for explicit selectors, "s(x) is a proof of e(x)", which is form (7) of
   S. Artemov, arXiv:2403.12272, and examples; the theorems: mktds_explicit_consistency.mktds. Untrusted: every theorem is a value of MKTDSPedestal.thm.
   Choices: mktds_selector_proofs.ML.dev.md.

   w assigns to each pair (t, a) the formula "t is a proof of a" of the coded theory d. The terms t may contain the open variable x. *)
use "mktds/mktds_truth_classes.ML";
structure MKTDSExplicitSelectors =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure S = MKTDSSelectorProofs
    structure T = MKTDSTruthClasses
    val [e, f, h, i, k, m, p, q, t, w] = List.map V ["e", "f", "h", "i", "k", "m", "p", "q", "t", "w"]
    val [ve, vf, vh, vi, vk, vm, vp, vq, vt, vw] = List.map Var [e, f, h, i, k, m, p, q, t, w]
    fun says w (t, a) = value w (pair t a)
    fun chosen h ((r, b), (t, s)) = value h (pair (pair r b) (pair t s))
    fun proof_terms w k d = sy "hasProofTerms" [w, k, d]
    fun refutation_terms w q d = sy "hasRefutationTerms" [w, q, d]
    fun choice_terms w h d = sy "hasChoiceTerms" [w, h, d]
    fun only_provable w b d = sy "provesOnlyProvable" [w, b, d]
    fun selector x t k q h = sy "consistency_selector" [x, t, k, q, h]
    (* d proves that the term y proves a, if the case holds and the chosen one of t and s proves a *)
    fun choice_axioms w (c, t, s, y) d a =
      (proves d (oimp c (oimp (says w (t, a)) (says w (y, a)))), proves d (oimp (oneg c) (oimp (says w (s, a)) (says w (y, a)))))
  in
    (* ---- definitions ----
       k, q and h are operations on terms: k(t, s) applies a proof of an implication to a proof of its premise; q(t, a) proves "t is no proof
       of a" if this is so; h((r, b), (t, s)) is t if r is a proof of b, else s. *)
    val () = List.app define_form
      [("hasApplicationTerms", ["w", "k", "d"], all_sets [t, s, a, c]
          (proves vd (oimp (says vw (vt, oimp va vc)) (oimp (says vw (vs, va)) (says vw (value vk (pair vt vs), vc)))))),
       (* e is a formula of d, and y is the term t if e holds, else s *)
       ("isChosenTerm", ["w", "e", "t", "s", "y", "d"], all_set a (let val (yes, no) = choice_axioms vw (ve, vt, vs, vy) vd va in conj yes no end)),
       ("hasProofTerms", ["w", "k", "d"], conjs
          [all_sets [t, a] (conj (set (says vw (vt, va))) (set (value vk (pair vt va)))),
           all_set a (imp (proves vd va) (ex t (conj (set vt) (proves vd (says vw (vt, va)))))),
           sy "hasApplicationTerms" [vw, vk, vd]]),
       ("hasRefutationTerms", ["w", "q", "d"], all_sets [t, a] (conj (set (value vq (pair vt va)))
           (proves vd (oimp (oneg (says vw (vt, va))) (says vw (value vq (pair vt va), oneg (says vw (vt, va)))))))),
       ("hasChoiceTerms", ["w", "h", "d"], all_sets [r, b, t, s] (let val y = chosen vh ((vr, vb), (vt, vs)) in
           conj (set y) (sy "isChosenTerm" [vw, says vw (vr, vb), vt, vs, y, vd]) end)),
       ("isGeneralisedIn", ["c", "d"], imp (proves vd vc) (proves vd (sy "code_all" [vc]))),
       ("hasSelectorTerms", ["w", "k", "q", "h", "d"], conjs [theory vd, proof_terms vw vk vd, refutation_terms vw vq vd, choice_terms vw vh vd]),
       (* t is a proof of "Bot --> x is no proof of Bot" *)
       ("isTermFromFalsity", ["t", "x", "w", "d"], conjs [set vt, set vx, proves vd (says vw (vt, oimp code_bot (oneg (says vw (vx, code_bot)))))]),
       ("provesOnlyProvable", ["w", "b", "d"], all_sets [t, a] (conj (set (value vb va)) (proves vd (oimp (says vw (vt, va)) (value vb va)))))]
    (* Section 5.2 of the paper: if x is a proof of Bot, apply t, a proof of "Bot --> x is no proof of Bot", to x; else x is refuted. *)
    val () = define_term ("consistency_selector", ["x", "t", "k", "q", "h"],
      chosen vh ((vx, code_bot), (value vk (pair vt vx), value vq (pair vx code_bot))))

    (* the formula "the selector proves that x is no proof of Bot" *)
    val () = define_term ("selected_consistency", ["x", "t", "w", "k", "q", "h"],
      says vw (selector vx vt vk vq vh, oneg (says vw (vx, code_bot))))

    (* The theorems on them: mktds_explicit_consistency.mktds. *)

    (* ---- the hypotheses are satisfied together ----
       consistency_example, with b in place of w, k, q and h: each pair names the formula Bot --> Bot. *)
    val consistency_selector_example =
      let
        val open_proof = pair open_variable code_bot
        fun more (b, d, e) = conjs [neg (proves d code_bot), sy "hasSelectorTerms" [b, b, b, b, d], only_provable b b d, eq e (value b open_proof)]
        fun last_part {b, known, shown, theory_d, ...} =
          let
            val d = T.example_both
            val b' = V "b"
            fun box_is_set sets f = #1 (T.top_facts [] (b, f, is_set sets f))
            fun given sets th = List.foldl (fn (s, th) => impE (impI (concl s) th) s) th sets
            val h = proves d code_bot
            val consistent_ = notI h (by (known (assume h)) (bot ()))
            val [st, sa] = List.map (assume o set) [vt, va]
            fun says' x = says b x
            val (ta, r_b) = (pair vt va, pair vr vb)
            val truth_of_all = shown (says' (vt, va))
            val terms_ = close_def_with [t, a] (proof_terms b b d) (andIs
              [allSetIs [t, a] (andI2 (box_is_set [] ta) (box_is_set [] ta)),
               allSetI a (impI (proves d va) (exI t (conj (set vt) (proves d (says' (vt, va)))) zero
                 (andI2 (is_set [] zero) (shown (says' (zero, va)))))),
               close_def_with [t, s, a, c] (sy "hasApplicationTerms" [b, b, d]) (allSetIs [t, s, a, c] (given [box_is_set [] (pair vt vs)]
                 (shown (oimp (says' (vt, oimp va vc)) (oimp (says' (vs, va)) (says' (value b (pair vt vs), vc)))))))])
            val refutes = let val a_no = oneg (says' (vt, va)) in close_def_with [t, a] (refutation_terms b b d)
              (allSetIs [t, a] (andI2 (box_is_set [] ta) (given [box_is_set [] ta]
                 (shown (oimp a_no (says' (value b ta, a_no))))))) end
            val chooses =
              let val u = pair r_b (pair vt vs)
                  val y = value b u
                  val (yes, no) = choice_axioms b (says' (vr, vb), vt, vs, y) d va
                  fun one q = given [box_is_set [] u] (case q of Node (_, _, [_, g]) => shown g | _ => raise MKTDS "chooses")
              in close_def_with [r, b', t, s] (choice_terms b b d) (allSetIs [r, b', t, s] (andI2 (box_is_set [] u)
                   (close_def_with [a] (sy "isChosenTerm" [b, says' (vr, vb), vt, vs, y, d]) (allSetI a (andI2 (one yes) (one no)))))) end
            val link = close_def_with [t, a] (only_provable b b d) (allSetIs [t, a] (andI2 (box_is_set [] va) (shown (oimp (says' (vt, va)) (value b va)))))
            val same = sym (T.top_value (b, open_proof, is_set [] open_proof))
          in andIs [consistent_, close_def_with [] (sy "hasSelectorTerms" [b, b, b, b, d]) (andIs [theory_d, terms_, refutes, chooses]), link, same] end
      in T.example (zero, zero) T.top_values T.top_facts (fn _ => code_bot) (T.example_top, fn _ => []) more last_part end
    (* inconsistency_example, where no term is a proof of anything: w names always the formula Bot *)
    val no_selector_example =
      let
        val c = V "w'"
        fun link (b, d) = ex c (only_provable (Var c) b d)
        val never = pairs_with (V "@x") (V "@y") (eq (Var (V "@y")) code_bot)
      in T.two_worlds (one zero, zero) (T.zero_in_one_zero, T.zero_not_in_zero) (T.example_top, fn _ => [])
           (fn (b, d, _) => conj (T.not_falsity_box (b, d)) (link (b, d)))
           (fn no => fn {b, shown, box_of, ...} =>
             let
               val d = T.example_both
               val [st, sa] = List.map (assume o set) [vt, va]
               val u = pair vt va
               val is_bot = S.value_of_pairs [st, sa] (V "@x", V "@y", eq (Var (V "@y")) code_bot) (u, code_bot) (refl code_bot) (fn _ => fn out => out)
               val z = fresh ()
               val th = impE (impI (set (value b va)) (shown (oimp code_bot (value b va)))) (box_of (sa, va))
               val th = impE (replace z (proves d (oimp (Var z) (value b va))) (sym is_bot)) th
             in andI2 no (exI c (only_provable (Var c) b d) never (close_def_with [t, a] (only_provable never b d) (allSetIs [t, a] (andI2 (box_of (sa, va)) th)))) end) end
  end
end;
