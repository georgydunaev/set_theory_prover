(* program/mktds/mktds_inner_examples.ML: Example 3 of S. Artemov, arXiv:2403.12272, inside Peano arithmetic: a term s(x) of PA, and PA proves for all x at
   once that s(x) is a proof of "x --> not not x". Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_invariant_statements.ML.dev.md. *)
use "mktds/mktds_consistency_selector.ML";
structure MKTDSInnerExamples =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure C = MKTDSTreeCodes
    structure R = MKTDSExtensionTruth
    structure T = MKTDSTreePrograms
    open MKTDSExtensionArithmetic MKTDSExtensionTruths MKTDSExtensionRules MKTDSExtensionProofs MKTDSExtensionTrees MKTDSExtensionProvability MKTDSExtensionReflection
         MKTDSExtensionNumeralSums MKTDSExtensionOpenFormulas
    open MKTDSExtensionTuples.Words
    val (j, n) = (V "j", V "n")
    val hn = point_of (Var n)
    val trees = MKTDSArithmeticNumbers.trees
    val ha = assume (mem va trees)
  in
    (* ---- explicit proofs, in a complete extension ----
       A derivation is |- "u is a proof of c", where c has no symbol for "not": not a is a --> falsity. hs: |- u in points; ts: |- u is a tree. *)
    fun without_not c = case c of                           (* |- c = c without "not" *)
        Node ("point_code_neg", _, _) => let val e = R.definition c in trans e (without_not (definiens e)) end
      | Node ("point_code_imp", _, [_, a, b]) =>
          let val (ea, eb) = (without_not a, without_not b) in trans (cong (fn w => p_imp w b) ea) (cong (fn w => p_imp (definiens ea) w) eb) end
      | _ => refl c
    fun of_proof th = case arguments_of th of [u, c] => (u, c) | _ => raise MKTDS "of_proof"
    fun as_formula e th = move (fn w => proves_point (#1 (of_proof th), w)) e th
    fun as_proof e th = move (fn w => proves_point (w, #2 (of_proof th))) e th
    (* the derivation by_axiom(c), from |- c is an axiom *)
    fun axiom_proof hs ts h = let val c = hd (arguments_of h) val u = symbol "by_axiom" [c]
      in use_rule "proof_axiom" hs [h, true_tree hs ts c] (proves_point (u, c)) end
    (* the same for an axiom of propositional logic: c = point_axiom_k(a, b), ... *)
    fun logical name hs ts c =
      let val e = R.definition c
      in as_formula (trans e (without_not (definiens e))) (axiom_proof hs ts (use_rule name hs ts (judgement ("says_axiom", [c])))) end
    fun by_detachment hs ts (th1, th2) =
      let val ((u, i), (v, c)) = (of_proof th1, of_proof th2)
      in case i of
          Node ("point_code_imp", _, [_, c', a]) => if c' <> c then raise MKTDS "by_detachment" else
            by_theorem detachment [(3, c)] hs (th1 :: th2 :: List.map (true_tree hs ts) [u, v, a, c]) (proves_point (symbol "by_mp" [u, v], a))
        | _ => raise MKTDS "by_detachment: no implication" end

    (* ---- the double negation ---- *)
    fun double x = symbol "double_negation_proof" [x]
    fun doubled x = p_imp x (p_not (p_not x))                                  (* x --> not not x *)
    val _ = point_of_tree_term [ha] (sy "double_negation_proof" [va])      (* makes the symbols *)
    val identity_is_proved =         (* in h, for each tree a: identity_proof(a) is a proof of a --> a *)
      let
        val (a, hs) = (Var n, [hn])
        val ts = [assume (tree a)]
        val mp = by_detachment hs ts
        val i = p_imp a a
        val th = mp (mp (logical "axiom_second" hs ts (symbol "axiom_s" [a, i, a]), logical "axiom_first" hs ts (symbol "axiom_k" [a, i])),
                     logical "axiom_first" hs ts (symbol "axiom_k" [a, a]))
      in all_points [n] (impI (tree a) (as_proof (sym (R.definition (symbol "identity_proof" [a]))) th)) end
    val double_negation_is_proved =  (* in h, for each tree a: double_negation_proof(a) is a proof of a --> not not a *)
      let
        val (a, hs) = (Var n, [hn])
        val ts = [assume (tree a)]
        val mp = by_detachment hs ts
        fun ax name f us = logical name hs ts (symbol f us)
        val (no, bot_) = (p_not a, symbol "code_bot" [])
        val (nn, back) = (p_not no, p_imp no a)
        val own = impE (at_points identity_is_proved [point hs no]) (true_tree hs ts no)
        val own = as_formula (without_not (#2 (of_proof own))) own
        val inner = mp (ax "axiom_first" "axiom_k" [p_imp back nn, a], mp (ax "axiom_second" "axiom_s" [no, a, bot_], own))
        val th = mp (mp (ax "axiom_second" "axiom_s" [a, back, nn], inner), ax "axiom_first" "axiom_k" [a, no])
      in all_points [n] (impI (tree a) (as_formula (sym (without_not (doubled a))) (as_proof (sym (R.definition (double a))) th))) end

    (* ---- inside PA ----
       for all x: "x is the number of a tree" --> "s(x) is a proof of x --> not not x". s(x) = number_double_negation_proof(x) is a term of PA, and so
       is the formula. [WHY] So "exactly one y is s(x)" is pure logic and is not said. A formula is any tree here, as in the rules for axioms. *)
    fun code_doubled t = number "code_imp" [t, number "code_neg" [number "code_neg" [t]]]
    fun code_tree t = code_truth (number "says_tree" [t])
    val selected = code_is_proof_of (number "double_negation_proof" [xn], code_doubled xn)
    fun for_all_numbers c prove =
      #2 (by_points (A.forall bound_name c) (fn q => case q of
          Node (_, [x], [_, p]) => let val z = fresh () in allInI z points (prove (point_of (Var z)) (put [] (Var z) x p)) end | _ => raise MKTDS "for_all_numbers"))
    fun implied prove hx q = case q of Node (_, _, [p, q]) => impI p (renamed_to q (prove hx (assume p))) | _ => raise MKTDS "implied"
    val double_negation_selected_in_arithmetic =
      for_all_numbers (oimp (code_tree xn) selected) (implied (fn hx => fn h => impE (at_points double_negation_is_proved [hx]) h))
    (* The condition can not be left out: for no other number x is s(x) a proof. *)
    val double_negation_selected_only_for_trees =
      for_all_numbers (oimp selected (code_tree xn)) (implied (fn hx => fn h =>
        let val (u, c) = of_proof h val hs = [hx]
        in andE1 (impE (at_points implication_trees [hx, point hs (p_not (p_not (element hx)))]) (#2 (trees_of_proof (point hs u) (point hs c) h))) end))

    (* ---- the term and the function on trees ---- *)
    val () = constructors := !constructors @ MKTDSSelectorProofs.named_proofs                (* so that they are known to be sets *)
    (* |- PA proves: number_f(the quotations of the trees ts) is the quotation of f(ts) *)
    fun term_at_quotations f ts =
      let val u = sy f (List.map element ts)
          val own = C.number_of (List.map quotation_number ts) u
          val hq = quotation_number (MKTDSArithmeticNumbers.tree ts u)
          fun code h = case concl h of Node (_, _, [c, _]) => c | _ => raise MKTDS "term_at_quotations"
      in MKTDSFreshNames.given_consistency (impEs (at_with [] [code own, code hq, u] MKTDSTrueNumbers.equal_numbers) [own, hq]) end
    (* sy f is a class of pairs (x, t(x)) with t given by rule: |- its value at x, for |- x in trees *)
    fun selector_rule t = (V "@x", V "@y", eq (Var (V "@y")) (t (Var (V "@x"))))
    fun selector_value whole sets t x =
      let val th = MKTDSSelectorProofs.value_of_pairs sets (selector_rule t) (x, t x) (refl (t x)) (fn _ => fn h => h)
      in move (fn w => eq (sy "value" [w, x]) (t x)) (sym (unfold (MKTDSArithmeticModel.own_names whole) whole)) th end
    (* |- the function whole, with the value t(x) at x, is primitive recursive on i. in_trees: |- x in trees, from |- x in i *)
    fun recursive_selector whole parts_ t (i, in_trees) =
      let
        val hx = assume (mem (Var n) i)
        val tx = in_trees hx
        val x = Var n
        val sets = List.map A.member_set (hx :: MKTDSArithmeticNumbers.tree (tx :: parts_) (t x) :: parts_)
        val (hj, th) = T.program_for tx ([], parts_, []) (t x)
        val th = move (T.computes (element hj) x) (sym (selector_value whole sets t x)) th
        fun goal p = all_in n i (T.computes p x (sy "value" [whole, x]))
      in close_def_with [j, n] (sy "isPrimitiveRecursive" [whole, i]) (exInI j (goal (Var j)) hj (allInI n i th)) end
    val double_negation_term_is_right = allInI a trees (term_at_quotations "double_negation_proof" [ha])
    val () = define_term ("double_negation_selector", [], let val (x, y, p) = selector_rule (fn x => sy "double_negation_proof" [x]) in pairs_with x y p end)
    val double_negation_selector_is_primitive_recursive =
      recursive_selector (sy "double_negation_selector" []) [] (fn x => sy "double_negation_proof" [x]) (trees, fn h => h)
  end
end;
