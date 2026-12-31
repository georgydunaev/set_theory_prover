(* program/mktds/mktds_extension_refutation.ML: if a number of a complete extension is not true, PA proves so for its numeral. Untrusted: every
   theorem is a value of MKTDSPedestal.thm. Choices: mktds_complete_extensions.ML.dev.md.

   A step to n is a rule with values u1, u2, ... of its variables, whose conclusion is n and whose premises are true numbers below n. The number n is
   true exactly if there is a step to it. For numbers below n the claim holds by induction, so PA refutes each step to n; and it suffices to look at
   the steps up to a bound, where u1, u2, ... are given by the one number of a tuple. *)
use "mktds/mktds_extension_smaller.ML";
structure MKTDSExtensionRefutation =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure J = MKTDSJudgements
    open MKTDSExtensionArithmetic MKTDSExtensionTruths MKTDSExtensionRules MKTDSExtensionInversion MKTDSExtensionProofs MKTDSExtensionQuotations MKTDSExtensionTrees
         MKTDSExtensionProvability MKTDSExtensionSubstitution MKTDSExtensionReflection MKTDSExtensionRulesProvable MKTDSExtensionNumerals MKTDSExtensionNumeralSums
         MKTDSExtensionNamed MKTDSExtensionTuples
    open MKTDSExtensionTuples.Words
    val (a, b, k, n, p, s, t) = (V "a", V "b", V "k", V "n", V "p", V "s", V "t")
    val [va, vb, vk, vn, vp, vs, vt] = List.map Var [a, b, k, n, p, s, t]
    val [ha, hb, hk, hn, hp, hs_, ht] = List.map point_of [va, vb, vk, vn, vp, vs, vt]
    open MKTDSExtensionSmaller
  in
    (* ---- a step by one rule ----
       code_no_step_R(n_): n_ is no pair of a number n and a tuple that is a step to n by the rule R *)
    (* [WHY] a rule with few variables gets few names: the last one stands for all the other parts of the tuple. With a name for each part, the theorems
       about all rules took four times as long. *)
    val all_parts = length rule_names            (* the parts of the tuple of a step *)
    fun own_parts (r : J.rule) = Int.min (#n r + 1, all_parts)
    fun step_names r = seventh_name :: List.take (rule_names, own_parts r)
    fun step_code r = pa_pair (v seventh_name) (code_tuple (List.map v (List.take (rule_names, own_parts r))))
    fun grouped_points r hus =           (* the points of a tuple with all parts, for the names of the rule *)
      let val k = own_parts r - 1 val rest = List.drop (hus, k)
      in List.take (hus, k) @ [point rest (number_tuple (List.map element rest))] end
    fun step_premises r = let val (_, js, c) = rule_parts r in
          equal (v seventh_name) (number_term c) :: List.map (fn j => of_term smaller (pa_pair (number_term j) (v seventh_name))) js end
    fun no_step_name (r : J.rule) = "code_no_step_" ^ #name r
    val no_steps = List.map (fn r =>
      let val chain = List.foldr (fn (p, q) => oimp p q) code_bot (step_premises r)
          val c = code_all_ (step_names r) (oimp (equal xn (step_code r)) chain)
          val p = define_predicate (fn _ => []) (no_step_name r, c)
          val () = name_predicate p ("isNoStepIn_" ^ #name r)
      in (r, chain, p) end) J.rules
    fun no_step_at (r : J.rule) z = sy ("isNoStepIn_" ^ #name r) [vh_, z]
    (* |- what the rule asks is impossible at n and the points us, from |- n and the tuple us are no step *)
    fun no_step_of h (hn, hus) =
      let val hz = point (hn :: hus) (pair_ (element hn) (number_tuple (List.map element hus)))
      in impE (at_points (opened_fresh (said h hz)) (hn :: hus)) (refl (element hz)) end
    val us = List.map (fn i => V ("u" ^ Int.toString i)) (List.tabulate (all_parts, fn i => i + 1))
    val qs = List.map (fn i => V ("q" ^ Int.toString i)) (List.tabulate (all_parts, fn i => i + 1))
    fun equal_parts hs (us, us') e =          (* |- u1 = u1', ... from |- the tuples us and us' are the same *)
      case (us, us') of
        ([_], [_]) => [e]
      | (u :: us, u' :: us') => let val both = impE (at_points pair_is_injective [point hs u, point hs (number_tuple us), point hs u', point hs (number_tuple us')]) e
                                in andE1 both :: equal_parts hs (us, us') (andE2 both) end
      | _ => raise MKTDS "equal_parts"
    (* PA proves for all n and us: if the premises of the rule imply falsity, the pair of n and the tuple us is no step *)
    fun impossible_step (r, chain, p : predicate) =
      theorem_about [p, smaller] (all_ (length (step_names r)) ^ "iai", code_all_ (step_names r) (oimp chain (of_term p (step_code r))))
        (fn (hs as hn' :: hus, [h, e]) => (fn goal =>
           let
             val hz = List.last hs val hus = List.take (hus, own_parts r)
             val u = no_step_at r (element hz)
             val zs = List.map (fn _ => fresh ()) (hn' :: hus)
             val hzs = List.map (point_of o Var) zs
             val e' = assume (eq (element hz) (pair_ (element (hd hzs)) (number_tuple (List.map element (tl hzs)))))
             val both = impE (at_points pair_is_injective [hn', point hus (number_tuple (List.map element hus)), hd hzs, point hzs (number_tuple (List.map element (tl hzs)))]) (trans (sym e) e')
             val es = andE1 both :: equal_parts (hus @ hzs) (List.map element hus, List.map element (tl hzs)) (andE2 both)
             val th = List.foldl (fn ((x, e), th) => move (fn w => put [] w x (concl th)) e th) h (ListPair.zip (List.map (fn h => case element h of Var x => x | _ => raise MKTDS "impossible_step") (hn' :: hus), es))
           in folded_ u (all_points zs (impI (concl e') th)) end) | _ => raise MKTDS "impossible_step")
    fun premises_of q = case q of Node ("Imp", _, [p, q]) => let val (ps, c) = premises_of q in (p :: ps, c) end | _ => ([], q)
    fun number_of_truth q = case q of Node (_, _, [_, n]) => n | _ => raise MKTDS "number_of_truth"
    (* for n that is not true, numbers us with names qs, and a name t of n: PA proves that n and us are no step by the rule *)
    fun step_is_refuted (r, chain, p : predicate) =
      let
        val (us, qs) = (List.take (us, own_parts r), List.take (qs, own_parts r))
        val hs = hn :: ht :: List.map (point_of o Var) (us @ qs)
        val hn_ = assume (named vt vn)
        val hqs = ListPair.map (fn (q, u) => assume (named (Var q) (Var u))) (qs, us)
        val (below, no) = (assume (refuted_below vn), assume (neg (is_true vn)))
        val own_names = List.map (named_term hs) (hn_ :: hqs)
        val inst = instance_about [p, smaller] hs (impossible_step (r, chain, p)) own_names
        val whole = (case concl inst of Node (_, _, [_, Node (_, _, [_, c, _])]) => c | _ => raise MKTDS "step_is_refuted")
        val law = at_points (law_of r) (List.map (point hs o Var) (List.take (us, #n r)))
        val (ps, c) = premises_of (concl law)
        val (ps, c) = (List.map number_of_truth ps, number_of_truth c)
        val trees = truth_tree smaller :: truth_tree p :: List.map #is_tree own_names @ name_facts
        val hs_all = tree_point_in (#tree smaller) :: tree_point_in (#tree p) :: hs
        fun parts_of c = case c of Node ("point_code_imp", _, [_, a, b]) => (a, b) | _ => raise MKTDS "step_is_refuted"
        fun tree_ u = true_tree hs_all trees u
        fun later (a, b) th = use_law weakened hs_all [a, b] [tree_ a, tree_ b, th]
        fun false_ (a, b) th = use_law refuted_implies hs_all [a, b] [tree_ a, tree_ b, th]
        fun by_cases p yes no = orE2 (by [] (disj p (neg p))) (yes (assume p)) (no (assume (neg p)))
        (* the premises one after the other; facts: those that hold *)
        fun go c [] facts e = raa (provable_point c) (notE no (move is_true (sym e) (impEs law (List.map andE2 (List.rev facts)))))
          | go c (m :: ms) facts e =
              let val (a, b) = parts_of c
                  val term = (case a of Node (_, _, [_, _, Node (_, _, [_, t, _])]) => t | _ => raise MKTDS "step_is_refuted")
              in by_cases (true_below m vn) (fn h => later (a, b) (go b ms (h :: facts) e))
                   (fn h => false_ (a, b) (use_law premise_is_refuted hs [m, vn, term, vt] [name_by hs hqs (term, m), hn_, below, h])) end
        val (a, b) = parts_of whole
        val term = (case a of Node (_, _, [_, _, t]) => t | _ => raise MKTDS "step_is_refuted")
        val chain_ = by_cases (eq vn c) (fn e => later (a, b) (go b ps [] e))
              (fn h => false_ (a, b) (use_law other_value_is_refuted hs [vt, term, vn, c] [hn_, name_by hs hqs (term, c), h]))
      in all_points (n :: t :: us @ qs) (impIs (List.map concl (hn_ :: below :: no :: hqs)) (detached_about [p, smaller] hs inst [chain_])) end
    and truth_tree (p : predicate) = #3 (#known p (name_point (hd rule_names)))
  end
end;
