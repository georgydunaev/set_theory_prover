(* program/mktds/mktds_search_sentences.ML: the theorems of PA that the search for the least proof needs. Untrusted: every theorem is a value of
   MKTDSPedestal.thm. Choices: mktds_decision_programs.ML.dev.md.

   r is a closed term, the number of a formula a. "t is a proof at n" says that t is the number of a proof of the formula "a at the numeral of n". *)
use "mktds/mktds_extension_refutation.ML";
use "mktds/mktds_extension_open_formulas.ML";
use "mktds/mktds_open_provability.ML";
use "mktds/mktds_consistency_selector.ML";
use "mktds/mktds_function_programs.ML";
structure MKTDSSearchSentences =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSNumeralPrograms MKTDSTruthSentences MKTDSFunctionPrograms
    structure A = MKTDSArithmetic
    structure CS = MKTDSConsistencySelector
    structure E = MKTDSArithmeticEquations
    structure F = MKTDSArithmeticFormulas
    structure M = MKTDSArithmeticNumbers
    structure N = MKTDSExtensionNumerals
    structure O = MKTDSExtensionOrder
    structure P = MKTDSExtensionPoints
    structure R = MKTDSExtensionTruth
    structure X = MKTDSExtensionArithmetic
    structure Y = MKTDSExtensionNumeralSums
    open MKTDSExtensionArithmetic MKTDSExtensionRules MKTDSExtensionProofs MKTDSExtensionTrees MKTDSExtensionReflection MKTDSExtensionProvability MKTDSExtensionTruths MKTDSExtensionSmaller MKTDSExtensionRefutation MKTDSExtensionOpenFormulas MKTDSOpenProvability
    val (element, plus, succ, equal, zero_, v) = (A.element, A.plus, A.succ, A.equal, A.pa_zero, A.variable)
    fun wrong _ = raise MKTDS "search_sentences"
    val number = MKTDSExtensionProofs.number
  in
    val r_term = hd R.closed_variables
    val r = element r_term
    (* ---- the formulas; their variables are only in equations ---- *)
    fun at_names xs ns c = List.foldr (fn ((x, n), c) => A.forall x (oimp (equal (v x) n) c)) c (ListPair.zip (xs, ns))
    val (v0, v1) = (F.v0, F.v1)
    fun numeral_is q n = at_names [v0, v1] [q, n] (N.code_numeral (v v0) (v v1))                      (* q is the number of the numeral of n *)
    val proof_there = CS.code_proof_at (r, v v1)
    fun proof_is f n t = at_names [F.n_, v1] [n, t] (f proof_there)
    fun least_is n t = at_names [F.n_, v1] [n, t] (CS.code_least_proof (r, v v1))
    fun none_below n m = at_names [F.n_, v1] [n, m] (A.forall F.z_ (oimp (code_less (v F.z_) (v v1)) (oneg (CS.code_proof_at (r, v F.z_)))))
    fun proof_up_to n b = at_names [F.n_, v1] [n, b] (R.exists F.a_ (sy "code_and" [code_most (v F.a_) (v v1), CS.code_proof_at (r, v F.a_)]))
    (* "v1 proves a at the term with the number v0" *)
    val statement_term = number "says_proof" [v v1, number "code_for_term" [r, v v0]]

    (* ---- what "for all x, if x = n, then c" says, at n itself ---- *)
    fun intro_at q prove = case q of
        Node ("AllIn", [x], [_, Node ("Imp", _, [Node (s, _, [Var y, n]), p])]) =>
          if s = "Eq" andalso x = y then
            let val z = fresh () val e = assume (eq (Var z) n)
            in renamed_to q (allInI z points (impI (concl e) (move (fn w => put [] w x p) (sym e) (intro_at (put [] n x p) prove)))) end
          else prove q
      | _ => prove q
    fun elim_at hs h = case concl h of
        Node ("AllIn", [x], [_, Node ("Imp", _, [Node (s, _, [Var y, n]), _])]) =>
          if s = "Eq" andalso x = y then elim_at hs (impE (allInE h (point hs n)) (refl n)) else h
      | _ => h
    fun by_values n c prove = sentence n c (fn (hs, eqs) => fn q => intro_at q (fn q => prove (hs, List.map (elim_at (hs @ List.map point_theorem R.closed_variables)) eqs) q))
    val [xw, xt, xu, xy, xx] = List.map v (first_names 5)

    (* ---- the number of a numeral ---- *)
    val first_numeral = by_values 2 (oimp (value_is [xt] N.zero_numeral xw) (numeral_is xw zero_)) (fn (hs, [e]) => (fn q =>
          renamed_to q (move (fn w => N.numeral w X.zero_) e N.zero_is_numeral)) | _ => wrong)
    val next_numeral_ = N.next_numeral (v v0)
    val next_number = by_values 3 (oimp (numeral_is xw xt) (oimp (value_is [xw] next_numeral_ xu) (numeral_is xu (succ xt)))) (fn (hs as [hq, hn, _], [k, e]) => (fn q =>
          renamed_to q (move (fn w => N.numeral w (X.next (element hn))) e (impE (at_points N.next_is_numeral [hq, hn]) k))) | _ => wrong)

    (* ---- "t is a proof at n", decided by the answer for its number ---- *)
    val [proof_yes, proof_no] = List.map (fn f =>
      by_values 4 (oimp (numeral_is xw xt) (oimp (value_is [xw, xu] statement_term xy) (oimp (answer f xy) (proof_is f xt xu))))
        (fn (hs as [hq, hn, ht, _], [k, e, h]) => (fn q => 
           let val h = move (fn w => put [] w (V "@z") (case concl h of Node ("Not", _, [_]) => neg (is_true (Var (V "@z"))) | _ => is_true (Var (V "@z")))) (sym e) h
               fun some_ q = case q of Node (_, [x], [_, p]) => (x, p) | _ => wrong ()
           in case q of
                Node ("Not", _, [p]) => notI p (cut_members (assume p, fn (hq', both) =>
                    notE h (move (fn w => is_true (symbol "says_proof" [element ht, symbol "code_for_term" [P.point r, w]])) (Y.same_numeral [hq', hq, hn] (andE1 both) k) (andE2 both))))
              | _ => let val (x, p) = some_ q in exInI x p hq (andI2 k h) end end) | _ => wrong)) [same, oneg]

    (* ---- the search ---- *)
    val none_below_zero = by_values 1 (none_below xw zero_) (fn (hs, _) => fn q => case q of
          Node (_, [x], [_, Node (_, _, [_, p])]) => 
            let val z = fresh () val hz = X.point_of (Var z) val h = assume (less (Var z) X.zero_)
            in renamed_to q (allInI z points (impI (concl h) (with_most h (fn (hk, e) => X.absurd (put [] (Var z) x p) [hz, hk] [(X.one_, e)] (X.sum (Var z) (element hk)))))) end
        | _ => wrong ())
    val least_found = by_values 2 (oimp (none_below xw xt) (oimp (proof_is same xw xt) (least_is xw xt))) (fn (_, [none, h]) => (fn q => renamed_to q (andI2 h none)) | _ => wrong)
    val none_below_next = by_values 2 (oimp (none_below xw xt) (oimp (proof_is oneg xw xt) (none_below xw (succ xt)))) (fn (hs as [_, ht], [none, no]) => (fn q => case q of
          Node (_, [x], [_, Node (_, _, [_, p])]) =>
            let val z = fresh () val hz = X.point_of (Var z) val t = element ht val h = assume (less (Var z) (X.next t))
                val goal = put [] (Var z) x p
                val e = assume (eq (Var z) t)
                val same_ = impI (concl e) (renamed_to goal (move (fn w => put [] w (V "@z") (put [] (Var (V "@z")) x p)) (sym e) (renamed_to (put [] t x p) no)))
                val other = assume (neg (eq (Var z) t))
                val less_ = impI (concl other) (renamed_to goal (impE (allInE none hz) (impEs (andE1 (at_points X.less_next [hz, ht])) [h, other])))
            in renamed_to q (allInI z points (impI (concl h) (by [same_, less_] goal))) end
        | _ => wrong ()) | _ => wrong)
    val some_below = by_values 2 (oimp (none_below xw (succ xt)) (oimp (proof_up_to xw xt) code_bot)) (fn (hs as [_, ht], [none, some_]) => (fn _ =>
          cut_members (some_, fn (hy, both) => notE (impE (allInE none hy) (with_most (andE1 both) (fn (hk, e) =>
            most_intro (X.next (element hy), X.next (element ht)) hk (X.combine [hy, hk, ht] [(X.one_, e)] (X.sum (X.next (element hy)) (element hk), X.next (element ht)))))) (andE2 both))) | _ => wrong)

    val least_is_unique = by_values 3 (oimp (least_is xw xt) (oimp (least_is xw xu) (equal xt xu))) (fn ([_, ht, hu], [h, h']) => (fn q =>
          let val (t, u) = (element ht, element hu) val goal = eq t u
              (* for k < m: k is a proof, and nothing below m is one *)
              fun smaller (hk, h) other k_less =
                let val no = impE (allInE (andE2 other) hk) k_less
                in raa goal (notE no (renamed_to (case concl no of Node (_, _, [p]) => p | _ => wrong ()) (andE1 h))) end
          in renamed_to q (by_three (ht, hu) (smaller (ht, h) h') (fn e => e) (smaller (hu, h') h)) end) | _ => wrong)

    (* ---- the bound ---- *)
    val [_, r', s] = List.map element R.closed_variables
    val [_, r'_term, s_term] = R.closed_variables
    val pair_term = F.pa_pair (v v0) (v v1)
    val pair_is_bounded = by_values 5 (oimp (code_most xw xt) (oimp (code_most xu xy) (oimp (value_is [xt, xy] pair_term xx) (code_most (F.pa_pair xw xu) xx))))
          (fn (hs as [hw, ht, hu, hy, _], [h1, h2, e]) => (fn q =>
             renamed_to q (move (fn z => at_most (R.point_pair (element hw) (element hu)) z) e (impEs (at_points O.both_grow [hw, hu, ht, hy]) [h1, h2]))) | _ => wrong)
    (* s is a closed term. a proof s at n that is at most t *)
    val proof_is_bounded = by_values 2 (oimp (code_most s xt) (oimp (proof_is same xw s) (proof_up_to xw xt))) (fn (hs, [h, k]) => (fn q => case q of
          Node (_, [x], [_, p]) => renamed_to q (exInI x p (point_theorem s_term) (renamed_to (put [] (P.point s) x p) (andI2 h k))) | _ => wrong ()) | _ => wrong)
    (* r' is the number of falsity, and r that of "n_ is no proof of falsity" *)
    val falsity_statement = number "says_proof" [v v0, r']                     (* "v0 proves falsity" *)
    val no_falsity = oneg (code_proof_of r')
    fun is_no_proof n = at_names [F.n_] [n] no_falsity
    val no_proof_of_falsity = by_values 2 (oimp (value_is [xw] falsity_statement xt) (oimp (is_untrue xt) (is_no_proof xw))) (fn (_, [e, h]) => (fn q =>
          renamed_to q (move (fn w => neg (is_true w)) (sym e) h)) | _ => wrong)
    (* a proof of falsity gives a proof of a: by the axioms falsity --> not not a and not not a --> a *)
    val ha = assume (mem va MKTDSArithmeticNumbers.trees)
    val a_there = number "code_for_term" [r, v v1]
    val from_falsity_term = number "by_mp" [number "by_axiom" [number "axiom_dn" [a_there]],
          number "by_mp" [number "by_axiom" [number "axiom_k" [number "code_bot" [], number "code_neg" [a_there]]], v v0]]
    (* the same inside h, for the points of hs. (f, |- f proves a), from |- n proves falsity; facts: |- the numbers of a and n are numbers of trees *)
    fun proof_from_falsity hs facts (n, h) a =
      let
        val (falsity, no) = (symbol "code_bot" [], symbol "code_neg" [a])
        val no_no = symbol "code_neg" [no]
        fun axiom_ name rule_name us =
          let val u = symbol name us val f = symbol "by_axiom" [u]
              val is_axiom = by_theorem (rule rule_name) [] hs facts (judgement ("says_axiom", [u]))
          in (f, move (fn w => proves_point (f, w)) (R.definition u) (use_rule "proof_axiom" hs (is_axiom :: facts) (proves_point (f, u)))) end
        fun mp (f, h1) (g, h2) c b =          (* f proves c --> b, and g proves c *)
          let val u = symbol "by_mp" [f, g] in (u, by_theorem detachment [(3, c)] hs (h1 :: h2 :: facts) (proves_point (u, b))) end
        val (g, th) = mp (axiom_ "axiom_k" "axiom_first" [falsity, no]) (n, h) falsity (symbol "code_imp" [no, falsity])
        val double = move (fn w => proves_point (g, w)) (sym (R.definition no_no)) th
      in mp (axiom_ "axiom_dn" "axiom_classical" [a]) (g, double) no_no a end
    val falsity_gives_proof =          (* r is the quotation of a tree *)
      by_values 4 (oimp (numeral_is xw xt) (oimp (value_is [xt] falsity_statement xu) (oimp (answer same xu) (oimp (value_is [xt, xw] from_falsity_term xy) (proof_up_to xt xy)))))
        (fn (hs as [hq, hn, _, hy], [k, e, h, e']) => (fn q => case q of
            Node (_, [x], [_, p]) =>
              let
                val (n, q1) = (element hn, element hq)
                val hr' = point_theorem r'_term val hr = point_theorem r_term
                val r_is_tree = move tree (sym (point_of_quotation (r, ha))) (is_tree ha)
                val e0 = trans (point_of_quotation (r', M.tree [] code_bot)) (point_of_tree_term [] code_bot)
                val h = move (fn w => proves_point (n, w)) e0 (move is_true (sym e) h)
                val hs = [hq, hn, hr, hr', hy]
                val a1 = symbol "code_for_term" [P.point r, q1]
                val facts = [r_is_tree, #is_tree (Y.numeral_term hs k), #1 (trees_of_proof hn (point hs (symbol "code_bot" [])) h)]
                val (f, th) = proof_from_falsity hs facts (n, h) a1
                val b = element hy
                val th = move (fn w => proves_point (w, a1)) e' th
                val inner_ = put [] b x p
                val hself = at_points O.most_itself [hy]
              in renamed_to q (exInI x p hy (andI2 hself (renamed_to (case inner_ of Node (_, _, [_, p]) => p | _ => wrong ())
                   (let val z = V "@k" in exInI z (conj (N.numeral (Var z) n) (proves_point (b, symbol "code_for_term" [P.point r, Var z]))) hq (andI2 k th) end)))) end
          | _ => wrong ()) | _ => wrong)

    (* ---- a proof u of "a at the numeral n" is one for PA ---- *)
    val numeral_of_number =          (* for a numeral n: its quotation is the number of the numeral of n *)
      let fun goal n = N.numeral (tree_point n) (P.point n)
          val m = V "m" val tree_ = fn h => allInE MKTDSTreePrograms.numerals_are_trees h
      in E.numeral_induction (m, goal)
           (move (fn w => N.numeral w (P.point zero_)) (sym (point_of_tree_term [] zero_)) (move (fn w => N.numeral (symbol "pa_zero" []) w) (sym (P.point_value [] [] zero_)) N.zero_is_numeral))
           (fn (hm, ih) => let val n = element hm val hs = [tree_point_in (tree_ hm), point_theorem (E.closed_numeral hm)]
              in move (fn w => N.numeral w (P.point (succ n))) (sym (point_of_tree_term [tree_ hm] (succ n)))
                   (move (fn w => N.numeral (symbol "pa_succ" [tree_point n]) w) (sym (allInE P.point_of_succ (allInE E.closed_terms_are_terms (E.closed_numeral hm)))) (impE (at_points N.next_is_numeral hs) ih)) end) end
  end
end;
