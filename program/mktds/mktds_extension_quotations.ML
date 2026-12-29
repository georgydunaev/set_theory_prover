(* program/mktds/mktds_extension_quotations.ML: quotations in a complete extension. Each number of a tree has one quotation, and this is a term
   without variables. Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_complete_extensions.ML.dev.md. *)
use "mktds/mktds_extension_proofs.ML";
structure MKTDSExtensionQuotations =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes
    structure A = MKTDSArithmetic
    structure F = MKTDSArithmeticFormulas
    structure P = MKTDSExtensionPoints
    structure R = MKTDSExtensionTruth
    open MKTDSExtensionArithmetic MKTDSExtensionTruths MKTDSExtensionRules MKTDSExtensionInversion MKTDSExtensionProofs
    val element = A.element
    val points = P.points
    fun point_of v = assume (mem v points)
    fun move f e th = let val z = fresh () in impE (replace z (f (Var z)) e) th end
    fun members (th, k) = obtain th (fn (_, h) => k (andE1 h, andE2 h))
    fun names n = List.take (F.places, n)
    fun v i = A.variable (List.nth (F.places, i))
    fun number f us = sy ("number_" ^ f) us
    val w' = V "w'"
  in
    fun quotes_ q n = judgement ("says_quotation", [q, n])
    fun quotes_in premises = List.filter (fn (_, th) => case concl th of Node (_, _, [_, Node (f, _, _)]) => f = "point_says_quotation" | _ => false) premises
    fun peeled u = definiens (R.definition u)
    fun by_peeling j prove u = move j (sym (R.definition u)) (prove (peeled u))
    (* |- u is a term, and |- the name x is absent from u, for u built with the symbols of PA from known terms *)
    fun true_term hs ths u =
      let fun j u = judgement ("says_term", [u])
          fun parts_ us = List.map (true_term hs ths) us @ ths
      in case known ths (j u) of
          SOME th => th
        | NONE => (case u of
            Node ("point_pa_zero", _, _) => use_rule "term_zero" hs [] (j u)
          | Node ("point_pa_succ", _, [_, a]) => use_rule "term_successor" hs (parts_ [a]) (j u)
          | Node ("point_pa_plus", _, [_, a, b]) => use_rule "term_sum" hs (parts_ [a, b]) (j u)
          | Node ("point_pa_times", _, [_, a, b]) => use_rule "term_product" hs (parts_ [a, b]) (j u)
          | Node ("point_code_var", _, _) => use_rule "term_variable" hs ths (j u)
          | Var _ => raise MKTDS "true_term"
          | _ => by_peeling j (true_term hs ths) u) end
    fun true_absent hs ths x u =
      let fun j u = judgement ("says_absent", [x, u])
          fun parts_ us = List.map (true_absent hs ths x) us @ ths
      in case known ths (j u) of
          SOME th => th
        | NONE => (case u of
            Node ("point_code_const", _, _) => use_rule "absent_constant" hs ths (j u)
          | Node ("point_code_app", _, [_, a, b]) => use_rule "absent_application" hs (parts_ [a, b]) (j u)
          | Node ("point_code_var", _, _) => use_rule "absent_variable" hs ths (j u)
          | Node ("point_code_bind", _, [_, y, a]) => if x = y then use_rule "absent_bound" hs ths (j u) else use_rule "absent_binder" hs (parts_ [a]) (j u)
          | Var _ => raise MKTDS "true_absent"
          | _ => by_peeling j (true_absent hs ths x) u) end
    fun and_code [c] = c | and_code (c :: cs) = sy "code_and" [c, and_code cs] | and_code [] = raise MKTDS "and_code"
    (* a quotation is a tree and a term, and no variable occurs in it *)
    val quotation_facts = rule_induction ("says_quotation", names 2, and_code
          [code_truth (number "says_tree" [v 0]), code_truth (number "says_term" [v 0]),
           A.forall (List.nth (F.places, 2)) (oimp (code_truth (number "says_tree" [v 2])) (code_truth (number "says_absent" [v 2, v 0])))]) (fn (hxs as [hq, _], h, ih) =>
        let
          val q = element hq
          fun goal_at q = conjs [tree q, judgement ("says_term", [q]), all_in w' points (imp (tree (Var w')) (judgement ("says_absent", [Var w', q])))]
        in by_rules hxs (goal_at q) h (fn {points = ps, premises, equations, ...} =>
             let
               val e = equation_of equations q
               val q' = definiens e
               val hw = point_of (Var w')
               val tw = assume (tree (Var w'))
               val hs = hw :: hxs @ ps
               val parts_ = List.map (fn (less_, true_) => parts 3 (ih (List.map (point hs) (arguments_of true_), less_, true_))) (quotes_in premises)
               val (trees, terms, absent) = (List.map hd parts_, List.map (fn hs => List.nth (hs, 1)) parts_, List.map (fn hs' => impE (allInE (List.nth (hs', 2)) hw) tw) parts_)
             in move goal_at (sym e) (andIs [true_tree hs trees q', true_term hs (trees @ terms) q',
                  allInI w' points (impI (concl tw) (true_absent hs (tw :: trees @ absent) (Var w') q'))]) end) end
      | _ => raise MKTDS "quotation_facts")
    fun facts_of_quotation hs h = parts 3 (impE (at_points quotation_facts (List.map (point hs) (arguments_of h))) h)
    fun true_quotation hs h = hd (facts_of_quotation hs h)
    val quotation_is_unique = rule_induction ("says_quotation", names 2,
          A.forall (List.nth (F.places, 2)) (oimp (code_truth (number "says_quotation" [v 2, v 1])) (A.equal (v 2) (v 0)))) (fn (hxs as [hq, hn], h, ih) =>
        let
          val (q, n) = (element hq, element hn)
          fun goal_at q n = all_in w' points (imp (quotes_ (Var w') n) (eq (Var w') q))
        in by_rules hxs (goal_at q n) h (fn {points = ps, premises, equations, ...} =>
             let
               val (eq_, en) = (equation_of equations q, equation_of equations n)
               val (q', n') = (definiens eq_, definiens en)
               val z = fresh ()
               val hz = point_of (Var z)
               val hs = hz :: hxs @ ps
               val g = assume (quotes_ (Var z) n')
               val th = by_rules hs (eq (Var z) q') g (fn {points = ps', premises = more, equations = es, ...} =>
                 let
                   val e = equation_of es (Var z)
                   (* the quotations of the two parts are the same *)
                   val same = ListPair.map (fn ((less_, true_), (_, other)) =>
                         let val us = arguments_of true_ val us' = arguments_of other
                             val th = ih (List.map (point (hs @ ps')) us, less_, true_)
                         in impE (allInE th (point (hs @ ps') (hd us'))) other end) (quotes_in premises, quotes_in more)
                 in List.foldl (fn (e1, e) => case (concl e1, concl e) of
                        (Node (_, _, [s, t]), Node (_, _, [l, r])) => (case s of Var x => let val y = fresh () in impE (replace y (eq l (put [] (Var y) x r)) e1) e end | _ => raise MKTDS "quotation_is_unique")
                      | _ => raise MKTDS "quotation_is_unique") e same end)
               val th = allInI w' points (allInE (allInI z points (impI (concl g) th)) (point_of (Var w')))
             in move (fn w => goal_at w n) (sym eq_) (move (goal_at q') (sym en) th) end) end
      | _ => raise MKTDS "quotation_is_unique")
    val quotations_exist = rule_induction ("says_tree", names 1, R.exists (List.nth (F.places, 1)) (code_truth (number "says_quotation" [v 1, v 0]))) (fn ([hn], h, ih) =>
        let
          val n = element hn
          fun goal_at n = ex_in w' points (quotes_ (Var w') n)
        in by_rules [hn] (goal_at n) h (fn {rule, points = ps, premises, equations} =>
             let
               val e = equation_of equations n
               val n' = definiens e
               val hs = hn :: ps
               fun shown q ths hs name = exInI w' (quotes_ (Var w') n') (point hs q) (use_rule name hs (List.map #2 premises @ ths) (quotes_ q n'))
               val zero = zero_code
               val th = case rule of
                   "tree_zero" => shown zero [] hs "quotation_zero"
                 | "tree_one" => shown (symbol "pa_succ" [zero]) [] hs "quotation_one"
                 | _ =>
                   (case premises of
                      (l1, t1) :: (l2, t2) :: _ =>
                        let fun part (l, t) = ih (List.map (point hs) (arguments_of t), l, t)
                        in members (part (l1, t1), fn (h1, g1) => members (part (l2, t2), fn (h2, g2) =>
                             shown (symbol "pa_pair" [element h1, element h2]) [g1, g2, true_quotation (h1 :: hs) g1, true_quotation (h2 :: hs) g2] (h1 :: h2 :: hs) "quotation_pair")) end
                    | _ => raise MKTDS "quotations_exist")
             in move goal_at (sym e) th end) end
      | _ => raise MKTDS "quotations_exist")
  end
end;
