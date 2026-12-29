(* program/mktds/mktds_judgement_rules.ML: each true judgement is reached by one of the rules from judgements with smaller numbers. Load after
   mktds_judgements.ML. Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_selector_proofs.ML.dev.md. *)
structure MKTDSJudgementRules =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSJudgements
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure K = MKTDSArithmeticBounds
    structure M = MKTDSArithmeticNumbers
    structure O = MKTDSTreeOrder
    structure R = MKTDSProofRules
    structure U = MKTDSSubstitutionValues
    val [e, t, w] = List.map V ["e", "t", "w"]
    val [ve, vt, vw] = List.map Var [e, t, w]
    fun move f e th = let val z = fresh () in impE (replace z (f (Var z)) e) th end
    fun tr u = mem u M.trees
    val below_ = O.below_
    fun below ts hyps (s, t) = case O.below ts hyps (s, t) of SOME th => th | NONE => raise MKTDS "no proof that a number is smaller"
    fun after ts s h t =      (* s is a part of s', h: |- s' is below r, and r is a part of t *)
      let val s' = (case concl h of Node (_, _, [s', _]) => s' | _ => raise MKTDS "after") val th = below ts [h] (s', t)
      in O.joined ts (s, s', t) (SOME (below ts [] (s, s')), SOME th) end
    fun not_free x c = sy "NotFreeIn" [x, c]
    val sub_ = A.substitution
    val pa = A.pa
  in
    (* ---- witnesses that a judgement does not show ---- *)
    (* a proof is greater than its formula: if u is a tree, a is a tree below u *)
    val formula_is_below =
      let
        val h = assume (proof vu va pa)
        val (u', a') = (fresh (), fresh ())
        fun says (u, a) = imp (tr u) (conj (tr a) (below_ a u))
        val spec = (u', a', says (Var u', Var a'))
        val whole = pairs_with (#1 spec) (#2 spec) (#3 spec)
        fun into sets st = impE (#1 (in_pairs sets spec st))
        fun out sets st th = impE (#2 (in_pairs sets spec st)) th
        val closed_ = prove_closed whole pa
          (fn a => fn m => let val sets = [A.member_set m] val ht = assume (tr (by_axiom a)) val ts = tree_parts sets ht
             in into sets (by_axiom a, a) (impI (concl ht) (andI2 (M.tree ts a) (below ts [] (a, by_axiom a)))) end)
          (fn (u, v, a, b) => fn hp => fn hq =>
             let
               val ht = assume (tr (by_mp u v))
               val sets = List.map (assume o set) [u, v, a, b]
               val ts = tree_parts sets ht
               val th = impE (out sets (u, oimp a b) hp) (M.tree ts u)
               val ts' = tree_parts sets (andE1 th) @ ts
             in into sets (by_mp u v, b) (impI (concl ht) (andI2 (M.tree ts' b) (after ts' b (andE2 th) (by_mp u v)))) end)
        val (su, sa) = proof_sets h
      in allIs [u, a] (impI (concl h) (out [su, sa] (vu, va) (proof_member h closed_))) end
    (* a term that is put for a variable is a part of the result, or the variable does not occur *)
    fun occurs_forms (e, c) = [not_free vx c, eq e vt, below_ vt e]
    val put_term_is_below =
      let
        val h = assume (sub_ ve vc vx vt)
        fun ors e c = Node ("Or", [], occurs_forms (e, c))
        fun p e c = imp (tr e) (ors e c)
        val (sx, st) = (assume (set vx), assume (tr vt))
        fun into e c facts = by facts (ors e c)
        (* [WHY] only the sets that the theorem needs: the cases of the induction do not remove the others *)
        fun no_free facts sets x c = (fn th => E.given (List.filter (fn h => List.exists (fn p => p = concl h) (hyps th)) sets) th) (#not_free (MKTDSSideConditions.prover (facts @ sets)) x c)
        (* t = a' or t is below a', for a part a' of e': t is below e' *)
        fun up sets ts (a', e') facts goal =
          let val th = below ts [] (a', e')
          in (move (fn w => below_ w e') (assume (eq a' vt)) th, below ts [assume (below_ vt a')] (vt, e')) end
        val th = U.substitution_induction p
          (fn _ => impI (tr vt) (into vt (A.variable vx) [refl vt]),
           fn _ => fn (u, no) => impI (tr u) (into u u [no]),
           fn sets => fn ((a, a', _, i1), (b, b', _, i2)) =>
             let
               val (e', c') = (code_app a' b', code_app a b)
               val ht = assume (tr e')
               val sets = A.member_set st :: sets
               val ts = st :: tree_parts sets ht
               val goal = ors e' c'
               fun side (i, a, a') no_case =
                 let val th = impE i (M.tree ts a') val (y1, y2) = up sets ts (a', e') [] goal
                 in orE goal th [no_case (assume (hd (occurs_forms (a', a)))), into e' c' [y1], into e' c' [y2]] end
             in impI (concl ht) (side (i1, a, a') (fn n1 => side (i2, b, b') (fn n2 => into e' c' [no_free [n1, n2] sets vx c']))) end,
           fn sets => fn (y, differ, no) => fn (a, a', _, i1) =>
             let
               val (e', c') = (code_bind y a', code_bind y a)
               val ht = assume (tr e')
               val sets = A.member_set st :: sets
               val ts = st :: tree_parts sets ht
               val goal = ors e' c'
               val (y1, y2) = up sets ts (a', e') [] goal
             in impI (concl ht) (orE goal (impE i1 (M.tree ts a')) [let val n = assume (not_free vx a) in into e' c' [no_free [n, differ, turned_ differ] sets vx c'] end, into e' c' [y1], into e' c' [y2]]) end) h
      in allSetIs [x, t] (allIs [e, c] (impIs [concl st, concl h] th)) end

    (* ---- each true judgement is reached by a rule ----
       by_rules h goal use: h says that j is a true judgement, and goal makes a formula from a term for j. For each rule, use gets the
       terms us for its variables, |- us are trees, |- the premises are true, the theorems for the variables that must differ, and find, which gives
       |- isBelow(u, j) for a variable or a premise u. It proves goal (the conclusion of the rule at us). *)
    type reached = {rule : rule, us : expr list, trees : thm list, premises : thm list, apart : thm list, smaller : expr -> thm}
    fun find_rule name = valOf (List.find (fn r : rule => #name r = name) rules)
    fun alternatives goal th cases =
      let val ps = case concl th of Node ("Or", _, ps) => ps | _ => raise MKTDS "alternatives"
      in orE goal th (List.map (fn (p, f) => f (assume p)) (ListPair.zip (ps, cases))) end
    (* the variables of "some x, ... . p" as new terms, and the n parts of p; for "some x in t" also |- x in t *)
    fun opened_form n th k =
      let fun go us th = case concl th of
              Node ("Ex", _, _) => obtain th (fn (w, th) => go (us @ [Var w]) th)
            | _ => k (us, parts n th)
      in go [] th end
    fun member_form th k = obtain th (fn (_, h) => k (andE1 h, andE2 h))
    val tree_forms =
      let
        fun ors u = Node ("Or", [], [eq u zero, eq u (one zero), ex_in a M.trees (ex_in b M.trees (eq u (pair va vb)))])
      in K.least_induction ("isTreeClosed", M.trees) ors
           [fn _ => by [refl zero] (ors zero), fn _ => by [refl (one zero)] (ors (one zero)),
            fn [(h1, _), (h2, _)] =>
                 let val (s, t) = (A.element h1, A.element h2)
                     val th = exInI a (ex_in b M.trees (eq (pair s t) (pair va vb))) h1 (exInI b (eq (pair s t) (pair s vb)) h2 (refl (pair s t)))
                 in by [th] (ors (pair s t)) end
             | _ => raise MKTDS "tree_forms"] end
    fun by_rules h goal (use : reached -> thm) =
      let
        fun finish name hyps us ts hs no =
          let
            val r = find_rule name
            val j = says (#conclusion r us)
            (* hyps: facts isBelow about terms that the conclusion does not show *)
            fun smaller u = below ts hyps (u, j)
          in use {rule = r, us = us, trees = List.map (M.tree ts) us, premises = hs, apart = no, smaller = smaller} end
        (* |- the judgement (s, us) is true *)
        fun J s us ts hs = state (s, us) (List.map (M.tree ts) us @ hs)
        val els = List.map A.element
        fun by_kind (s, us, hs) =
          let
            fun G vs = goal (says (s, vs))
            val whole = G us
            fun at_1 f e th = move (fn w => G (f w)) (sym e) th          (* from the case u = u' of an argument *)
            val sets = List.map A.member_set (List.take (hs, length us))
          in case (s, us, hs) of
               ("says_tree", [u], [tu]) =>
                 let fun at e th = at_1 (fn w => [w]) e th
                 in alternatives whole (allInE tree_forms tu)
                   [fn e => at e (finish "tree_zero" [] [] [] [] []), fn e => at e (finish "tree_one" [] [] [] [] []),
                    fn h => member_form h (fn (ha, h) => member_form h (fn (hb, e) => at e (finish "tree_pair" [] (els [ha, hb]) [ha, hb] [] [])))] end
             | ("says_name", [u], [tu, nu]) =>
                 let fun at e th = at_1 (fn w => [w]) e th
                     fun bit name h = member_form h (fn (ha, e) => let val ts = [M.name_tree ha] in at e (finish name [] (els [ha]) ts [J "says_name" (els [ha]) ts [ha]] []) end)
                 in alternatives whole (allInE R.name_rules nu) [fn e => at e (finish "name_empty" [] [] [] [] []), bit "name_bit0", bit "name_bit1"] end
             | ("says_term", [u], [tu, mu]) =>
                 let
                   fun at e th = at_1 (fn w => [w]) e th
                   fun term_tree h = allInE terms_are_trees h
                   fun T h = J "says_term" (els [h]) [term_tree h] [h]
                   fun two name h = member_form h (fn (ha, h) => member_form h (fn (hb, e) =>
                     at e (finish name [] (els [ha, hb]) (List.map term_tree [ha, hb]) (List.map T [ha, hb]) [])))
                 in alternatives whole (allInE R.term_rules mu)
                   [fn h => member_form h (fn (ha, e) => let val ts = [M.name_tree ha] in at e (finish "term_variable" [] (els [ha]) ts [J "says_name" (els [ha]) ts [ha]] []) end),
                    fn e => at e (finish "term_zero" [] [] [] [] []),
                    fn h => member_form h (fn (ha, e) => at e (finish "term_successor" [] (els [ha]) [term_tree ha] [T ha] [])),
                    two "term_sum", two "term_product"] end
             | ("says_absent", [x, c], [tx, tc, no]) =>
                 let
                   fun at e th = at_1 (fn w => [x, w]) e th
                   fun ts_ e more = tx :: tree_parts (sets @ more) (move tr e tc)
                   fun N ts h = case concl h of Node (_, _, us) => J "says_absent" us ts [h] | _ => raise MKTDS "by_rules"
                 in alternatives whole (impE (at_with sets [x, c] R.not_free_rules) no)
                   [fn h => opened_form 3 h (fn ([y], [e, sy_, d]) => at e (finish "absent_variable" [] [x, y] (ts_ e [sy_]) [] [d]) | _ => bad ()),
                    fn h => opened_form 2 h (fn ([y], [e, sy_]) => at e (finish "absent_constant" [] [x, y] (ts_ e [sy_]) [] []) | _ => bad ()),
                    fn h => opened_form 5 h (fn ([a, b], [e, sa, sb, h1, h2]) =>
                      let val ts = ts_ e [sa, sb] in at e (finish "absent_application" [] [x, a, b] ts (List.map (N ts) [h1, h2]) []) end | _ => bad ()),
                    fn h => opened_form 2 h (fn ([a], [e, sa]) => at e (finish "absent_bound" [] [x, a] (ts_ e [sa]) [] []) | _ => bad ()),
                    fn h => opened_form 4 h (fn ([y, a], [e, sy_, sa, h1]) =>
                      let val ts = ts_ e [sy_, sa] in at e (finish "absent_binder" [] [x, y, a] ts [N ts h1] []) end | _ => bad ())] end
             | ("says_substitution", [e', c, x, t], [te, tc, tx, tt, hs_]) =>
                 let
                   fun at (e1, e2) th = move (fn w => G [w, c, x, t]) (sym e1) (move (fn w => G [definiens e1, w, x, t]) (sym e2) th)     (* for e' and c *)
                   fun S ts h = case concl h of Node (_, _, us) => J "says_substitution" us ts [h] | _ => raise MKTDS "by_rules"
                   fun set_parts h = [hd (parts 3 (open_def h)), List.nth (parts 3 (open_def h), 1)]
                   fun ts_ (e1, e2) more = tx :: tt :: tree_parts (sets @ more) (move tr e1 te) @ tree_parts (sets @ more) (move tr e2 tc)
                 in alternatives whole (impE (at_with sets [x, t, e', c] R.substitution_rules) hs_)
                   [fn h => at (andE2 h, andE1 h) (finish "put_variable" [] [x, t] [tx, tt] [] []),
                    fn h => move (fn w => G [w, c, x, t]) (sym (andE2 h)) (finish "put_absent" [] [x, t, c] [tx, tt, tc] [J "says_absent" [x, c] [tx, tc] [andE1 h]] []),
                    fn h => opened_form 4 h (fn ([a, b, p, q], [e2, e1, h1, h2]) =>
                      let val ts = ts_ (e1, e2) (set_parts h1 @ set_parts h2)
                      in at (e1, e2) (finish "put_application" [] [x, t, a, b, p, q] ts (List.map (S ts) [h1, h2]) []) end | _ => bad ()),
                    fn h => opened_form 6 h (fn ([y, a, p], [e2, e1, sy_, d, n, h1]) =>
                      let val ts = ts_ (e1, e2) (sy_ :: set_parts h1)
                      in at (e1, e2) (finish "put_binder" [] [x, t, y, a, p] ts [J "says_absent" [y, t] ts [n], S ts h1] [d]) end | _ => bad ())] end
             | ("says_axiom", [u], [tu, mu]) =>
                 let
                   fun at e th = at_1 (fn w => [w]) e th
                   fun ts_ e more = tree_parts more (move tr e tu)
                   fun set_parts h = [hd (parts 3 (open_def h)), List.nth (parts 3 (open_def h), 1)]
                   fun N hy = J "says_name" (els [hy]) [M.name_tree hy] [hy]
                   fun T ht = J "says_term" (els [ht]) [allInE terms_are_trees ht] [ht]
                   fun S ts h = case concl h of Node (_, _, us) => J "says_substitution" us ts [h] | _ => raise MKTDS "by_rules"
                   val names_sets = List.map A.member_set
                   fun of_class use h = use (A.out_of h)
                   fun propositional h = opened_form 4 h (fn (us as [a, b, c], [sa, sb, sc, h]) =>
                         let fun axiom name us e = at e (finish name [] us (ts_ e [sa, sb, sc]) [] [])
                         in orE2 h (axiom "axiom_first" [a, b] (assume (eq u (sy "axiom_k" [a, b]))))
                              (let val rest = assume (disj (eq u (sy "axiom_s" us)) (eq u (sy "axiom_dn" [a])))
                               in orE2 rest (axiom "axiom_second" us (assume (eq u (sy "axiom_s" us)))) (axiom "axiom_classical" [a] (assume (eq u (sy "axiom_dn" [a])))) end) end
                       | _ => bad ())
                   fun at_same (e, same) (y, c, t, e') (hy, ht, hs_) ts =         (* e' = t *)
                         let
                           fun q w = oimp (A.forall y c) w
                           val e1 = move (fn w => eq u (q w)) same e
                           val hs' = move (fn w => sub_ w c y t) same hs_
                           val ts = allInE terms_are_trees ht :: ts
                         in at e1 (finish "axiom_instance" [] [y, c, t, t] ts [N hy, T ht, S ts hs'] []) end
                   (* [WHY] "(for all y, c) --> e" does not show the term t that was put for y. If y does not occur in c, 0 does as well. *)
                   fun instance h = opened_form 4 h (fn ([y, c, t, e'], [hy, ht, hs_, e]) =>
                         let
                           val sets = names_sets [hy, ht] @ set_parts hs_
                           val ts = M.name_tree hy :: ts_ e sets
                           val tt = allInE terms_are_trees ht
                           fun reach hyps t ts ht hs_ = at e (finish "axiom_instance" hyps [y, c, t, e'] ts [N hy, T ht, S ts hs_] [])
                           val lemma = impEs (at_with sets [y, t, e', c] put_term_is_below) [tt, hs_, M.tree ts e']
                         in alternatives whole lemma
                              [fn no =>
                                 let
                                   val same = impEs (at_with sets [y, t, e', c, c] U.substitution_is_unique) [hs_, put_in [no] [] sets (c, y, t)]       (* c = e' *)
                                   val hs' = move (fn w => sub_ w c y A.pa_zero) same (put_in [no] [] sets (c, y, A.pa_zero))
                                 in reach [] A.pa_zero ts A.zero_term hs' end,
                               fn same => at_same (e, same) (y, c, t, e') (hy, ht, hs_) ts,
                               fn small => reach [small] t (tt :: ts) ht hs_] end
                       | _ => bad ())
                   fun distribution_ h = opened_form 4 h (fn (us as [y, a, b], [hy, sa, sb, e]) =>
                         at e (finish "axiom_distribution" [] us (M.name_tree hy :: ts_ e (sa :: sb :: names_sets [hy])) [N hy] []) | _ => bad ())
                   fun vacuous h = opened_form 4 h (fn (us as [y, a], [hy, sa, no, e]) =>
                         let val ts = M.name_tree hy :: ts_ e (sa :: names_sets [hy])
                         in at e (finish "axiom_vacuous" [] us ts [N hy, J "says_absent" us ts [no]] []) end | _ => bad ())
                   fun reflexivity h = opened_form 2 h (fn (us, [ht, e]) => at e (finish "axiom_reflexivity" [] us [allInE terms_are_trees ht] [T ht] []) | _ => bad ())
                   fun replacement h = opened_form 6 h (fn (us, [hy, h1, h2, ha, hb, e]) =>
                         let val sets = names_sets [hy, h1, h2] @ set_parts ha @ set_parts hb
                             val ts = M.name_tree hy :: List.map (fn h => allInE terms_are_trees h) [h1, h2] @ ts_ e sets
                         in at e (finish "axiom_replacement" [] us ts [N hy, T h1, T h2, S ts ha, S ts hb] []) end | _ => bad ())
                   fun induction_ h = opened_form 4 h (fn (us, [hy, h0, h1, e]) =>
                         let val ts = M.name_tree hy :: ts_ e (names_sets [hy] @ set_parts h0 @ set_parts h1)
                         in at e (finish "axiom_induction" [] us ts [N hy, S ts h0, S ts h1] []) end | _ => bad ())
                   fun equations (name0, n0) (name1, n1) h = opened_form 3 h (fn ([s, t], [h1, h2, h]) =>
                         let fun one_ (name, n) e = let val hs = List.take ([h1, h2], n)
                               in at e (finish name [] (List.take ([s, t], n)) (List.map (fn h => allInE terms_are_trees h) hs) (List.map T hs) []) end
                         in alternatives whole h [one_ (name0, n0), one_ (name1, n1)] end | _ => bad ())
                   fun general h = member_form h (fn (hy, h) => member_form h (fn (ha, e) =>
                         let val ts = M.name_tree hy :: ts_ e (names_sets [hy, ha])
                         in at e (finish "axiom_general" [] (els [hy, ha]) ts [N hy, J "says_axiom" (els [ha]) ts [ha]] []) end))
                 in alternatives whole (allInE R.arithmetic_rules mu)
                      (List.map of_class [propositional, instance, distribution_, vacuous, reflexivity, replacement, induction_,
                         equations ("axiom_not_zero", 1) ("axiom_injective", 2), equations ("axiom_plus_zero", 1) ("axiom_plus_successor", 2),
                         equations ("axiom_times_zero", 1) ("axiom_times_successor", 2)] @ [general]) end
             | ("says_proof", [u, a], [tu, ta, hp]) =>
                 let
                   fun at e th = at_1 (fn w => [w, a]) e th
                   fun P ts h = case concl h of Node (_, _, [u, a, _]) => J "says_proof" [u, a] ts [h] | _ => raise MKTDS "by_rules"
                 in alternatives whole (impE (at_with [] [pa, u, a] R.proof_rules) hp)
                   [fn h => at (andE2 h) (finish "proof_axiom" [] [a] [ta] [J "says_axiom" [a] [ta] [andE1 h]] []),
                    fn h => opened_form 3 h (fn ([v, w, c], [e, h1, h2]) =>
                      let
                        val ((sv, _), (sw, sc)) = (proof_sets h1, proof_sets h2)
                        val ts = ta :: tree_parts [sv, sw] (move tr e tu)
                        fun formula h v = case concl h of Node (_, _, [_, a, _]) =>
                              impE (impE (at_with [] [v, a] formula_is_below) h) (M.tree ts v) | _ => raise MKTDS "by_rules"
                        val (k1, k2) = (formula h1 v, formula h2 w)          (* c --> a is a tree below v, and c one below w *)
                        val ts = andE1 k2 :: ts
                        val u' = by_mp v w
                        (* (v, c --> a) and (w, c) are below ((v, w), a), which is below (u', a) *)
                        fun first_step (_, th) k x = impE (allE x (allInE (allInE (allInE th (M.tree ts v)) (M.tree ts w)) ta)) (andE2 k)
                        fun up th = case concl th of Node (_, _, [s, m]) =>
                              O.joined ts (s, m, pair u' a) (SOME th, SOME (below ts [] (m, pair u' a))) | _ => raise MKTDS "by_rules"
                        val hyps = [up (first_step (#first O.doubled_pairs) k1 (oimp c a)), up (first_step (#second O.doubled_pairs) k2 c), andE2 k2]
                      in at e (finish "proof_detachment" hyps [v, w, a, c] ts [P ts h1, P ts h2] []) end | _ => bad ())] end
             | _ => raise MKTDS "by_rules" end
      in by_kinds h (goal (A.element h)) (fn (s, us) => fn e => fn hs => move goal (sym e) (by_kind (s, us, hs))) end
  end
end;
