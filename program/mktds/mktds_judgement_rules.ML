(* program/mktds/mktds_judgement_rules.ML: each true judgement is reached by one of the rules from judgements with smaller numbers.
   Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_selector_proofs.ML.dev.md. *)
use "mktds/mktds_judgements.ML";
structure MKTDSJudgementRules =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSJudgements
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure ST = MKTDSSetTheory
    structure K = MKTDSArithmeticBounds
    structure M = MKTDSArithmeticNumbers
    structure O = MKTDSTreeOrder
    structure PR = MKTDSProgramRuns
    structure R = MKTDSProofRules
    structure U = MKTDSSubstitutionValues
    val [e, p, t, w] = List.map V ["e", "p", "t", "w"]
    val [ve, vp, vt, vw] = List.map Var [e, p, t, w]
    structure V' = MKTDSMetalemmaVerifier
    fun tr u = mem u M.trees
    val below_ = O.below_
    fun below ts hyps (s, t) = case O.below ts hyps (s, t) of SOME th => th | NONE => raise MKTDS "no proof that a number is smaller"
    fun after ts s h t =      (* s is a part of s', h: |- s' is below r, and r is a part of t *)
      let val s' = (case concl h of Node (_, _, [s', _]) => s' | _ => raise MKTDS "after") val th = below ts [h] (s', t)
      in O.joined (s, s', t) (SOME (below ts [] (s, s')), SOME th) end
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
       terms us for its variables, |- us are trees, |- the premises are true, and smaller, which gives
       |- isBelow(u, j) for a variable or a premise u. It proves goal (the conclusion of the rule at us). *)
    type reached = {rule : rule, us : expr list, trees : thm list, premises : thm list, smaller : expr -> thm}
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
    (* a quotation is reached by one of its clauses *)
    val quotation_forms =
      let
        fun some_pair (u, v) = List.foldr (fn (x, p) => ex x p) (conjs ([eq u (quoted_pair vp vr), eq v (pair va vb)] @ List.map set [vp, va, vr, vb] @ [quotes vp va, quotes vr vb])) [p, a, r, b]
        fun forms (u, v) = [conj (eq u A.pa_zero) (eq v zero), conj (eq u (A.succ A.pa_zero)) (eq v (one zero)), some_pair (u, v)]
        fun ors (u, v) = Node ("Or", [], forms (u, v))
        val h = assume (quotes vu vv)
        fun leaf (u, v) = by [refl u, refl v] (ors (u, v))
        fun pair_ (vs as [p', a', q', b'], sets, [(h1, _), (h2, _)]) =
              let val (u, v) = (quoted_pair p' q', pair a' b')
                  fun intro (Node ("Ex", [x], [p])) (w :: ws) th = exI x p w (intro (put [] w x p) ws th) | intro _ _ th = th
              in by [intro (some_pair (u, v)) [p', a', q', b'] (andIs ([refl u, refl v] @ List.map (is_set sets) vs @ [h1, h2]))] (ors (u, v)) end
          | pair_ _ = raise MKTDS "quotation_forms"
        val th = V'.pair_induction ("isTreeQuotationClosed", quotations) (u, v, ors (vu, vv))
                   [fn _ => leaf (A.pa_zero, zero), fn _ => leaf (A.succ A.pa_zero, one zero), pair_] h
      in allSetIs [u, v] (impI (concl h) th) end
    fun by_rules h goal (use : reached -> thm) =
      let
        fun finish name hyps us ts hs =
          let
            val r = find_rule name
            val j = says (#conclusion r us)
            (* hyps: facts isBelow about terms that the conclusion does not show *)
            fun smaller u = below ts hyps (u, j)
          in use {rule = r, us = us, trees = List.map (M.tree ts) us, premises = hs, smaller = smaller} end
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
                   [fn e => at e (finish "tree_zero" [] [] [] []), fn e => at e (finish "tree_one" [] [] [] []),
                    fn h => member_form h (fn (ha, h) => member_form h (fn (hb, e) => at e (finish "tree_pair" [] (els [ha, hb]) [ha, hb] [])))] end
             | ("says_different", [u, v], [tu, tv, no]) =>
                 let
                   fun at (e1, e2) th = move (fn w => G [w, v]) (sym e1) (move (fn w => G [definiens e1, w]) (sym e2) th)
                   val no' = fn (e1, e2) => move (fn w => neg (eq w (definiens e2))) e1 (move (fn w => neg (eq u w)) e2 no)
                   fun same es = raa whole (notE (no' es) (refl (definiens (#1 es))))
                   fun with_pair h k = member_form h (fn (ha, h) => member_form h (fn (hb, e) => k (ha, hb, e)))
                   fun leaf name ts es = at es (finish name [] (els ts) ts [])
                   val left = [fn e1 => (fn e2 => same (e1, e2), fn e2 => leaf "different_zero_one" [] (e1, e2), fn (hc, hd, e2) => leaf "different_zero_pair" [hc, hd] (e1, e2)),
                               fn e1 => (fn e2 => leaf "different_one_zero" [] (e1, e2), fn e2 => same (e1, e2), fn (hc, hd, e2) => leaf "different_one_pair" [hc, hd] (e1, e2))]
                   fun right (f0, f1, f2) = alternatives whole (allInE tree_forms tv) [f0, f1, fn h => with_pair h f2]
                   fun two_pairs (ha, hb, e1) (hc, hd, e2) =
                     let
                       val ts = [ha, hb, hc, hd]
                       val us = els ts val (a, b, c, d) = (A.element ha, A.element hb, A.element hc, A.element hd)
                       val first = eq a c
                       fun part name i d = at (e1, e2) (finish name [] us ts [J "says_different" [List.nth (us, i), List.nth (us, i + 2)] ts [d]])
                       val e = assume first
                       val second = notI (eq b d) (notE (no' (e1, e2)) (move (fn w => eq (pair a b) (pair c w)) (assume (eq b d)) (move (fn w => eq (pair a b) (pair w b)) e (refl (pair a b)))))
                     in orE2 (by [] (disj first (neg first))) (part "different_second" 1 second) (part "different_first" 0 (assume (neg first))) end
                 in alternatives whole (allInE tree_forms tu)
                      [fn e1 => right ((List.nth (left, 0)) e1), fn e1 => right ((List.nth (left, 1)) e1),
                       fn h => with_pair h (fn (ha, hb, e1) => right (fn e2 => leaf "different_pair_zero" [ha, hb] (e1, e2), fn e2 => leaf "different_pair_one" [ha, hb] (e1, e2),
                         two_pairs (ha, hb, e1)))] end
             | ("says_quotation", [q, c], [tq, tc, hq]) =>
                 let
                   fun at h th = move (fn w => G [w, c]) (sym (andE1 h)) (move (fn w => G [definiens (andE1 h), w]) (sym (andE2 h)) th)
                 in alternatives whole (impEs (at_with sets [q, c] quotation_forms) [hq])
                   [fn h => at h (finish "quotation_zero" [] [] [] []), fn h => at h (finish "quotation_one" [] [] [] []),
                    fn h => opened_form 8 h (fn (us as [p, a, r, b], [e1, e2, s1, s2, s3, s4, h1, h2]) =>
                      let val both = [s1, s2, s3, s4]
                          val ts = tree_parts (sets @ both) (move tr e1 tq) @ tree_parts (sets @ both) (move tr e2 tc)
                      in at (andI2 e1 e2) (finish "quotation_pair" [] us ts [J "says_quotation" [p, a] ts [h1], J "says_quotation" [r, b] ts [h2]]) end | _ => bad ())] end
             | ("says_diagonal", [w, c], [tw, tc, h]) =>
                 opened_form 4 (open_def h) (fn ([e', q], [e, sq, hq, hs]) =>
                   let
                     val own = [sq, hd (parts 3 (open_def hs))]
                     val ts = tc :: tree_parts (sets @ own) (move tr e tw)
                   in move (fn u => G [u, c]) (sym e) (finish "diagonal" [] [e', q, c] ts [J "says_quotation" [q, c] ts [hq], J "says_substitution" [e', c, zero, q] ts [hs]]) end | _ => bad ())
             | ("says_name", [u], [tu, nu]) =>
                 let fun at e th = at_1 (fn w => [w]) e th
                     fun bit name h = member_form h (fn (ha, e) => let val ts = [M.name_tree ha] in at e (finish name [] (els [ha]) ts [J "says_name" (els [ha]) ts [ha]]) end)
                 in alternatives whole (allInE R.name_rules nu) [fn e => at e (finish "name_empty" [] [] [] []), bit "name_bit0", bit "name_bit1"] end
             | ("says_term", [u], [tu, mu]) =>
                 let
                   fun at e th = at_1 (fn w => [w]) e th
                   fun term_tree h = allInE terms_are_trees h
                   fun T h = J "says_term" (els [h]) [term_tree h] [h]
                   fun two name h = member_form h (fn (ha, h) => member_form h (fn (hb, e) =>
                     at e (finish name [] (els [ha, hb]) (List.map term_tree [ha, hb]) (List.map T [ha, hb]))))
                 in alternatives whole (allInE R.term_rules mu)
                   [fn h => member_form h (fn (ha, e) => let val ts = [M.name_tree ha] in at e (finish "term_variable" [] (els [ha]) ts [J "says_name" (els [ha]) ts [ha]]) end),
                    fn e => at e (finish "term_zero" [] [] [] []),
                    fn h => member_form h (fn (ha, e) => at e (finish "term_successor" [] (els [ha]) [term_tree ha] [T ha])),
                    two "term_sum", two "term_product"] end
             | ("says_absent", [x, c], [tx, tc, no]) =>
                 let
                   fun at e th = at_1 (fn w => [x, w]) e th
                   fun ts_ e more = tx :: tree_parts (sets @ more) (move tr e tc)
                   fun N ts h = case concl h of Node (_, _, us) => J "says_absent" us ts [h] | _ => raise MKTDS "by_rules"
                 in alternatives whole (impE (at_with sets [x, c] R.not_free_rules) no)
                   [fn h => opened_form 3 h (fn ([y], [e, sy_, d]) => at e (let val ts = ts_ e [sy_] in finish "absent_variable" [] [x, y] ts [J "says_different" [x, y] ts [d]] end) | _ => bad ()),
                    fn h => opened_form 2 h (fn ([y], [e, sy_]) => at e (finish "absent_constant" [] [x, y] (ts_ e [sy_]) []) | _ => bad ()),
                    fn h => opened_form 5 h (fn ([a, b], [e, sa, sb, h1, h2]) =>
                      let val ts = ts_ e [sa, sb] in at e (finish "absent_application" [] [x, a, b] ts (List.map (N ts) [h1, h2])) end | _ => bad ()),
                    fn h => opened_form 2 h (fn ([a], [e, sa]) => at e (finish "absent_bound" [] [x, a] (ts_ e [sa]) []) | _ => bad ()),
                    fn h => opened_form 4 h (fn ([y, a], [e, sy_, sa, h1]) =>
                      let val ts = ts_ e [sy_, sa] in at e (finish "absent_binder" [] [x, y, a] ts [N ts h1]) end | _ => bad ())] end
             | ("says_substitution", [e', c, x, t], [te, tc, tx, tt, hs_]) =>
                 let
                   fun at (e1, e2) th = move (fn w => G [w, c, x, t]) (sym e1) (move (fn w => G [definiens e1, w, x, t]) (sym e2) th)     (* for e' and c *)
                   fun S ts h = case concl h of Node (_, _, us) => J "says_substitution" us ts [h] | _ => raise MKTDS "by_rules"
                   fun set_parts h = [hd (parts 3 (open_def h)), List.nth (parts 3 (open_def h), 1)]
                   fun ts_ (e1, e2) more = tx :: tt :: tree_parts (sets @ more) (move tr e1 te) @ tree_parts (sets @ more) (move tr e2 tc)
                 in alternatives whole (impE (at_with sets [x, t, e', c] R.substitution_rules) hs_)
                   [fn h => at (andE2 h, andE1 h) (finish "put_variable" [] [x, t] [tx, tt] []),
                    fn h => move (fn w => G [w, c, x, t]) (sym (andE2 h)) (finish "put_absent" [] [x, t, c] [tx, tt, tc] [J "says_absent" [x, c] [tx, tc] [andE1 h]]),
                    fn h => opened_form 4 h (fn ([a, b, p, q], [e2, e1, h1, h2]) =>
                      let val ts = ts_ (e1, e2) (set_parts h1 @ set_parts h2)
                      in at (e1, e2) (finish "put_application" [] [x, t, a, b, p, q] ts (List.map (S ts) [h1, h2])) end | _ => bad ()),
                    fn h => opened_form 6 h (fn ([y, a, p], [e2, e1, sy_, d, n, h1]) =>
                      let val ts = ts_ (e1, e2) (sy_ :: set_parts h1)
                      in at (e1, e2) (finish "put_binder" [] [x, t, y, a, p] ts [J "says_different" [y, x] ts [d], J "says_absent" [y, t] ts [n], S ts h1]) end | _ => bad ())] end
             | ("says_set_proof", [w, c], [tw, tc, h]) =>
                 opened_form 3 (open_def h) (fn ([u, k], [e, hk, hp]) =>
                   let val ts = tc :: tree_parts [A.member_set hk, #1 (proof_sets hp)] (move tr e tw)
                   in move (fn w => G [w, c]) (sym e) (finish "set_proof" [] [u, k, c] ts
                        [J "says_assumption" [k] ts [hk], J "says_proof" [u, oimp k c] ts [hp]]) end | _ => bad ())
             | ("says_run", [w, p, x, y], [_, _, _, _, hr]) =>
                 let
                   val c = pair p (pair x y)
                   fun case_ (name, _, xs, f) h = opened_form (2 + length xs + length (#1 (f (List.map Var xs)))) h (fn (us, e1 :: e2 :: rest) =>
                     let
                       val (needs, (p', x', y')) = f us
                       val (ts, hs) = (List.take (rest, length xs), List.drop (rest, length xs))
                       val w' = PR.held needs
                       val (ep, e2) = pair_parts (List.map A.member_set ts @ sets) e2
                       val (ex_, ey) = pair_parts (List.map A.member_set ts @ sets) e2
                       val th = finish name [] us ts (List.map (fn ((w, (p, x, y)), h) => J "says_run" [w, p, x, y] ts [h]) (ListPair.zip (needs, hs)))
                       val th = move (fn u => G [u, p', x', y']) (sym e1) th
                       val th = move (fn u => G [w, u, x', y']) (sym ep) th
                       val th = move (fn u => G [w, p, u, y']) (sym ex_) th
                     in move (fn u => G [w, p, x, u]) (sym ey) th end | _ => bad ())
                 in alternatives whole (impE (at_with (List.map (is_set sets) [w, c]) [w, c] PR.run_rules) hr) (List.map case_ PR.steps) end
             | ("says_listed", [v, p, k], [_, _, _, hl]) =>
                 let
                   val c = pair p k
                   fun case_ (name, _, xs, f) h =
                     let val (needs, own, _) = f (List.map Var xs) in opened_form (2 + length xs + length needs + length own) h (fn (us, e1 :: e2 :: rest) =>
                     let
                       val (needs, own, (v', (p', k'))) = f us
                       val (ts, hs) = (List.take (rest, length xs), List.drop (rest, length xs))
                       val (ep, ek) = pair_parts (List.map A.member_set ts @ sets) e2
                       val premises = List.map (fn (w, (p, x, y)) => ("says_run", [w, p, x, y])) needs @ List.map (fn (v, (p, k)) => ("says_listed", [v, p, k])) own
                       val th = finish name [] us ts (List.map (fn ((s, us), h) => J s us ts [h]) (ListPair.zip (premises, hs)))
                       val th = move (fn u => G [u, p', k']) (sym e1) th
                       val th = move (fn u => G [v, u, k']) (sym ep) th
                     in move (fn u => G [v, p, u]) (sym ek) th end | _ => bad ()) end
                 in alternatives whole (impE (at_with (List.map (is_set sets) [v, c]) [v, c] PR.listing_rules) hl) (List.map case_ PR.listing_steps) end
             | ("says_listed_proof", [w, p, c], [tw, tp, tc, h]) =>
                 opened_form 5 (open_def h) (fn ([v, u, k], [e, tv, tk, hl, hp]) =>
                   let val ts = tv :: tp :: tk :: tc :: tree_parts (List.map A.member_set [tv, tp, tk] @ [#1 (proof_sets hp)]) (move tr e tw)
                   in move (fn w => G [w, p, c]) (sym e) (finish "listed_proof" [] [v, p, u, k, c] ts
                        [J "says_listed" [v, p, k] ts [hl], J "says_proof" [u, oimp k c] ts [hp]]) end | _ => bad ())
             | ("says_assumption", [u], [tu, mu]) =>
                 let
                   fun at e th = at_1 (fn w => [w]) e th
                 in alternatives whole (allInE ST.assumption_rules mu)
                   [fn e => at e (finish "assumption_true" [] [] [] []),
                    fn h => finish "assumption_axiom" [] [u] [tu] [J "says_set_axiom" [u] [tu] [andE2 (A.out_of h)]],
                    fn h => member_form h (fn (ha, h) => member_form h (fn (hb, e) =>
                      let val ts = tree_parts (List.map A.member_set [ha, hb]) (move tr e tu)
                      in at e (finish "assumption_two" [] (els [ha, hb]) ts (List.map (fn h => J "says_assumption" (els [h]) ts [h]) [ha, hb])) end))] end
             | ("says_proof", [u, a], [tu, ta, hp]) =>
                 let
                   fun at e th = at_1 (fn w => [w, a]) e th
                   fun P ts h = case concl h of Node (_, _, [u, a, _]) => J "says_proof" [u, a] ts [h] | _ => raise MKTDS "by_rules"
                 in alternatives whole (impE (at_with [] [pa, u, a] R.proof_rules) hp)
                   [fn h => at (andE2 h) (finish "proof_axiom" [] [a] [ta] [J "says_axiom" [a] [ta] [andE1 h]]),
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
                              O.joined (s, m, pair u' a) (SOME th, SOME (below ts [] (m, pair u' a))) | _ => raise MKTDS "by_rules"
                        val hyps = [up (first_step (#first O.doubled_pairs) k1 (oimp c a)), up (first_step (#second O.doubled_pairs) k2 c), andE2 k2]
                      in at e (finish "proof_detachment" hyps [v, w, a, c] ts [P ts h1, P ts h2]) end | _ => bad ())] end
             | (kind, [u], [tu, mu]) =>          (* says_axiom or says_set_axiom, which share some of their axioms *)
                 let
                   val for_sets = (kind = "says_set_axiom")
                   val finish = fn name => finish (if not for_sets then name else case name of
                         "axiom_first" => "set_first" | "axiom_second" => "set_second" | "axiom_classical" => "set_classical" | "axiom_distribution" => "set_distribution_numbers"
                       | "axiom_vacuous" => "set_vacuous_numbers" | "axiom_replacement" => "set_replacement" | "axiom_induction" => "set_induction"
                       | "axiom_general" => "set_general_numbers" | _ => name)
                   fun at e th = at_1 (fn w => [w]) e th
                   fun ts_ e more = tree_parts more (move tr e tu)
                   fun set_parts h = [hd (parts 3 (open_def h)), List.nth (parts 3 (open_def h), 1)]
                   fun N hy = J "says_name" (els [hy]) [M.name_tree hy] [hy]
                   fun T ht = J "says_term" (els [ht]) [allInE terms_are_trees ht] [ht]
                   fun S ts h = case concl h of Node (_, _, us) => J "says_substitution" us ts [h] | _ => raise MKTDS "by_rules"
                   val names_sets = List.map A.member_set
                   fun of_class use h = use (A.out_of h)
                   fun propositional h = opened_form 4 h (fn (us as [a, b, c], [sa, sb, sc, h]) =>
                         let fun axiom name us e = at e (finish name [] us (ts_ e [sa, sb, sc]) [])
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
                         in at e1 (finish "axiom_instance" [] [y, c, t, t] ts [N hy, T ht, S ts hs']) end
                   (* [WHY] "(for all y, c) --> e" does not show the term t that was put for y. If y does not occur in c, 0 does as well. *)
                   fun instance h = opened_form 4 h (fn ([y, c, t, e'], [hy, ht, hs_, e]) =>
                         let
                           val sets = names_sets [hy, ht] @ set_parts hs_
                           val ts = M.name_tree hy :: ts_ e sets
                           val tt = allInE terms_are_trees ht
                           fun reach hyps t ts ht hs_ = at e (finish "axiom_instance" hyps [y, c, t, e'] ts [N hy, T ht, S ts hs_])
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
                         at e (finish "axiom_distribution" [] us (M.name_tree hy :: ts_ e (sa :: sb :: names_sets [hy])) [N hy]) | _ => bad ())
                   fun vacuous h = opened_form 4 h (fn (us as [y, a], [hy, sa, no, e]) =>
                         let val ts = M.name_tree hy :: ts_ e (sa :: names_sets [hy])
                         in at e (finish "axiom_vacuous" [] us ts [N hy, J "says_absent" us ts [no]]) end | _ => bad ())
                   fun reflexivity h = opened_form 2 h (fn (us, [ht, e]) => at e (finish "axiom_reflexivity" [] us [allInE terms_are_trees ht] [T ht]) | _ => bad ())
                   fun replacement h = opened_form 6 h (fn (us, [hy, h1, h2, ha, hb, e]) =>
                         let val sets = names_sets [hy, h1, h2] @ set_parts ha @ set_parts hb
                             val ts = M.name_tree hy :: List.map (fn h => allInE terms_are_trees h) [h1, h2] @ ts_ e sets
                         in at e (finish "axiom_replacement" [] us ts [N hy, T h1, T h2, S ts ha, S ts hb]) end | _ => bad ())
                   fun induction_ h = opened_form 4 h (fn (us, [hy, h0, h1, e]) =>
                         let val ts = M.name_tree hy :: ts_ e (names_sets [hy] @ set_parts h0 @ set_parts h1)
                         in at e (finish "axiom_induction" [] us ts [N hy, S ts h0, S ts h1]) end | _ => bad ())
                   fun equations (name0, n0) (name1, n1) h = opened_form 3 h (fn ([s, t], [h1, h2, h]) =>
                         let fun one_ (name, n) e = let val hs = List.take ([h1, h2], n)
                               in at e (finish name [] (List.take ([s, t], n)) (List.map (fn h => allInE terms_are_trees h) hs) (List.map T hs)) end
                         in alternatives whole h [one_ (name0, n0), one_ (name1, n1)] end | _ => bad ())
                   fun general_by name h = member_form h (fn (hy, h) => member_form h (fn (ha, e) =>
                         let val ts = M.name_tree hy :: ts_ e (names_sets [hy, ha])
                         in at e (finish name [] (els [hy, ha]) ts [N hy, J kind (els [ha]) ts [ha]]) end))
                   val general = general_by "axiom_general"
                   (* the axioms for sets only *)
                   fun guarded h = opened_form 5 h (fn (us as [y, c, v, e'], [hy, hv, no, hs_, e]) =>
                         let val ts = List.map M.name_tree [hy, hv] @ ts_ e (names_sets [hy, hv] @ set_parts hs_)
                         in at e (finish "set_guarded_instance" [] us ts [N hy, N hv, J "says_different" [v, ST.bound_name] ts [no], S ts hs_]) end | _ => bad ())
                   fun set_instance h = opened_form 4 h (fn (us as [y, c, t, e'], [hy, ht, hs_, e]) =>
                         let val ts = M.name_tree hy :: allInE terms_are_trees ht :: ts_ e (names_sets [hy, ht] @ set_parts hs_)
                         in at e (finish "set_instance" [] us ts [N hy, T ht, S ts hs_]) end | _ => bad ())
                   fun set_distribution h = opened_form 4 h (fn (us as [y, a, b], [hy, sa, sb, e]) =>
                         at e (finish "set_distribution" [] us (M.name_tree hy :: ts_ e (sa :: sb :: names_sets [hy])) [N hy]) | _ => bad ())
                   fun set_vacuous h = opened_form 4 h (fn (us as [y, a], [hy, sa, no, e]) =>
                         let val ts = M.name_tree hy :: ts_ e (sa :: names_sets [hy])
                         in at e (finish "set_vacuous" [] us ts [N hy, J "says_absent" us ts [no]]) end | _ => bad ())
                   fun avoiding name y h = opened_form 3 h (fn (us as [c], [sc, no, e]) =>
                         let val ts = ts_ e [sc] in at e (finish name [] us ts [J "says_absent" [y, c] ts [no]]) end | _ => bad ())
                 in if for_sets
                    then alternatives whole (allInE ST.set_axiom_rules mu)
                           (List.map of_class [propositional, distribution_, vacuous, replacement, induction_, guarded, set_instance, set_distribution, set_vacuous,
                              avoiding "set_separation" ST.separated, avoiding "set_collection" ST.collected]
                            @ [fn e => at e (finish "set_single" [] [] [] []), general, general_by "set_general"])
                    else alternatives whole (allInE R.arithmetic_rules mu)
                      (List.map of_class [propositional, instance, distribution_, vacuous, reflexivity, replacement, induction_,
                         equations ("axiom_not_zero", 1) ("axiom_injective", 2), equations ("axiom_plus_zero", 1) ("axiom_plus_successor", 2),
                         equations ("axiom_times_zero", 1) ("axiom_times_successor", 2)] @ [general]) end
             | _ => raise MKTDS "by_rules" end
      in by_kinds h (goal (A.element h)) (fn (s, us) => fn e => fn hs => move goal (sym e) (by_kind (s, us, hs))) end
  end
end;
