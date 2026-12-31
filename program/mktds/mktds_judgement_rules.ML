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
    val terms = A.terms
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
    (* What holds for a proof by an axiom, and is kept by modus ponens, holds for all proofs. p(u, a): a formula about a proof u of a.
       on_axiom a: |- p(by_axiom(a), a), from |- a in d; on_mp sets (u, v, a, b): |- p(by_mp(u, v), b), from |- p(u, a --> b) and |- p(v, a). h: |- isProofOf(u, a, d) *)
    fun proof_induction p on_axiom on_mp h = case concl h of
        Node ("isProofOf", _, [u, a, d]) =>
          let
            val (u', a') = (fresh (), fresh ())
            val spec = (u', a', p (Var u', Var a'))
            fun into sets st = impE (#1 (in_pairs sets spec st))
            fun out sets st = impE (#2 (in_pairs sets spec st))
            val closed_ = prove_closed (pairs_with (#1 spec) (#2 spec) (#3 spec)) d
              (fn a => fn m => into [A.member_set m] (by_axiom a, a) (on_axiom a m))
              (fn (u, v, a, b) => fn hp => fn hq => let val sets = List.map set_ [u, v, a, b]
                 in into sets (by_mp u v, b) (on_mp sets (u, v, a, b) (out sets (u, oimp a b) hp) (out sets (v, a) hq)) end)
            val (su, sa) = proof_sets h
          in out [su, sa] (u, a) (proof_member h closed_) end
      | _ => raise MKTDS "proof_induction"
    (* a proof is greater than its formula: if u is a tree, a is a tree below u *)
    val formula_is_below =
      let
        val h = assume (proof vu va pa)
        val th = proof_induction (fn (u, a) => imp (tr u) (conj (tr a) (below_ a u)))
          (fn a => fn m => let val u = by_axiom a val ht = assume (tr u) val ts = tree_parts [A.member_set m] ht
             in impI (concl ht) (andI2 (M.tree ts a) (below ts [] (a, u))) end)
          (fn sets => fn (u, v, a, b) => fn p => fn _ =>            (* b is a part of a --> b, which is below u *)
             let
               val ht = assume (tr (by_mp u v))
               val ts = tree_parts sets ht
               val th = impE p (M.tree ts u)
               val ts = tree_parts sets (andE1 th) @ ts
             in impI (concl ht) (andI2 (M.tree ts b) (after ts b (andE2 th) (by_mp u v))) end) h
      in allIs [u, a] (impI (concl h) th) end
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
       |- isBelow(u, j) for a variable or a premise u. It proves goal (the conclusion of the rule at us).

       For each kind of judgement one function goes through the ways in which its fact can hold. It gets the arguments us of the judgement, the theorems
       hs that they are trees and that the fact holds, goal at such arguments, and reach. reach name hyps us ts premises uses the rule name at us;
       ts: |- the trees that us are built from; hyps: facts isBelow about terms that the conclusion does not show. *)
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
    type reaching = string -> thm list -> expr list -> thm list -> thm list -> thm
    fun reach_with use name hyps us ts premises =
      let
        val r = find_rule name
        val j = says (#conclusion r us)
      in use {rule = r, us = us, trees = List.map (M.tree ts) us, premises = premises, smaller = fn u => below ts hyps (u, j)} end
    (* |- the judgement (s, us) is true, from its fact; ts: |- the parts of us are trees *)
    fun known s ts us h = state (s, us) (List.map (M.tree ts) us @ [h])
    val els = List.map A.element
    val sets_of = List.map A.member_set
    fun arguments_of h = case concl h of Node (_, _, us) => us | _ => raise MKTDS "arguments_of"
    fun known_name h = known "says_name" [M.name_tree h] (els [h]) h
    fun known_term h = known "says_term" [term_tree h] (els [h]) h
    fun known_absence ts h = known "says_absent" ts (arguments_of h) h
    fun known_substitution ts h = known "says_substitution" ts (arguments_of h) h
    (* G [u] from G [u'], for |- u = u' *)
    fun at_equal G e th = move (fn w => G [w]) (sym e) th

    fun tree_reached (G, reach : reaching) ([u], [tu]) =
          alternatives (G [u]) (allInE tree_forms tu)
            [fn e => at_equal G e (reach "tree_zero" [] [] [] []), fn e => at_equal G e (reach "tree_one" [] [] [] []),
             fn h => member_form h (fn (ha, h) => member_form h (fn (hb, e) => at_equal G e (reach "tree_pair" [] (els [ha, hb]) [ha, hb] [])))]
      | tree_reached _ _ = bad ()
    (* each of u and v is 0, {0} or a pair. Two of these forms differ by a rule without premises, and two different pairs differ in a part *)
    fun difference_reached (G, reach : reaching) ([u, v], [tu, tv, no]) =
          let
            datatype form = Zero of thm | One of thm | Pair of thm * thm * thm
            fun is_form f = case f of Zero e => e | One e => e | Pair (_, _, e) => e
            fun trees_in f = case f of Pair (ha, hb, _) => [ha, hb] | _ => []
            fun by_form h k = alternatives (G [u, v]) (allInE tree_forms h)
                  [fn e => k (Zero e), fn e => k (One e), fn h => member_form h (fn (ha, h) => member_form h (fn (hb, e) => k (Pair (ha, hb, e))))]
          in by_form tu (fn f => by_form tv (fn f' =>
               let
                 val (e1, e2) = (is_form f, is_form f')
                 val (s, t) = (definiens e1, definiens e2)
                 val no' = move (fn w => neg (eq w t)) e1 (move (fn w => neg (eq u w)) e2 no)
                 val ts = trees_in f @ trees_in f'
                 fun leaf name = reach name [] (els ts) ts []
                 fun same () = raa (G [s, t]) (notE no' (refl s))
                 fun two_pairs [a, b, c, d] =
                       let
                         val us = [a, b, c, d]
                         val first = eq a c
                         val e = assume first
                         val second = notI (eq b d) (notE no' (move (fn w => eq (pair a b) (pair c w)) (assume (eq b d)) (move (fn w => eq (pair a b) (pair w b)) e (refl (pair a b)))))
                       in two_cases first (fn _ => reach "different_second" [] us ts [known "says_different" ts [b, d] second])
                            (fn no => reach "different_first" [] us ts [known "says_different" ts [a, c] no]) end
                   | two_pairs _ = bad ()
                 val th = case (f, f') of
                     (Zero _, Zero _) => same () | (Zero _, One _) => leaf "different_zero_one" | (Zero _, Pair _) => leaf "different_zero_pair"
                   | (One _, Zero _) => leaf "different_one_zero" | (One _, One _) => same () | (One _, Pair _) => leaf "different_one_pair"
                   | (Pair _, Zero _) => leaf "different_pair_zero" | (Pair _, One _) => leaf "different_pair_one" | (Pair _, Pair _) => two_pairs (els ts)
               in move (fn w => G [w, v]) (sym e1) (move (fn w => G [s, w]) (sym e2) th) end)) end
      | difference_reached _ _ = bad ()
    fun quotation_reached (G, reach : reaching) ([q, c], [tq, tc, hq]) =
          let
            val sets = sets_of [tq, tc]
            fun at h th = move (fn w => G [w, c]) (sym (andE1 h)) (move (fn w => G [definiens (andE1 h), w]) (sym (andE2 h)) th)
          in alternatives (G [q, c]) (impE (at_with sets [q, c] quotation_forms) hq)
               [fn h => at h (reach "quotation_zero" [] [] [] []), fn h => at h (reach "quotation_one" [] [] [] []),
                fn h => opened_form 8 h (fn (us, [e1, e2, s1, s2, s3, s4, h1, h2]) =>
                  let val sets = [s1, s2, s3, s4] @ sets
                      val ts = tree_parts sets (move tr e1 tq) @ tree_parts sets (move tr e2 tc)
                  in at (andI2 e1 e2) (reach "quotation_pair" [] us ts (List.map (fn h => known "says_quotation" ts (quoted_parts h) h) [h1, h2])) end | _ => bad ())] end
      | quotation_reached _ _ = bad ()
    and quoted_parts h = case concl h of Node (_, _, [Node (_, _, us), _]) => us | _ => raise MKTDS "quoted_parts"
    fun diagonal_reached (G, reach : reaching) ([w, c], [tw, tc, h]) =
          opened_form 4 (open_def h) (fn ([e', q], [e, sq, hq, hs]) =>
            let val ts = tc :: tree_parts (sets_of [tw, tc] @ [sq, hd (A.substitution_sets hs)]) (move tr e tw)
            in move (fn u => G [u, c]) (sym e) (reach "diagonal" [] [e', q, c] ts [known "says_quotation" ts [q, c] hq, known_substitution ts hs]) end | _ => bad ())
      | diagonal_reached _ _ = bad ()
    fun name_reached (G, reach : reaching) ([u], [_, nu]) =
          let fun bit name h = member_form h (fn (ha, e) => at_equal G e (reach name [] (els [ha]) [M.name_tree ha] [known_name ha]))
          in alternatives (G [u]) (allInE R.name_rules nu) [fn e => at_equal G e (reach "name_empty" [] [] [] []), bit "name_bit0", bit "name_bit1"] end
      | name_reached _ _ = bad ()
    fun term_reached (G, reach : reaching) ([u], [_, mu]) =
          let
            fun of_terms name hs e = at_equal G e (reach name [] (els hs) (List.map term_tree hs) (List.map known_term hs))
            fun two name h = member_form h (fn (ha, h) => member_form h (fn (hb, e) => of_terms name [ha, hb] e))
          in alternatives (G [u]) (allInE R.term_rules mu)
               [fn h => member_form h (fn (ha, e) => at_equal G e (reach "term_variable" [] (els [ha]) [M.name_tree ha] [known_name ha])),
                of_terms "term_zero" [], fn h => member_form h (fn (ha, e) => of_terms "term_successor" [ha] e), two "term_sum", two "term_product"] end
      | term_reached _ _ = bad ()
    fun absence_reached (G, reach : reaching) ([x, c], [tx, tc, no]) =
          let
            (* n facts: c is a term of the new sets us, these are sets, and the premises *)
            fun of_sets name n h = opened_form n h (fn (us, e :: facts) =>
              let
                val (sets, facts) = (List.take (facts, length us), List.drop (facts, length us))
                val ts = tx :: tree_parts (sets_of [tx, tc] @ sets) (move tr e tc)
                fun premise h = case concl h of Node ("Not", _, _) => known "says_different" ts [x, hd us] h | _ => known_absence ts h
              in move (fn w => G [x, w]) (sym e) (reach name [] (x :: us) ts (List.map premise facts)) end | _ => bad ())
          in alternatives (G [x, c]) (impE (at_with (sets_of [tx, tc]) [x, c] R.not_free_rules) no)
               [of_sets "absent_variable" 3, of_sets "absent_constant" 2, of_sets "absent_application" 5,
                of_sets "absent_bound" 2, of_sets "absent_binder" 4] end
      | absence_reached _ _ = bad ()
    fun substitution_reached (G, reach : reaching) ([e', c, x, t], [te, tc, tx, tt, h]) =
          let
            val sets = sets_of [te, tc, tx, tt]
            fun at (e1, e2) th = move (fn w => G [w, c, x, t]) (sym e1) (move (fn w => G [definiens e1, w, x, t]) (sym e2) th)     (* for e' and c *)
            fun parts_in (e1, e2) more = let val sets = sets @ more in tx :: tt :: tree_parts sets (move tr e1 te) @ tree_parts sets (move tr e2 tc) end
          in alternatives (G [e', c, x, t]) (impE (at_with sets [x, t, e', c] R.substitution_rules) h)
               [fn h => at (andE2 h, andE1 h) (reach "put_variable" [] [x, t] [tx, tt] []),
                fn h => move (fn w => G [w, c, x, t]) (sym (andE2 h)) (reach "put_absent" [] [x, t, c] [tx, tt, tc] [known_absence [tx, tc] (andE1 h)]),
                fn h => opened_form 4 h (fn (us, [e2, e1, h1, h2]) =>
                  let val ts = parts_in (e1, e2) (A.substitution_sets h1 @ A.substitution_sets h2)
                  in at (e1, e2) (reach "put_application" [] (x :: t :: us) ts (List.map (known_substitution ts) [h1, h2])) end | _ => bad ()),
                fn h => opened_form 6 h (fn (us, [e2, e1, sy_, d, n, h1]) =>
                  let val ts = parts_in (e1, e2) (sy_ :: A.substitution_sets h1)
                  in at (e1, e2) (reach "put_binder" [] (x :: t :: us) ts [known "says_different" ts [hd us, x] d, known_absence ts n, known_substitution ts h1]) end
                  | _ => bad ())] end
      | substitution_reached _ _ = bad ()
    fun known_proof ts h = known "says_proof" ts (List.take (arguments_of h, 2)) h
    (* modus ponens: from the proofs v of c --> a and w of c. c is not shown, but it is a tree below w, and c --> a one below v (formula_is_below). So (v, c --> a) and
       (w, c) are below ((v, w), a), which is below the judgement *)
    fun detachment_reached reach (a, ta, tu) e (v, w, c) (h1, h2) =
      let
        val sets = [#1 (proof_sets h1), #1 (proof_sets h2)]
        val ts = ta :: tree_parts sets (move tr e tu)
        val (tv, tw) = (M.tree ts v, M.tree ts w)
        fun formula_below h t = let val us = arguments_of h in impEs (at_with [] (List.take (us, 2)) formula_is_below) [h, t] end
        val (k1, k2) = (formula_below h1 tv, formula_below h2 tw)
        val ts = andE1 k2 :: ts
        val whole = pair (by_mp v w) a
        fun small (_, law) k x =
          let val th = impE (allE x (allInE (allInE (allInE law tv) tw) ta)) (andE2 k)
          in case concl th of Node (_, _, [s, m]) => O.joined (s, m, whole) (SOME th, SOME (below ts [] (m, whole))) | _ => bad () end
        val hyps = [small (#first O.doubled_pairs) k1 (oimp c a), small (#second O.doubled_pairs) k2 c, andE2 k2]
      in reach "proof_detachment" hyps [v, w, a, c] ts (List.map (known_proof ts) [h1, h2]) end
    fun proof_reached (G, reach : reaching) ([u, a], [tu, ta, hp]) =
          let fun at e th = move (fn w => G [w, a]) (sym e) th
          in alternatives (G [u, a]) (impE (at_with [] [pa, u, a] R.proof_rules) hp)
               [fn h => at (andE2 h) (reach "proof_axiom" [] [a] [ta] [known "says_axiom" [ta] [a] (andE1 h)]),
                fn h => opened_form 3 h (fn ([v, w, c], [e, h1, h2]) => at e (detachment_reached reach (a, ta, tu) e (v, w, c) (h1, h2)) | _ => bad ())] end
      | proof_reached _ _ = bad ()
    fun set_proof_reached (G, reach : reaching) ([w, c], [tw, tc, h]) =
          opened_form 3 (open_def h) (fn ([u, k], [e, hk, hp]) =>
            let val ts = tc :: tree_parts [A.member_set hk, #1 (proof_sets hp)] (move tr e tw)
            in move (fn w => G [w, c]) (sym e) (reach "set_proof" [] [u, k, c] ts [known "says_assumption" ts [k] hk, known_proof ts hp]) end | _ => bad ())
      | set_proof_reached _ _ = bad ()
    fun assumption_reached (G, reach : reaching) ([u], [tu, mu]) =
          alternatives (G [u]) (allInE ST.assumption_rules mu)
            [fn e => at_equal G e (reach "assumption_true" [] [] [] []),
             fn h => reach "assumption_axiom" [] [u] [tu] [known "says_set_axiom" [tu] [u] (andE2 (A.out_of h))],
             fn h => member_form h (fn (ha, h) => member_form h (fn (hb, e) =>
               let val ts = tree_parts (sets_of [ha, hb]) (move tr e tu)
               in at_equal G e (reach "assumption_two" [] (els [ha, hb]) ts (List.map (fn h => known "says_assumption" ts (els [h]) h) [ha, hb])) end))]
      | assumption_reached _ _ = bad ()

    (* ---- programs that run, and the axioms that a program lists ----
       A step of MKTDSProgramRuns: h says that there are trees us, with v = v' and c = c' for v' and c' made of them, and the premises.
       The function at takes the goal for v' and the parts of c' to the goal for v and the parts of c. *)
    fun step_reached (reach : reaching) sets (name, trees_n, premises_of, at) h =
      opened_form (2 + trees_n + length (premises_of (List.tabulate (trees_n, fn _ => zero)))) h (fn (us, e1 :: e2 :: rest) =>
        let
          val (ts, hs) = (List.take (rest, trees_n), List.drop (rest, trees_n))
          val premises = List.map (fn ((s, us), h) => known s ts us h) (ListPair.zip (premises_of us, hs))
        in at us (sym e1, e2, sets_of ts @ sets) (reach name [] us ts premises) end | _ => bad ())
    fun of_run (w, (p, x, y)) = ("says_run", [w, p, x, y])
    fun of_listing (v, (p, k)) = ("says_listed", [v, p, k])
    fun run_reached (G, reach : reaching) ([w, p, x, y], [tw, tp, tx, ty, h]) =
          let
            val sets = sets_of [tw, tp, tx, ty]
            val c = pair p (pair x y)
            fun case_ (name, _, xs, f) = step_reached reach sets (name, length xs, List.map of_run o #1 o f, fn us => fn (e1, e2, sets) => fn th =>
              let
                val (_, (_, x', y')) = f us
                val (e_p, e_xy) = pair_parts sets e2
                val (e_x, e_y) = pair_parts sets e_xy
                val th = move (fn u => G [u, #1 (#2 (f us)), x', y']) e1 th
                val th = move (fn u => G [w, u, x', y']) (sym e_p) th
              in move (fn u => G [w, p, x, u]) (sym e_y) (move (fn u => G [w, p, u, y']) (sym e_x) th) end)
          in alternatives (G [w, p, x, y]) (impE (at_with (List.map (is_set sets) [w, c]) [w, c] PR.run_rules) h) (List.map case_ PR.steps) end
      | run_reached _ _ = bad ()
    fun listing_reached (G, reach : reaching) ([v, p, k], [tv, tp, tk, h]) =
          let
            val sets = sets_of [tv, tp, tk]
            val c = pair p k
            fun premises (needs, own, _) = List.map of_run needs @ List.map of_listing own
            fun case_ (name, _, xs, f) = step_reached reach sets (name, length xs, premises o f, fn us => fn (e1, e2, sets) => fn th =>
              let
                val (_, _, (_, (p', k'))) = f us
                val (e_p, e_k) = pair_parts sets e2
              in move (fn u => G [v, p, u]) (sym e_k) (move (fn u => G [v, u, k']) (sym e_p) (move (fn u => G [u, p', k']) e1 th)) end)
          in alternatives (G [v, p, k]) (impE (at_with (List.map (is_set sets) [v, c]) [v, c] PR.listing_rules) h) (List.map case_ PR.listing_steps) end
      | listing_reached _ _ = bad ()
    fun listed_proof_reached (G, reach : reaching) ([w, p, c], [tw, tp, tc, h]) =
          opened_form 5 (open_def h) (fn ([v, u, k], [e, tv, tk, hl, hp]) =>
            let val ts = [tv, tp, tk, tc] @ tree_parts (sets_of [tv, tp, tk] @ [#1 (proof_sets hp)]) (move tr e tw)
            in move (fn w => G [w, p, c]) (sym e) (reach "listed_proof" [] [v, p, u, k, c] ts [known "says_listed" ts [v, p, k] hl, known_proof ts hp]) end | _ => bad ())
      | listed_proof_reached _ _ = bad ()

    (* ---- the axioms ----
       The description of a scheme: some us, with facts of five kinds about them, and u = the axiom. The facts say which of us are sets, trees, and the premises. *)
    fun fact_sets h = case concl h of
        Node ("In", _, _) => [A.member_set h] | Node ("isSet", _, _) => [h] | Node ("isSubstitution", _, _) => A.substitution_sets h | _ => []
    fun fact_trees h = case concl h of
        Node ("In", _, [_, t]) => if t = A.names then [M.name_tree h] else if t = terms then [term_tree h] else [] | _ => []
    fun premises_from ts h = case concl h of
        Node ("In", _, [_, t]) => [if t = A.names then known_name h else known_term h]
      | Node ("isSubstitution", _, _) => [known_substitution ts h]
      | Node ("NotFreeIn", _, _) => [known_absence ts h]
      | Node ("Not", _, [Node (_, _, us)]) => [known "says_different" ts us h]
      | _ => []
    fun axiom_reached for_sets (G, reach_ : reaching) ([u], [tu, mu]) =
          let
            (* the axioms that both theories have are rules for each of them *)
            fun reach name = reach_ (if for_sets then (case List.find (fn (s, _) => s = name) shared_names of SOME (_, s) => s | NONE => name) else name)
            val at = at_equal G
            fun trees_from facts e = List.concat (List.map fact_trees facts) @ tree_parts (List.concat (List.map fact_sets facts)) (move tr e tu)
            fun split hs = (List.take (hs, length hs - 1), List.last hs)
            fun scheme name n h = opened_form n (A.out_of h) (fn (us, hs) =>
              let val (facts, e) = split hs val ts = trees_from facts e
              in at e (reach name [] us ts (List.concat (List.map (premises_from ts) facts))) end)
            fun propositional h = opened_form 4 (A.out_of h) (fn (us as [a, _, _], hs) =>
                  let
                    val (sets, h) = split hs
                    fun axiom name us q = let val e = assume (eq u q) in at e (reach name [] us (trees_from sets e) []) end
                    val rest = disj (eq u (sy "axiom_s" us)) (eq u (sy "axiom_dn" [a]))
                    val two = List.take (us, 2)
                  in orE2 h (axiom "axiom_first" two (sy "axiom_k" two))
                       (orE2 (assume rest) (axiom "axiom_second" us (sy "axiom_s" us)) (axiom "axiom_classical" [a] (sy "axiom_dn" [a]))) end
              | _ => bad ())
            (* [WHY] "(for all y, c) --> e'" does not show the term t that was put for y. If y does not occur in c, 0 does as well. *)
            fun instance h = opened_form 4 (A.out_of h) (fn ([y, c, t, e'], [hy, ht, hs, e]) =>
                  let
                    val sets = sets_of [hy, ht] @ A.substitution_sets hs
                    val ts = trees_from [hy, hs] e
                    fun with_term hyps ht ts e (e', hs) = at e (reach "axiom_instance" hyps [y, c, A.element ht, e'] ts [known_name hy, known_term ht, known_substitution ts hs])
                  in alternatives (G [u]) (impEs (at_with sets [y, t, e', c] put_term_is_below) [term_tree ht, hs, M.tree ts e'])
                       [fn no =>            (* c = e' *)
                          let
                            fun put t = put_in [no] [] sets (c, y, t)
                            val same = impEs (at_with sets [y, t, e', c, c] U.substitution_is_unique) [hs, put t]
                          in with_term [] A.zero_term ts e (e', move (fn w => sub_ w c y A.pa_zero) same (put A.pa_zero)) end,
                        fn same =>          (* e' = t *)
                          with_term [] ht (term_tree ht :: ts) (move (fn w => eq u (oimp (A.forall y c) w)) same e) (t, move (fn w => sub_ w c y t) same hs),
                        fn small => with_term [small] ht (term_tree ht :: ts) e (e', hs)] end
              | _ => bad ())
            fun equations (name0, n0) (name1, n1) h = opened_form 3 (A.out_of h) (fn (us, [h1, h2, h]) =>
                  let fun one_ (name, n) e = let val hs = List.take ([h1, h2], n)
                        in at e (reach name [] (List.take (us, n)) (List.map term_tree hs) (List.map known_term hs)) end
                  in alternatives (G [u]) h [one_ (name0, n0), one_ (name1, n1)] end | _ => bad ())
            fun general name h = member_form h (fn (hy, h) => member_form h (fn (ha, e) =>
                  let val ts = M.name_tree hy :: tree_parts (sets_of [hy, ha]) (move tr e tu)
                  in at e (reach name [] (els [hy, ha]) ts [known_name hy, known (if for_sets then "says_set_axiom" else "says_axiom") ts (els [ha]) ha]) end))
            val replacement = scheme "axiom_replacement" 6
            val induction_ = scheme "axiom_induction" 4
            val (distribution_, vacuous) = (scheme "axiom_distribution" 4, scheme "axiom_vacuous" 4)
          in alternatives (G [u]) (allInE (if for_sets then ST.set_axiom_rules else R.arithmetic_rules) mu)
               (if for_sets
                then [propositional, distribution_, vacuous, replacement, induction_, scheme "set_guarded_instance" 5, scheme "set_instance" 4, scheme "set_distribution" 4,
                      scheme "set_vacuous" 4, scheme "set_separation" 3, scheme "set_collection" 3, fn e => at e (reach "set_single" [] [] [] []),
                      general "axiom_general", general "set_general"]
                else [propositional, instance, distribution_, vacuous, scheme "axiom_reflexivity" 2, replacement, induction_,
                      equations ("axiom_not_zero", 1) ("axiom_injective", 2), equations ("axiom_plus_zero", 1) ("axiom_plus_successor", 2),
                      equations ("axiom_times_zero", 1) ("axiom_times_successor", 2), general "axiom_general"]) end
      | axiom_reached _ _ _ = bad ()

    fun by_rules h goal (use : reached -> thm) =
      by_kinds h (goal (A.element h)) (fn (s, us) => fn e => fn hs =>
        let val by_kind = case s of
              "says_tree" => tree_reached | "says_name" => name_reached | "says_different" => difference_reached | "says_quotation" => quotation_reached
            | "says_term" => term_reached | "says_absent" => absence_reached | "says_substitution" => substitution_reached
            | "says_axiom" => axiom_reached false | "says_proof" => proof_reached | "says_diagonal" => diagonal_reached
            | "says_set_axiom" => axiom_reached true | "says_assumption" => assumption_reached | "says_set_proof" => set_proof_reached
            | "says_run" => run_reached | "says_listed" => listing_reached | "says_listed_proof" => listed_proof_reached
            | _ => raise MKTDS "by_rules"
        in move goal (sym e) (by_kind (fn vs => goal (says (s, vs)), reach_with use) (us, hs)) end)
  end
end;
