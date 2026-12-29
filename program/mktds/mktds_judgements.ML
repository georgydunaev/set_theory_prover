(* program/mktds/mktds_judgements.ML: the notion "u is a proof of a in PA" as a set of trees that a list of rules builds. Load after
   mktds_tree_order.ML. Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_selector_proofs.ML.dev.md.

   A judgement is a tree that says one fact, such as "t is a term". true_judgements holds the judgements whose fact is true. Each rule leads
   from true judgements to a true judgement (rule_is_sound), and each true judgement is reached by a rule from judgements with smaller
   numbers (by_rules). So a formula of PA can check a finite list of judgements. *)
structure MKTDSJudgements =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure K = MKTDSArithmeticBounds
    structure M = MKTDSArithmeticNumbers
    structure O = MKTDSTreeOrder
    structure R = MKTDSProofRules
    structure S = MKTDSSelectorProofs
    structure U = MKTDSSubstitutionValues
    structure V' = MKTDSMetalemmaVerifier
    val [e, t] = List.map V ["e", "t"]
    val [ve, vt] = List.map Var [e, t]
    fun move f e th = let val z = fresh () in impE (replace z (f (Var z)) e) th end
    val (trees, names, terms, pa) = (M.trees, A.names, A.terms, A.pa)
    fun not_free x c = sy "NotFreeIn" [x, c]
    fun tr u = mem u trees
    val variable = A.variable
    val sub_ = A.substitution
    fun ors ps = Node ("Or", [], ps)
  in
    (* ---- parts of trees ---- *)
    val parts_are_trees =
      let
        val [p, q] = List.map V ["p", "q"]      (* a and b are bound in the clauses *)
        val [vp, vq] = List.map Var [p, q]
        fun says u = all_sets [p, q] (imp (eq u (pair vp vq)) (conj (tr vp) (tr vq)))
        val [sa, sb] = List.map (assume o set) [vp, vq]
        fun none u no = allSetIs [p, q] (let val e = eq u (pair vp vq) in impI e (raa (conj (tr vp) (tr vq)) (no (assume e))) end)
        val at0 = none zero (fn e => notE (impE (at_with [sa, sb] [vp, vq] MKTDSSideConditions.pair_is_not_empty) sa) (sym e))
        val at1 = none (one zero) (fn e => notE (at_with [sa, sb] [vp, vq] M.pair_is_not_one) (sym e))
        fun at2 [(h1, _), (h2, _)] =
              let val u = pair (A.element h1) (A.element h2)
                  val e = eq u (pair vp vq)
                  val (e1, e2) = pair_parts (sa :: sb :: List.map A.member_set [h1, h2]) (assume e)
              in allSetIs [p, q] (impI e (andI2 (move tr e1 h1) (move tr e2 h2))) end
          | at2 _ = raise MKTDS "parts_are_trees"
        val th = K.least_induction ("isTreeClosed", trees) says [fn _ => at0, fn _ => at1, at2]
        val h = assume (tr (pair va vb))
        val sets = List.map (assume o set) [va, vb]
      in allSetIs [a, b] (impI (concl h) (impE (at_with sets [va, vb] (allInE th h)) (refl (pair va vb)))) end
    (* the trees that a tree is built from: |- u in trees for the variables and other parts without a definition *)
    fun tree_parts sets h =
      let val u = A.element h
      in if not (O.has_variables u) then [] else case u of
          Node ("pair", _, [s, t]) =>
            let val th = impE (at_with (List.map (is_set sets) [s, t]) [s, t] parts_are_trees) h in tree_parts sets (andE1 th) @ tree_parts sets (andE2 th) end
        | Var _ => [h]
        | _ => let val (u', e) = O.view u in if u' = u then [h] else tree_parts sets (move tr e h) end end
    val terms_are_trees = K.least_induction ("isTermClosed", terms) tr
      let
        fun tree1 f [(_, SOME p)] = M.tree [p] (f (A.element p)) | tree1 _ _ = raise MKTDS "terms_are_trees"
        fun tree2 f [(_, SOME p), (_, SOME q)] = M.tree [p, q] (f (A.element p) (A.element q)) | tree2 _ _ = raise MKTDS "terms_are_trees"
      in [fn hs => M.tree [M.name_tree (#1 (hd hs))] (variable (A.element (#1 (hd hs)))), fn _ => M.tree [] A.pa_zero, tree1 A.succ, tree2 A.plus, tree2 A.times] end

    (* ---- judgements ----
       [WHY] The arguments stand in an order, and some of them several times, for which the premises of each rule have smaller numbers than its
       conclusion: a premise fits into the conclusion part by part. S(variable u) is there since "S(y) is put for y" is a premise of the axiom
       of induction. *)
    val tags = let fun next 0 t = [] | next n t = t :: next (n - 1) (pair zero t) in zero :: next 6 (one zero) end
    fun padded u = pair u (pair u (pair (A.succ (variable u)) (pair u u)))
    val kinds =     (* the name, the number of arguments, the body, and the facts that make it true *)
      [("says_tree", 1, fn us => hd us, fn us => []),
       ("says_name", 1, fn us => hd us, fn us => [mem (hd us) names]),
       ("says_term", 1, fn us => hd us, fn us => [mem (hd us) terms]),
       ("says_absent", 2, fn us => pair (hd us) (List.nth (us, 1)), fn us => [not_free (hd us) (List.nth (us, 1))]),
       ("says_substitution", 4, fn [e, c, y, t] => pair c (pair y (pair t (pair e c))) | _ => raise MKTDS "kinds", fn [e, c, y, t] => [sub_ e c y t] | _ => raise MKTDS "kinds"),
       ("says_axiom", 1, fn us => padded (hd us), fn us => [mem (hd us) pa]),
       ("says_proof", 2, fn us => pair (pair (hd us) (List.nth (us, 1))) (padded (hd us)), fn us => [proof (hd us) (List.nth (us, 1)) pa])]
    fun kind s = valOf (List.find (fn (s', _, _, _) => s' = s) kinds)
    fun tag_of s = let fun at ((s', _, _, _) :: ks, t :: ts) = if s' = s then t else at (ks, ts) | at _ = raise MKTDS "tag_of" in at (kinds, tags) end
    fun says (s, us) = sy s us
    fun arguments s = List.map Var (List.take ([a, b, c, d], #2 (kind s)))
    val () = List.app (fn (s, n, body, _) => define_term (s, List.take (["a", "b", "c", "d"], n), pair (tag_of s) (body (arguments s)))) kinds
    val () = constructors := !constructors @ List.map #1 kinds
    fun facts (s, us) = List.map tr us @ #4 (kind s) us
    fun form (s, _, _, _) = let val us = arguments s in (List.map (fn Var x => x | _ => a) us, andIs_ (eq vz (says (s, us)) :: facts (s, us))) end
    and andIs_ ps = conjs ps
    val () = define_term ("true_judgements", [], class z (ors (List.map (R.form o form) kinds)))
    val truths = sy "true_judgements" []
    fun true_ (s, us) = mem (says (s, us)) truths
    fun position s = let fun at i ((s', _, _, _) :: ks) = if s' = s then i else at (i + 1) ks | at _ [] = raise MKTDS "position" in at 0 kinds end
    (* |- the judgement is true, from its facts *)
    fun state (s, us) hs =
      let
        val ts = List.take (hs, length us)
        val sets = List.map A.member_set ts
        val u = says (s, us)
        val forms = List.map form kinds
        val (xs, _) = List.nth (forms, position s)
      in A.into_class (u, truths) (is_set sets u) (fn goal =>
           let
             (* the form at u: the class variable is replaced *)
             val p = case goal of Node ("Or", _, ps) => List.nth (ps, position s) | _ => raise MKTDS "state"
             fun body (Node ("Ex", [_], [p])) = body p | body p = p
           in by [R.ex_intro xs (body p) us (andIs (refl u :: hs))] goal end) end
    fun fact_list n th = if n = 1 then [th] else andE1 th :: fact_list (n - 1) (andE2 th)
    (* from |- u in true_judgements: goal, where use (s, us) e hs proves it for the case u = says (s, us), with |- e and the facts hs *)
    fun by_kinds h goal use =
      let
        val th = A.out_of h
        fun case_ (k as (s, n, _, _), p) =
          let
            fun go us th = if length us = n
              then let val e :: hs = fact_list (1 + length (facts (s, us))) th in use (s, us) e hs end
              else obtain th (fn (w, th) => go (us @ [Var w]) th)
          in go [] (assume p) end
      in orE goal th (List.map case_ (ListPair.zip (kinds, case concl th of Node ("Or", _, ps) => ps | _ => raise MKTDS "by_kinds"))) end
    (* different tags *)
    fun different_tags sets (s, t) = (* |- not s = t *)
      if s = zero then (case t of Node ("pair", _, [a, b]) =>
            let val e = assume (eq s t) in notI (concl e) (notE (impE (at_with (List.map (is_set sets) [a, b]) [a, b] MKTDSSideConditions.pair_is_not_empty) (is_set sets a)) (sym e)) end
          | _ => zero_is_not_one)
      else if t = zero then turned_ (different_tags sets (t, s))
      else case (s, t) of
          (Node ("pair", _, [_, s']), Node ("pair", _, [_, t'])) =>
            let val e = assume (eq s t) in notI (concl e) (notE (different_tags sets (s', t')) (#2 (pair_parts sets e))) end
        | (Node ("pair", _, _), _) => turned_ (different_tags sets (t, s))
        | (_, Node ("pair", _, [a, b])) => let val e = assume (eq s t) in notI (concl e) (notE (at_with (List.map (is_set sets) [a, b]) [a, b] M.pair_is_not_one) (sym e)) end
        | _ => raise MKTDS "different_tags"
    and turned_ th = case concl th of Node (_, _, [Node (_, _, [s, t])]) => let val e = assume (eq t s) in notI (concl e) (notE th (sym e)) end | _ => raise MKTDS "turned_"
    val tag_theorems =
      List.map (fn (s, t) => ((s, t), different_tags [] (tag_of s, tag_of t)))
        (List.concat (List.map (fn (s, _, _, _) => List.mapPartial (fn (t, _, _, _) => if s = t then NONE else SOME (s, t)) kinds) kinds))
    fun opened_says th = up_to (List.map #1 kinds) (let val (q, _, _) = opened (List.map #1 kinds) (concl th) in q end) th
    (* the facts of a judgement that is true: a theorem for each kind. The arguments of a judgement can be read off *)
    fun arguments_equal sets (s, us, us') e =      (* |- u = u' for the arguments, from |- says (s, us) = says (s, us') *)
      let
        val e = #2 (pair_parts sets (opened_says e))
        fun go e = case concl e of
            Node (_, _, [Node ("pair", _, _), Node ("pair", _, _)]) => let val (e1, e2) = pair_parts sets e in go e1 @ go e2 end
          | _ => [e]
        val es = go e
      in List.map (fn (u, u') => valOf (List.find (fn e => concl e = eq u u') es)) (ListPair.zip (us, us')) end
    val fact_theorems =
      List.map (fn (s, n, _, _) =>
        let
          val us = arguments s
          val sets = List.map (assume o set) us
          val h = assume (true_ (s, us))
          val goal = andIs_ (facts (s, us))
          val th = by_kinds h goal (fn (s', us') => fn e => fn hs =>
            let val sets = sets @ List.map A.member_set (List.take (hs, length us')) in
              if s' <> s then
                let val (e1, _) = pair_parts sets (opened_says e)
                in raa goal (notE (#2 (valOf (List.find (fn (p, _) => p = (s, s')) tag_theorems))) e1) end
              else
                let
                  val es = arguments_equal sets (s, us, us') e
                  val zs = List.map (fn _ => fresh ()) us
                  val body = andIs_ (facts (s, List.map Var zs))
                  (* one argument after the other: u' becomes u *)
                  fun go _ [] th = th
                    | go i (e :: es) th =
                        let fun f w = List.foldl (fn ((z, v), p) => put [] v z p) body
                              (ListPair.zip (zs, List.tabulate (n, fn k => if k < i then List.nth (us, k) else if k = i then w else List.nth (us', k))))
                        in go (i + 1) es (move f (sym e) th) end
                in go 0 es (andIs hs) end end)
        in (s, allSetIs (List.map (fn Var x => x | _ => a) us) (impI (concl h) th)) end) kinds
    (* the facts from |- the judgement (s, us) is true *)
    fun true_facts sets h = case A.element h of
        Node (s, _, us) => fact_list (length (facts (s, us))) (impE (at_with (List.map (is_set sets) us) us (#2 (valOf (List.find (fn (s', _) => s' = s) fact_theorems)))) h)
      | _ => raise MKTDS "true_facts"
  end
end;
