(* program/mktds/mktds_inner_proofs.ML: a check of proofs that are written out as terms (MKTDSExplicitProofs), done in a complete extension: so PA can prove,
   for all numbers at once, that such a term is a proof. Untrusted: every theorem is a value of MKTDSPedestal.thm.
   Choices: mktds_complete_induction.ML.dev.md. *)
use "mktds/mktds_explicit_proofs.ML";
use "mktds/mktds_inner_examples.ML";
structure MKTDSInnerProofs =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSExplicitProofs
    structure A = MKTDSArithmetic
    structure F = MKTDSArithmeticFormulas
    structure O = MKTDSExtensionOrder
    structure R = MKTDSExtensionTruth
    open MKTDSExtensionArithmetic MKTDSExtensionTruths MKTDSExtensionRules MKTDSExtensionInversion MKTDSExtensionProofs MKTDSExtensionQuotations
         MKTDSExtensionTrees MKTDSExtensionProvability MKTDSExtensionSubstitution MKTDSExtensionReflection MKTDSInnerExamples
    open MKTDSExtensionTuples.Words
    val x_ = F.x_
    val v = A.variable o (fn i => List.nth (F.places, i))
    fun names n = List.take (F.places, n)
  in
    fun different (x, y) = judgement ("says_different", [x, y])
    fun is_name y = judgement ("says_name", [y])
    fun is_axiom c = judgement ("says_axiom", [c])
    (* the point of a tree that is written with symbols; its variables stand for points *)
    fun point_term u = case u of
        Var _ => u
      | Node (f, _, us) =>
          if not (MKTDSTreeOrder.has_variables u) andalso (u = x_ orelse f = "bit0" orelse f = "bit1") then name_point u
          else symbol f (List.map point_term us)
      | _ => raise MKTDS "point_term"

    (* makes the symbols for the points of a tree u with the variables xs, and |- its point is the term above *)
    fun make_symbols xs u =
      let val e = point_of_tree_term (List.map (fn x => assume (mem x MKTDSArithmeticNumbers.trees)) xs) u
      in if right_side e = put_points xs (point_term u) then e else raise MKTDS "make_symbols" end
    and put_points xs u = List.foldl (fn (Var x, u) => put [] (tree_point (Var x)) x u | (_, u) => u) u xs
    (* the results of the induction for the premises of the given kind *)
    fun by_smaller kind hs ih premises = List.mapPartial (fn (less_, th) => case concl th of
          Node (_, _, [_, Node (f, _, _)]) => if f = "point_" ^ kind then SOME (ih (List.map (point hs) (arguments_of th), less_, th)) else NONE
        | _ => NONE) premises

    (* ---- names ---- *)
    val names_are_trees = rule_induction ("says_name", names 1, code_truth (number "says_tree" [v 0])) (fn ([hn], h, ih) =>
          by_rules [hn] (tree (element hn)) h (fn {points = ps, premises, equations, ...} =>
            let val hs = hn :: ps val e = equation_of equations (element hn)
            in move tree (sym e) (true_tree hs (by_smaller "says_name" hs ih premises) (definiens e)) end)
        | _ => raise MKTDS "names_are_trees")
    (* k: the point of a given tree. |- for all trees n: n = k, or "n is not k" and "k is not n" are true *)
    fun same_or_different k =
      let
        val n = V "n" val vn = Var n
        val k_ = O.view k
        fun goal k n = disj (eq n k) (conj (different (n, k)) (different (k, n)))
        val h = assume (tree vn)
        val hn = point_of vn
        fun both k hs ths (r1, r2) n = orI2 (eq n k) (andI2 (use_rule r1 hs ths (different (n, k))) (use_rule r2 hs ths (different (k, n))))
        fun case_ k {rule, points = ps, premises, equations} =
          let
            val e = equation_of equations vn
            val n = definiens e
            val hs = hn :: ps
            val ths = List.map #2 premises
            val at = both k hs ths
            val th = case (rule, k) of
                ("tree_zero", Node ("point_zero", _, _)) => orI1 (conj (different (n, k)) (different (k, n))) (refl k)
              | ("tree_one", Node ("point_next", _, _)) => orI1 (conj (different (n, k)) (different (k, n))) (refl k)
              | ("tree_zero", Node ("point_next", _, _)) => at ("different_zero_one", "different_one_zero") n
              | ("tree_one", Node ("point_zero", _, _)) => at ("different_one_zero", "different_zero_one") n
              | ("tree_pair", Node ("point_zero", _, _)) => at ("different_pair_zero", "different_zero_pair") n
              | ("tree_pair", Node ("point_next", _, _)) => at ("different_pair_one", "different_one_pair") n
              | ("tree_zero", _) => at ("different_zero_pair", "different_pair_zero") n
              | ("tree_one", _) => at ("different_one_pair", "different_pair_one") n
              | (_, Node ("point_pair", _, [_, k1, k2])) =>
                  let
                    val (n1, n2) = (case n of Node (_, _, [_, n1, n2]) => (n1, n2) | _ => raise MKTDS "same_or_different")
                    fun part n k = impE (at_points (same_or_different k) [point hs n]) (true_tree hs ths n)
                    fun two c = case c of Node (_, _, [p, q]) => (assume p, assume q) | _ => raise MKTDS "same_or_different"
                    fun by_part name d = orI2 (eq n k)
                          (andI2 (use_rule name hs (andE1 d :: ths) (different (n, k))) (use_rule name hs (andE2 d :: ths) (different (k, n))))
                    val (c1, c2) = (part n1 k1, part n2 k2)
                    val ((e1, d1), (e2, d2)) = (two (concl c1), two (concl c2))
                    val equal_ = trans (cong (fn w => symbol "pair" [w, n2]) e1) (cong (fn w => symbol "pair" [k1, w]) e2)
                    val same = orI1 (conj (different (n, k)) (different (k, n))) equal_
                  in orE2 c1 (orE2 c2 same (by_part "different_second" d2)) (by_part "different_first" d1) end
              | _ => raise MKTDS "same_or_different"
          in move (goal k) (sym e) th end
        val th = by_rules [hn] (goal (definiens k_) vn) h (case_ (definiens k_))
      in all_points [n] (impI (concl h) (move (fn w => goal w vn) (sym k_) th)) end

    (* ---- two facts about substitutions ----
       If e is c with t for y, then c is c with y for y. If y does not occur in t, it does not occur in e. *)
    fun by_put_rules name goal_at from facts_ = rule_induction ("says_substitution", names 4, from) (fn (hxs as [he, hc, hy, ht], h, ih) =>
        let val (e, c, y, t) = (element he, element hc, element hy, element ht)
            fun goal (e, c) = goal_at (e, c, y, t)
        in by_rules hxs (goal (e, c)) h (fn {rule, points = ps, premises, equations} =>
             let
               val hs = hxs @ ps
               val (ee, ec) = (equation_of equations e, equation_of equations c)
               val (e', c') = (definiens ee, definiens ec)
               val th = facts_ (hs, List.map #2 premises, by_smaller "says_substitution" hs ih premises) rule (e', c', y, t)
             in move (fn w => goal (w, c)) (sym ee) (move (fn w => goal (e', w)) (sym ec) th) end) end
      | _ => raise MKTDS name)
    val variable_for_itself =
      by_put_rules "variable_for_itself" (fn (_, c, y, _) => puts (c, c, y, var_point y))
        (code_truth (number "says_substitution" [v 1, v 1, v 2, number "code_var" [v 2]]))
        (fn (hs, ths, before_) => fn rule => fn (_, c, y, _) =>
          let val more = if rule <> "put_binder" then [] else case c of
                    Node (_, _, [_, z, _]) => [use_rule "absent_variable" hs ths (absent z (var_point y))] | _ => raise MKTDS "variable_for_itself"
          in use_rule rule hs (more @ before_ @ ths) (puts (c, c, y, var_point y)) end)
    val replaced_is_absent =
      by_put_rules "replaced_is_absent" (fn (e, _, y, t) => imp (absent y t) (absent y e))
        (oimp (code_truth (number "says_absent" [v 2, v 3])) (code_truth (number "says_absent" [v 2, v 0])))
        (fn (hs, ths, before_) => fn rule => fn (e, _, y, t) =>
          let val h = assume (absent y t)
              val ths = h :: List.map (fn th => impE th h) before_ @ ths
          in impI (concl h) (case known ths (absent y e) of
               SOME th => th | NONE => use_rule (if rule = "put_application" then "absent_application" else "absent_binder") hs ths (absent y e)) end)

    (* ---- the check of a term ----
       A copy of MKTDSExplicitProofs.check for points. known: hs: |- u in points; ts: true judgements, with "u is a tree" for the variables and "y is a
       name"; proofs: |- "u is a proof of a"; axioms: |- "a is an axiom". The result is |- "u is a proof of a", where a is written as in the check. *)
    type inner = {hs : thm list, ts : thm list, proofs : thm list, axioms : thm list}
    fun inner_axiom (k as {hs, ts, axioms, ...} : inner) q =
      let
        val goal = is_axiom (point_term q)
        fun propositional name f us =
          let val c = symbol f (List.map point_term us) val e = R.definition c
          in move is_axiom (trans e (without_not (definiens e))) (use_rule name hs ts (is_axiom c)) end
      in case known axioms goal of
          SOME th => th
        | NONE => (case q of
            Node ("code_forall", _, [_, a]) => use_rule "axiom_general" hs (inner_axiom k a :: ts) goal
          | _ => (case shape q of
              First (a, b) => propositional "axiom_first" "axiom_k" [a, b] | Second (a, b, c) => propositional "axiom_second" "axiom_s" [a, b, c]
            | Classical_ a => propositional "axiom_classical" "axiom_dn" [a] | Distribution _ => use_rule "axiom_distribution" hs ts goal)) end
    (* [WHY] As by_detachment, but the facts "is a tree" come from the premises: to make them anew at each step took nearly all of the time. *)
    fun detached hs (th1, th2) =
      case (arguments_of th1, arguments_of th2) of
        ([u, i as Node ("point_code_imp", _, [_, c', a])], [v, c]) =>
          if c' <> c then raise MKTDS "detached: another premise" else
          let
            val (hu, hi, hv, hc, ha) = (point hs u, point hs i, point hs v, point hs c, point hs a)
            val ((t_u, t_i), (t_v, t_c)) = (trees_of_proof hu hi th1, trees_of_proof hv hc th2)
          in impEs (at_points detachment [hu, hv, ha, hc]) [t_u, t_v, andE2 (impE (at_points implication_trees [hc, ha]) t_i), t_c, th1, th2] end
      | _ => raise MKTDS "detached: no implication"
    (* laws: for a symbol f of a proof the theorem that f(us) is a proof if the last of us is one *)
    val inner_laws = ref [] : (string * thm) list ref
    fun inner_check (k as {hs, ts, proofs, ...} : inner) u =
      let val own = point_term u in case List.find (fn h => hd (arguments_of h) = own) proofs of
          SOME h => h
        | NONE => (case u of
            Node ("by_axiom", _, [a]) => axiom_proof hs ts (inner_axiom k a)
          | Node ("by_mp", _, [v, w]) => detached hs (inner_check k v, inner_check k w)
          | Node (f, _, us) =>
              (case List.find (fn (g, _) => f = g) (!inner_laws) of
                 SOME (_, law) =>
                   let val ths = inner_check k (List.last us) :: ts
                       fun go th = case concl th of
                           Node ("Imp", _, [p as Node (_, _, [_, Node (g, _, _ :: ws)]), _]) =>
                             go (impE th (if g = "point_says_tree" then true_tree hs ths (hd ws)
                                          else valOf (known ths p) handle Option => raise MKTDS ("inner_check: " ^ f)))
                         | _ => th
                   in go (at_points law (List.map (point hs o point_term) us)) end
               | NONE => as_proof (sym (R.definition own)) (inner_check k (definiens (unfold [] u))))
          | _ => raise MKTDS "inner_check") end
    val [y, a, b, u] = List.take (leaves, 4)
    fun inner_law f ys =
      let
        val us = List.map Var [y, a, b, u]
        val hs = List.map point_of us
        val h = assume (proves_point (Var u, point_term (below ys (A.forall (Var y) (oimp (Var a) (Var b))))))
        val given_ = List.map (assume o tree) us @ [assume (is_name (Var y))]
        val t = sy f us
        val _ = make_symbols us t
        val th = inner_check {hs = hs, ts = given_ @ name_facts, proofs = [h], axioms = []} (definiens (unfold [] t))
        val law = all_points [y, a, b, u] (impIs (List.map concl (given_ @ [h])) (as_proof (sym (R.definition (point_term t))) th))
      in (inner_laws := (f, law) :: !inner_laws; law) end
    val inner_distributed = inner_law "distributed_proof" []
    val inner_distributed_twice = inner_law "distributed_twice" [x_]
  end
end;
