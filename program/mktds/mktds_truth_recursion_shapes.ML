(* program/mktds/mktds_truth_recursion_shapes.ML: the parts of terms and formulas, no term is a formula, and an induction over trees that gives the claim for
   all parts of a tree, however deep they are. Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_truth_recursion_claim.ML.dev.md. *)
use "mktds/mktds_truth_recursion_records.ML";
structure MKTDSTruthShapes =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSTruthRecords
    structure A = MKTDSArithmetic
    structure CR = MKTDSCodeRecursion
    structure K = MKTDSArithmeticBounds
    structure L = MKTDSFormulaLevels
    structure M = MKTDSArithmeticNumbers
    structure P = MKTDSTreePrograms
    structure RS = MKTDSTruthRecursionStatements
    structure T = MKTDSTruthProgramStatements
    val (element, set_of, trees, expressions, variable) = (A.element, A.member_set, M.trees, T.expressions, A.variable)
    fun wrong s = raise MKTDS ("truth_shapes: " ^ s)
    val names_ = List.map (V o str) (String.explode "abcklprxy")
    val [a, b, c, k, l, p, r, x, y] = names_
    val [va, vb, vc, vk, vl, vp, vr, vx, vy] = List.map Var names_
    val (a', b', y') = (V "a'", V "b'", V "y'")
    val (va', vb', vy') = (Var a', Var b', Var y')
  in
    (* ---- the parts of an expression ---- *)
    fun expression_ u = mem u expressions
    fun name_ u = mem u T.object_names
    val forms = [([y'], variable vy', name_ vy'), ([a'], A.succ va', expression_ va')] @
          List.map (fn (_, f) => ([a', b'], sy f [va', vb'], conj (expression_ va') (expression_ vb'))) T.two_symbols @
          [([y', a'], A.forall vy' va', conj (name_ vy') (expression_ va'))]
    (* |- for each form u: if c = u, then q. facts: of the parts of c, which has the form i (none for i = 0) *)
    fun has_parts i c facts =
      let val sets = List.map set_of facts
          fun part (k, (xs, u, q)) =
            let val e = assume (eq c u) val own = List.map (assume o set o Var) xs
                val th = let val es = L.equal_parts (own @ sets) e
                         in if i = k then andIs (ListPair.map (fn (e, h) => move (fn w => case concl h of Node (_, _, [_, t]) => mem w t | _ =>
                                 wrong "has_parts") e h) (es, facts)) else wrong "has_parts" end handle L.Different no => raa q no
            in allSetIs xs (impI (concl e) th) end
      in andIs (List.map part (numbered forms)) end
    val expressions_have_parts = K.least_induction ("isObjectExpressionClosed", expressions)
          (fn c => conjs (List.map (fn (xs, u, q) => all_sets xs (imp (eq c u) q)) forms))
          (let fun one i f [(h, _)] = has_parts i (f (element h)) [h] | one _ _ _ = wrong "one"
               fun two i f [(h1, _), (h2, _)] = has_parts i (f (element h1) (element h2)) [h1, h2] | two _ _ _ = wrong "two"
           in [one 1 variable, fn _ => has_parts 0 T.zero_ [], fn _ => has_parts 0 code_bot [], one 2 A.succ] @
              List.map (fn (i, (_, f)) => two (i + 2) (fn a => fn b => sy f [a, b])) (numbered T.two_symbols) @ [two 7 A.forall] end)
    val form_names = ["code_var", "pa_succ"] @ List.map #2 T.two_symbols @ ["code_forall"]
    val at_all_forms = MKTDSArithmeticLaws.renamed expressions_have_parts
    (* from |- u in object_expressions: |- v in object_expressions, or |- v in the object names, for each part v that is a variable here *)
    fun expression_parts sets h =
      let val u = element h in case u of
          Var _ => [h]
        | Node (f, _, us) => (case List.find (fn (_, g) => g = f) (numbered form_names) of
              SOME (i, _) =>
                let val th = impE (at_with (List.map (is_set sets) us) us (List.nth (parts 7 (allInE at_all_forms h), i - 1))) (refl u)
                in if length us = 1 then if f = "code_var" then [th] else expression_parts sets th
                   else (if f = "code_forall" then [andE1 th] else expression_parts sets (andE1 th)) @ expression_parts sets (andE2 th) end
            | NONE => if null us then [] else expression_parts sets (move expression_ (unfold (body_variables u) u) h))
        | _ => wrong "expression_parts" end
    fun listed_intro (h1, h2) = A.into_class (element h1, listed (case concl h2 of
          Node (_, _, [_, Node (_, _, [Node (_, _, [l])])]) => l | _ => wrong "listed_intro")) (set_of h1) (fn goal => andI2 h1 h2)
    (* from |- u in listed_expressions(l): for the parts v that are variables the list of (|- v in object_expressions or in the object names,
       |- v in listed_expressions(l) or in the names in l) *)
    fun listed_parts sets h =
      let val th = A.out_of h
          val (own, over) = (expression_parts sets (andE1 th), MKTDSCodeExpressions.parts_over sets (andE2 th))
          fun fact v = case List.find (fn h => element h = v) over of SOME h => h | NONE => wrong "listed_parts"
      in List.map (fn h => (h, if concl h = name_ (element h) then fact (element h) else listed_intro (h, fact (element h)))) own end
    fun listed_expression h = andE1 (A.out_of h)
    fun part_of parts v = case List.find (fn (h, _) => element h = v) parts of SOME p => p | NONE => wrong "part_of"

    (* ---- no term is a formula ---- *)
    fun no_such c shapes sets = allSetIs [a', b'] (andIs (List.map (L.never ([assume (set va'), assume (set vb')] @ sets) c) shapes))
    fun apart_text shapes c = all_sets [a', b'] (conjs (List.map (fn u => neg (eq c u)) shapes))
    val formula_shapes = [A.equal va' vb', code_bot, oimp va' vb', A.forall va' vb']
    val term_shapes = [variable va', T.zero_, A.succ va', A.plus va' vb', A.times va' vb']
    fun cases_ shapes us = List.map (fn f => fn hs => no_such (f (List.map (element o #1) hs)) shapes (List.map (set_of o #1) hs)) us
    fun one_ f [a] = f a | one_ _ _ = wrong "one_"
    fun two_ f [a, b] = f a b | two_ _ _ = wrong "two_"
    val terms_are_no_formulas = K.least_induction ("isTermClosed", A.terms) (apart_text formula_shapes)
          (cases_ formula_shapes [one_ variable, fn _ => T.zero_, one_ A.succ, two_ A.plus, two_ A.times])
    val bounded_formulas_are_no_terms = L.bounded_induction (apart_text term_shapes)
          (cases_ term_shapes [fn _ => code_bot, two_ A.equal, two_ oimp, fn [y, z, t, c] => bounded_all (y, z, t, c) | _ => wrong "bounded"])
    (* |- Bot from |- u in the class and |- u in ..., for a term u that is opened; v1, v2: its parts *)
    fun clash_with th k h (v1, v2) sets =
      let val no = List.nth (parts (if k < 10 then 4 else 5) (at_with (List.map (is_set sets) [v1, v2]) [v1, v2] (allInE
            (MKTDSArithmeticLaws.renamed th) h)), k mod 10)
      in notE no (refl (element h)) end
    (* from |- u in pa_terms, for an equation u (0), falsity (1), an implication (2) or "for all" (3) *)
    fun no_term k h sets = clash_with terms_are_no_formulas k h (case element h of Node (_, _, [a, b]) => (a, b) | _ => (zero, zero)) sets
    (* from |- u in bounded_formulas, for a variable (0), 0 (1), a successor (2), a sum (3) or a product (4) *)
    fun not_bounded k h sets = clash_with bounded_formulas_are_no_terms (k + 10) h (case element h of
          Node (_, _, [a, b]) => (a, b) | Node (_, _, [a]) => (a, zero) | _ => (zero, zero)) sets

    (* ---- an induction for all parts ----
       hasPartsIn(c, k): there is a class of members of k that has the two parts of the pair c, and with each pair its parts. So a claim for c may use the claim
       for each part of c. [WHY] The step for "for some y, d" needs the claim for d, and d is not one of the two parts of this implication. *)
    fun both_in r = conj (mem va vr) (mem vb vr)
    val () = List.app define_form
      [("isClosedUnderParts", ["r"], all_sets [a, b] (imp (mem (pair va vb) vr) (both_in vr))),
       ("hasPartsIn", ["c", "k"], ex r (conjs [sy "isClosedUnderParts" [vr], all_in x vr (mem vx vk), all_sets [a, b] (imp (eq vc (pair va vb))
             (both_in vr))]))]
    fun closed_ r = sy "isClosedUnderParts" [r]
    fun parts_body (r, c, k) = conjs [closed_ r, all_in x r (mem vx k), all_sets [a, b] (imp (eq c (pair va vb)) (conj (mem va r) (mem vb r)))]
    fun parts_in (c, k) = sy "hasPartsIn" [c, k]
    fun in_class r h = case r of Node (_, [x], [p]) => impEs (class_intro x p (element h)) [set_of h, h] | _ => wrong "in_class"
    val trees_by_parts =        (* all k. if each tree c with its parts in k is in k, then all trees are in k *)
      let
        val step = assume (all_in c trees (imp (parts_in (vc, vk)) (mem vc vk)))
        fun claim u = ex r (conjs [closed_ vr, all_in x vr (mem vx vk), mem u vr])
        fun claim_intro u r0 ths = exI r (conjs [closed_ vr, all_in x vr (mem vx vk), mem u vr]) r0 (andIs ths)
        val (sa, sb) = (assume (set va), assume (set vb))
        fun closed_intro r prove = close_def_with [a, b] (closed_ r) (allSetIs [a, b] (let val h = assume (mem (pair va vb) r) in impI (concl h) (prove h) end))
        fun in_k u r ths = impE (allInE step u) (close_def_with [V "r", x, a, b] (parts_in (element u, vk))
              (exI (V "r") (parts_body (vr, element u, vk)) r (andIs ths)))
        fun both r = conj (mem va r) (mem vb r)
        fun leaf hc l =
          let
            val c = element hc
            fun no_pair e = raa (both (one c)) (P.leaf_is_no_pair [sa, sb] l e)
            val none = class x (neg (eq vx vx))
            fun nothing h = notE (impE (class_elim x (neg (eq vx vx)) (element h)) h) (refl (element h))
            val inside = in_k hc none [closed_intro none (fn h => raa (both none) (nothing h)), allInI x none (raa (mem vx vk) (nothing (assume
                  (mem vx none)))),
                  allSetIs [a, b] (let val e = assume (eq c (pair va vb)) in impI (concl e) (raa (both none) (P.leaf_is_no_pair [sa, sb] l e)) end)]
            val only = one c
            fun equal_ h = MKTDSTruthClasses.in_one h
          in claim_intro c only [closed_intro only (fn h => no_pair (sym (equal_ h))),
               allInI x only (move (fn w => mem w vk) (sym (equal_ (assume (mem vx only)))) inside), MKTDSTruthClasses.own c (set_of hc)] end
        fun two ((hs, ih1), (ht, ih2)) = obtain ih1 (fn (r1, h1) => obtain ih2 (fn (r2, h2) =>
          let
            val (s, t) = (element hs, element ht)
            val u = M.tree [hs, ht] (pair s t)
            val (r1, r2) = (Var r1, Var r2)
            val [c1, s1, m1] = parts 3 h1 val [c2, s2, m2] = parts 3 h2
            fun goes_up r0 into_ c h = let val th = impE (at_with [sa, sb] [va, vb] (open_def_with [fresh (), fresh ()] c)) h in andI2 (into_ (andE1 th))
                  (into_ (andE2 th)) end
            (* the members of r1 or r2 *)
            val body = disj (mem vx r1) (mem vx r2) val r0 = class x body
            fun left h = impEs (class_intro x body (element h)) [set_of h, orI1 (mem (element h) r2) h]
            fun right h = impEs (class_intro x body (element h)) [set_of h, orI2 (mem (element h) r1) h]
            fun cases h on1 on2 = let val u = element h in orE2 (impE (class_elim x body u) h) (on1 (assume (mem u r1))) (on2 (assume (mem u r2))) end
            val closed0 = closed_intro r0 (fn h => cases h (goes_up r0 left c1) (goes_up r0 right c2))
            val sub0 = allInI x r0 (cases (assume (mem vx r0)) (fn h => allInE s1 h) (fn h => allInE s2 h))
            fun of_pair e = let val (e1, e2) = pair_parts [sa, sb, set_of hs, set_of ht] e       (* e: |- (s, t) = (a, b) *)
                            in andI2 (move (fn w => mem w r0) e1 (left m1)) (move (fn w => mem w r0) e2 (right m2)) end
            val top = let val e = assume (eq (pair s t) (pair va vb)) in allSetIs [a, b] (impI (concl e) (of_pair e)) end
            val inside = in_k u r0 [closed0, sub0, top]
            (* and the pair itself *)
            val body' = disj (mem vx r0) (eq vx (pair s t)) val r' = class x body'
            fun old h = impEs (class_intro x body' (element h)) [set_of h, orI1 (eq (element h) (pair s t)) h]
            fun cases' h on1 on2 = let val u = element h in orE2 (impE (class_elim x body' u) h) (on1 (assume (mem u r0))) (on2 (assume (eq u (pair s t)))) end
            fun lifted th = andI2 (old (andE1 th)) (old (andE2 th))
            val closed' = closed_intro r' (fn h => cases' h (fn h => lifted (impE (at_with [sa, sb] [va, vb] (open_def_with [fresh (), fresh ()] closed0)) h))
                  (fn e => lifted (of_pair (sym e))))
            val sub' = allInI x r' (cases' (assume (mem vx r')) (fn h => allInE sub0 h) (fn e => move (fn w => mem w vk) (sym e) inside))
            val own = impEs (class_intro x body' (pair s t)) [set_of u, orI2 (mem (pair s t) r0) (refl (pair s t))]
          in claim_intro (pair s t) r' [closed', sub', own] end))
        val th = M.tree_induction (c, claim) (leaf (M.tree [] zero) P.zero_leaf) (leaf (M.tree [] (one zero)) P.one_leaf) two
        val hc = assume (mem vc trees)
        val last = obtain (allInE th hc) (fn (_, h) => case parts 3 h of [_, s, m] => allInE s m | _ => wrong "trees_by_parts")
      in allI k (impI (concl step) (allInI c trees last)) end
    (* use of |- hasPartsIn(c, k): the class r that it gives; top: from |- c = u the members |- v in r for the parts v of u that are variables here;
       down: the same from |- u in r; up: |- v in k, from |- v in r *)
    fun with_parts h use = obtain (open_def h) (fn (_, h) => case parts 3 h of
          [closed, up, top] =>
            let
              val closed = open_def closed
              fun halves sets th e = case right_side e of
                  Node (_, _, [s, t]) => let val two = impE (at_with [is_set sets s, is_set sets t] [s, t] th) e in go sets (andE1 two) @ go sets
                        (andE2 two) end
                | _ => wrong "with_parts"
              and go sets h = let val u = element h in case CR.kind_of u of
                  CR.Open => [h]
                | CR.Pair_ _ =>
                    let val e = CR.pair_equation u
                        val (s, t) = case right_side e of Node (_, _, [s, t]) => (s, t) | _ => wrong "with_parts"
                        val two = impE (at_with [is_set sets s, is_set sets t] [s, t] closed) (move (fn w => mem w (case concl h of Node (_, _, [_,
                              r]) => r | _ => wrong "r")) e h)
                    in go sets (andE1 two) @ go sets (andE2 two) end
                | _ => [] end
            in use {top = fn sets => fn e => halves sets top (trans e (CR.pair_equation (right_side e))), down = go, up = fn h => allInE up h} end
        | _ => wrong "with_parts")
  end
end;
