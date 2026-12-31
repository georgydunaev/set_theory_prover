(* program/mktds/mktds_invariant_shapes.ML: in a complete extension, what a true judgement about an absent variable or a substitution says of the parts of an
   equation, an implication and a generalisation. Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_invariant_statements.ML.dev.md. *)
use "mktds/mktds_extension_arithmetic.ML";
use "mktds/mktds_extension_assignments.ML";
use "mktds/mktds_extension_inversion.ML";
use "mktds/mktds_extension_numerals.ML";
use "mktds/mktds_extension_proofs.ML";
use "mktds/mktds_extension_provability.ML";
use "mktds/mktds_extension_rules.ML";
use "mktds/mktds_extension_substitution.ML";
use "mktds/mktds_extension_truth.ML";
use "mktds/mktds_extension_truths.ML";
use "mktds/mktds_invariant_terms.ML";
structure MKTDSInvariantShapes =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure R = MKTDSExtensionTruth
    open MKTDSExtensionArithmetic MKTDSExtensionTruths MKTDSExtensionRules MKTDSExtensionInversion MKTDSExtensionProofs MKTDSExtensionProvability MKTDSExtensionNumerals
         MKTDSExtensionAssignments MKTDSExtensionSubstitution
    val names_ as [a, b, k, p, q, r, s, y, z] = List.map V ["a", "b", "k", "p", "q", "r'", "s'", "y'", "y2"]
    val [va, vb, vk, vp, vq, vr, vs, vy, vz] = List.map Var names_
    val [ha, hb, hk, hp, hq, hr, hs, hy, hz] = List.map (point_of o Var) names_
    fun different (a, b) = judgement ("says_different", [a, b])
    fun app a b = symbol "code_app" [a, b]
    fun const k = symbol "code_const" [k]
    fun bind y a = symbol "code_bind" [y, a]
    fun var y = symbol "code_var" [y]
    fun facts_of (f : reached) = List.map #2 (#premises f) @ #equations f
    fun shape_parts f u = case right_side (equation_of (#equations f) u) of Node (_, _, _ :: us) => us | _ => raise MKTDS "shape_parts"
    fun split_or th = case concl th of Node ("Or", _, [p, q]) => (assume p, assume q) | _ => raise MKTDS "split_or"
    fun points_at hs th us = at_points th (List.map (point hs) us)
    (* goal "for some points", from the terms us and |- what is said of them *)
    fun with_terms hs goal us ths = intro_ goal (List.map (point hs) us) (by ths)
    val (is_term, absent_in_application) = (MKTDSInvariantTerms.is_term, MKTDSInvariantTerms.absent_in_application)
  in
    (* the shapes of formulas, by the number of the way in truth_from: 0 an equation, 1 an implication, 2 a generalisation *)
    fun shape i us = symbol (List.nth (["pa_eq", "code_imp", "code_forall"], i)) us

    (* ---- the parts ---- *)
    val application_trees =
      let val h = assume (tree (app va vb))
      in all_points [a, b] (impI (concl h) (let val (h1, h2) = pair_trees [ha, hb] (#2 (pair_trees [ha, hb] h)) in andI2 h1 h2 end)) end
    val absent_in_binder =
      let val h = assume (absent vy (bind vz va)) val goal = disj (eq vy vz) (absent vy va)
      in all_points [y, z, a] (impI (concl h) (by_rules [hy, hz, ha] goal h (fn f => by (refl vy :: List.map sym (#equations f) @ facts_of f) goal))) end
    val stays_put =                (* an absent variable: nothing changes, also in the parts *)
      let val h = assume (absent vy (app vp vq)) val t = assume (tree (app vp vq)) val (ty, tr) = (assume (tree vy), assume (tree vr))
          val hs0 = [hp, hq, hy, hr]
          val both = impE (at_points absent_in_application [hy, hp, hq]) h
          val trees_ = impE (at_points application_trees [hp, hq]) t
          fun one part u = use_rule "put_absent" hs0 [part both, ty, tr, part trees_] (puts (u, u, vy, vr))
      in all_points [p, q, y, r] (impIs (List.map concl [ty, tr, t, h]) (andI2 (one andE1 vp) (one andE2 vq))) end
    val gives_application =        (* e is an application: so is c, or c is the variable *)
      let val h = assume (puts (app vp vq, vs, vy, vr))
          val some = ex_in a points (ex_in b points (conjs [eq vs (app va vb), puts (vp, va, vy, vr), puts (vq, vb, vy, vr)]))
          val own = conj (eq vs (var vy)) (eq vr (app vp vq))
          val goal = disj own some
          val hs0 = [hp, hq, hs, hy, hr]
      in all_points [p, q, s, y, r] (impI (concl h) (by_rules hs0 goal h (fn f => case #rule f of
           "put_variable" => orI1 some (by (facts_of f) own)
         | "put_absent" =>
             let val e = equation_of (#equations f) vs
                 val moved = List.map (fn th => case concl th of
                       Node (_, _, [_, Node (j, _, us)]) => let val z = fresh () in impE (replace z (is_true (Node (j, [], List.map (fn u => if u = vs then Var z else u) us))) e) th end
                     | _ => th) (List.map #2 (#premises f))
             in orI2 own (with_terms hs0 some [vp, vq] [e, impEs (at_points stays_put [hp, hq, hy, hr])
                    (List.map (fn q => valOf (known moved q)) [tree vy, tree vr, tree (app vp vq), absent vy (app vp vq)])]) end
         | _ => orI2 own (with_terms (hs0 @ #points f) some (case shape_parts f vs of [a', b'] => [a', b'] | _ => raise MKTDS "gives_application") (facts_of f))))) end
    val gives_constant =
      let val h = assume (puts (const vk, vs, vy, vr))
          val goal = disj (conj (eq vs (var vy)) (eq vr (const vk))) (eq vs (const vk))
      in all_points [k, s, y, r] (impI (concl h) (by_rules [hk, hs, hy, hr] goal h (fn f => by (facts_of f) goal))) end
    val gives_binder =
      let val h = assume (puts (bind vz vq, vs, vy, vr))
          val some = ex_in a points (conjs [eq vs (bind vz va), disj (conj (absent vy vs) (eq vq va)) (conjs [different (vz, vy), absent vz vr, puts (vq, va, vy, vr)])])
          val own = conj (eq vs (var vy)) (eq vr (bind vz vq))
          val goal = disj own some
          val hs0 = [hz, hq, hs, hy, hr]
      in all_points [z, q, s, y, r] (impI (concl h) (by_rules hs0 goal h (fn f => case #rule f of
           "put_variable" => orI1 some (by (facts_of f) own)
         | "put_absent" => orI2 own (with_terms hs0 some [vq] (refl vq :: facts_of f))
         | _ => orI2 own (with_terms (hs0 @ #points f) some [List.last (shape_parts f vs)] (facts_of f))))) end
    val takes_binder =
      let val h = assume (puts (vs, bind vz va, vy, vr))
          val goal = ex_in q points (conjs [eq vs (bind vz vq), disj (conj (absent vy (bind vz va)) (eq vq va)) (conjs [different (vz, vy), absent vz vr, puts (vq, va, vy, vr)])])
          val hs0 = [hz, ha, hs, hy, hr]
      in all_points [s, z, a, y, r] (impI (concl h) (by_rules hs0 goal h (fn f => case #rule f of
           "put_absent" => with_terms hs0 goal [va] (refl va :: facts_of f)
         | _ => with_terms (hs0 @ #points f) goal [List.last (shape_parts f vs)] (facts_of f)))) end

    val gives_variable =
      let val h = assume (puts (var vz, vs, vy, vr))
          val goal = disj (conj (eq vs (var vy)) (eq vr (var vz))) (conj (absent vy (var vz)) (eq vs (var vz)))
      in all_points [z, s, y, r] (impI (concl h) (by_rules [hz, hs, hy, hr] goal h (fn f =>
           by (List.map sym (#equations f) @ facts_of f @ (case #rule f of
               "put_absent" => [move (absent vy) (equation_of (#equations f) vs) (valOf (known (List.map #2 (#premises f)) (absent vy vs)))] | _ => [])) goal))) end

    (* ---- shapes ----
       e is c with the term r put for y. MKTDSInvariantTerms.put_leaves goes from the shape of c to that of e, given_leaves back. *)
    val r_is_term = assume (is_term vr)
    (* |- goal, from |- r = u, where u is no term by its form *)
    fun no_term hs goal e_ = by_rules hs goal (move is_term e_ r_is_term) (fn _ => raise MKTDS "no_term")
    (* goal, from |- c is given to the pattern e: use gets |- c = the pattern with other parts, and the substitutions in the parts. top proves the
       goal from |- c is the variable y and e is r, for the whole pattern. Inside the pattern this can not be. *)
    fun given_leaves goal top hs th use =
      let val inside = fn hs => fn own => no_term hs goal (andE2 own)
      in case arguments_of th of
          [Var _, s, _, _] => use hs (refl s) [th]
        | [Node ("point_code_app", _, [_, u1, u2]), s, y, r] =>
            let val th = impE (points_at hs gives_application [u1, u2, s, y, r]) th
                val (own, some) = split_or th
            in orE2 th (top hs own) (with_points_ 2 some (fn hs' => fn th =>
                 let val hs = hs' @ hs val [e, h1, h2] = parts 3 th
                 in given_leaves goal inside hs h1 (fn hs => fn e1 => fn ths1 => given_leaves goal inside hs h2 (fn hs => fn e2 => fn ths2 =>
                      use hs (trans e (trans (cong (fn w => app w (left_side e2)) e1) (cong (app (right_side e1)) e2))) (ths1 @ ths2))) end)) end
        | [Node ("point_code_const", _, [_, c]), s, y, r] =>
            let val th = impE (points_at hs gives_constant [c, s, y, r]) th val (own, e) = split_or th in orE2 th (top hs own) (use hs e []) end
        | [u as Node (f, xs, h0 :: _), s, y, r] =>
            let val d = R.definition u
                fun top' hs own = top hs (andI2 (andE1 own) (trans (andE2 own) (sym d)))
            in given_leaves goal top' hs (move (fn w => puts (w, s, y, r)) d th) (fn hs => fn e => fn ths =>
                 use hs (trans e (sym (R.definition (Node (f, xs, h0 :: List.map (fn th => List.nth (arguments_of th, 1)) ths))))) ths) end
        | _ => raise MKTDS "given_leaves" end

    val names' as [c, e, p', q', a', b'] = List.map V ["c", "e2", "p'", "q'", "a'", "b'"]
    val [vc, ve, vp', vq', va', vb'] = List.map Var names'
    val [hc, he] = List.map point_of [vc, ve]
    fun args th = List.take (arguments_of th, 2)                       (* e and c, from |- e is c with r for y *)
    (* if one of e and c is an equation, so is the other, and so for an implication *)
    fun two_parts i =
      let
        fun form (u, w) = shape i [u, w]
        val goal = somes_ [p', q', a', b'] (conjs [eq ve (form (vp', vq')), eq vc (form (va', vb')), puts (vp', va', vy, vr), puts (vq', vb', vy, vr)])
        val h = assume (puts (ve, vc, vy, vr))
        val hs0 = [he, hc, hy, hr]
        val from_e = assume (somes_ [p', q'] (eq ve (form (vp', vq'))))
        val from_c = assume (somes_ [a', b'] (eq vc (form (va', vb'))))
        fun found hs e_e e_c ths =
          let val us = List.map args ths in with_terms hs goal (List.map hd us @ List.map List.last us) (e_e :: e_c :: ths) end
        val case_e = with_points_ 2 from_e (fn hs => fn e_e => given_leaves goal (fn hs => fn own => no_term hs goal (andE2 own)) (hs @ hs0)
              (move (fn w => puts (w, vc, vy, vr)) e_e h) (fn hs => fn e_c => found hs e_e e_c))
        val case_c = with_points_ 2 from_c (fn hs => fn e_c => MKTDSInvariantTerms.put_leaves (hs @ hs0)
              (move (fn w => puts (ve, w, vy, vr)) e_c h) (fn hs => fn e_e => found hs e_e e_c))
        val either = assume (disj (concl from_e) (concl from_c))
      in all_points [e, c, y, r] (impIs (List.map concl [r_is_term, h, either]) (orE2 either case_e case_c)) end
    val [equations_match, implications_match] = List.map two_parts [0, 1]
    (* the same for a generalisation. The bound variable is one, and y is absent, or it is another variable that r does not have *)
    fun matching_scopes (z, q, a) = disj (conj (absent vy (shape 2 [z, a])) (eq q a)) (conjs [different (z, vy), absent z vr, puts (q, a, vy, vr)])
    val generalisations_match =
      let
        fun form (z, u) = shape 2 [z, u]
        val goal = somes_ [z, q', a'] (conjs [eq ve (form (vz, vq')), eq vc (form (vz, va')), matching_scopes (vz, vq', va')])
        val h = assume (puts (ve, vc, vy, vr))
        val hs0 = [he, hc, hy, hr]
        val from_e = assume (somes_ [z, q'] (eq ve (form (vz, vq'))))
        val from_c = assume (somes_ [z, a'] (eq vc (form (vz, va'))))
        val sign = symbol "universal_sign" []
        fun view (z, u) = R.definition (form (z, u))                       (* |- the generalisation = bind z (app sign u) *)
        val case_e = with_points_ 2 from_e (fn [h1, h2] => (fn e_e =>
              let
                val (z1, q1) = (element h1, element h2)
                val hs = h1 :: h2 :: hs0
                val th = impE (points_at hs gives_binder [z1, app sign q1, vc, vy, vr]) (move (fn w => puts (w, vc, vy, vr)) (trans e_e (view (z1, q1))) h)
                val (own, some) = split_or th
              in orE2 th (no_term hs goal (andE2 own)) (with_points_ 1 some (fn [h3] => (fn th =>
                   let
                     val a1 = element h3
                     val hs = h3 :: hs
                     val (e_c, rest) = (andE1 th, andE2 th)
                     val (p, q) = split_or rest
                     val stays =
                       let val e_c' = trans e_c (trans (cong (bind z1) (sym (andE2 p))) (sym (view (z1, q1))))
                       in with_terms hs goal [z1, q1, q1] [e_e, e_c', move (absent vy) e_c' (andE1 p), refl q1] end
                     val changes = given_leaves goal (fn hs => fn own => no_term hs goal (andE2 own)) hs (andE2 (andE2 q)) (fn hs => fn e1 => fn ths =>
                           let val a2 = List.last (args (hd ths))
                           in with_terms hs goal [z1, q1, a2] [e_e, trans e_c (trans (cong (bind z1) e1) (sym (view (z1, a2)))), q, hd ths] end)
                   in orE2 rest stays changes end) | _ => raise MKTDS "generalisations_match")) end) | _ => raise MKTDS "generalisations_match")
        val case_c = with_points_ 2 from_c (fn [h1, h2] => (fn e_c =>
              let
                val (z1, a1) = (element h1, element h2)
                val hs = h1 :: h2 :: hs0
                val th = impE (points_at hs takes_binder [ve, z1, app sign a1, vy, vr]) (move (fn w => puts (ve, w, vy, vr)) (trans e_c (view (z1, a1))) h)
              in with_points_ 1 th (fn [h3] => (fn th =>
                   let
                     val hs = h3 :: hs
                     val (e_e, rest) = (andE1 th, andE2 th)
                     val (p, q) = split_or rest
                     val stays =
                       let val e_e' = trans e_e (trans (cong (bind z1) (andE2 p)) (sym (view (z1, a1))))
                       in with_terms hs goal [z1, a1, a1] [e_e', e_c, move (absent vy) (sym (view (z1, a1))) (andE1 p), refl a1] end
                     val changes = MKTDSInvariantTerms.put_leaves hs (andE2 (andE2 q)) (fn hs => fn e1 => fn ths =>
                           let val q2 = hd (args (hd ths))
                           in with_terms hs goal [z1, q2, a1] [trans e_e (trans (cong (bind z1) e1) (sym (view (z1, q2)))), e_c, q, hd ths] end)
                   in orE2 rest stays changes end) | _ => raise MKTDS "generalisations_match") end) | _ => raise MKTDS "generalisations_match")
        val either = assume (disj (concl from_e) (concl from_c))
      in all_points [e, c, y, r] (impIs (List.map concl [r_is_term, h, either]) (orE2 either case_e case_c)) end
  end
end;
