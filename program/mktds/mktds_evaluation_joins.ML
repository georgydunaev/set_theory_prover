(* program/mktds/mktds_evaluation_joins.ML: evaluations of a complete extension joined to one, with one more entry. Untrusted: every theorem is a value of
   MKTDSPedestal.thm. Choices: mktds_formula_levels.ML.dev.md. *)
use "mktds/mktds_evaluation_steps.ML";
structure MKTDSEvaluationJoins =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure F = MKTDSArithmeticFormulas
    structure R = MKTDSExtensionTruth
    structure O = MKTDSExtensionOrder
    open MKTDSExtensionArithmetic MKTDSExtensionRules MKTDSExtensionProofs MKTDSExtensionProvability MKTDSExtensionNumerals
         MKTDSExtensionNumeralSums MKTDSExtensionSets MKTDSExtensionAssignments MKTDSEvaluationFormulas MKTDSEvaluationSteps
    val names6 = List.map V ["a", "b", "c", "a'", "b'", "c'"]
    val [va, vb, vc, va', vb', vc'] = List.map Var names6
    val [ha, hb, hc, ha', hb', hc'] = List.map (point_of o Var) names6
    val (n, z) = (V "n", V "z")
    val (vn, vz) = (Var n, Var z)
    val hn = point_of vn
    fun wrong s = raise MKTDS ("evaluation joins: " ^ s)
    val v = A.variable
    val (set1, set2) = ((va, vb, vc), (va', vb', vc'))
    val (points1, points2) = ([ha, hb, hc], [ha', hb', hc'])
  in
    (* ---- the rule that leads to an entry ---- *)
    fun cut_with th f = impE (impI (concl th) (f (assume (concl th)))) th
    (* goal, from |- one of the rules leads to n: use gets the number i of the rule, the points for its variables, |- n = the entry made, and what it needs *)
    fun by_steps goal h use =
      let
        fun cases k one i th = if k = 1 then cut_with th (one i) else
              (case concl th of Node (_, _, [p, q]) => orE2 th (one i (assume p)) (cases (k - 1) one (i + 1) (assume q)) | _ => wrong "by_steps")
        fun one_rule i th = with_points_ (length (#variables (rule_at i))) th (fn hs => fn th =>
              let val ths = parts (length (conjuncts (concl th))) th in use i hs (hd ths, tl ths) end)
        fun one_kind first j th = let val k = length (#3 (List.nth (kinds, j))) in cases k (fn i => one_rule (first j + i)) 0 (opened_fresh th) end
        fun first j = List.foldl (fn ((_, _, rs), k) => length rs + k) 0 (List.take (kinds, j))
      in cases (length kinds) (one_kind first) 0 h end
    (* |- one of the rules leads to n, from |- n = the entry made by rule i, and what it needs *)
    fun step_by i hs (e, facts) set_ =
      let
        val n0 = left_side e
        fun at k 0 1 prove q = prove q
          | at _ 0 _ prove (Node (_, _, [q1, q2])) = orI1 q2 (prove q1)
          | at k j m prove (Node (_, _, [q1, q2])) = orI2 q1 (at k (j - 1) (m - 1) prove q2)
          | at _ _ _ _ _ = wrong "step_by"
        fun kind j i = let val k = length (#3 (List.nth (kinds, j))) in if i < k then (j, i, k) else kind (j + 1) (i - k) end
        val (j, i', k) = kind 0 i
        fun own q = intro_ q hs (fn q => renamed_to q (andIs (e :: facts)))
      in at 0 j (length kinds) (fn p => folded_ p (at 0 i' k own (body_of p))) (step n0 set_) end

    (* ---- larger sets ---- *)
    fun includes old new = all_in z points (imp (entry vz old) (entry vz new))
    fun set_of_points [h1, h2, h3] = (element h1, element h2, element h3) | set_of_points _ = wrong "set_of_points"
    (* |- the same for the larger set, from what a rule needs *)
    fun grown hs more th = case concl th of
        Node ("isEntryIn", _, _ :: u :: _) => impE (allInE more (point hs u)) th
      | Node ("areAllTrueIn", _, [_, y, z', x, e, t, _, _, _]) =>
          let val new = (case concl more of Node (_, _, [_, Node (_, _, [_, Node (_, _, [_, _, a, b, c])])]) => (a, b, c) | _ => wrong "grown")
              val (h1, h2) = (new_point (), new_point ())
              val e' = assume (eq (sum (element h1) (element h2)) t)
              val th = impE (allInE (allInE (opened_fresh th) h1) h2) e'
              val th = grown (h1 :: h2 :: hs) more th
          in folded_ (all_true (y, z', x, e, t) new) (allInI (name_of h1) points (allInI (name_of h2) points (impI (concl e') th))) end
      | _ => th
    val steps_grow =
      let val more = assume (includes set1 set2) val h = assume (step vn set1)
      in all_points (n :: names6) (impIs [concl more, concl h] (by_steps (step vn set2) h (fn i => fn hs => fn (e, facts) =>
           step_by i hs (e, List.map (grown hs more) facts) set2))) end

    (* ---- two evaluations joined, with one more entry n, which a rule makes from entries of both ---- *)
    val triple = List.map V ["p'", "q'", "r'"]
    val new_set = (case List.map Var triple of [p, q, r] => (p, q, r) | _ => wrong "new_set")
    fun alls_ xs p = List.foldr (fn (x, p) => all_in x points p) p xs
    fun joined n0 set1 set2 = somes_ triple (conjs [evaluation new_set, includes set1 new_set, includes set2 new_set, entry n0 new_set])
    val evaluations_join =
      let
        val (h1, h2) = (assume (evaluation set1), assume (evaluation set2))
        val leads = assume (alls_ triple (imps [includes set1 new_set, includes set2 new_set] (step vn new_set)))
        val [q_, u_, t_, y_] = [F.q_, F.u_, F.t_, F.y_]
        val xn = v F.n_
        val env = in_env [(F.a_, ha), (F.b_, hb), (F.c_, hc), (q_, ha'), (u_, hb'), (t_, hc'), (y_, hn)]
        val union_ = sets_by env (F.n_, code_or_ [code_entry xn (v F.a_, v F.b_, v F.c_), code_entry xn (v q_, v u_, v t_), A.equal xn (v y_)])
        val w = sum vn (sum vc vc')
        val hw = point [] w
        fun small part rest = most_intro (part, w) (point [] rest) (ring [] (sum part rest) w)
        val goal = joined vn set1 set2
        val th = cut_members (allInE union_ hw, fn (hp, th) => cut_members (th, fn (hq, all_) =>
          let
            val set3 = (element hp, element hq, w)
            fun entry_in hx (bound, own) =        (* own: |- one of the three; bound: x at most w *)
              folded_ (entry (element hx) set3) (andI2 bound (by [impE (allInE all_ hx) bound, own] (member_of (element hx) (element hp, element hq))))
            fun inclusion (set_, c, rest) =
              let val hz = new_point () val x = element hz val h = assume (entry x set_)
                  val bound = impEs (at_points O.most_most [hz, point [] c, hw]) [andE1 (open_def_with [] h), small c rest]
                  val or_ = disj (entry x set1) (disj (entry x set2) (eq x vn))
              in renamed_to (includes set_ set3) (allInI (name_of hz) points (impI (concl h) (entry_in hz (bound, by [h] or_)))) end
            val (i1, i2) = (inclusion (set1, vc, sum vn vc'), inclusion (set2, vc', sum vn vc))
            val own_step = impEs (allInE (allInE (allInE leads hp) hq) hw) [i1, i2]
            val hx = new_point ()
            val x = element hx
            val hx_in = assume (entry x set3)
            val (bound, member_) = (andE1 (open_def_with [] hx_in), andE2 (open_def_with [] hx_in))
            fun from (h, set_, hs, i) = impEs (at_points steps_grow (hx :: hs @ [hp, hq, hw])) [i, impE (allInE (opened_fresh h) hx) (assume (entry x set_))]
            val whole = step x set3
            val which = impE (iffE1 (impE (allInE all_ hx) bound)) member_
            val th = orE2 which (from (h1, set1, points1, i1)) (orE2 (assume (disj (entry x set2) (eq x vn))) (from (h2, set2, points2, i2))
                       (move (fn w => step w set3) (sym (assume (eq x vn))) own_step))
            val computed = folded_ (evaluation set3) (allInI (name_of hx) points (impI (concl hx_in) th))
            val own = entry_in hn (small vn (sum vc vc'), by [refl vn] (disj (entry vn set1) (disj (entry vn set2) (eq vn vn))))
          in intro_ goal [hp, hq, hw] (fn q => renamed_to q (andIs [computed, i1, i2, own])) end))
      in all_points (n :: names6) (impIs (List.map concl [h1, h2, leads]) th) end
  end
end;
