(* program/mktds/mktds_extension_definable_truth.ML: in a complete extension h truth_definition(n) says of each formula of level n whether it holds.
   Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_partial_truth.ML.dev.md.

   isTruthFor(h, t, l): for each formula c in l, and each assignment s that a number e gives, t holds at the pair of (the number of c) and e exactly if c
   holds at s. *)
use "mktds/mktds_extension_truth_clauses.ML";
use "mktds/mktds_extension_sentences.ML";
structure MKTDSExtensionDefinableTruth =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure F = MKTDSArithmeticFormulas
    structure J = MKTDSJudgements
    structure M = MKTDSArithmeticNumbers
    structure Model = MKTDSArithmeticModel
    structure R = MKTDSExtensionTruth
    structure W = MKTDSTheoryTowers
    open MKTDSExtensionArithmetic MKTDSExtensionRules MKTDSExtensionTrees MKTDSExtensionNumerals MKTDSExtensionNumeralSums MKTDSExtensionSets
         MKTDSExtensionAssignments MKTDSExtensionMatching MKTDSTruthDefinitions MKTDSExtensionTruthClauses
    val (c, e, f, l, m, n, s, t, v, w, y) = (V "c", V "e'", V "f'", V "l", V "m", V "n", V "s'", V "t", V "v", V "w", V "y")
    val [vc, ve, vf, vl, vm, vn, vs, vt, vv, vw, vy] = List.map Var [c, e, f, l, m, n, s, t, v, w, y]
    val [he, hf] = List.map point_of [ve, vf]
    val pair_ = R.point_pair
    val set_of = A.member_set
    val omega = W.omega
    val ht = assume (mem vt R.plain_codes)
    val hg = assume (given_by vs ve)
    val (hs, _) = parts_of_given hg
    fun truth_at t c e = holds_at t (pair_ (tree_point c) e)
  in
    fun agrees t c s e = iff (truth_at t c e) (R.holds c s)
    val () = define_form ("isTruthFor", ["h", "t", "l"], all_in c vl (all s (all e (imps [given_by vs ve, mem ve points] (agrees vt vc vs ve)))))
    fun truth_for t l = sy "isTruthFor" [vh_, t, l]
    fun truth_of h hc hg he = case concl hg of Node (_, _, [_, s, e]) => impEs (allE e (allE s (allInE (opened_fresh h) hc))) [hg, he] | _ => raise MKTDS "truth_of"
    (* |- isTrueFrom(h, t, u) <-> p and |- c holds at s <-> p give: truth_from(t) agrees with c. u: the pair of the number of c, written with those of
       its parts, for which there are the theorems trees_, and e *)
    fun by_condition c trees_ (i, j) =
      let val e_ = point_of_tree_term trees_ c
          val u = pair_ (right_side e_) ve
          val own = allInE (andE2 (impE (allInE truth_is_uniform ht) h_uniform)) (point (he :: List.map tree_point_in trees_) u)
          val th = F.iff_trans (F.iff_trans own i) (iffI (iffE2 j) (iffE1 j))
      in move (fn w => iff (holds_at (truth_from vt) (pair_ w ve)) (R.holds c vs)) (sym e_) th end
    fun value_facts ha = with_points_ 1 (allInE (impEs (alls [vs, ve] terms_have_one_value) [he, hg]) ha)

    val atoms_have_truth =          (* t uniform: truth_from(t) agrees with each equation, and with falsity *)
      let
        val goal = agrees (truth_from vt) vc vs ve
        val hc = assume (mem vc atomic_formulas)
        fun is c' e_ th = move (fn w => agrees (truth_from vt) w vs ve) (sym e_) th
        fun never no = let val p = (case concl no of Node (_, _, [p]) => p | _ => raise MKTDS "never") in iffI (impI p (notE no (assume p))) (impI (bot ()) (raa p (assume (bot ())))) end
        val falsity = by_condition code_bot [] (never (at_points falsity_is_not_true [he]), never (impE (allE vs R.holds_falsity) hs))
        fun equation (ha, hb) =
          let
            val (a, b) = (element ha, element hb)
            val trees_ = List.map (allInE J.terms_are_trees) [ha, hb]
            val (pa, pb) = (tree_point a, tree_point b)
            val i = at_points true_equations (List.map tree_point_in trees_ @ [he])
            val q = #2 (F.sides i)
            val th = value_facts ha (fn hs1 => fn th1 => value_facts hb (fn hs2 => fn th2 =>
              let
                val (h1, h2) = (hd hs1, hd hs2)
                val (m1, m2) = (element h1, element h2)
                val j = impEs (at_with (List.map set_of [ha, hb] @ [R.set_of_assignment hs]) [a, b, vs, m1, m2] R.holds_equation) [andE1 th1, andE1 th2]
                fun values hw = (allInE (andE2 th1) hw, allInE (andE2 th2) hw)
                val out = impI q (with_points_ 1 (assume q) (fn hw => fn th =>
                      let val (i1, i2) = values (hd hw) in trans (sym (impE (iffE1 i1) (andE1 th))) (impE (iffE1 i2) (andE2 th)) end))
                val back = let val e = assume (eq m1 m2) val (i1, i2) = values h1
                      in impI (concl e) (some_member q h1 (andI2 (impE (iffE2 i1) (refl m1)) (impE (iffE2 i2) e))) end
              in by_condition (A.equal a b) trees_ (i, F.iff_trans j (iffI back out)) end))
          in th end
        val th = orE2 (andE2 (A.out_of hc)) (is code_bot (assume (eq vc code_bot)) falsity)
              (members (assume (case concl (A.out_of hc) of Node (_, _, [_, Node (_, _, [_, q])]) => q | _ => raise MKTDS "atoms_have_truth"), fn (ha, th) =>
                 members (th, fn (hb, e_) => is (A.equal (element ha) (element hb)) e_ (equation (ha, hb)))))
      in allInI c atomic_formulas (allIs [s, e] (impIs [concl hg, concl he] th)) end

    val truth_goes_up =             (* if t has truth for l, truth_from(t) has it for the implications and generalisations over l *)
      let
        val hl = assume (sub vl R.plain_codes)
        val h_truth = assume (truth_for vt vl)
        val goal = agrees (truth_from vt) vc vs ve
        val hc = assume (mem vc (formulas_from vl))
        fun is e_ th = move (fn w => agrees (truth_from vt) w vs ve) (sym e_) th
        fun plain_ ha = allInE (open_def hl) ha
        fun tree_ ha = M.code_tree (R.plain_is_code (plain_ ha))
        fun implication (ha, hb) =
          let val (a, b) = (element ha, element hb)
              val trees_ = List.map tree_ [ha, hb]
              val i = at_points true_implications (List.map tree_point_in trees_ @ [he])
              val j = impE (allE vs (allInE (allInE R.holds_implication (R.plain_is_code (plain_ ha))) (R.plain_is_code (plain_ hb)))) hs
          in by_condition (oimp a b) trees_ (F.iff_trans i (R.iff_imp (truth_of h_truth ha hg he, truth_of h_truth hb hg he)), j) end
        fun generalisation (hy, ha) =
          let
            val (y0, a) = (element hy, element ha)
            val hy' = #1 (R.plain_name hy)
            val trees_ = [M.name_tree hy', tree_ ha]
            val hq = tree_point_in (hd trees_)
            val i = at_points true_generalisations (List.map tree_point_in trees_ @ [he])
            val j = impE (allE vs (allInE (allInE R.holds_universal hy) (plain_ ha))) hs
            val (p, q) = (#2 (F.sides i), #2 (F.sides j))
            fun at_update hm hf u_ = truth_of h_truth ha (impEs (alls [vs, ve, element hf] (allInE (allInE updates_match hy') hm)) [hg, u_, he, hf]) hf
            val (m, z) = (fresh (), fresh ())
            val (hm, hz) = (point_of (Var m), point_of (Var z))
            val out = impI p (renamed_to q (allInI m points (cut_members (at_points assignments_have_updates [he, hq, hm], fn (hf, u_) =>
                  impE (iffE1 (at_update hm hf u_)) (impE (allInE (allInE (assume p) hm) hf) u_)))))
            val u_ = assume (updates (Var z, ve, tree_point y0, Var m))
            val back = impI q (renamed_to p (allInI m points (allInI z points (impI (concl u_) (impE (iffE2 (at_update hm hz u_)) (allInE (assume q) hm))))))
          in by_condition (A.forall y0 a) trees_ (F.iff_trans i (iffI out back), j) end
        val th = by_formula goal hc (fn h => impEs (alls [vs, ve] (allInE atoms_have_truth h)) [hg, he], fn (ha, hb, e_) => is e_ (implication (ha, hb)),
              fn (hy, ha, e_) => is e_ (generalisation (hy, ha)))
        val th = close_def_with [c, s, e] (truth_for (truth_from vt) (formulas_from vl)) (allInI c (formulas_from vl) (allIs [s, e] (impIs [concl hg, concl he] th)))
      in allInI t R.plain_codes (allI l (impIs (List.map concl [h_uniform, hl, h_truth]) th)) end

    fun allI_plain th = allInI t R.plain_codes (impI (concl h_uniform) th)
    val truth_is_defined =          (* n in omega: truth_definition(n) is uniform, and has truth for the formulas of level n *)
      let
        fun p n = conj (uniform (truth_definition n)) (truth_for (truth_definition n) (level n))
        fun from (e1, e2) (h1, h2) =
          let val (t', l') = (right_side e1, right_side e2)
          in andI2 (move uniform (sym e1) h1) (move (fn w => truth_for w (level (left_ e2))) (sym e1) (move (truth_for t') (sym e2) h2)) end
        and left_ e = case concl e of Node (_, _, [Node (_, _, [n]), _]) => n | _ => raise MKTDS "truth_is_defined"
        val plain_bot = R.over [] code_bot
        val uniform_bot =
          let val x = V "x" val hx = point_of (Var x) val h_s = assume (R.assignment vs)
              val e_ = unfold [] (holds_at code_bot (Var x))
              fun no hs = impE (allE (R.assignment_name hs) R.holds_falsity) hs
              val (n1, n2) = (no (R.updated h_s (is_set [] F.n_) hx), no (R.updated R.none_for_all (is_set [] F.n_) hx))
              val i = by [n1, n2, e_, fold [] (holds_at code_bot (Var x))] (iff (R.holds code_bot (Model.update vs F.n_ (Var x))) (holds_at code_bot (Var x)))
          in close_def_with [s, x] (uniform code_bot) (allI s (impI (concl h_s) (allInI x points i))) end
        val base =
          let val t0 = truth_from code_bot
              val u0 = andE1 (impE (allInE truth_is_uniform plain_bot) uniform_bot)
              val th = impEs (allInE (allI_plain atoms_have_truth) plain_bot) [uniform_bot]
          in from (truth_begins, levels_begin) (u0, close_def_with [c, s, e] (truth_for t0 atomic_formulas) th) end
        fun step hn h =
          let val n0 = element hn
              val hp = allInE truth_definitions_are_plain hn
              val (h1, h2) = (andE1 h, andE2 h)
              val new = andE1 (impE (allInE truth_is_uniform hp) h1)
              val up = impEs (allE (level n0) (allInE truth_goes_up hp)) [h1, allInE levels_are_plain hn, h2]
          in from (allInE truth_goes_on hn, allInE levels_go_on hn) (new, up) end
      in allInI n omega (W.natural_induction (n, p vn) base step (assume (mem vn omega))) end
  end
end;
