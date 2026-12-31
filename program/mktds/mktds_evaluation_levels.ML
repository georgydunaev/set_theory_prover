(* program/mktds/mktds_evaluation_levels.ML: in a complete extension a formula of the level Sigma_n is true exactly if the moves for which the evaluations
   give it the value 1 are a win; the same for Pi_n. Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_formula_levels.ML.dev.md. *)
use "mktds/mktds_evaluation_bounded.ML";
use "mktds/mktds_prefix_truth.ML";
structure MKTDSEvaluationLevels =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure F = MKTDSArithmeticFormulas
    structure L = MKTDSFormulaLevels
    structure M = MKTDSArithmeticNumbers
    structure Model = MKTDSArithmeticModel
    structure P = MKTDSExtensionPoints
    structure Pr = MKTDSProvability
    structure PT = MKTDSPrefixTruth
    structure R = MKTDSExtensionTruth
    structure O = MKTDSExtensionOrder
    structure W = MKTDSTheoryTowers
    open MKTDSExtensionArithmetic MKTDSExtensionRules MKTDSExtensionInversion MKTDSExtensionProofs MKTDSExtensionTrees MKTDSExtensionNumerals
         MKTDSExtensionNumeralSums MKTDSExtensionSets MKTDSExtensionAssignments MKTDSExtensionMatching MKTDSEvaluationFormulas MKTDSEvaluationSteps
         MKTDSEvaluationJoins MKTDSEvaluationValues MKTDSEvaluationConditions MKTDSEvaluationTruth MKTDSEvaluationBounded
    val zero = MKTDSProofCodes.zero                                       (* [WHY] MKTDSExtensionNumeralSums has another *)
    val (c, d, e, l, m, n, s, t, x, y) = (V "c'", V "d'", V "e'", V "l'", V "m'", V "n'", V "s'", V "t'", V "x'", V "y'")
    val [vc, vd, ve, vl, vm, vn, vs, vt, vx, vy] = List.map Var [c, d, e, l, m, n, s, t, x, y]
    val [he, hl, hm, hx] = List.map point_of [ve, vl, vm, vx]
    val (trees, set_of, omega, update) = (M.trees, A.member_set, W.omega, Model.update)
    fun wrong s = raise MKTDS ("evaluation levels: " ^ s)
    val pair_ = R.point_pair
    fun moved p e th = move p (sym e) th
  in
    (* ---- a tree whose number is a pair ---- *)
    val pairs_of_trees =                  (* all t in trees. for all points a and b: if the number of t is (a, b), then t is a pair of trees with the
                                             numbers a and b *)
      let
        val [a, b, t1, t2] = List.map V ["a'", "b'", "t_1", "t_2"]
        val [va, vb, v1, v2] = List.map Var [a, b, t1, t2]
        fun parts_ t = ex_in t1 trees (ex_in t2 trees (conjs [eq t (pair v1 v2), eq va (tree_point v1), eq vb (tree_point v2)]))
        fun claim t = all_in a points (all_in b points (imp (eq (tree_point t) (pair_ va vb)) (parts_ t)))
        val hs = List.map point_of [va, vb]
        fun case_ hts t use =
          let val h = assume (eq (tree_point t) (pair_ va vb))
              val e = trans (sym (point_of_tree_term hts t)) h
          in all_points [a, b] (impI (concl h) (use e)) end
        fun constant t = case_ [] t (fn e => (ignore (solve hs e); wrong "constant") handle Clash no => raa (parts_ t) no)
        fun both (h1, h2) = case_ [h1, h2] (pair (element h1) (element h2)) (fn e =>
              let val (u1, u2) = (element h1, element h2)
                  val es = impE (at_points pair_is_injective (tree_point_in h1 :: tree_point_in h2 :: hs)) e
                  val body = conjs [eq (pair u1 u2) (pair v1 v2), eq va (tree_point v1), eq vb (tree_point v2)]
                  val th = andIs [refl (pair u1 u2), sym (andE1 es), sym (andE2 es)]
              in exInI t1 (ex_in t2 trees body) h1 (exInI t2 (put [] u1 t1 body) h2 th) end)
      in E.induction ("isTreeClosed", trees, t, claim)
           [(0, fn _ => M.tree [] zero, fn _ => constant zero), (0, fn _ => M.tree [] M.sign_one, fn _ => constant M.sign_one),
            (2, fn hs => M.tree hs (pair (element (hd hs)) (element (List.last hs))),
             fn [(h1, _), (h2, _)] => both (h1, h2) | _ => wrong "pairs_of_trees")] end
    (* goal, from |- t in trees and |- the number of t = u, where u is the number that pattern has if its variables have certain points: use gets for these
       variables |- a tree, and |- t = pattern with these trees *)
    fun as_pattern pattern ht e use =
      let
        fun split ht e use =          (* use gets the trees t1, t2, |- t = (t1, t2) and |- their numbers are the parts of the pair *)
          let val (a, b) = (case right_side e of Node ("point_pair", _, [_, a, b]) => (a, b) | _ => wrong "split")
              val pts = List.map (point [] o Var) (free_variables (pair a b))
              val th = impE (allInE (allInE (allInE pairs_of_trees ht) (point [] a)) (point [] b)) e
          in cut_members (th, fn (h1, th) => cut_members (th, fn (h2, th) =>
               let val es = parts 3 th in use (h1, h2) (hd es) (sym (List.nth (es, 1)), sym (List.nth (es, 2))) end)) end
        and free_variables u = case u of Var x => [x] | Node (_, _, us) => List.concat (List.map free_variables us)
        fun constant ht e t = same_tree (ht, M.tree [] t) (trans e (sym (point_of_tree_term [] t)))
        fun viewed e = trans e (O.view (right_side e))
        fun go pattern ht e found use = case pattern of
            Var x => use ((x, ht) :: found) (refl (element ht))
          | Node ("empty_class", _, _) => use found (constant ht e zero)
          | Node ("singleton", _, [Node ("empty_class", _, _)]) => use found (constant ht e M.sign_one)
          | Node ("singleton", _, [Node ("singleton", _, [p])]) =>
              go (pair p p) ht e found (fn found => fn th => use found (trans th
                    (M.doubled (case right_side th of Node (_, _, [u, _]) => u | _ => wrong "doubled"))))
          | Node ("pair", _, [p, q]) => split ht (viewed e) (fn (h1, h2) => fn th => fn (e1, e2) =>
              go p h1 e1 found (fn found => fn th1 => go q h2 e2 found (fn found => fn th2 =>
                use found (trans th (trans (cong (fn w => pair w (element h2)) th1) (cong (pair (right_side th1)) th2))))))
          | Node (f, [], _) =>
              let val def = unfold (body_variables pattern) pattern
              in go (definiens def) ht e found (fn found => fn th =>
                   let val u = List.foldl (fn ((x, h), u) => put [] (element h) x u) pattern found
                   in use found (trans th (sym (unfold (body_variables u) u))) end) end
          | _ => wrong "as_pattern"
      in go pattern ht e [] use end
    (* |- all c in trees. if c is not of the form, then its number has not this form *)
    fun form_is_kept (short, form, name) =
      let val hc = assume (mem vc trees)
          val no = assume (neg (sy name [vc]))
          val p = begins short (tree_point vc)
          val [y0, d0] = List.map V ["y_0", "d_0"]
          val th = with_points_ 2 (opened_fresh (assume p)) (fn _ => fn e => as_pattern (form (Var y0) (Var d0)) hc e (fn found => fn th =>
                let fun tree_ x = #2 (valOf (List.find (fn (y, _) => y = x) found))
                    val hs = List.map (set_of o tree_) [y0, d0]
                in notE no (L.of_form (sy name [vc], form) (hd hs, List.last hs) handle MKTDS _ => moved (fn w => sy name [w]) th
                     (L.of_form (sy name [right_side th], form) (hd hs, List.last hs))) end))
      in allInI c trees (impI (concl no) (notI p th)) end
    val some_form_is_kept = form_is_kept ("beginsWithSome", R.exists, "isSomeFormula")
    val all_form_is_kept = form_is_kept ("beginsWithAll", A.forall, "isAllFormula")

    (* ---- the moves for which a formula has the value 1 ----
       winning_moves(h, x, e): these lists of moves, for the number x of the formula and the list e. *)
    val () = define_term ("winning_moves", ["h", "x'", "e'"], class l (conj (mem vl points) (evaluated (vx, ve, vl, one_))))
    fun winning x e = sy "winning_moves" [vh_, x, e]
    fun rest_after q m x = PT.after_move q m x
    val included_in_points = Model.included_in PT.points_are_a_set
    val winning_is_set =
      let val u = winning vx ve
      in all_points [x, e] (included_in_points (close_def_with [y] (sub u points) (allInI y u (andE1 (A.out_of (assume (mem vy u))))))) end
    (* |- l is in the class <-> what is said of l; hl: |- l in points *)
    fun is_winning hl (x, e) =
      let val l = element hl val u = mem l (winning x e) val q = evaluated (x, e, l, one_)
      in iffI (impI u (andE2 (A.out_of (assume u)))) (impI q (A.into_class (l, winning x e) (set_of hl) (fn goal => by [hl, assume q] goal))) end
    fun is_after hl hq hm x =
      let val (l, q, m) = (element hl, element hq, element hm)
          val u = mem l (rest_after q m x) val p = mem (pair_ (pair_ q m) l) x
      in iffI (impI u (andE2 (A.out_of (assume u)))) (impI p (A.into_class (l, rest_after q m x) (set_of hl) (fn goal => by [hl, assume p] goal))) end
    fun after_winning hl hq hm (x, e) =          (* l is in the rest after the move (q, m) <-> the value is 1 at the move and then l *)
      F.iff_trans (is_after hl hq hm (winning x e)) (is_winning (point [hl, hq, hm] (pair_ (pair_ (element hq) (element hm)) (element hl))) (x, e))
    fun same_points s t prove =                  (* s = t, for two classes of points; prove gets |- l in points: |- l in s <-> l in t *)
      same_class s t (fn h => impE (iffE1 (prove (andE1 (A.out_of h)))) h)
                     (fn h => impE (iffE2 (prove (case t of Node ("points", _, _) => h | _ => andE1 (A.out_of h)))) h)

    (* ---- no moves and all moves ---- *)
    val hn = assume (mem vn omega)
    val h_one = point [] one_
    val nothing_wins =         (* n in omega: the empty set is no win, and the set of all points is one *)
      let
        val all_ = points
        fun p n = conjs [neg (mem zero (PT.some_wins n)), neg (mem zero (PT.all_wins n)), mem all_ (PT.some_wins n), mem all_ (PT.all_wins n)]
        val (s0, s1) = (is_set [] zero, PT.points_are_a_set)
        fun never h = MKTDSTruthClasses.not_in_empty h
        val (b0, b1) = (allSetE PT.wins_begin s0, allSetE PT.wins_begin s1)
        val no = notI (mem zero_ zero) (never (assume (mem zero_ zero)))
        val base = by [b0, b1, no, zero_point] (p zero)
        fun after_nothing hq hm = same_class (rest_after (element hq) (element hm) zero) zero
              (fn h => raa (mem (element h) zero) (never (andE2 (A.out_of h))))
                    (fn h => raa (mem (element h) (rest_after (element hq) (element hm) zero)) (never h))
        fun after_all hq hm = same_points (rest_after (element hq) (element hm) all_) all_ (fn hl =>
              by [is_after hl hq hm all_, hl, point [hl, hq, hm] (pair_ (pair_ (element hq) (element hm)) (element hl))]
                (iff (mem (element hl) (rest_after (element hq) (element hm) all_)) (mem (element hl) all_)))
        fun step hn ih =
          let
            val n0 = element hn
            val [i1, i2, i3, i4] = parts 4 ih
            val (w0, w1) = (allSetE (allInE PT.wins_go_on hn) s0, allSetE (allInE PT.wins_go_on hn) s1)
            fun not_some th no = let val (p, q) = F.sides th in notI p (with_points_ 1 (impE (iffE1 th) (assume p)) (fn hs => fn th => no (hd hs) th)) end
            fun not_all th no = let val (p, q) = F.sides th in notI p (no zero_point (allInE (impE (iffE1 th) (assume p)) zero_point)) end
            fun lost hq i hm th = notE i (move (fn w => mem w (case concl th of Node (_, _, [_, w]) => w | _ => wrong "lost")) (after_nothing hq hm) th)
            fun won hq i hm = move (fn w => mem w (case concl i of Node (_, _, [_, w]) => w | _ => wrong "won")) (sym (after_all hq hm)) i
            val hm = new_point ()
            val some_ = (case #2 (F.sides (andE1 w1)) of q => some_member q zero_point (won zero_point i4 zero_point))
            val every = renamed_to (#2 (F.sides (andE2 w1))) (allInI (name_of hm) points (won h_one i3 hm))
          in andIs [not_some (andE1 w0) (lost zero_point i2), not_all (andE2 w0) (lost h_one i1), impE (iffE2 (andE1 w1)) some_, impE (iffE2 (andE2 w1))
                every] end
      in allInI n omega (W.natural_induction (n, p vn) base step (assume (mem vn omega))) end

    (* ---- the theorem ---- *)
    val hg = assume (gives ve vs)
    val hs = assignment_given hg
    fun wins_if_true c wins = all_in e points (all s (imp (gives ve vs) (iff (mem (winning (tree_point c) ve) wins) (R.holds c vs))))
    fun closed_claim th = allInI e points (allI s (impI (concl hg) th))
    fun use_claim h (he, hg) = case concl hg of Node (_, _, [_, _, s]) => impE (allE s (allInE h he)) hg | _ => wrong "use_claim"
    val levels_are_won =         (* n in omega: for each c in Sigma_n, or Pi_n, its winning moves are a win <-> c is true *)
      let
        fun p n = conj (all_in c (L.sigma n) (wins_if_true vc (PT.some_wins n))) (all_in c (L.pi n) (wins_if_true vc (PT.all_wins n)))
        fun set_at x = at_points winning_is_set [x, he]
        fun plain_of hn c_in own = R.plain_is_code (allInE (open_def (own (allInE L.levels_are_plain hn))) c_in)
        val base =
          let
            val hc = assume (mem vc L.bounded)
            val x = tree_point_in (bounded_tree hc)
            val i = andE1 (decided_use (allInE bounded_formulas_have_values hc) (he, hg))
            val b = allSetE PT.wins_begin (set_at x)
            fun one own = allInI c L.bounded (closed_claim (F.iff_trans (own b) (F.iff_trans (is_winning zero_point (tree_point vc, ve)) i)))
          in andI2 (moved (fn w => all_in c w (wins_if_true vc (PT.some_wins zero))) L.sigma_begins (one andE1))
                   (moved (fn w => all_in c w (wins_if_true vc (PT.all_wins zero))) L.pi_begins (one andE2)) end
        fun step hn ih =
          let
            val n0 = element hn
            val n1 = Model.next n0
            val [lose_some, lose_all, won_some, won_all] = parts 4 (allInE nothing_wins hn)
            fun member_of_wins x own = own (allSetE (allInE PT.wins_go_on hn) (set_at x))
            (* the winning moves of c after a move for the other kind of quantifiers are those of c *)
            fun core (other, own, hq, passed, kept_, is_plain) hc no =
              let
                val c0 = element hc
                val ht = M.code_tree (plain_of hn hc is_plain)
                val x = tree_point_in ht
                val no_form = impE (allInE kept_ ht) no
                fun same hm = same_points (rest_after (element hq) (element hm) (winning (tree_point c0) ve)) (winning (tree_point c0) ve) (fn hl =>
                      by [after_winning hl hq hm (tree_point c0, ve), is_winning hl (tree_point c0, ve), impE (at_points passed [x, he, hm, hl]) no_form]
                        (iff (mem (element hl) (rest_after (element hq) (element hm) (winning (tree_point c0) ve)))
                              (mem (element hl) (winning (tree_point c0) ve))))
                val i = member_of_wins x own
                val (a, q) = F.sides i
                val old = use_claim (allInE (other ih) hc) (he, hg)
                val b = #1 (F.sides old)
                val wins = (case b of Node (_, _, [_, w]) => w | _ => wrong "core")
                fun into hm = move (fn w => mem w wins) (sym (same hm)) (assume b)
                fun out hm th = move (fn w => mem w wins) (same hm) th
                val j = (case q of
                    Node ("ExIn", _, _) => iffI (impI q (with_points_ 1 (assume q) (fn hs => fn th => out (hd hs) th)))
                          (impI b (some_member q zero_point (into zero_point)))
                  | _ => let val hm = new_point ()
                         in iffI (impI q (out zero_point (allInE (assume q) zero_point))) (impI b (renamed_to q (allInI (name_of hm) points (into hm)))) end)
              in closed_claim (F.iff_trans i (F.iff_trans j old)) end
            (* the winning moves of "for some y, d" (or "for all y, d") after the move (v, m) are those of d after the move m, at the longer list *)
            fun one_more (own, hq, taken_, make) hy hd_ is_plain =
              let
                val (y0, d0) = (element hy, element hd_)
                val ny = plain_in_names hy
                val code_d = plain_of (W.next_natural hn) hd_ is_plain
                val trees_ = [M.name_tree ny, M.code_tree code_d]
                val [py, pd] = List.map tree_point_in trees_
                val c0 = make y0 d0
                val e_ = point_of_tree_term trees_ c0
                val u = right_side e_
                val hu = point [py, pd] u
                fun same (hv, hm) =
                  let val e1 = list (tree_point y0, element hv) ve
                      val (s, t) = (rest_after (element hq) (pair_ (element hv) (element hm)) (winning u ve), rest_after (element hq) (element hm)
                            (winning (tree_point d0) e1))
                      val h_vm = point [hv, hm] (pair_ (element hv) (element hm))
                  in same_points s t (fn hl => by [after_winning hl hq h_vm (u, ve), after_winning hl hq hm (tree_point d0, e1),
                       at_points taken_ [py, pd, he, hv, hm, hl]] (iff (mem (element hl) s) (mem (element hl) t))) end
                fun part hv =          (* the claim for d, when y has the value of hv; and |- the wins at this list <-> what is said of the moves m *)
                  let val e1 = point [hv, py, he] (list (tree_point y0, element hv) ve)
                      val g1 = longer (ny, hv, he) hg
                  in (e1, g1, own (allSetE (allInE PT.wins_go_on hn) (at_points winning_is_set [pd, e1]))) end
              in {y = hy, d = hd_, c = c0, number = e_, number_point = hu, parts = (py, pd), same = same, part = part, code = code_d} end
            fun finish {number = e_, c = c0, ...} wins i = closed_claim (moved (fn w => iff (mem (winning w ve) wins) (R.holds c0 vs)) e_ i)
            fun plain_code h own = allInE (open_def (own (allInE L.levels_are_plain (W.next_natural hn)))) h
            fun for_some hy hd_ dc =
              let
                val r = one_more (andE1, zero_point, some_is_taken, R.exists) hy hd_ andE1
                val hu = #number_point r
                val i = member_of_wins hu andE1
                val (a, q) = F.sides i
                val j = impE (allE vs (allInE (allInE PT.holds_existential hy) (plain_code hd_ andE1))) hs
                val p = right_side j
                val (py, pd) = #parts r
                val w = PT.all_wins n0
                val out = impI q (with_points_ 1 (assume q) (fn hms => fn th =>
                  let val hm = hd hms
                  in two_cases (is_pair (element hm))
                       (fn yes => with_points_ 2 (opened_fresh yes) (fn hs2 => fn e2 =>
                          let val (hv, hm') = (hd hs2, List.last hs2)
                              val (e1, g1, k) = #part r hv
                              val th = move (fn u => mem (rest_after zero_ u (winning (element hu) ve)) w) e2 th
                              val th = move (fn u => mem u w) (#same r (hv, hm')) th
                              val win = impE (iffE2 k) (some_member (right_side k) hm' th)
                          in some_member p hv (impE (iffE1 (use_claim dc (e1, g1))) win) end))
                       (fn no => raa p (notE lose_all
                          let val s = rest_after zero_ (element hm) (winning (element hu) ve)
                              val e0 = same_class s zero (fn h => raa (mem (element h) zero)
                                    let val hl = andE1 (A.out_of h)
                                    in notE no (impE (at_points some_needs_a_pair [py, pd, he, hm, hl])
                                          (impE (iffE1 (after_winning hl zero_point hm (element hu, ve))) h)) end)
                                    (fn h => raa (mem (element h) s) (MKTDSTruthClasses.not_in_empty h))
                          in move (fn u => mem u w) e0 th end)) end))
                val back = impI p (with_points_ 1 (assume p) (fn hvs => fn th =>
                  let val hv = hd hvs val (e1, g1, k) = #part r hv
                      val win = impE (iffE1 k) (impE (iffE2 (use_claim dc (e1, g1))) th)
                  in with_points_ 1 win (fn hms => fn th => some_member q (point [hv, hd hms] (pair_ (element hv) (element (hd hms))))
                       (move (fn u => mem u w) (sym (#same r (hv, hd hms))) th)) end))
              in finish r (PT.some_wins n1) (F.iff_trans i (F.iff_trans (iffI out back) (iffI (iffE2 j) (iffE1 j)))) end
            fun for_all hy hd_ dc =
              let
                val r = one_more (andE2, h_one, all_is_taken, A.forall) hy hd_ andE2
                val hu = #number_point r
                val i = member_of_wins hu andE2
                val (a, q) = F.sides i
                val j = impE (allE vs (allInE (allInE R.holds_universal hy) (plain_code hd_ andE2))) hs
                val p = right_side j
                val (py, pd) = #parts r
                val w = PT.some_wins n0
                val out = impI q (let val hv = new_point () val hm = new_point () val (e1, g1, k) = #part r hv
                      val th = allInE (assume q) (point [hv, hm] (pair_ (element hv) (element hm)))
                      val win = impE (iffE2 k) (renamed_to (right_side k) (allInI (name_of hm) points (move (fn u => mem u w) (#same r (hv, hm)) th)))
                  in renamed_to p (allInI (name_of hv) points (impE (iffE1 (use_claim dc (e1, g1))) win)) end)
                val back = impI p (let val hm = new_point () val s = rest_after one_ (element hm) (winning (element hu) ve)
                  in renamed_to q (allInI (name_of hm) points (two_cases (is_pair (element hm))
                       (fn yes => with_points_ 2 (opened_fresh yes) (fn hs2 => fn e2 =>
                          let val (hv, hm') = (hd hs2, List.last hs2)
                              val (e1, g1, k) = #part r hv
                              val win = impE (iffE1 k) (impE (iffE2 (use_claim dc (e1, g1))) (allInE (assume p) hv))
                              val th = move (fn u => mem u w) (sym (#same r (hv, hm'))) (allInE win hm')
                          in move (fn u => mem (rest_after one_ u (winning (element hu) ve)) w) (sym e2) th end))
                       (fn no => move (fn u => mem u w) (sym (same_points s points (fn hl =>
                          by [after_winning hl h_one hm (element hu, ve), hl, impE (at_points all_needs_no_pair [py, pd, he, hm, hl]) no]
                            (iff (mem (element hl) s) (mem (element hl) points))))) won_some))) end)
              in finish r (PT.all_wins n1) (F.iff_trans i (F.iff_trans (iffI out back) (iffI (iffE2 j) (iffE1 j)))) end
            val at_some = L.sigma_induction hn (fn c => wins_if_true c (PT.some_wins n1))
                  (core (andE2, andE1, zero_point, some_is_passed, some_form_is_kept, andE2)) for_some
            val at_all = L.pi_induction hn (fn c => wins_if_true c (PT.all_wins n1)) (core (andE1, andE2, h_one, all_is_passed, all_form_is_kept, andE1))
                  for_all
            fun rebound l th = allInI c l (allInE th (assume (mem vc l)))
          in andI2 (rebound (L.sigma n1) at_some) (rebound (L.pi n1) at_all) end
      in allInI n omega (W.natural_induction (n, p vn) base step (assume (mem vn omega))) end
  end
end;
