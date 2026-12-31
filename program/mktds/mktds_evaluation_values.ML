(* program/mktds/mktds_evaluation_values.ML: in a complete extension an entry is in some evaluation exactly if a rule makes it from such entries. Untrusted:
   every theorem is a value of MKTDSPedestal.thm. Choices: mktds_formula_levels.ML.dev.md. *)
use "mktds/mktds_evaluation_joins.ML";
structure MKTDSEvaluationValues =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure F = MKTDSArithmeticFormulas
    structure P = MKTDSExtensionPoints
    structure R = MKTDSExtensionTruth
    open MKTDSExtensionArithmetic MKTDSExtensionRules MKTDSExtensionProofs MKTDSExtensionProvability MKTDSExtensionNumerals
         MKTDSExtensionNumeralSums MKTDSExtensionSets MKTDSExtensionAssignments MKTDSEvaluationFormulas MKTDSEvaluationSteps MKTDSEvaluationJoins
    val names6 = List.map V ["a", "b", "c", "a'", "b'", "c'"]
    val [va, vb, vc, va', vb', vc'] = List.map Var names6
    val (n, m, v, w) = (V "n", V "m", V "v", V "w")
    val [vn, vm, vv, vw] = List.map Var [n, m, v, w]
    val names5 = List.map V ["y'", "z'", "x'", "e'", "t'"]          (* [WHY] others are bound in the theorems of MKTDSExtensionTruth *)
    val [vy, vz, vx, ve, vt] = List.map Var names5
    fun wrong s = raise MKTDS ("evaluation values: " ^ s)
    val (set1, set2) = ((va, vb, vc), (va', vb', vc'))
    val [hs1, hs2] = List.map (List.map (point_of o Var)) [List.take (names6, 3), List.drop (names6, 3)]
    val pair_ = R.point_pair
  in
    fun with_evaluation h use =           (* use gets the points a, b, c, |- they name an evaluation, and |- the entry *)
      with_points_ 3 (opened_fresh h) (fn hs => fn th => use hs (andE1 th, andE2 th))
    fun evaluated_intro q hs (c, e) = folded_ (evaluated q) (intro_ (body_of (evaluated q)) hs (fn q => renamed_to q (andI2 c e)))
    val h_one = point [] one_
    val nothing = [h_one, h_one, zero_point]
    fun not_in_nothing hx h =            (* Bot from |- x is an entry of the empty set *)
      let val both = open_def_with [] h
      in notE zero_is_out (move (fn w => member_of w (one_, one_)) (impE (iffE1 (at_points MKTDSExtensionOrder.most_zero [hx])) (andE1 both)) (andE2 both)) end
    val no_entries =
      let val set_ = set_of_points nothing
          val hx = new_point () val h = assume (entry (element hx) set_)
      in folded_ (evaluation set_) (allInI (name_of hx) points (impI (concl h) (raa (step (element hx) set_) (not_in_nothing hx h)))) end
    fun with_join th use = with_points_ 3 th (fn hs => fn th => use hs (parts 4 th))
    val entry_is_added =                 (* two evaluations, n in the second: some evaluation has all entries of the first, all of the second, and n *)
      let val (c1, c2, e) = (assume (evaluation set1), assume (evaluation set2), assume (entry vn set2))
          val hn = point_of vn
          val hs3 = List.map (fn s => point_of (Var (V s))) ["p'", "q'", "r'"]
          val new = set_of_points hs3
          val (i1, i2) = (assume (includes set1 new), assume (includes set2 new))
          val own = impEs (at_points steps_grow (hn :: hs2 @ hs3)) [i2, impE (allInE (opened_fresh c2) hn) e]
          val leads = List.foldr (fn (h, th) => allInI (name_of h) points th) (impIs [concl i1, concl i2] own) hs3
      in all_points (n :: names6) (impIs (List.map concl [c1, c2, e]) (impEs (at_points evaluations_join (hn :: hs1 @ hs2)) [c1, c2, leads])) end

    (* ---- one evaluation for all splittings of t ----
       [WHY] t can be nonstandard, so the evaluations are joined by an induction inside the extension: up to k, for the splittings v + w = t with v < k. *)
    val all_have_one_evaluation =
      let
        val hs as [hy, hz, hx, he, ht] = List.map (point_of o Var) names5
        fun split v w = splitting in_points (vy, vz, vx, ve, v, w, one_)
        val given_ = assume (all_evaluated (vy, vz, vx, ve, vt))
        fun entries k set_ = all_in v points (all_in w points (imps [eq (sum vv vw) vt, less vv k] (at_entry (split vv vw) set_)))
        val names3 = List.map V ["p'", "q'", "r'"]
        val new = set_of_points (List.map (point_of o Var) names3)
        fun claim k = somes_ names3 (conj (evaluation new) (entries k new))
        val ys = [F.v0, F.v1, F.v2, F.v3, F.v4]
        val xs = List.map A.variable ys
        val [cy, cz, cx, ce, ct] = xs
        val (y_, w_, n_) = (F.y_, F.w_, F.n_)
        val [xy, xw, xn] = List.map A.variable [y_, w_, n_]
        val code_claim = some_ [F.a_, F.b_, F.c_] (sy "code_and" [sy "code_evaluation" [], A.forall y_ (A.forall w_ (oimp (A.equal (A.plus xy xw) ct)
              (oimp (code_less xy xn) (code_entry_below (entry_number in_pa (splitting in_pa (cy, cz, cx, ce, xy, xw, one_of in_pa)))))))])
        val env = in_env (ListPair.zip (ys, hs))
        fun shut k hs3 c prove =        (* prove gets the points v and w, |- v + w = t and |- v < k: |- the entry is in the set *)
          let val (hv, hw) = (new_point (), new_point ())
              val (v', w') = (element hv, element hw)
              val (e1, e2) = (assume (eq (sum v' w') vt), assume (less v' k))
              val th = allInI (name_of hv) points (allInI (name_of hw) points (impIs [concl e1, concl e2] (prove (hv, hw) (e1, e2))))
          in intro_ (claim k) hs3 (fn q => renamed_to q (andI2 c th)) end
        val base = shut zero_ nothing no_entries (fn (hv, hw) => fn (_, e2) =>
              raa (at_entry (split (element hv) (element hw)) (set_of_points nothing)) (with_most e2 (fn (hj, e) =>
                absurd (bot ()) [hv, hj] [(one_, e)] (sum (element hv) (element hj)))))
        fun step_ (hm, ih) =
          let
            val m' = element hm
            fun at_ all_ (hv, hw) es = impEs (allInE (allInE all_ hv) hw) es
            (* v < S(m): v = m, or v < m *)
            fun by_v (hv, e2) at_m older =
              let val v' = element hv
              in two_cases (eq v' m') at_m (fn no => older (by [impE (iffE1 (at_points less_next [hv, hm])) e2, no] (less v' m'))) end
            fun with_m h = with_most h (fn (hj, e) =>            (* m + j = t *)
              let val j = element hj
                  val new_ = impE (allInE (allInE (opened_fresh given_) hm) hj) e
              in with_points_ 3 ih (fn hs1 => fn th1 => with_evaluation new_ (fn hs2 => fn (c2, e2) =>
                   let val n0 = entry_number in_points (split m' j)
                       val pts = hm :: hj :: hs
                   in with_join (impEs (at_points entry_is_added (point pts n0 :: hs1 @ hs2)) [andE1 th1, c2, e2]) (fn hs3 => fn ths =>
                        let val [c3, i1, _, e3] = ths val set3 = set_of_points hs3
                        in shut (next m') hs3 c3 (fn (hv, hw) => fn (e1, less_) =>
                             let val (v', w') = (element hv, element hw)
                             in by_v (hv, less_)
                                  (fn same => let val same_w = combine (hv :: hw :: hj :: pts) [(one_, e1), (one_, sym e), (one_, sym same)] (w', j)
                                              in move (fn w => at_entry (split w w') set3) (sym same)
                                                    (move (fn w => at_entry (split m' w) set3) (sym same_w) e3) end)
                                  (fn l => impE (allInE i1 (point (hv :: hw :: hs) (entry_number in_points (split v' w'))))
                                        (at_ (andE2 th1) (hv, hw) [e1, l])) end) end) end)) end)
            fun without h = with_points_ 3 ih (fn hs1 => fn th1 => shut (next m') hs1 (andE1 th1) (fn (hv, hw) => fn (e1, less_) =>
              by_v (hv, less_)
                (fn same => raa (at_entry (split (element hv) (element hw)) (set_of_points hs1)) (with_most h (fn (hj, e) =>
                   absurd (bot ()) (hv :: hw :: hj :: hm :: hs) [(one_, e), (one_, e1), (one_, sym same)] (sum (element hw) (element hj)))))
                (fn l => at_ (andE2 th1) (hv, hw) [e1, l])))
          in by_order (hm, ht) with_m without end
        fun at hk th = renamed_to (R.says env n_ code_claim hk) th
        val th = R.induction env (n_, code_claim) (at zero_point base) (fn (hm, ih) => at (point [hm] (next (element hm)))
              (step_ (hm, renamed_to (claim (element hm)) ih)))
        val last = renamed_to (claim (next vt)) (allInE th (point [] (next vt)))
        val goal = somes_ names3 (conj (evaluation new) (all_true (vy, vz, vx, ve, vt) new))
        val th = with_points_ 3 last (fn hs3 => fn th =>
          let val (hv, hw) = (new_point (), new_point ())
              val (v', w') = (element hv, element hw)
              val e1 = assume (eq (sum v' w') vt)
              val l = most_intro (next v', next vt) hw (combine (hv :: hw :: hs) [(one_, e1)] (sum (next v') w', next vt))
              val own = impEs (allInE (allInE (andE2 th) hv) hw) [e1, l]
              val all_ = folded_ (all_true (vy, vz, vx, ve, vt) (set_of_points hs3))
                    (allInI (name_of hv) points (allInI (name_of hw) points (impI (concl e1) own)))
          in intro_ goal hs3 (fn q => renamed_to q (andI2 (andE1 th) all_)) end)
      in all_points names5 (impI (concl given_) th) end

    (* ---- the rules for entries of evaluations ---- *)
    fun fact_shown fact = case fact of Entry q => evaluated q | All_true us => all_evaluated us | _ => fact_in set1 fact
    fun rule_vars i = List.map V (#variables (rule_at i))
    (* for the rule i: |- all its variables. what it needs --> the entry made is in some evaluation *)
    val made_by_rules = List.map (fn (r : rule, i) =>
      let
        val vs = rule_vars i val us = List.map Var vs
        val hs = List.map point_of us
        val q = #made r in_points us
        val n0 = entry_number in_points q
        val facts = #needs r in_points us
        val given_ = List.map (assume o fact_shown) facts
        (* each fact with its own evaluation, if it needs one: use gets the lists of |- evaluation and |- the fact there *)
        fun collect [] use = use []
          | collect ((fact, h) :: more) use = (case fact of
                Entry _ => with_evaluation h (fn hs => fn (c, e) => collect more (fn rest => use (SOME (hs, c, e) :: rest)))
              | All_true (y, z, x, e, t) => with_points_ 3 (impE (at_points all_have_one_evaluation (List.map (point hs) [y, z, x, e, t])) h) (fn hs => fn th =>
                    collect more (fn rest => use (SOME (hs, andE1 th, andE2 th) :: rest)))
              | _ => collect more (fn rest => use (NONE :: rest)))
        val th = collect (ListPair.zip (facts, given_)) (fn found =>
          let
            val sets = List.mapPartial (fn f => f) found
            val none = (nothing, no_entries, no_entries)
            val (s1, s2) = (case sets of [] => (none, none) | [s] => (s, none) | [s, s'] => (s, s') | _ => wrong "made_by_rules")
            fun set_of (hs, _, _) = set_of_points hs
            val hs3 = List.map (fn s => point_of (Var (V s))) ["p'", "q'", "r'"]
            val new = set_of_points hs3
            val (i1, i2) = (assume (includes (set_of s1) new), assume (includes (set_of s2) new))
            fun up [] _ _ = [] 
              | up ((NONE, h) :: more) j l = h :: up more j l
              | up ((SOME (hs', _, e), _) :: more) j l = grown (hs' @ hs) (hd l) e :: up more j (tl l)
            val own = step_by i hs (refl n0, up (ListPair.zip (found, given_)) 0 [i1, i2]) new
            val leads = List.foldr (fn (h, th) => allInI (name_of h) points th) (impIs [concl i1, concl i2] own) hs3
            val th = impEs (at_points evaluations_join (point hs n0 :: #1 s1 @ #1 s2)) [#2 s1, #2 s2, leads]
          in with_join th (fn hs => fn ths => evaluated_intro q hs (hd ths, List.last ths)) end)
      in all_points vs (impIs (List.map concl given_) th) end) (ListPair.zip (rules, List.tabulate (length rules, fn i => i)))
    (* goal, from |- the entry (x, e, s, v) is in some evaluation: use gets the number of a rule, the points for its variables, |- the number of the entry =
       that of the entry made, and what the rule needs, for some evaluations *)
    fun by_evaluated goal h use = with_evaluation h (fn hs3 => fn (c, e) =>
      let
        val n0 = (case concl e of Node (_, _, _ :: n0 :: _) => n0 | _ => wrong "by_evaluated")
        val th = impE (allInE (opened_fresh c) (point [] n0)) e
        fun entry_shown th = (case concl th of
            Node ("isEntryIn", _, [_, Node (_, _, [_, Node (_, _, [_, x, e]), Node (_, _, [_, s, b])]), _, _, _]) => evaluated_intro (x, e, s, b) hs3 (c, th)
          | _ => wrong "entry_shown")
        fun shown_ th = case concl th of
            Node ("isEntryIn", _, _) => entry_shown th
          | Node ("areAllTrueIn", _, _ :: us) =>
              let val (y, z, x, e, t) = (case us of y :: z :: x :: e :: t :: _ => (y, z, x, e, t) | _ => wrong "by_evaluated")
                  val (hv, hw) = (new_point (), new_point ())
                  val e1 = assume (eq (sum (element hv) (element hw)) t)
              in folded_ (all_evaluated (y, z, x, e, t)) (allInI (name_of hv) points (allInI (name_of hw) points (impI (concl e1)
                   (entry_shown (impE (allInE (allInE (opened_fresh th) hv) hw) e1))))) end
          | _ => th
      in by_steps goal th (fn i => fn hs => fn (e, facts) => use i hs (e, List.map shown_ facts)) end)
  end
end;
