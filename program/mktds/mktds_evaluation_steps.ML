(* program/mktds/mktds_evaluation_steps.ML: what the formulas for evaluations say in a complete extension. Untrusted: every theorem is a value of
   MKTDSPedestal.thm. Choices: mktds_formula_levels.ML.dev.md. *)
use "mktds/mktds_evaluation_formulas.ML";
structure MKTDSEvaluationSteps =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure F = MKTDSArithmeticFormulas
    structure R = MKTDSExtensionTruth
    structure O = MKTDSExtensionOrder
    open MKTDSExtensionArithmetic MKTDSExtensionRules MKTDSExtensionInversion MKTDSExtensionProofs MKTDSExtensionProvability MKTDSExtensionNumerals
         MKTDSExtensionNumeralSums MKTDSExtensionSets MKTDSExtensionAssignments MKTDSEvaluationFormulas
    val names3 = List.map V ["a", "b", "c"]
    val [va, vb, vc] = List.map Var names3
    val [ha, hb, hc] = List.map point_of [va, vb, vc]
    val (n, x, y, z, e, s, t, m, v, w) = (V "n", V "x", V "y", V "z", V "e", V "s", V "t", V "m", V "v", V "w")
    val [vn, vx, vy, vz, ve, vs, vt, vm, vv, vw] = List.map Var [n, x, y, z, e, s, t, m, v, w]
    val hn = point_of vn
    fun wrong s = raise MKTDS ("evaluation steps: " ^ s)
    type set_name = expr * expr * expr                                    (* a, b and the bound c, which name a finite set *)
  in
    (* ---- what the parts of the formulas say ---- *)
    fun at_entry q (a, b, c) = entry (entry_number in_points q) (a, b, c)
    fun begins short x = sy short [vh_, x]
    fun all_true (y, z, x, e, t) (a, b, c) = sy "areAllTrueIn" [vh_, y, z, x, e, t, a, b, c]
    fun evaluation (a, b, c) = sy "isEvaluationIn" [vh_, a, b, c]
    fun evaluated (x, e, s, b) = sy "evaluatedIn" [vh_, x, e, s, b]
    fun all_evaluated (y, z, x, e, t) = sy "areAllEvaluatedIn" [vh_, y, z, x, e, t]
    fun all_split t p = all_in v points (all_in w points (imp (eq (sum vv vw) t) p))                      (* p, for all v and w with the sum t *)
    val split_entry = splitting in_points (vy, vz, vx, ve, vv, vw, one_)
    val () = List.app define_form
      (List.map (fn (_, f, short) => (short, ["h", "x"], somes_ [y, z] (eq vx (symbol f [vy, vz])))) beginnings
       @ [("isPairIn", ["h", "x"], somes_ [y, z] (eq vx (R.point_pair vy vz))),
          ("areAllTrueIn", ["h", "y", "z", "x", "e", "t", "a", "b", "c"], all_split vt (at_entry split_entry (va, vb, vc)))])
    fun fact_in set_ fact = case fact of                              (* what a rule needs, for the entries of a set *)
        Entry q => at_entry q set_
      | Apart (s, t) => neg (eq s t)
      | All_true us => all_true us set_
      | No_some x => neg (begins "beginsWithSome" x) | No_all x => neg (begins "beginsWithAll" x) | No_pair x => neg (begins "isPairIn" x)
    fun rule_says (r : rule) n0 set_ =
      let val xs = List.map V (#variables r) val us = List.map Var xs
      in somes_ xs (conjs (eq n0 (entry_number in_points (#made r in_points us)) :: List.map (fact_in set_) (#needs r in_points us))) end
    fun disjs [p] = p | disjs (p :: ps) = disj p (disjs ps) | disjs [] = wrong "disjs"
    val () = List.app (fn (_, short, rules) => define_form (short, ["h", "n", "a", "b", "c"], disjs
          (List.map (fn r => rule_says r vn (va, vb, vc)) rules))) kinds
    fun kind_step short n (a, b, c) = sy short [vh_, n, a, b, c]
    fun step n set_ = disjs (List.map (fn (_, short, _) => kind_step short n set_) kinds)
    val () = define_form ("isEvaluationIn", ["h", "a", "b", "c"], all_in n points (imp (entry vn (va, vb, vc)) (step vn (va, vb, vc))))
    val () = define_form ("evaluatedIn", ["h", "x", "e", "s", "v"], somes_ names3 (conj (evaluation (va, vb, vc)) (at_entry (vx, ve, vs, vv) (va, vb, vc))))
    val () = define_form ("areAllEvaluatedIn", ["h", "y", "z", "x", "e", "t"], all_split vt (evaluated split_entry))

    (* ---- the readings ---- *)
    (* |- q' <-> q, where q' is q with a bound for each of its quantifiers "for some": u at most a given number. bound: this from the points hs for the
       variables and what is said of them *)
    fun without_bounds q' q bound =
      let
        fun drop hs th = case concl th of
            Node ("ExIn", _, _) => cut_members (th, fn (h, th) => drop (hs @ [h]) (andE2 th))
          | _ => folded_ex hs th
        and folded_ex hs th = intro_ q hs (fn p => renamed_to p th)
        fun add q' [] th _ = renamed_to q' th
          | add (q' as Node (_, [x], [_, p])) (h :: hs) th all_ =
              (case put [] (element h) x p of
                 Node (_, _, [_, rest]) => some_member q' h (andI2 (bound all_ th (element h)) (add rest hs th all_)) | _ => wrong "without_bounds")
          | add _ _ _ _ = wrong "without_bounds"
        fun opened_ hs th = case concl th of
            Node ("ExIn", _, _) => cut_members (th, fn (h, th) => opened_ (hs @ [h]) th)
          | _ => add q' hs th hs
      in iffI (impI q' (drop [] (assume q'))) (impI q (opened_ [] (assume q))) end
    fun most_trans hs h1 h2 = case (concl h1, concl h2) of
        (Node (_, _, [_, s, r]), Node (_, _, [_, _, t])) => impEs (at_points O.most_most (List.map (point hs) [s, r, t])) [h1, h2] | _ => wrong "most_trans"
    fun atom f prove = R.atoms := named_atom f prove :: !R.atoms
    val () = atom "code_is_entry_below" (fn env => fn q' => case q' of
        Node (_, _, [q1 as Node (_, [d], [_, Node (_, _, [_, e1])]), q2 as Node (_, [d'], [_, Node (_, _, [_, e2])])]) =>
          let
            val (t, c) = (case e1 of Node (_, _, [Node (_, _, [_, t, _]), c]) => (t, c) | _ => wrong "entry")
            val (k, a) = (case e2 of Node (_, _, [Node (_, _, [_, k, _]), a]) => (k, a) | _ => wrong "entry")
            val b = case k of Node (_, _, [_, Node (_, _, [_, _, b])]) => b | _ => wrong "entry"
            fun pt hs u = point hs u
            val i1 = without_bounds q1 (ex_in d points e1) (fn hs => fn th => fn u => most_intro (u, c) (pt hs t) (trans (ring hs (sum u t) (sum t u)) th))
            val k' = case k of Node (_, _, [_, k']) => k' | _ => wrong "entry"
            val i2 = without_bounds q2 (ex_in d' points e2) (fn hs => fn th => fn u =>
                       most_intro (u, a) (pt hs (product k' u)) (trans (ring hs (sum u (product k' u)) (product k u)) th))
            val i = F.iff_and (F.iff_trans i1 (with_symbol (at_most t c) (ex_in d points e1)), F.iff_trans i2
                  (with_symbol (member_of t (a, b)) (ex_in d' points e2)))
          in F.iff_trans i (with_symbol (entry t (a, b, c)) (#2 (F.sides i))) end
      | _ => wrong "entry")
    val () = List.app (fn (f, short) => atom f (fn env => fn q' => 
        let val q = (case q' of Node (_, _, [_, Node (_, _, [_, Node (_, _, [_, Node (_, _, [_, Node (_, _, [t, _])])])])]) => begins short t | _ =>
              wrong "beginnings")
            val q0 = body_of q
            val i = without_bounds q' q0 (fn hs => fn e => fn u =>
                      let val (t, w) = (left_side e, right_side e) in move (at_most u) (sym e) (O.most_by [] (u, w)) end)
        in F.iff_trans i (with_symbol q q0) end))
      (("code_begins_pair", "isPairIn") :: List.map (fn (s, _, short) => ("code_begins_" ^ s, short)) beginnings)
    val () = R.atoms := ("code_all_true", fn env : R.environment => fn us =>
      let val c = sy "code_all_true" us
          val e1 = R.definition c
          val e2 = trans e1 (R.definition (definiens e1))
          val th = R.reading env (definiens e2)
          val whole = move (fn w => iff (R.holds w (R.assignment_name (#hs env))) (right_side th)) (sym e2) th
          val us' = List.map (value_at env) (us @ List.map A.variable [F.a_, F.b_, F.c_])
      in F.iff_trans whole (with_symbol (sy "areAllTrueIn" (vh_ :: us')) (right_side th)) end) :: !R.atoms

    (* ---- the rules ---- *)
    val rules = List.concat (List.map #3 kinds)
    fun rule_at i : rule = List.nth (rules, i)
    val short_env = [(F.a_, ha), (F.b_, hb), (F.c_, hc)]
    val short_points = (va, vb, vc)
    fun iff_ors [i] = i | iff_ors (i :: is) = F.iff_or (i, iff_ors is) | iff_ors [] = wrong "iff_ors"
    fun disjuncts 1 q = [q] | disjuncts k q = (case q of Node (_, _, [p, q]) => p :: disjuncts (k - 1) q | _ => wrong "disjuncts")
    val small_n = assume (at_most vn vc)
    (* n at most c: the bounded formula for a kind of rules says that such a rule leads to n *)
    val step_readings = List.map (fn (f, short, rules) =>
      let
        val i = R.reading (in_env ((F.n_, hn) :: short_env)) (definiens (R.definition (sy f [])))
        val k = length rules
        val goal = kind_step short vn short_points
        fun part ((r : rule, q'), q) = without_bounds q' q (fn hs => fn th => fn u =>
          let
            val ths = parts (length (conjuncts (concl th))) th
            val whole = (right_side (hd ths), move (fn w => at_most w vc) (hd ths) small_n)
            fun used th = case concl th of Node ("isEntryIn", _, _ :: m :: _) => [(m, andE1 (open_def_with [] th))] | _ => []
            fun try [] = wrong "a variable of a rule without a bound"
              | try ((m, h) :: more) = ((most_trans hs (O.most_by [] (u, m)) h) handle MKTDS _ => try more)
          in try (whole :: List.concat (List.map used (tl ths))) end)
        val is = List.map part (ListPair.zip (ListPair.zip (rules, disjuncts k (#2 (F.sides i))), disjuncts k (body_of goal)))
        val th = iff_ors is
      in F.iff_trans th (with_symbol goal (#2 (F.sides th))) end) kinds
    val steps_read = iff_ors step_readings
    (* [WHY] The formula is read once, for any assignment s with the values a, b and c for its three variables: to read all rules takes seconds. *)
    val evaluation_reading =
      let
        val s = V "s'" val vs' = Var s
        val hs = assume (R.assignment vs')
        val rows = List.map (fn (x, h) => assume (eq (MKTDSArithmeticModel.row vs' x) (element h))) short_env
        val env = {hs = hs, values = List.map (fn ((x, h), e) => (x, (e, h))) (ListPair.zip (short_env, rows)), depth = 0} : R.environment
        val c = sy "code_evaluation" []
        val e = R.definition c
        val i = R.reading env (definiens e)
        val q' = #2 (F.sides i)
        val goal = evaluation short_points
        val steps_at = all_points [n] (impI (concl small_n) steps_read)
        val hm = new_point ()
        val m' = element hm
        val at_m = impE (at_points steps_at [hm])
        val h = assume (entry m' short_points)
        val j = at_m (andE1 (open_def_with [] h))
        val p = #1 (F.sides j)
        val out = impI q' (folded_ goal (allInI (name_of hm) points (impI (concl h) (impE (iffE1 j)
                    (impE (renamed_to (imp (concl h) p) (impE (allInE (assume q') hm) (andE1 (open_def_with [] h)))) h)))))
        val small = assume (at_most m' vc)
        val back = impI goal (renamed_to q' (allInI (name_of hm) points (impI (concl small) (impI (concl h)
                     (impE (iffE2 j) (impE (allInE (opened_fresh (assume goal)) hm) h))))))
        val th = move (fn w => iff (R.holds w vs') goal) (sym e) (F.iff_trans i (iffI out back))
      in allI s (all_points names3 (impIs (List.map concl (hs :: rows)) th)) end
    val () = R.atoms := ("code_evaluation", fn env : R.environment => fn _ =>
      let val values_ = List.map (R.value_in env o #1) short_env
      in impEs (at_points (allE (R.assignment_name (#hs env)) evaluation_reading) (List.map #2 values_)) (#hs env :: List.map #1 values_) end) :: !R.atoms
  end
end;
