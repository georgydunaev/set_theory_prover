(* program/mktds/mktds_extension_term_values.ML: the formula "the term with the number s has the value v at the assignment e", in a complete extension.
   Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_partial_truth.ML.dev.md.

   A computation is a finite set of pairs (s, v), in which each pair comes from others by the rule for 0, S, + or *, or is a variable and its value. The
   assignment is the variable assignment_name of the formulas. *)
use "mktds/mktds_extension_assignments.ML";
structure MKTDSExtensionTermValues =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure C = MKTDSTreeCodes
    structure F = MKTDSArithmeticFormulas
    structure P = MKTDSExtensionPoints
    structure R = MKTDSExtensionTruth
    structure O = MKTDSExtensionOrder
    open MKTDSExtensionArithmetic MKTDSExtensionRules MKTDSExtensionInversion MKTDSExtensionProofs MKTDSExtensionProvability MKTDSExtensionNumerals
         MKTDSExtensionNumeralSums MKTDSExtensionSets MKTDSExtensionAssignments
    val v = A.variable
    val [n_, a_, b_, c_] = [F.n_, F.a_, F.b_, F.c_]
    val [xn, xa, xb, xc] = List.map v [n_, a_, b_, c_]
    val pair_ = R.point_pair
    val code_pair = F.pa_pair
    val names6 = List.map V ["a", "b", "c", "a'", "b'", "c'"]
    val [va, vb, vc, va', vb', vc'] = List.map Var names6
    val [ha, hb, hc, ha', hb', hc'] = List.map (point_of o Var) names6
    val (n, s, t, m, k) = (V "n", V "s", V "t", V "m", V "k")
    val [vn, vs, vt, vm, vk] = List.map Var [n, s, t, m, k]
    val [hn, hs_, ht, hm, hk] = List.map point_of [vn, vs, vt, vm, vk]
  in
    val assignment_name = F.t_
    val e = V "e"
    val ve = Var e
    val he = point_of ve
    (* ---- the formulas ---- *)
    fun code_symbol f us = sy ("number_" ^ f) us
    val [y0, y1, y2, y3] = [F.v0, F.v1, F.v2, F.v3]
    val two_rules = [("pa_plus", A.plus, sum), ("pa_times", A.times, product)]
    val short_set = (Var (V "a"), Var (V "b"), Var (V "c"))
    fun entry_ s w = code_entry (code_pair (v s) (v w)) (xa, xb, xc)
    val () = List.app define_term
      [("code_value_rule", [], code_or_ ([A.equal xn (code_pair (code_symbol "pa_zero" []) A.pa_zero),
          some_ [y0, y1] (code_and_ [A.equal xn (code_pair (code_symbol "pa_succ" [v y0]) (A.succ (v y1))), entry_ y0 y1])] @
          List.map (fn (f, code, _) => some_ [y0, y1, y2, y3] (code_and_ [A.equal xn (code_pair (code_symbol f [v y0, v y2]) (code (v y1) (v y3))),
            entry_ y0 y1, entry_ y2 y3])) two_rules @
          [some_ [y0, y1] (sy "code_and" [A.equal xn (code_pair (code_symbol "code_var" [v y0]) (v y1)), code_assigns (v assignment_name) (v y0) (v y1)])])),
       ("code_computation", [], A.forall n_ (oimp (code_entry xn (xa, xb, xc)) (sy "code_value_rule" []))),
       ("code_evaluates", ["s", "t"], some_ [a_, b_, c_] (sy "code_and" [sy "code_computation" [], code_entry (code_pair vs vt) (xa, xb, xc)]))]
    val () = constructors := !constructors @ ["code_value_rule", "code_computation", "code_evaluates"]
    fun code_evaluates s t = sy "code_evaluates" [s, t]
    fun name_atom f names_ symbol = name_reading f [] (symbol, names_) (fn env => List.map (fn (x, _) => element (#2 (R.value_in env x))) names_)
    val () = name_atom "code_value_rule" [(assignment_name, he), (n_, hn), (a_, ha), (b_, hb), (c_, hc)] "isValueStepIn"
    val () = name_atom "code_computation" [(assignment_name, he), (a_, ha), (b_, hb), (c_, hc)] "isComputationIn"
    val () =
      let val i = R.reading (R.environment_of [(assignment_name, he), (n_, hs_), (F.y_, ht)]) (code_evaluates xn (v F.y_))
      in define_form ("evaluatesTo", ["h", "e", "s", "t"], #2 (F.sides i));
         MKTDSExtensionOpenFormulas.atom "code_evaluates" (fn env => fn us => fn th =>
           F.iff_trans th (with_symbol (sy "evaluatesTo" (vh_ :: element (#2 (R.value_in env assignment_name)) :: List.map (value_at env) us)) (#2 (F.sides th)))) end
    fun step n (a, b, c) = sy "isValueStepIn" [vh_, ve, n, a, b, c]
    fun computation (a, b, c) = sy "isComputationIn" [vh_, ve, a, b, c]
    fun evaluates s t = sy "evaluatesTo" [vh_, ve, s, t]

    (* ---- the rules ----
       The entries x, y, ... give the entry made: place is the number of a rule in the formula code_value_rule. needed: the entries that the rule
       needs; other: what else it needs. *)
    type value_rule = {place : int, made : expr list -> expr * expr, needed : expr list -> (expr * expr) list, other : expr list -> expr list}
    fun none_ _ = []
    fun two_ f = fn [s, m] => f (s, m) | _ => raise MKTDS "value_rules"
    fun two_rule (place, (f, _, f')) : value_rule =
      {place = place + 1, made = fn [s, m, t, n] => (symbol f [s, t], f' m n) | _ => raise MKTDS "two_rule", needed = fn [s, m, t, n] => [(s, m), (t, n)] | _ => raise MKTDS "two_rule", other = none_}
    val value_rules : value_rule list =
      [{place = 0, made = fn _ => (symbol "pa_zero" [], zero_), needed = none_, other = none_},
       {place = 1, made = two_ (fn (s, m) => (symbol "pa_succ" [s], next m)), needed = two_ (fn e => [e]), other = none_}]
      @ List.map two_rule (numbered two_rules)
      @ [{place = 4, made = two_ (fn (y, m) => (symbol "code_var" [y], m)), needed = none_, other = two_ (fn (y, m) => [assigns ve y m])}]
    (* goal, from |- a rule leads to n: use i gets the rule, the points for its variables, |- n = the pair made, and the entries needed *)
    fun by_step goal h use =
      let
        fun go i th = case (concl th, i) of
            (Node ("Or", _, [p, q]), _) => orE2 th (case_ i (assume p)) (go (i + 1) (assume q))
          | _ => case_ i th
        and case_ i th =
          let val r : value_rule = List.nth (value_rules, i)
              fun opened_ hs th = case concl th of
                  Node ("ExIn", _, _) => cut_members (th, fn (h, th) => opened_ (hs @ [h]) th)
                | _ => let val us = List.map element hs val k = length (#needed r us) + length (#other r us) val ths = parts (k + 1) th in use r hs (hd ths, tl ths) end
          in cut_with th (fn th => opened_ [] th) end
        and cut_with th f = impE (impI (concl th) (f (assume (concl th)))) th
      in go 0 (opened_fresh h) end
    (* |- the rule r leads to n, from |- n = the pair made, and the entries needed *)
    fun step_by (r : value_rule) hs (e, ths) set_ =
      let val n = left_side e
          val goal = step n set_
          val body = body_of goal
          fun at i q = if i = 0 then (case q of Node ("Or", _, [q1, q2]) => orI1 q2 (inside q1 hs) | _ => inside q hs)
                else (case q of Node (_, _, [q1, q2]) => orI2 q1 (at (i - 1) q2) | _ => raise MKTDS "step_by")
          and inside q [] = renamed_to q (andIs (e :: ths))
            | inside (q as Node (_, [x], [_, p])) (h :: hs) = some_member q h (inside (put [] (element h) x p) hs)
            | inside _ _ = raise MKTDS "step_by"
      in folded_ goal (at (#place r) body) end
    val steps_grow =        (* if the entries of one set are entries of another, a rule that leads to n from the first does so from the second *)
      let
        val (old, new) = ((va, vb, vc), (va', vb', vc'))
        val z = V "z"
        val more = assume (all_in z points (imp (entry (Var z) old) (entry (Var z) new)))
        val h = assume (step vn old)
        fun bigger th = case concl th of Node ("isEntryIn", _, _ :: u :: _) => impE (allInE more (point [] u)) th | _ => th
        val goal = step vn new
      in all_points (e :: n :: names6) (impIs [concl more, concl h] (by_step goal h (fn r => fn hs => fn (e, ths) => step_by r hs (e, List.map bigger ths) new))) end

    (* ---- a computation gets one more entry ---- *)
    val triple = List.map V ["p'", "q'", "r'"]
    val new_set = (case List.map Var triple of [p, q, r] => (p, q, r) | _ => raise MKTDS "new_set")
    fun includes old new = let val z = V "z" in all_in z points (imp (entry (Var z) old) (entry (Var z) new)) end
    fun alls_ xs p = List.foldr (fn (x, p) => all_in x points p) p xs
    val one_more_entry =
      let
        val (set1, set2) = ((va, vb, vc), (va', vb', vc'))
        val (h1, h2) = (assume (computation set1), assume (computation set2))
        val leads = assume (alls_ triple (imps [includes set1 new_set, includes set2 new_set] (step vn new_set)))
        val [q_, u_, t_, y_] = [F.q_, F.u_, F.t_, F.y_]
        val env = in_env [(a_, ha), (b_, hb), (c_, hc), (q_, ha'), (u_, hb'), (t_, hc'), (y_, hn)]
        val union_ = sets_by env (n_, code_or_ [code_entry xn (xa, xb, xc), code_entry xn (v q_, v u_, v t_), A.equal xn (v y_)])
        val w = sum vn (sum vc vc')
        val hw = point [] w
        fun small part rest hx = most_intro (part, w) (point [] rest) (ring [] (sum part rest) w)
        val goal = somes_ triple (conj (computation new_set) (entry vn new_set))
        val th = cut_members (allInE union_ hw, fn (hp, th) => cut_members (th, fn (hq, all_) =>
          let
            val set3 = (element hp, element hq, w)
            fun entry_in hx (bound, own) =        (* own: |- one of the three; bound: |- x at most w *)
              close_def_with [] (entry (element hx) set3) (andI2 bound (by [impE (allInE all_ hx) bound, own] (member_of (element hx) (element hp, element hq))))
            fun inclusion (set_, c, rest) =
              let val z = V "z" val hz = point_of (Var z) val h = assume (entry (Var z) set_)
                  val bound = impEs (at_points O.most_most [hz, point [] c, hw]) [andE1 (open_def_with [] h), small c rest hz]
                  val or_ = disj (entry (Var z) set1) (disj (entry (Var z) set2) (eq (Var z) vn))
              in allInI z points (impI (concl h) (entry_in hz (bound, by [h] or_))) end
            val (i1, i2) = (inclusion (set1, vc, sum vn vc'), inclusion (set2, vc', sum vn vc))
            val own_step = impEs (allInE (allInE (allInE leads hp) hq) hw) [i1, i2]
            val hx = new_point ()
            val x = element hx
            val hx_in = assume (entry x set3)
            val (bound, member_) = (andE1 (open_def_with [] hx_in), andE2 (open_def_with [] hx_in))
            fun from (h, set_, (a, b, c), i) = impEs (at_points steps_grow [he, hx, a, b, c, hp, hq, hw])
                  [i, impE (allInE (opened_fresh h) hx) (assume (entry x set_))]
            val whole = step x set3
            val th = by [impE (allInE all_ hx) bound, member_, impI (entry x set1) (from (h1, set1, (ha, hb, hc), i1)), impI (entry x set2) (from (h2, set2, (ha', hb', hc'), i2)),
                         impI (eq x vn) (move (fn w => step w set3) (sym (assume (eq x vn))) own_step)] whole
            val computed = folded_ (computation set3) (allInI (name_of hx) points (impI (concl hx_in) th))
            val own = entry_in hn (small vn (sum vc vc') hn, by [refl vn] (disj (entry vn set1) (disj (entry vn set2) (eq vn vn))))
            fun into q [] = andI2 computed own
              | into (q as Node (_, [x], [_, p])) (h :: hs) = some_member q h (into (put [] (element h) x p) hs)
              | into _ _ = raise MKTDS "one_more_entry"
          in into goal [hp, hq, hw] end))
      in all_points (e :: n :: names6) (impIs (List.map concl [h1, h2, leads]) th) end

    (* ---- the rules for values ---- *)
    fun with_computation h use =         (* use gets |- a, b, c in points, |- the computation and |- the entry *)
      cut_members (opened_fresh h, fn (ha, th) => cut_members (th, fn (hb, th) => cut_members (th, fn (hc, th) => use (ha, hb, hc) (andE1 th, andE2 th))))
    fun value_intro (s, t) hs (c, e) =
      let val p = evaluates s t
          fun into q [] = andI2 c e
            | into (q as Node (_, [x], [_, p])) (h :: hs) = some_member q h (into (put [] (element h) x p) hs)
            | into _ _ = raise MKTDS "value_intro"
      in folded_ p (into (body_of p) hs) end
    fun leaves_of (r : value_rule) = List.take (leaves, case #place r of 0 => 0 | 1 => 2 | 4 => 2 | _ => 4)
    fun as_set [h1, h2, h3] = (element h1, element h2, element h3) | as_set _ = raise MKTDS "as_set"
    val h_one = point [] one_
    val no_entries =
      let val set_ = (one_, one_, zero_)
          val hx = new_point () val h = assume (entry (element hx) set_)
          val both = open_def_with [] h
          val at_0 = move (fn w => member_of w (one_, one_)) (impE (iffE1 (at_points MKTDSExtensionOrder.most_zero [hx])) (andE1 both)) (andE2 both)
          val th = raa (step (element hx) set_) (notE zero_is_out at_0)
      in folded_ (computation set_) (allInI (name_of hx) points (impI (concl h) th)) end
    val values_by_rules = List.map (fn r : value_rule =>
      let
        val vs = leaves_of r
        val us = List.map Var vs
        val hs = List.map point_of us
        val (s, t) = #made r us
        val n0 = pair_ s t
        val given_ = List.map (fn (s, t) => assume (evaluates s t)) (#needed r us)
        val others = List.map assume (#other r us)
        fun build (set1, c1, e1) (set2, c2, e2) =       (* e1, e2: |- the entry needed, if any *)
          let
            val hs' = List.map point_of (List.map Var triple)
            val i1 = assume (includes (as_set set1) new_set) val i2 = assume (includes (as_set set2) new_set)
            fun up (i, e) = case concl e of Node (_, _, _ :: u :: _) => impE (allInE i (point hs u)) e | _ => raise MKTDS "values_by_rules"
            val own = step_by r hs (refl n0, List.map (fn e => up (i1, e)) e1 @ List.map (fn e => up (i2, e)) e2 @ others) new_set
            val leads = List.foldr (fn (x, th) => allInI x points th) (impIs [concl i1, concl i2] own) triple
            val th = impEs (at_points one_more_entry (he :: point hs n0 :: set1 @ set2)) [c1, c2, leads]
          in cut_members (th, fn (h1, th) => cut_members (th, fn (h2, th) => cut_members (th, fn (h3, th) => value_intro (s, t) [h1, h2, h3] (andE1 th, andE2 th)))) end
        val none = ([h_one, h_one, zero_point], no_entries, [])
        val th = case given_ of
            [] => build none none
          | [h] => with_computation h (fn (a, b, c) => fn (c1, e1) => build ([a, b, c], c1, [e1]) none)
          | [h, h'] => with_computation h (fn (a, b, c) => fn (c1, e1) => with_computation h' (fn (a', b', c') => fn (c2, e2) => build ([a, b, c], c1, [e1]) ([a', b', c'], c2, [e2])))
          | _ => raise MKTDS "values_by_rules"
      in all_points (e :: vs) (impIs (List.map concl (given_ @ others)) th) end) value_rules
    val [zero_has_value, next_has_value, sum_has_value, product_has_value, variable_has_value] = values_by_rules
    (* goal, from |- s has the value t: use gets the rule, the points for its variables, |- (s, t) = the pair made, and |- the values needed *)
    fun by_value goal h use = with_computation h (fn (a, b, c) => fn (computed, e) =>
      let val n = (case concl e of Node (_, _, _ :: n :: _) => n | _ => raise MKTDS "by_value")
          val th = impE (allInE (opened_fresh computed) (point [] n)) e
          fun value_ e = case concl e of Node (_, _, _ :: Node (_, _, [_, s, t]) :: _) => value_intro (s, t) [a, b, c] (computed, e) | _ => raise MKTDS "by_value"
          fun value_or_other th = case concl th of Node ("isEntryIn", _, _) => value_ th | _ => th
      in by_step goal th (fn r => fn hs => fn (e, ths) => use r hs (e, List.map value_or_other ths)) end)
    (* for the term of each rule: from its value the values of its parts *)
    val values_of_parts = List.map (fn r : value_rule =>
      let
        val vs = leaves_of r
        val us = List.map Var vs
        val (s, t') = #made r us
        val h = assume (evaluates s vt)
        fun is_value_at us x = if #place r = 4 then x = List.last us else List.exists (fn (_, m) => m = x) (#needed r us)
        val is_value = is_value_at us o Var
        val (xs, ms) = (List.filter (not o is_value) vs, List.filter is_value vs)
        val goal = somes_ ms (conjs (eq vt t' :: List.map (fn (s, m) => evaluates s m) (#needed r us) @ #other r us))
        val hs = ht :: List.map (point_of o Var) xs
        val th = by_value goal h (fn r' : value_rule => fn hs' => fn (e, ths) =>
          let
            val made_ = #made r' (List.map element hs')
            val both = impE (at_points pair_is_injective (List.map (point (hs @ hs')) [s, vt, #1 made_, #2 made_])) e
            val ws = List.mapPartial (fn h => case element h of Var x => SOME x | _ => NONE) hs'
            val hs_all = hs @ hs'
          in let val (_, facts) = eliminate hs_all ws (solve hs_all (andE1 both), [], andE2 both :: ths)
                 fun into (q as Node ("ExIn", [x], [_, p])) (h :: hs) = some_member q h (into (put [] (element h) x p) hs)
                   | into q _ = by facts q
             in into goal (List.filter (is_value_at (List.map element hs') o element) hs') end
             handle Clash no => raa goal no end)
      in all_points (e :: xs @ [t]) (impI (concl h) th) end) value_rules
    val [value_of_zero, value_of_next, value_of_sum, value_of_product, value_of_variable] = values_of_parts
  end
end;
