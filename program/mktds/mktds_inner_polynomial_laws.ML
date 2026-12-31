(* program/mktds/mktds_inner_polynomial_laws.ML: the laws of PA at the numbers of polynomials, in a complete extension. Untrusted: every theorem is a value of
   MKTDSPedestal.thm. Choices: mktds_inner_polynomials.ML.dev.md. *)
use "mktds/mktds_inner_polynomials.ML";
structure MKTDSInnerPolynomialLaws =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure C = MKTDSTreeCodes
    structure F = MKTDSArithmeticFormulas
    structure R = MKTDSExtensionTruth
    structure O = MKTDSExtensionOrder
    structure Pr = MKTDSProvability
    open MKTDSExtensionArithmetic MKTDSExtensionTruths MKTDSExtensionRules MKTDSExtensionInversion MKTDSExtensionProofs MKTDSExtensionQuotations
         MKTDSExtensionTrees MKTDSExtensionProvability MKTDSExtensionSubstitution MKTDSExtensionReflection MKTDSExtensionRulesProvable
         MKTDSExtensionNumerals MKTDSExtensionNumeralSums
         MKTDSExtensionSets MKTDSExtensionAssignments MKTDSInnerPolynomials
    val v = A.variable
    val (n_, y_, x_, z_, u_) = (F.n_, F.y_, F.x_, F.z_, F.u_)
    val (v0, v1, v2) = (F.v0, F.v1, F.v2)
    val [xn, xy, xx, xz, xu] = List.map v [n_, y_, x_, z_, u_]
    val env0 = R.environment_of []
    val [n', w', t'] = List.map V ["n'", "w'", "t'"]
    val [vn', vw', vt'] = List.map Var [n', w', t']
    fun wrong s = raise MKTDS ("inner polynomial laws: " ^ s)
  in
    val X = variable_in in_points
    val code_x = variable_in in_terms
    val (plus_, times_) = (plus_in in_points, times_in in_points)
    fun power w = formed (power_in in_points w)
    fun part_of w s = formed (part_in in_points (w, s))             (* the pair (w, s) of a power w and a sum s of terms a * w, a * (w * x), ... *)
    fun code_power w = code_formed (power_in in_terms w)
    fun code_part w s = code_formed (part_in in_terms (w, s))
    fun code_equation s t = Pr.provable (number "pa_eq" [s, t])
    fun equal_ s t = provable_point (p_eq s t)                                                                  (* PA proves s = t *)

    (* ---- the formulas ---- *)
    val name_of_x = C.tree_code (fn u => u) n_
    val _ = C.tree_code (fn u => u) (sy "code_var" [va])
    val xo = v own_
    val () = define_predicate ("code_inner_term", "code_only_x_free", "isInnerTermIn", code_and_
          [code_truth (number "says_tree" [xo]), code_truth (number "says_term" [xo]), A.forall u_ (oimp (code_truth (number "says_tree" [xu]))
             (oimp (code_truth (number "says_different" [xu, name_of_x])) (code_truth (number "says_absent" [xu, xo]))))])
    val () = define_predicate ("code_is_polynomial", "code_polynomial_number", "isPolynomialIn", sy "code_or" [R.exists v0 (code_numeral xo (v v0)),
          some_ [v0, v1, v2] (code_and_ [A.equal xo (plus_in in_terms (v v0, v v1)), code_part code_x (v v0), code_numeral (v v1) (v v2)])])
    (* [WHY] The formula for "PA proves" binds F.v0 itself, so u_ is taken. *)
    val () = define_said ("code_equals_part", "equalsPartIn", ["w'", "t'"], R.exists u_ (sy "code_and" [code_part vw' (v u_), code_equation vt' (v u_)]))
    val () = define_said ("code_equals_polynomial", "equalsPolynomialIn", ["t'"],
          R.exists u_ (sy "code_and" [sy "code_is_polynomial" [v u_], code_equation vt' (v u_)]))
    fun inner t = sy "isInnerTermIn" [vh_, t]
    fun polynomial t = sy "isPolynomialIn" [vh_, t]
    fun equals_part w t = sy "equalsPartIn" [vh_, w, t]
    fun equals_polynomial t = sy "equalsPolynomialIn" [vh_, t]
    fun code_equals_part w t = sy "code_equals_part" [w, t]
    fun code_polynomial t = sy "code_is_polynomial" [t]
    fun code_equals_polynomial t = sy "code_equals_polynomial" [t]

    (* ---- induction and cases ----
       |- for all points n_, ys: the formula c, by induction on n_. prove gets the points for n_ and ys, before (|- k in points, |- k < n_): the claim for k,
       the premises of c and what is to be shown *)
    fun by_induction ys c prove =
      let val whole = code_all_ ys c
      in strong_induction env0 (n_, whole) (fn (hm, below) => let val q = R.says env0 n_ whole hm in renamed_to q (walk (length ys) q (fn hs => fn p =>
           given_premises p (fn gs => fn goal => prove (hm :: hs, fn (hk, less_) => impE (allInE below hk) less_) gs goal))) end) end
    (* ---- the rules that can have made a power or a part ----
       [WHY] As theorems, once: to look at all rules at each use took most of the time. *)
    val [w1, s1, a1, m1] = List.map V ["w1", "s1", "a1", "m1"]
    val [vw1, vs1, va1, vm1] = List.map Var [w1, s1, a1, m1]
    fun by_rule hs goal h use = by_formation goal h (fn r => fn hs' => fn (e, ths) =>
      let val all_ = hs @ hs'
          val (es, facts) = eliminate all_ (List.map name_of hs') (solve all_ e, [], ths)
          val e = hd es
          val u = (case concl e of Node (_, _, [_, u]) => u | _ => wrong "by_rule")
          (* the points for the variables of the rule: w is that of the part *)
      in use (place_of r) (List.tl hs' handle List.Empty => []) (hs', e, facts, u) end handle Clash no => raa goal no)
    fun one_of q (first, second) = case q of Node (_, _, [q1, q2]) =>
          (if first then orI1 q2 (second q1) else orI2 q1 (second q2)) | _ => wrong "one_of"
    val power_cases = all_points [w'] (
      let val h = assume (power vw')
          val goal = disj (eq vw' X) (ex_in w1 points (conj (eq vw' (times_ (vw1, X))) (power vw1)))
      in impI (concl h) (by_rule [point_of vw'] goal h (fn i => fn _ => fn (hs', e, facts, _) =>
           if i = 0 then one_of goal (true, fn _ => e) else one_of goal (false, fn q => intro_ q hs' (fn _ => andIs (e :: facts))))) end)
    val part_cases = all_points [w', n'] (
      let val h = assume (part_of vw' vn')
          val goal = disj (somes_ [a1, m1] (conjs [eq vn' (times_ (va1, vw')), power vw', numeral va1 vm1]))
                (somes_ [s1, a1, m1] (conjs [eq vn' (plus_ (vs1, times_ (va1, vw'))), power vw', part_of (next_in in_points vw') vs1, numeral va1 vm1]))
      in impI (concl h) (by_rule [point_of vw', point_of vn'] goal h (fn i => fn hs => fn (_, e, facts, _) =>
           one_of goal (i = 2, fn q => intro_ q hs (fn _ => andIs (e :: facts))))) end)
    (* goal, from |- h: a power, or a part, that is a variable: use gets the place of the rule, all points, |- x = u for this variable, what the rule needs,
       and the goal with u for x *)
    fun by_cases hs goal h use =
      let
        fun case_ (i, k) th = with_points_ k th (fn hs' => fn th =>
          let val e :: facts = parts (length (conjuncts (concl th))) th
              fun at (Node (_, _, [Var x, u])) = move (fn w => put [] w x goal) (sym e) (use i (hs @ hs') [e] facts (put [] u x goal)) | at _ = wrong "by_cases"
          in at (concl e) end)
        fun two (c1, c2) law us = let val th = impE (at_points law (List.map (point hs) us)) h
          in case concl th of Node (_, _, [p, q]) => orE2 th (case_ c1 (assume p)) (case_ c2 (assume q)) | _ => wrong "by_cases" end
      in case concl h of
          Node (_, _, [_, Node (_, _, [_, _, Node ("point_pair", _, [_, w, s])])]) => two ((2, 2), (3, 3)) part_cases [w, s]
        | Node (_, _, [_, Node (_, _, [_, _, w])]) => two ((0, 0), (1, 1)) power_cases [w]
        | _ => wrong "by_cases" end

    (* ---- the laws of PA at terms that contain the variable x and no other ----
       As in MKTDSExtensionRulesProvable, where no variable occurs in the terms: here the law must not bind x. *)
    val law_names = List.filter (fn y => y <> bound_name) (rule_names @ [seventh_name])
    fun known_ p = valOf (known name_facts p) handle Option => wrong "names"
    type term_ = {point : thm, is_tree : thm, is_term : thm, absent : thm}
    fun term_of hs h : term_ = case concl h of
        Node (_, _, [_, q]) => let val [t1, t2, a] = parts 3 (opened_fresh h) in {point = point hs q, is_tree = t1, is_term = t2, absent = a} end | _ =>
             wrong "term_of"
    fun without x ({point = hq, absent = a, ...} : term_) =
      let val y = name_point x in impEs (allInE a (point [] y)) [true_tree [] name_facts y, known_ (judgement ("says_different", [y, bound_point]))] end
    fun put_term x q u = if u = var_point x then q else case u of
        Node ("point_of_tree", _, _) => u | Node (f, xs, us) => Node (f, xs, List.map (put_term x q) us) | _ => u
    (* |- the law with q for its first variable; before: the terms that are in it already *)
    fun at_term hs (q : term_, before_) th = case concl th of
        Node (_, _, [_, Node (_, _, [_, x, a])]) =>
          let
            val t = element (#point q)
            val e = put_term x t a
            val name = valOf (List.find (fn y => name_point y = x) law_names) handle Option => wrong "at_term"
            val trees_ = #is_tree q :: name_facts @ List.map #is_tree before_
            fun kept (u, no) = use_rule "put_absent" hs (no :: trees_) (puts (u, u, x, t))
            fun variable_ y = let val y = name_point y in
                  if y = x then use_rule "put_variable" hs trees_ (puts (t, var_point x, x, t))
                  else kept (var_point y, use_rule "absent_variable" hs trees_ (absent x (var_point y))) end
            val inside = List.map (fn q => (element (#point q), without name q)) before_
            val facts = List.map variable_ law_names @ List.map kept inside @ List.map #2 inside @ List.map (fn y => without y q) law_names @ trees_
            val s = put_by hs facts (e, a, x, t)
          in impEs (at_points instance_is_provable (List.map (point hs) [x, a, t, e])) [th, known_ (judgement ("says_name", [x])), #is_term q, s] end
      | _ => wrong "at_term"
    (* |- the conclusion of the law at the terms, from |- its premises at them *)
    fun by_law hs law qs ths =
      let fun go _ [] th = th | go before_ (q :: qs) th = go (before_ @ [q]) qs (at_term hs (q, before_) th)
      in detached hs (go [] (List.map (term_of hs) qs) law) ths end

    (* ---- numerals, powers and parts are such terms ---- *)
    fun inner_by hs ths q =
      let
        val hu = new_point ()
        val u = element hu
        val (tu, du) = (assume (tree u), assume (judgement ("says_different", [u, bound_point])))
        val opened_ = List.map (fn h => case concl h of Node ("isInnerTermIn", _, _) => parts 3 (opened_fresh h) | _ => [h]) ths
        val facts = List.concat (List.map (fn [t1, t2, a] => [t1, t2, impEs (allInE a hu) [tu, du]] | ths => ths) opened_)
        val all_ = allInI (name_of hu) points (impIs [concl tu, concl du] (true_absent (hu :: hs) (tu :: du :: facts @ name_facts) u q))
        val p = inner q
      in folded_ p (andIs [true_tree hs (facts @ name_facts) q, true_term hs (facts @ name_facts) q, renamed_to (case body_of p of
           Node (_, _, [_, Node (_, _, [_, a])]) => a | _ => wrong "inner_by") all_]) end
    val x_is_inner = inner_by [] [] X
    fun numeral_is_inner hs k =
      let val {point = hq, is_tree = t1, is_term = t2, absent = a, ...} : quoted = numeral_term hs k
          val q = element hq
          val p = inner q
          val hu = new_point () val u = element hu
          val (tu, du) = (assume (tree u), assume (judgement ("says_different", [u, bound_point])))
          val all_ = allInI (name_of hu) points (impIs [concl tu, concl du] (impE (allInE a hu) tu))
      in folded_ p (andIs [t1, t2, renamed_to (case body_of p of Node (_, _, [_, Node (_, _, [_, a])]) => a | _ => wrong "numeral_is_inner") all_]) end
    val powers_are_inner = by_induction [] (oimp (code_power xn) (sy "code_inner_term" [xn])) (fn (hs, before_) => fn [h] => (fn goal =>
          by_cases hs goal h (fn i => fn hs => fn es => fn facts => fn q => case (i, facts) of
              (0, _) => x_is_inner
            | (1, [p]) => let val e = hd es val w = (case concl p of Node (_, _, [_, Node (_, _, [_, _, w])]) => w | _ => wrong "power")
                              val less_ = move (less w) (sym e) (O.less_by [] (w, next_in in_points w))
                          in inner_by hs [impE (before_ (point hs w, less_)) p, x_is_inner] (next_in in_points w) end
            | _ => wrong "powers_are_inner")) | _ => wrong "powers_are_inner")
    fun power_is_inner hs p = case concl p of Node (_, _, [_, Node (_, _, [_, _, w])]) => impE (allInE powers_are_inner (point hs w)) p | _ =>
         wrong "power_is_inner"
    fun part_sides p = case concl p of Node (_, _, [_, Node (_, _, [_, _, Node (_, _, [_, w, s])])]) => (w, s) | _ => wrong "part_sides"
    val parts_are_inner = by_induction [y_] (oimp (code_part xy xn) (sy "code_and" [sy "code_inner_term" [xn], code_power xy]))
      (fn (hs, before_) => fn [h] => (fn goal =>
          by_cases hs goal h (fn i => fn hs => fn es => fn facts => fn q => case (i, facts, q) of
              (2, [p, k], Node (_, _, [Node (_, _, [_, t]), _])) => andI2 (inner_by hs [power_is_inner hs p, numeral_is_inner hs k] t) p
            | (3, [p, p', k], Node (_, _, [Node (_, _, [_, t]), _])) =>
                let val (w, s) = part_sides p'
                    val less_ = move (less s) (sym (hd es)) (O.less_by [] (s, t))
                    val th = andE1 (impE (allInE (before_ (point hs s, less_)) (point hs w)) p')
                in andI2 (inner_by hs [power_is_inner hs p, numeral_is_inner hs k, th] t) p end
            | _ => wrong "parts_are_inner")) | _ => wrong "parts_are_inner")
    fun part_is_inner hs p = let val (w, s) = part_sides p in impE (at_points parts_are_inner [point hs s, point hs w]) p end
  end
end;
