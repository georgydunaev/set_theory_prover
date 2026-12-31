(* program/mktds/mktds_invariant_values.ML: in a complete extension, the values of any number that has values, not only of terms, do not depend on absent
   variables, and a term put for a variable counts as its value. Untrusted: every theorem is a value of MKTDSPedestal.thm.
   Choices: mktds_invariant_statements.ML.dev.md.

   [WHY] MKTDSInvariantTerms has these theorems for terms, by induction along the rules for terms. An axiom of PA may hold an equation between numbers
   that are no terms, such as S of a variable whose name is no name. Such a number has values too. So the induction here is on the number. *)
use "mktds/mktds_extension_arithmetic.ML";
use "mktds/mktds_extension_assignments.ML";
use "mktds/mktds_extension_inversion.ML";
use "mktds/mktds_extension_order.ML";
use "mktds/mktds_extension_proofs.ML";
use "mktds/mktds_extension_provability.ML";
use "mktds/mktds_extension_rules.ML";
use "mktds/mktds_extension_sets.ML";
use "mktds/mktds_extension_substitution.ML";
use "mktds/mktds_extension_term_values.ML";
use "mktds/mktds_extension_truth.ML";
use "mktds/mktds_extension_truths.ML";
use "mktds/mktds_invariant_assignments.ML";
use "mktds/mktds_invariant_terms.ML";
use "mktds/mktds_invariant_shapes.ML";
structure MKTDSInvariantValues =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure F = MKTDSArithmeticFormulas
    structure O = MKTDSExtensionOrder
    structure R = MKTDSExtensionTruth
    structure TV = MKTDSExtensionTermValues
    open MKTDSExtensionArithmetic MKTDSExtensionTruths MKTDSExtensionRules MKTDSExtensionInversion MKTDSExtensionProofs MKTDSExtensionProvability
         MKTDSExtensionSets MKTDSExtensionAssignments MKTDSExtensionSubstitution MKTDSInvariantAssignments MKTDSInvariantTerms MKTDSInvariantShapes
    (* [WHY] e: MKTDSExtensionTermValues.by_value takes a computation at this assignment *)
    val names_ as [e, f, y, v, s, t, r, z] = List.map V ["e", "f'", "y'", "v'", "s'", "t'", "r'", "y2"]
    val [ve, vf, vy, vv, vs, vt, vr, vz] = List.map Var names_
    val [he, hf, hy, hv, hs, ht, hr, hz] = List.map (point_of o Var) names_
    val [xs, xt, xv, xy, xr, xe, xf] = List.map A.variable [F.x_, F.y_, F.v5, F.v2, F.z_, F.v0, F.v1]
    fun var y = symbol "code_var" [y]
    (* the rules for S, + and *: the number of the rule of MKTDSExtensionTermValues, and what MKTDSInvariantTerms has for the symbol *)
    fun symbol_of place : symbol_of_terms = List.nth (symbols_of_terms, place - 1)
    fun terms_of n hs = List.map (fn i => List.nth (hs, 2 * i)) (List.tabulate (n, fn i => i))          (* the points a1, a2 of [a1, m1, a2, m2] *)
    (* goal, from |- s has the value v at e, where s and v are points: use gets the number of the rule, the points a1, m1, ..., |- s = the term made of
       a1, ..., |- v = its value, and |- the parts have the values m1, ... *)
    fun by_rule_of_value hs_ goal h use =
      let val (s, v) = (case concl h of Node (_, _, [_, _, s, v]) => (s, v) | _ => raise MKTDS "by_rule_of_value")
      in TV.by_value goal h (fn r => fn hs => fn (e_, ths) =>
           let val (s0, v0) = #made r (List.map element hs)
               val both = impE (at_points pair_is_injective (List.map (point (hs @ hs_)) [s, v, s0, v0])) e_
           in use (#place r, hs, andE1 both, andE2 both, ths) end) end
    fun value_by place f_ hs ths = impEs (at_points (List.nth (TV.values_by_rules, place)) (f_ :: hs)) ths
    fun part_is_less hs s0 e_s a = move (less a) (sym e_s) (O.less_by [] (a, s0))
    (* the induction: |- all s. says s, for the formula c with the variable x_; the given names have the values hs *)
    fun split_or th = case concl th of Node ("Or", _, [p, q]) => (assume p, assume q) | _ => raise MKTDS "split_or"
    fun by_size env (c, says) prove =
      let val th = strong_induction env (F.x_, c) (fn (hm, below) =>
            renamed_to (R.says env F.x_ c hm) (prove hm (fn (ha, less_) => renamed_to (says (element ha)) (impE (allInE below ha) less_))))
      in all_points [s] (renamed_to (says vs) (allInE th hs)) end
    val h_agree = assume (agree_outside (ve, vf, vy))
  in
    val absent_name_differs =             (* y is absent from the variable z: z is not y *)
      let val h = assume (absent vy (var vz)) val e_ = assume (eq vz vy)
          val no = by_rules [hy, hz] (neg (eq vy vz)) h (fn {premises, ...} =>
                impE (at_points different_are_apart [hy, hz]) (valOf (known (List.map #2 premises) (judgement ("says_different", [vy, vz])))))
      in all_points [y, z] (impI (concl h) (notI (concl e_) (notE no (sym e_)))) end
    val env = in_env [(F.v0, he), (F.v1, hf), (F.v2, hy)]
    (* ---- absent variables ----
       e and f agree outside y, and y is absent from s, or e and f give the same to y too *)
    fun does_not_matter (e, f, y) s = disj (same_assignment (e, f)) (absent y s)
    val values_agree =
      let
        val same = same_assignment (ve, vf)
        fun says u = imp (does_not_matter (ve, vf, vy) u) (all_in v points (imp (evaluates ve u vv) (evaluates vf u vv)))
        val c = oimp (sy "code_or" [code_same_assignment (xe, xf), code_truth (number "says_absent" [xy, xs])])
                  (A.forall F.v5 (oimp (code_value_at (xe, xs, xv)) (code_value_at (xf, xs, xv))))
        val th = by_size env (c, says) (fn hm => fn ih =>
          let
            val m = element hm
            val hd_ = assume (does_not_matter (ve, vf, vy) m)
            val h = assume (evaluates ve m vv)
            val goal = evaluates vf m vv
            val base = [he, hf, hy, hm, hv]
            val th = by_rule_of_value base goal h (fn (place, hs, e_s, e_v, ths) =>
              let
                val s0 = right_side e_s
                val hs_all = hs @ base
                val at_s0 = move (does_not_matter (ve, vf, vy)) e_s hd_
                val (same_, absent_) = (assume same, assume (absent vy s0))
                val value_ =
                  if place = 0 then value_by 0 hf [] []
                  else if place = 4 then
                    let val [hq, hw] = hs
                        val moved = orE2 at_s0
                              (impE (iffE1 (impE (at_points same_assignment_at [he, hf, hq, hw]) same_)) (hd ths))
                              (impE (iffE1 (impEs (at_points agree_outside_at [he, hf, hy, hq, hw]) [h_agree, impE (at_points absent_name_differs [hy, hq]) absent_])) (hd ths))
                    in value_by 4 hf hs [moved] end
                  else
                    let val d = symbol_of place
                        val n = #n d
                        val args = terms_of n hs
                        fun part (i, ((ha, hw), h)) =
                          let val a = element ha
                              val same_part = orE2 at_s0 (orI1 (absent vy a) same_)
                                    (orI2 same (List.nth (parts n (impE (at_points (#absent d) (hy :: args)) absent_), i - 1)))
                          in impE (allInE (impE (ih (ha, part_is_less hs_all s0 e_s a)) same_part) hw) h end
                        val ws = List.map (fn i => List.nth (hs, 2 * i + 1)) (List.tabulate (n, fn i => i))
                    in value_by place hf hs (List.map part (numbered (ListPair.zip (ListPair.zip (args, ws), ths)))) end
              in move (fn w => evaluates vf w vv) (sym e_s) (move (evaluates vf s0) (sym e_v) value_) end)
          in impI (concl hd_) (allInI v points (impI (concl h) th)) end)
        val h = assume (does_not_matter (ve, vf, vy) vs)
      in all_points [e, f, y, s, v] (impIs [concl h_agree, concl h] (allInE (impE (at_points th [hs]) h) hv)) end

    (* ---- a term r put for the variable y ----
       t is s with r for y. to_formula: e is for t and f for s; else e is for s and f for t. The assignment for s gives to y the values of r at the
       other one. *)
    val env' = in_env [(F.v0, he), (F.v1, hf), (F.v2, hy), (F.z_, hr)]
    val r_is_term = assume (is_term vr)
    fun gives_values_of (e, r) (f, y) = all_in v points (iff (evaluates e r vv) (assigns f y vv))
    fun put_one_way to_formula =
      let
        val gives_ = assume (if to_formula then gives_values_of (ve, vr) (vf, vy) else gives_values_of (vf, vr) (ve, vy))
        fun put_ (u, w) = if to_formula then puts (u, w, vy, vr) else puts (w, u, vy, vr)        (* u: the part with the value at e *)
        fun code_put (u, w) = code_truth (number "says_substitution" (if to_formula then [u, w, xy, xr] else [w, u, xy, xr]))
        fun says u = all_in t points (imp (put_ (u, vt)) (all_in v points (imp (evaluates ve u vv) (evaluates vf vt vv))))
        val c = A.forall F.y_ (oimp (code_put (xs, xt)) (A.forall F.v5 (oimp (code_value_at (xe, xs, xv)) (code_value_at (xf, xt, xv)))))
        val th = by_size env' (c, says) (fn hm => fn ih =>
          let
            val m = element hm
            val h_put = assume (put_ (m, vt))
            val h = assume (evaluates ve m vv)
            val goal = evaluates vf vt vv
            val base = [he, hf, hy, hr, ht, hm, hv]
            val th = by_rule_of_value base goal h (fn (place, hs, e_s, e_v, ths) =>
              let
                val s0 = right_side e_s
                val hs_all = hs @ base
                val put0 = move (fn w => put_ (w, vt)) e_s h_put
                fun is_value e_t th = move (fn w => evaluates vf w vv) (sym e_t) (move (evaluates vf (right_side e_t)) (sym e_v) th)
                (* s is the variable, and t is r *)
                fun for_variable hs own =
                  let val th = move (fn w => evaluates ve w vv) (sym (andE2 own)) (move (fn w => evaluates ve w vv) e_s h)
                  in move (fn w => evaluates vf w vv) (sym (andE1 own))
                       (impE (iffE2 (at_points variable_values [hf, hy, hv])) (impE (iffE1 (allInE gives_ hv)) th)) end
                fun with_parts hs' e_t puts_ =      (* |- t = the term with other parts, and the substitutions for the parts *)
                  let val d = symbol_of place
                      val n = #n d
                      val args = terms_of n hs
                      val ws = List.map (fn i => List.nth (hs, 2 * i + 1)) (List.tabulate (n, fn i => i))
                      val others = (case right_side e_t of Node (_, _, _ :: us) => List.map (point (hs' @ hs_all)) us | _ => raise MKTDS "put_one_way")
                      val given_ = ListPair.zip (ListPair.zip (args, others), ListPair.zip (ws, ListPair.zip (puts_, ths)))
                      val sames = List.map (fn ((ha, hb), (hw, (p, h))) =>
                            impE (allInE (impE (allInE (ih (ha, part_is_less hs_all s0 e_s (element ha))) hb) p) hw) h) given_
                  in is_value e_t (value_by place hf (List.concat (ListPair.map (fn (h, h') => [h, h']) (others, ws))) sames) end
                fun leaf_variable () =
                  let
                    val [hq, hw] = hs
                    val q = element hq
                    val value_ = hd ths                                                     (* e gives v to q *)
                    fun kept absent_ e_t = is_value e_t (value_by 4 hf hs [impE (iffE1 (impEs (at_points agree_outside_at [he, hf, hy, hq, hw])
                          [h_agree, impE (at_points absent_name_differs [hy, hq]) absent_])) value_])
                    val th = if to_formula then impE (at_points gives_variable [hq, ht, hy, hr]) put0 else impE (at_points put_in_variable [ht, hq, hy, hr]) put0
                    val (p, q_) = split_or th
                    val own =
                      if to_formula then for_variable hs p
                      else let val th = move (assigns ve vy) (sym e_v) (move (fn u => assigns ve u (element hw)) (andE1 p) value_)
                           in move (fn w => evaluates vf w vv) (sym (andE2 p)) (impE (iffE2 (allInE gives_ hv)) th) end
                  in orE2 th own (kept (andE1 q_) (andE2 q_)) end
              in if place = 4 then leaf_variable ()
                 else let fun use hs' e_t puts_ = if place = 0 then is_value e_t (value_by 0 hf [] []) else with_parts hs' e_t puts_
                      in if to_formula then given_leaves goal for_variable hs_all put0 use else put_leaves hs_all put0 use end end)
          in allInI t points (impI (concl h_put) (allInI v points (impI (concl h) th))) end)
        val h_put = assume (put_ (vs, vt))
      in all_points [e, f, y, r, s, t, v] (impIs (List.map concl [r_is_term, h_agree, gives_, h_put]) (allInE (impE (allInE (allInE th hs) ht) h_put) hv)) end
    val put_values =                      (* t is s with r for y: the values of t at e are those of s at f *)
      let
        val h_gives = assume (gives_values_of (ve, vr) (vf, vy))
        val h_put = assume (puts (vt, vs, vy, vr))
        val out = impEs (at_points (put_one_way true) [he, hf, hy, hr, ht, hs, hv]) [r_is_term, h_agree, h_gives, h_put]
        val back = impEs (at_points (put_one_way false) [hf, he, hy, hr, hs, ht, hv]) [r_is_term, impE (at_points agree_symmetric [he, hf, hy]) h_agree, h_gives, h_put]
      in all_points [e, f, y, r, s, t, v] (impIs (List.map concl [r_is_term, h_agree, h_gives, h_put]) (iffI out back)) end
  end
end;
