(* program/mktds/mktds_truth_definitions.ML: for each n in omega the formula truth_definition(n) of Peano arithmetic, "the formula with the number f is
   true at the assignment e" for the formulas of level n. Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices:
   mktds_partial_truth.ML.dev.md.

   The level of a formula is a bound for its depth: equations and falsity have each level, and a --> b and "for all y, a" have the level n + 1 if
   a and b have the level n. *)
use "mktds/mktds_extension_term_values.ML";
use "mktds/mktds_iteration.ML";
structure MKTDSTruthDefinitions =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure F = MKTDSArithmeticFormulas
    structure R = MKTDSExtensionTruth
    structure W = MKTDSTheoryTowers
    open MKTDSExtensionArithmetic MKTDSExtensionAssignments MKTDSExtensionTermValues
    val v = A.variable
    val [xn, xt, xx, xy, xz, xw] = List.map v [F.n_, F.t_, F.x_, F.y_, F.z_, F.w_]
    val code_pair = F.pa_pair
    val (l, m, n, t) = (V "l", V "m", V "n", V "t")
    val [vl, vm, vn, vt] = List.map Var [l, m, n, t]
    val (element, set_of, omega) = (A.element, A.member_set, W.omega)
    val next = MKTDSArithmeticModel.next
    val plain = R.plain
    val plain_codes = R.plain_codes
    fun out h = A.out_of h
  in
    (* ---- the formulas ----
       Their free variable is n_, the pair of the number f of a formula and an assignment e. true_at t u says t of the term u.
       true_implication and true_generalisation speak of the formula t for the parts.
       [WHY] The first formula is truth_from(falsity), and not only true_equation: so each theorem about truth_from is about all of them. *)
    fun true_at t u = sy "code_true_at" [t, u]
    fun this_is f = A.equal xn (code_pair f xt)
    val () = List.app define_term
      [("code_true_at", ["t", "u"], sy "code_for_term" [vt, Var (V "u")]),
       ("true_equation", [], some_ [F.t_, F.x_, F.y_, F.w_] (code_and_ [this_is (sy "number_pa_eq" [xx, xy]), code_evaluates xx xw, code_evaluates xy xw])),
       ("true_implication", ["t"], some_ [F.t_, F.x_, F.y_] (sy "code_and" [this_is (sy "number_code_imp" [xx, xy]),
          oimp (true_at vt (code_pair xx xt)) (true_at vt (code_pair xy xt))])),
       ("true_generalisation", ["t"], some_ [F.t_, F.x_, F.y_] (sy "code_and" [this_is (sy "number_code_forall" [xy, xx]),
          A.forall F.w_ (A.forall F.z_ (oimp (code_updates (xz, xt, xy, xw)) (true_at vt (code_pair xx xz))))])),
       ("truth_from", ["t"], code_or_ [sy "true_equation" [], sy "true_implication" [vt], sy "true_generalisation" [vt]])]
    val () = constructors := !constructors @ ["code_true_at", "true_equation", "true_implication", "true_generalisation", "truth_from"]
    fun truth_from t = sy "truth_from" [t]
    val {begins = truth_begins, goes_on = truth_goes_on} =
      MKTDSIteration.iterate {name = "truth_definition", step = "truth_step", rows = "truth_rows", value = "truth_value", attempt = "isTruthAttempt"} (truth_from code_bot, truth_from)
    fun truth_definition n = sy "truth_definition" [n]
    val truth_definitions_are_plain =
      let fun p t = mem t plain_codes
          val base = move p (sym truth_begins) (R.over [] (truth_from code_bot))
          fun step hn h = move p (sym (allInE truth_goes_on hn)) (R.over [h] (truth_from (truth_definition (element hn))))
      in allInI n omega (W.natural_induction (n, p (truth_definition vn)) base step (assume (mem vn omega))) end

    (* ---- the levels ---- *)
    val [a, b, y, z] = List.map V ["a", "b", "y", "z"]
    val [va, vb, vy, vz] = List.map Var [a, b, y, z]
    val terms = A.terms
    val () = List.app define_term
      [("atomic_formulas", [], class z (conj (mem vz plain_codes) (disj (eq vz code_bot) (ex_in a terms (ex_in b terms (eq vz (A.equal va vb))))))),
       ("formulas_from", ["l"], class z (disj (mem vz (sy "atomic_formulas" [])) (disj (ex_in a vl (ex_in b vl (eq vz (oimp va vb))))
          (ex_in y plain (ex_in a vl (eq vz (A.forall vy va)))))))]
    val atomic_formulas = sy "atomic_formulas" []
    fun formulas_from l = sy "formulas_from" [l]
    val {begins = levels_begin, goes_on = levels_go_on} =
      MKTDSIteration.iterate {name = "formulas_of_level", step = "level_step", rows = "level_rows", value = "level_value", attempt = "isLevelAttempt"} (atomic_formulas, formulas_from)
    fun level n = sy "formulas_of_level" [n]
    (* goal, from |- c in formulas_from(l) *)
    fun by_formula goal h (atom, imp_, all_) =
      let val th = out h
          fun part th = case concl th of Node (_, _, [p, q]) => (assume p, assume q) | _ => raise MKTDS "by_formula"
          val (h1, rest) = part th
          val (h2, h3) = part rest
      in orE2 th (atom h1) (orE2 rest
           (members (h2, fn (ha, th) => members (th, fn (hb, e) => imp_ (ha, hb, e))))
           (members (h3, fn (hy, th) => members (th, fn (ha, e) => all_ (hy, ha, e))))) end
    (* |- k is part of l, from h: x in k |- x in l *)
    fun included_in k l f = close_def_with [z] (sub k l) (allInI z k (f (assume (mem vz k))))
    fun upwards h h' = allInE (open_def h) h'                       (* |- x in l, from |- k is part of l and |- x in k *)
    val atoms_are_plain = included_in atomic_formulas plain_codes (andE1 o out)
    val formulas_from_are_plain =                                   (* all l. l part of plain_codes --> formulas_from(l) part of plain_codes *)
      let val h = assume (sub vl plain_codes)
          fun is e u = move (fn w => mem w plain_codes) (sym e) u
          val th = included_in (formulas_from vl) plain_codes (fn hz => by_formula (mem vz plain_codes) hz
                (andE1 o out, fn (ha, hb, e) => is e (R.over [upwards h ha, upwards h hb] (oimp (element ha) (element hb))),
                 fn (hy, ha, e) => is e (R.over [hy, upwards h ha] (A.forall (element hy) (element ha)))))
      in allI l (impI (concl h) th) end
    val levels_are_plain =
      let fun p k = sub k plain_codes
          val base = move p (sym levels_begin) atoms_are_plain
          fun step hn h = move p (sym (allInE levels_go_on hn)) (impE (allE (level (element hn)) formulas_from_are_plain) h)
      in allInI n omega (W.natural_induction (n, p (level vn)) base step (assume (mem vn omega))) end
    val implications_from =                                         (* all l. a, b in l: a --> b in formulas_from(l) *)
      let val (ha, hb) = (assume (mem va vl), assume (mem vb vl)) val c = oimp va vb
      in allI l (allInI a vl (allInI b vl (A.into_class (c, formulas_from vl) (is_set [set_of ha, set_of hb] c) (fn goal => case goal of
           Node (_, _, [p, Node (_, _, [q, r])]) => orI2 p (orI1 r (intro_ q [ha, hb] (fn _ => refl c))) | _ => raise MKTDS "implications_from")))) end
    val generalisations_from =                                      (* all l. y in plain_names, a in l: "for all y, a" in formulas_from(l) *)
      let val (hy, ha) = (assume (mem vy plain), assume (mem va vl)) val c = A.forall vy va
      in allI l (allInI y plain (allInI a vl (A.into_class (c, formulas_from vl) (is_set [set_of hy, set_of ha] c) (fn goal => case goal of
           Node (_, _, [p, Node (_, _, [q, r])]) => orI2 p (orI2 q (intro_ r [hy, ha] (fn _ => refl c))) | _ => raise MKTDS "generalisations_from")))) end
    val atoms_from = allI l (allInI z atomic_formulas (let val h = assume (mem vz atomic_formulas) in A.into_class (vz, formulas_from vl) (set_of h) (fn goal => case goal of
           Node (_, _, [_, q]) => orI1 q h | _ => raise MKTDS "atoms_from") end))
    val formulas_from_grow =                                        (* all k l. k part of l --> formulas_from(k) part of formulas_from(l) *)
      let val (k, vk) = (V "k", Var (V "k"))
          val h = assume (sub vk vl)
          fun is e u = move (fn w => mem w (formulas_from vl)) (sym e) u
          fun at th = MKTDSArithmeticLaws.renamed (allE vl th)
          val th = included_in (formulas_from vk) (formulas_from vl) (fn hz => by_formula (mem vz (formulas_from vl)) hz
                (allInE (at atoms_from), fn (ha, hb, e) => is e (allInE (allInE (at implications_from) (upwards h ha)) (upwards h hb)),
                 fn (hy, ha, e) => is e (allInE (allInE (at generalisations_from) hy) (upwards h ha))))
      in allIs [k, l] (impI (concl h) th) end
    val levels_grow =                                               (* a formula of level n has the level n + 1 *)
      let
        fun grows k = sub (level k) (level (next k))
        val base = move (fn w => sub (level zero) w) (sym (allInE levels_go_on W.zero_natural))
              (move (fn w => sub w (formulas_from (level zero))) (sym levels_begin) (included_in atomic_formulas (formulas_from (level zero)) (allInE (allE (level zero) atoms_from))))
        fun step hn h =
          let val (l0, l1) = (level (element hn), level (next (element hn)))
          in move (fn w => sub l1 w) (sym (allInE levels_go_on (W.next_natural hn)))
               (move (fn w => sub w (formulas_from l1)) (sym (allInE levels_go_on hn)) (impE (at_with [] [l0, l1] formulas_from_grow) h)) end
      in allInI n omega (W.natural_induction (n, grows vn) base step (assume (mem vn omega))) end
  end
end;
