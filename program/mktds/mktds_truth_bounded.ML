(* program/mktds/mktds_truth_bounded.ML: programs that prove in PA how the evaluations treat a bounded "for all": it has the value 1 if the formula has the
   value 1 at all values up to the bound, and the value 0 if the formula has the value 0
   at one of them. Untrusted: every theorem is a value of MKTDSPedestal.thm.
   Choices: mktds_truth_program_statements.ML.dev.md.

   One theorem of PA with parameters, also for its bound variables, is proved by completeness. The program puts terms for the free parameters, then the names
   y and z for the bound ones. [WHY] A term may have all plain names, so the bound names must be parameters when the terms are put in. *)
use "mktds/mktds_truth_connectives.ML";
use "mktds/mktds_quantifier_rules.ML";
structure MKTDSTruthBounded =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure F = MKTDSArithmeticFormulas
    structure PC = MKTDSProofContexts
    structure Q = MKTDSQuantifierRules
    structure RP = MKTDSRulePrograms
    structure S = MKTDSTruthProgramStatements
    structure Sy = MKTDSSymbolPrograms
    open MKTDSExtensionArithmetic MKTDSExtensionRules MKTDSExtensionProofs MKTDSExtensionNumerals MKTDSExtensionSets
         MKTDSExtensionAssignments MKTDSEvaluationSteps MKTDSEvaluationValues MKTDSEvaluationConditions MKTDSProgramInstances MKTDSTruthClauses
         MKTDSUniqueValues
    fun wrong s = raise MKTDS ("truth_bounded: " ^ s)
    val (variable, element) = (A.variable, A.element)
  in
    (* ---- the formulas ----
       q and r quote the names of the two variables, u is the bound with the value m at the list e. at_values c (a, b): if a + b = m, then c for
       the values a, b *)
    fun whole (q, r, u, x) = MKTDSExtensionProofs.number F.bounded_all [q, r, u, x]
    fun part_ i (q, r, x, e) (a, b) = S.value_of (x, S.longer (r, b, S.longer (q, a, e)), i)
    fun at_values (true_, (q, r, u, x), e, m) (a, b) =
      oimp (A.equal (A.plus a b) m) (if true_ then part_ S.one_ (q, r, x, e) (a, b) else oneg (part_ S.zero_ (q, r, x, e) (a, b)))
    fun all_two (a, b) c = A.forall a (A.forall b (c (variable a, variable b)))
    fun says_ (all_ as (true_, parts_ as (_, _, u, _), e, m)) (a, b) =        (* what the statement says, with a and b as the bound names *)
      let val all_ = all_two (a, b) (at_values all_)
      in (S.value_of (u, e, m), S.value_of (whole parts_, e, if true_ then S.one_ else S.zero_), if true_ then all_ else oneg all_, all_) end
    fun clause_ (h, p, q, _) = oimp h (S.iff_ (p, q))

    (* ---- the theorem in each complete extension ---- *)
    val [a1, a2] = List.take (List.drop (plain_places, 6), 2)
    fun same_bound hs (hu, h) = case (concl hu, concl h) of       (* |- m' = m, from two values of the bound *)
        (Node (_, _, [_, u, e, _, m]), Node (_, _, [_, _, _, _, m'])) => value_is_unique (h, hu) (point hs u, point hs e, point hs m', point hs m)
      | _ => wrong "same_bound"
    fun is_value_of u h = case concl h of Node ("evaluatedIn", _, [_, u', _, _, _]) => u' = u | _ => false
    fun found f facts = case List.find f facts of SOME h => h | NONE => wrong "found"
    fun all_true (hs as [hq, hr, hu, hx, he, hm], h) p all_ =
      let val (q, r, u, x, e, m) = (element hq, element hr, element hu, element hx, element he, element hm)
          val split_ = all_evaluated (q, r, x, e, m)
          val out = inverted hs all_ (assume p) (fn hs' => fn facts =>
                let val same = same_bound (hs' @ hs) (h, found (is_value_of u) facts)
                    val every = found (fn h => case concl h of Node ("areAllEvaluatedIn", _, _) => true | _ => false) facts
                in renamed_to all_ (opened_fresh (move (fn w => all_evaluated (q, r, x, e, w)) same every)) end)
          val back = shown_by (at_code value_of_bounded_all [hq, hr, hu, hx, he] one_) [hm] [h, folded_ split_ (assume all_)]
      in iffI (impI p out) (impI all_ back) end
      | all_true _ _ _ = wrong "all_true"
    fun splitting (q, r, x, e, v, w) = MKTDSEvaluationFormulas.splitting MKTDSEvaluationFormulas.in_points (q, r, x, e, v, w, zero_)
    fun some_false (hs as [hq, hr, hu, hx, he, hm], h) p (no_all as Node (_, _, [all_])) =
      let val (q, r, u, x, e, m) = (element hq, element hr, element hu, element hx, element he, element hm)
          val every = assume all_
          val out = notI all_ (inverted hs (bot ()) (assume p) (fn hs' => fn facts =>
                let val at_sum = found (is_value_of u) facts
                    val (k, w) = (case concl at_sum of Node (_, _, [_, _, _, _, Node (_, _, [_, k, w])]) => (k, w) | _ => wrong "sum")
                    val no = impE (allInE (allInE every (point hs' k)) (point hs' w)) (same_bound (hs' @ hs) (h, at_sum))
                in notE no (found (is_value_of x) (List.filter (fn h => concl h <> concl at_sum) facts)) end))
          val no = assume (neg p)
          val (v, w) = (fresh (), fresh ())
          val (hv, hw) = (point_of (Var v), point_of (Var w))
          val same = assume (eq (sum (Var v) (Var w)) m)
          val zero_there = evaluated (splitting (q, r, x, e, Var v, Var w))
          val value_ = shown_by (at_code value_of_bounded_all [hq, hr, hu, hx, he] zero_) [hv, hw]
                [move (fn t => evaluated (u, e, zero_, t)) (sym same) h, assume zero_there]
          val all_ = renamed_to all_ (allInI v points (allInI w points (impI (concl same) (notI zero_there (notE no value_)))))
          val back = raa_not p (notE (assume no_all) all_)
      in iffI (impI p out) (impI no_all back) end
      | some_false _ _ _ = wrong "some_false"
    fun fixed_ (true_, prove) =
      let fun c [q, r, u, x, e, m] = clause_ (says_ (true_, (q, r, u, x), e, m) (a1, a2)) | c _ = wrong "fixed_"
      in (c, for_points (fn (hs, facts) => fn q => case (facts, q) of
              ([h], Node ("Iff", _, [p, said])) => prove (hs, h) p said
            | _ => wrong "fixed_")) end
    val plain_theorems = List.map (fn t as (true_, _) => let val (c, prove) = fixed_ t in (true_, c, parameter_theorem 6 c prove) end)
          [(true, all_true), (false, some_false)]

    (* ---- other names for the bound variables ----
       h1, h2: |- the old names are names; k1, k2: the same for the new ones. facts, args: as for put_for; they say that the new names are not free in c *)
    fun at_new_names known_ c ((h1, h2), (k1, k2)) =          (* a derivation of (for all old names, c) --> c for the new names *)
      let val (a, b, p) = (element h1, element h2, element k1)
          val all_ = all_two (a, b) c
          val put1 = put_for known_ a (variable_argument (#1 known_) k1) (A.forall b (c (variable a, variable b)))
          val put2 = put_for known_ b (variable_argument (#1 known_) k2) (c (variable p, variable b))
          fun instance hy hk put_ = RP.Axiom (A.instantiation_member hy (A.variable_term hk) put_)
      in RP.Lam (all_, RP.App (instance h2 k2 put2, RP.App (instance h1 k1 put1, RP.Assumed all_))) end
    fun absences known_ c ((h1, h2), (k1, k2)) =              (* |- the new names are not free in "for all old names, c" *)
      let val all_ = all_two (element h1, element h2) c in (all_, absent_from known_ (element k1) all_, absent_from known_ (element k2) all_) end
    (* g --> for all y, b, from the axioms and Premise 1: for all y, (g --> b), if y is not free in g *)
    fun into_all ts hy no (g, b) premise =
      let val vacuous = PC.vacuous_member hy (is_set (List.map A.member_set ts) g) no
      in RP.Lam (g, RP.App (RP.App (RP.Axiom (PC.distribution_member hy ts (g, b)), premise), RP.App (RP.Axiom vacuous, RP.Assumed g))) end

    (* ---- the theorems with parameters as bound names ---- *)
    (* |- PA proves c, from a derivation as in MKTDSRulePrograms *)
    fun in_pa c s =
      let fun known th = case concl th of
                  Node (f, xs, [d, q]) => Known (RP.up_to_connectives (Node (f, xs, [d, RP.in_connectives q])) th) | _ => wrong "in_pa"
          fun steps s = case s of
              RP.Theorem th => known th
            | RP.Axiom h => known (A.proved h)
            | RP.Assumed a => Hyp (RP.in_connectives a)
            | RP.Lam (a, s) => Lam (RP.in_connectives a, steps s)
            | RP.App (s, t) => App (steps s, steps t)
            | RP.Classical a => Classical (RP.in_connectives a)
            | _ => wrong "in_pa: Premise"
          val th = A.in_pa [] (RP.in_connectives c) (steps s)
      in case concl th of Node (f, xs, [d, _]) => RP.up_to_connectives (Node (f, xs, [d, c])) th | _ => wrong "in_pa" end
    val outer_names = List.take (S.own_names, 6)
    val (p1, p2) = (List.nth (S.own_names, 6), List.nth (S.own_names, 7))
    val (named, plain_named) = ((name_theorem p1, name_theorem p2), (name_theorem a1, name_theorem a2))
    fun renamed_all c (names_ as (_, (k1, k2))) =              (* |- PA proves (for all old names, c) --> for all new names, c *)
      let val (all_, no1, no2) = absences ([], []) c names_
          val (k, k') = (element k1, element k2)
          val inner = c (variable k, variable k')
          val th = in_pa (oimp all_ inner) (at_new_names ([], []) c names_)
          val th = in_pa (oimp all_ (A.forall k' inner)) (into_all [] k2 no2 (all_, inner) (RP.Theorem (A.generalised k2 th)))
      in in_pa (oimp all_ (all_two (k, k') c)) (into_all [] k1 no1 (all_, A.forall k' inner) (RP.Theorem (A.generalised k1 th))) end
    (* from g --> (x <-> y), y --> z and z --> y; or the same with the negations of y and z *)
    fun exchanged turned_ (g, x, y, z) (s1, s2, s3) =
      let val (y', z') = if turned_ then (y, z) else (oneg y, oneg z)
          val same = RP.App (s1, RP.Assumed g)
          val (there, back) = if turned_ then (fn s => RP.App (s2, s), fn s => RP.App (s3, s))
                else (fn s => RP.Lam (z, RP.App (s, RP.App (s3, RP.Assumed z))), fn s => RP.Lam (y, RP.App (s, RP.App (s2, RP.Assumed y))))
      in RP.Lam (g, Q.iff_intro (x, z') (RP.Lam (x, there (RP.App (Q.iff_forth (x, y') same, RP.Assumed x))))
                      (RP.Lam (z', RP.App (Q.iff_back (x, y') same, back (RP.Assumed z'))))) end
    val theorems =
      List.map (fn (true_, _, th) =>
        let val th = at_names outer_names th
            val (q, r, u, x, e, m) = case List.map variable outer_names of [q, r, u, x, e, m] => (q, r, u, x, e, m) | _ => wrong "theorems"
            val it = (true_, (q, r, u, x), e, m)
            val c = at_values it
            val (h, w, _, old) = says_ it (a1, a2)
            val (_, _, _, new) = says_ it (p1, p2)
            val th = in_pa (clause_ (says_ it (p1, p2))) (exchanged true_ (h, w, old, new) (RP.Theorem th,
                  RP.Theorem (renamed_all c (plain_named, named)), RP.Theorem (renamed_all c (named, plain_named))))
        in (true_, generalised_over outer_names th) end) plain_theorems

    (* ---- the programs ----
       y, z: the names; q, r: closed terms in the place of their quotations; u, x: the numbers of the bound and of the formula; m: the value of the bound *)
    val [y, z, q, r, u, x, m, g, a, p] = List.map (V o str) (String.explode "yzqruxmgap")
    val [vy, vz, vq, vr, vu, vx, vm, vg, va, vp] = List.map Var [y, z, q, r, u, x, m, g, a, p]
    val [ny, nz] = List.map (fn x => S.in_ x S.object_names) [y, z]
    val [cq, cr, cu, cx] = List.map (fn x => S.in_ x S.closed_terms) [q, r, u, x]
    val tm = S.in_ m S.terms_
    val sides = List.map assume [neg (eq vy vz), not_free vy vm, not_free vz vm]
    val inputs = [ny, nz, cq, cr, cu, cx, tm]
    val name_of_ = MKTDSVariableLists.name_of_listed
    val given_names = (name_of_ ny, name_of_ nz)
    val known_ = (sides @ apart_from_parameters ny @ apart_from_parameters nz @ List.map A.member_set inputs,
                  free_argument tm :: List.map closed_argument [cq, cr, cu, cx])
    val into_two =                      (* (y, (z, (g, (a, w)))), w: g --> a: a proof of g --> for all y, for all z, a, if y and z are not free in g *)
      let val hs = [assume (mem vy A.names), assume (mem vz A.names), S.in_ g MKTDSArithmeticNumbers.trees, S.in_ a MKTDSArithmeticNumbers.trees]
          val (hy, hz) = (hd hs, hd (tl hs))
          val nos as [no1, no2] = List.map assume [not_free vy vg, not_free vz vg]
          val inner = A.forall vz va
      in Q.composed [] hs (List.map concl nos) [oimp vg va] (oimp vg (A.forall vy inner)) (fn {made, general, ...} => fn us => fn done =>
           general hz (hd us) (fn w => made [w] (into_all hs hz no2 (vg, va) (RP.Premise 1)) (oimp vg inner) (fn w =>
             general hy w (fn w => made [w] (into_all hs hy no1 (vg, inner) (RP.Premise 1)) (oimp vg (A.forall vy inner)) done)))) end
    fun exchange turned_ =
      let val (y', z') = if turned_ then (vy, vz) else (oneg vy, oneg vz)
          val hs = List.map (fn x => S.in_ x MKTDSArithmeticNumbers.trees) [g, x, y, z]
      in RP.proof_rule hs [] [oimp vg (S.iff_ (vx, y')), oimp vy vz, oimp vz vy] (oimp vg (S.iff_ (vx, z')))
           (exchanged turned_ (vg, vx, vy, vz) (RP.Premise 1, RP.Premise 2, RP.Premise 3)) end
    fun bounded_entry (true_, th) =
      let
        val it = (true_, (vq, vr, vu, vx), S.list_, vm)
        val c = at_values it
        val (said_p, said) = (says_ it (p1, p2), says_ it (vy, vz))
        val (h, w, _, old) = said_p val (_, _, _, new) = said
        val goal = clause_ said
        val instance = instances [cq, cr, cu, cx, tm] [] [] th (List.map closed_argument [cq, cr, cu, cx] @ [list_argument, free_argument tm]) (clause_ said_p)
        val side = List.map concl sides
        fun renaming names_ =
          let val (_, (k1, k2)) = names_
              val (all_, no1, no2) = absences known_ c names_
              val inner = c (variable (element k1), variable (element k2))
          in ((k1, k2, all_, inner, [no1, no2]), RP.proof_rule inputs side [] (oimp all_ inner) (at_new_names known_ c names_)) end
        val (there, rule1) = renaming (named, given_names)
        val (back, rule2) = renaming (given_names, named)
        val trees_ = List.map RP.as_tree inputs
      in Q.with_rules [instance, rule1, rule2, into_two, exchange true_] (fn rules => RP.exists_program inputs side (RP.input_of inputs) (RP.gives_proof goal)
           (fn (hi, rs) => fn done =>
             let
               val (instance, rule1, rule2) = (List.nth (rules, 0), List.nth (rules, 1), List.nth (rules, 2))
               val (into_two, exchange) = (List.nth (rules, 3), List.nth (rules, 4))
               fun run_ u = Sy.run_for hi rs [] u
               fun apply rule hs facts ps use = RP.use_rule hi rule (List.map (run_ o element) hs @ List.map #1 ps)
                     (hs @ List.map (fn (r, _) => #result r) ps) (facts @ List.map #2 ps) use
               val tree_ = Sy.tree trees_
               fun renamed (k1, k2, all_, inner, nos) rule use = apply rule inputs sides [] (fn w =>
                     apply into_two [k1, k2, tree_ all_, tree_ inner] nos [w] use)
             in apply instance [cq, cr, cu, cx, tm] [] [] (fn s1 => renamed there rule1 (fn s2 => renamed back rule2 (fn s3 =>
                  apply exchange (List.map tree_ [h, w, old, new]) [] [s1, s2, s3] done))) end)) end
    (* the statement: q and r are inputs, with q and r for the quotations of y and z in the formula of the statement s of MKTDSTruthProgramStatements.
       [WHY] No program can make the quotation of y from the tree y, since none tells ∅ from {∅}. The caller has the quotations *)
    fun with_quotations s =
      let fun go e = if e = S.quotation vy then vq else if e = S.quotation vz then vr else case e of Node (f, xs, es) => Node (f, xs, List.map go es) | _ => e
          fun formula e = case e of Node ("isProofOf", _, [_, c, _]) => SOME c
            | Node (_, _, es) => List.foldl (fn (e, NONE) => formula e | (_, found_) => found_) NONE es | _ => NONE
      in S.from_terms inputs (List.map concl sides) (go (valOf (formula s))) end
    val statements = (with_quotations S.true_bounded_all, with_quotations S.false_bounded_all)
    val (true_bounded_all, false_bounded_all) = (case List.map bounded_entry theorems of
        [th, th'] => (exactly (#1 statements) th, exactly (#2 statements) th') | _ => wrong "two theorems")
  end
end;
