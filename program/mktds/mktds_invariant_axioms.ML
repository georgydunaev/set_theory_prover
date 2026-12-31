(* program/mktds/mktds_invariant_axioms.ML: let the formula t meet Tarski's conditions for all numbers up to n. Then t is true of each axiom of Peano
   arithmetic up to n, at each assignment that gives one value to each name. Untrusted: every theorem is a value of MKTDSPedestal.thm.
   Choices: mktds_invariant_statements.ML.dev.md. *)
use "mktds/mktds_extension_arithmetic.ML";
use "mktds/mktds_extension_assignments.ML";
use "mktds/mktds_extension_inversion.ML";
use "mktds/mktds_extension_numerals.ML";
use "mktds/mktds_extension_points.ML";
use "mktds/mktds_extension_proofs.ML";
use "mktds/mktds_extension_provability.ML";
use "mktds/mktds_extension_rules.ML";
use "mktds/mktds_extension_sets.ML";
use "mktds/mktds_extension_substitution.ML";
use "mktds/mktds_extension_term_values.ML";
use "mktds/mktds_extension_truth.ML";
use "mktds/mktds_extension_truth_clauses.ML";
use "mktds/mktds_extension_truths.ML";
use "mktds/mktds_truth_definitions.ML";
use "mktds/mktds_invariant_statements.ML";
use "mktds/mktds_invariant_steps.ML";
use "mktds/mktds_invariant_assignments.ML";
use "mktds/mktds_invariant_terms.ML";
use "mktds/mktds_invariant_shapes.ML";
use "mktds/mktds_invariant_values.ML";
use "mktds/mktds_invariant_formulas.ML";
structure MKTDSInvariantAxioms =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure F = MKTDSArithmeticFormulas
    structure P = MKTDSExtensionPoints
    structure R = MKTDSExtensionTruth
    structure S = MKTDSInvariantStatements
    structure TV = MKTDSExtensionTermValues
    open MKTDSExtensionArithmetic MKTDSExtensionTruths MKTDSExtensionRules MKTDSExtensionInversion MKTDSExtensionProofs MKTDSExtensionProvability MKTDSExtensionNumerals
         MKTDSExtensionSets MKTDSExtensionAssignments MKTDSExtensionSubstitution MKTDSTruthDefinitions MKTDSExtensionTruthClauses
         MKTDSInvariantSteps MKTDSInvariantAssignments MKTDSInvariantTerms MKTDSInvariantShapes MKTDSInvariantValues MKTDSInvariantFormulas
    val names_ as [a, e, n, v] = List.map V ["a", "e'", "n'", "v'"]
    val [va, ve, vn, vv] = List.map Var names_
    val [ha, he, hn, hv] = List.map (point_of o Var) names_
    val vt = Var (V "t")
    val at_e = assume (functional ve)
    fun turned i = iffI (iffE2 i) (iffE1 i)
  in
    (* |- t is true of u at e <-> what the connectives of u say of its parts; small: |- u is at most n. stop: what stays as it is *)
    fun reading_of hs he small stop u =
      let
        fun again w = reading_of hs he (part_most hs small w) stop w
        fun shape_of (p, q) = [point hs p, point hs q]
      in if List.exists (fn w => w = u) stop then iff_same (true_of u (element he)) else case u of
          Node ("point_code_bot", _, _) =>
            let val i = agreement h_agrees (point [] u, he, small)
            in by [i, at_points falsity_is_not_true [he]] (iff (true_of u (element he)) (bot ())) end
        | Node ("point_code_imp", _, [_, p, q]) => F.iff_trans (tarski 1 (shape_of (p, q)) he small) (R.iff_imp (again p, again q))
        | Node ("point_pa_eq", _, [_, p, q]) => tarski 0 (shape_of (p, q)) he small
        | Node ("point_code_forall", _, [_, p, q]) => tarski 2 (shape_of (p, q)) he small
        | _ => let val e = R.definition u
                   val i = reading_of hs he (move (fn w => at_most w vn) e small) stop (right_side e)
               in move (fn w => iff (true_of w (element he)) (#2 (F.sides i))) (sym e) i end end
    (* d is c with the term r for y, r has exactly the value w at e, and f differs from e at y only, where it gives w: |- d is true at e <-> c is at f *)
    fun put_truth hs (hy, hr, r_term) (hc, small_c) (hd_, small_d) put_ (he, hf, agree) (value_, gives_) =
      let val gives' = renamed_to (gives_values_of (element he, element hr) (element hf, element hy))
                (allInI v points (F.iff_trans (allInE value_ hv) (turned (allInE gives_ hv))))
      in impEs (at_points substitution_is_true [hn, hy, hr, hc, hd_, he, hf]) [h_agrees, r_term, small_c, small_d, put_, agree, gives'] end
    (* the same, where f is e with the value w for y *)
    fun gives_by (hf, he, hy, hw) u_ = allInI v points (impE (at_points updates_give [hf, he, hy, hw, hv]) u_)
    fun agree_by (hf, he, hy, hw) u_ = impE (at_points updates_agree [hf, he, hy, hw]) u_
    fun with_value (he, h_functional) hs h_term use = cut_members (impEs (at_points terms_have_values [he, hs]) [h_functional, h_term], use)
    (* |- the term u has a value m at e, from |- its leaves have values *)
    fun value_at_e leaves_ u = case List.find (fn (w, _, _) => w = u) leaves_ of
        SOME (_, hw, th) => (hw, th)
      | NONE => (case u of
          Node ("point_pa_zero", _, _) => (zero_point, at_points TV.zero_has_value [he])
        | Node (f, _, _ :: us) =>
            let val d : symbol_of_terms = valOf (List.find (fn d : symbol_of_terms => "point_" ^ #f d = f) symbols_of_terms)
                val ms = List.map (value_at_e leaves_) us
                val hms = List.map #1 ms
                val hs = List.map (fn (_, h, _) => h) leaves_ @ List.mapPartial (fn (w, _, _) => case w of Var _ => SOME (point [] w) | _ => NONE) leaves_
            in (point hms (#value d (List.map element hms)),
                impEs (at_points (#has d) (he :: List.concat (ListPair.map (fn (u, h) => [point hs u, h]) (us, hms)))) (List.map #2 ms)) end
        | _ => raise MKTDS "value_at_e")
    fun of_updates (p : expr) prove =      (* |- for all w and z in points, if z is e with the value w for y, ..., where p says this *)
      let val (hw, hz) = (new_point (), new_point ())
          val body = (case p of Node (_, [x], [_, Node (_, [z], [_, q])]) => put [] (element hz) z (put [] (element hw) x q) | _ => raise MKTDS "of_updates")
          val u_ = (case body of Node (_, _, [u, _]) => assume u | _ => raise MKTDS "of_updates")
      in renamed_to p (allInI (name_of hw) points (allInI (name_of hz) points (impI (concl u_) (prove (hw, hz, u_))))) end

    (* ---- the axioms ----
       |- t is true of u at e, for the axiom u that the rule makes from the points ps; small: |- u is at most n. facts: the premises of the rule.
       general: for "for all y, a", |- t is true of a at each assignment with one value for each name *)
    fun axiom_is_true rule ps u small facts general =
      let
        val hs = ps @ [he, hn]
        fun small_ w = part_most hs small w
        fun it p = valOf (known facts p) handle Option => raise MKTDS ("axiom_is_true: " ^ rule)
        fun shown prove =         (* prove gets what the connectives of u say *)
          let val i = reading_of hs he small (List.map element ps) u in impE (iffE2 i) (prove (#2 (F.sides i))) end
        fun implied p prove = case p of Node ("Imp", _, [p, q]) => impI p (prove (assume p, q)) | _ => raise MKTDS "implied"
        fun equation leaves_ =    (* u is an equation: both sides have equal values *)
          shown (fn q => case u of
            Node (_, _, [_, l, r]) =>
              let val ((h1, th1), (h2, th2)) = (value_at_e leaves_ l, value_at_e leaves_ r)
                  val e_ = ring (List.map (fn (_, h, _) => h) leaves_) (element h1) (element h2)
              in intro_ q [h2] (fn _ => andI2 (move (evaluates ve l) e_ th1) th2) end
          | _ => raise MKTDS "equation")
        fun with_values_ [] leaves_ use = use leaves_
          | with_values_ (hs' :: more) leaves_ use = with_value (he, at_e) hs' (it (is_term (element hs'))) (fn (hw, th) =>
              with_values_ more (leaves_ @ [(element hs', hw, impE (iffE2 (allInE th hw)) (refl (element hw)))]) use)
        fun equation_axiom () = with_values_ ps [] equation
      in case (rule, ps) of
          ("axiom_first", _) => shown (by [])
        | ("axiom_second", _) => shown (by [])
        | ("axiom_classical", _) => shown (by [])
        | ("axiom_instance", [hy, hc, ht, hd_]) =>
            shown (fn q => implied q (fn (all_, _) => with_value (he, at_e) ht (it (is_term (element ht))) (fn (hw, value_) =>
              cut_members (at_points assignments_have_updates [he, hy, hw], fn (hz, u_) =>
                impE (iffE2 (put_truth hs (hy, ht, it (is_term (element ht))) (hc, small_ (element hc)) (hd_, small_ (element hd_)) (it (puts (element hd_, element hc, element hy, element ht)))
                       (he, hz, agree_by (hz, he, hy, hw) u_) (value_, gives_by (hz, he, hy, hw) u_))) (impE (at_points all_ [hw, hz]) u_)))))
        | ("axiom_distribution", [hy, ha, hb]) =>
            shown (fn q => implied q (fn (all1, q) => implied q (fn (all2, q) => of_updates q (fn (hw, hz, u_) =>
              let val ab = symbol "code_imp" [element ha, element hb]
              in impE (impE (iffE1 (tarski 1 [ha, hb] hz (small_ ab))) (impE (at_points all1 [hw, hz]) u_)) (impE (at_points all2 [hw, hz]) u_) end))))
        | ("axiom_vacuous", [hy, ha]) =>
            shown (fn q => implied q (fn (h, q) => of_updates q (fn (hw, hz, u_) =>
              impEs (at_points truth_agrees [hn, hy, ha, he, hz]) [h_agrees, small_ (element ha), agree_by (hz, he, hy, hw) u_,
                orI2 (same_assignment (ve, element hz)) (it (absent (element hy) (element ha))), h])))
        | ("axiom_reflexivity", _) => equation_axiom ()
        | ("axiom_replacement", [hy, hc, hs1, ht1, ha, hb]) =>
            shown (fn q => implied q (fn (_, q) => implied q (fn (same_, q) => implied q (fn (h, _) =>
              with_points_ 1 same_ (fn hw => fn th =>
                let val hw = hd hw
                in cut_members (at_points assignments_have_updates [he, hy, hw], fn (hz, u_) =>
                     let fun one (hr, hd_, th) = put_truth hs (hy, hr, it (is_term (element hr))) (hc, small_ (element hc)) (hd_, small_ (element hd_))
                               (it (puts (element hd_, element hc, element hy, element hr))) (he, hz, agree_by (hz, he, hy, hw) u_)
                               (impEs (at_points value_is_one [he, hr, hw]) [at_e, it (is_term (element hr)), th], gives_by (hz, he, hy, hw) u_)
                     in impE (iffE2 (one (ht1, hb, andE2 th))) (impE (iffE1 (one (hs1, ha, andE1 th))) h) end) end)))))
        | ("axiom_induction", [hy, hc, ha, hd_]) =>
            shown (fn q => implied q (fn (h0, q) => implied q (fn (steps, q) =>
              let
                val (y0, c0) = (element hy, element hc)
                val [xw, xe, xy, xc, xz] = List.map A.variable [F.x_, F.v0, F.v2, F.v1, F.y_]
                val env = in_env [(F.v0, he), (F.v2, hy), (F.v1, hc)]
                val code = A.forall F.y_ (oimp (code_updates (xz, xe, xy, xw)) (true_at vt (F.pa_pair xc xz)))
                fun says hm = R.says env F.x_ code hm
                fun at_updates hm prove =
                  let val hz = new_point () val u_ = assume (updates (element hz, ve, y0, element hm))
                  in renamed_to (says hm) (allInI (name_of hz) points (impI (concl u_) (prove (hz, u_)))) end
                fun put_ (r, d) = it (puts (d, c0, y0, r))
                val base = at_updates zero_point (fn (hz, u_) =>
                      impE (iffE1 (put_truth hs (hy, point [] zero_code, rule_term "term_zero" [] []) (hc, small_ c0) (ha, small_ (element ha)) (put_ (zero_code, element ha))
                        (he, hz, agree_by (hz, he, hy, zero_point) u_)
                        (allInI v points (at_points zero_is_value [he, hv]), gives_by (hz, he, hy, zero_point) u_))) h0)
                fun step (hm, ih) = at_updates (point [hm] (next (element hm))) (fn (hz, u_) =>
                      cut_members (at_points assignments_have_updates [he, hy, hm], fn (hz1, u1) =>
                        let
                          val hm' = point [hm] (next (element hm))
                          val x = symbol "code_var" [y0]
                          val r = symbol "pa_succ" [x]
                          val gives1 = gives_by (hz1, he, hy, hm) u1
                          val x_value = allInI v points (F.iff_trans (at_points variable_values [hz1, hy, hv]) (allInE gives1 hv))
                          val r_value = one_value_at (hd symbols_of_terms) (hz1, [point hs x]) [hm] [x_value]
                          val names_known = List.filter (fn th => concl th = tree y0 orelse concl th = judgement ("says_name", [y0])) facts
                          val r_term = rule_term "term_successor" [hy] (rule_term_of x names_known :: names_known) 
                          val agree = impEs (at_points agree_transitive [hz1, he, hz, hy])
                                [impE (at_points agree_symmetric [he, hz1, hy]) (agree_by (hz1, he, hy, hm) u1), agree_by (hz, he, hy, hm') u_]
                          val i = put_truth hs (hy, point hs r, r_term) (hc, small_ c0) (hd_, small_ (element hd_)) (put_ (r, element hd_)) (hz1, hz, agree)
                                (r_value, gives_by (hz, he, hy, hm') u_)
                          val c_true = impE (allInE ih hz1) u1
                          val step_ = impE (iffE1 (tarski 1 [hc, hd_] hz1 (small_ (symbol "code_imp" [c0, element hd_])))) (impE (at_points steps [hm, hz1]) u1)
                        in impE (iffE1 i) (impE step_ c_true) end))
                val th = R.induction env (F.x_, code) base step
              in of_updates q (fn (hw, hz, u_) => impE (allInE (allInE th hw) hz) u_) end)))
        | ("axiom_not_zero", [hs1]) =>
            shown (fn q => implied q (fn (h, _) => with_points_ 1 h (fn hw => fn th =>
              let val hw = hd hw
                  val z = impE (at_points TV.value_of_zero [he, hw]) (andE2 th)
              in with_points_ 1 (impE (at_points TV.value_of_next [he, hs1, hw]) (andE1 th)) (fn hm => fn th =>
                   notE (at_points P.next_not_zero hm) (trans (sym (andE1 th)) z)) end)))
        | ("axiom_injective", [hs1, ht1]) =>
            shown (fn q => implied q (fn (h, q) => with_points_ 1 h (fn hw => fn th =>
              let val hw = hd hw
                  fun value_ (hs1, th) use = with_points_ 1 (impE (at_points TV.value_of_next [he, hs1, hw]) th) use
              in value_ (hs1, andE1 th) (fn h1 => fn th1 => value_ (ht1, andE2 th) (fn h2 => fn th2 =>
                   let val e_ = impE (at_points P.next_injective [hd h1, hd h2]) (trans (sym (andE1 th1)) (andE1 th2))
                   in intro_ q h2 (fn _ => andI2 (move (evaluates ve (element hs1)) e_ (andE2 th1)) (andE2 th2)) end)) end)))
        | ("axiom_general", [hy, ha]) => shown (fn q => of_updates q (fn (hw, hz, u_) =>
              general ha (small_ (element ha)) (hz, impEs (at_points updates_are_functional [hz, he, hy, hw]) [at_e, u_])))
        | _ => if List.exists (fn s => s = rule) ["axiom_plus_zero", "axiom_plus_successor", "axiom_times_zero", "axiom_times_successor"] then equation_axiom ()
               else raise MKTDS ("axiom_is_true: " ^ rule) end
    and rule_term name hs facts =
      let val th = at_points (rule name) (if name = "term_successor" then [point hs (symbol "code_var" [element (hd hs)])] else hs)
          val target = (let fun last_ (Node ("Imp", _, [_, q])) = last_ q | last_ q = q in last_ (concl th) end)
      in use_rule name hs facts target end
    and rule_term_of x facts = use_rule "term_variable" [] facts (is_term x)

    val axioms_are_true =          (* by induction along the rules, since "for all y, a" is an axiom if a is *)
      let
        val [x_n, x_e, x_a] = List.map A.variable [F.z_, F.x_, List.nth (F.places, 0)]
        fun says u = all_in n points (imps [concl h_agrees, at_most u vn] (all_in e points (imp (concl at_e) (true_of u ve))))
        val code = A.forall F.z_ (oimp (S.agrees_up_to vt x_n) (oimp (code_most x_a x_n) (A.forall F.x_ (oimp (code_functional x_e) (true_at vt (F.pa_pair x_a x_e))))))
        val th = rule_induction ("says_axiom", [List.nth (F.places, 0)], code) (fn ([hq], h, ih) =>
              let
                val q = element hq
                val small = assume (at_most q vn)
                val th = by_rules [hq] (true_of q ve) h (fn f =>
                      let
                        val e_ = equation_of (#equations f) q
                        val u = right_side e_
                        fun general ha' small' (hz, functional_) =
                          let val (less_, true_) = valOf (List.find (fn (_, th) => concl th = judgement ("says_axiom", [element ha'])) (#premises f))
                              val th = renamed_to (says (element ha')) (ih ([ha'], less_, true_))
                          in impE (allInE (impEs (allInE th hn) [h_agrees, small']) hz) functional_ end
                      in move (fn w => true_of w ve) (sym e_)
                           (axiom_is_true (#rule f) (#points f) u (move (fn w => at_most w vn) e_ small) (List.map #2 (#premises f)) general) end handle MKTDS m => raise MKTDS (#rule f ^ ": " ^ m))
              in renamed_to (says q) (all_points [n] (impIs [concl h_agrees, concl small] (all_points [e] (impI (concl at_e) th)))) end
            | _ => raise MKTDS "axioms_are_true")
        val h = assume (judgement ("says_axiom", [va]))
        val small = assume (at_most va vn)
        val th = impEs (allInE (renamed_to (says va) (impE (at_points th [ha]) h)) hn) [h_agrees, small]
      in all_points [n, a, e] (impIs (List.map concl [h_agrees, h, small, at_e]) (impE (allInE th he) at_e)) end
  end
end;
