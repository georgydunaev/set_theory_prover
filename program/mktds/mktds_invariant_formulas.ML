(* program/mktds/mktds_invariant_formulas.ML: let the formula t meet Tarski's conditions for all numbers up to n. Then up to n it says the same of a formula
   at assignments that differ at absent variables only, and a term put for a variable counts as its value. Untrusted: every theorem is a value of
   MKTDSPedestal.thm. Choices: mktds_invariant_statements.ML.dev.md.

   Both by induction in a complete extension on the number of the formula. The theorems have the hypotheses that t is a formula and uniform. *)
use "mktds/mktds_extension_arithmetic.ML";
use "mktds/mktds_extension_assignments.ML";
use "mktds/mktds_extension_inversion.ML";
use "mktds/mktds_extension_numerals.ML";
use "mktds/mktds_extension_order.ML";
use "mktds/mktds_extension_proofs.ML";
use "mktds/mktds_extension_provability.ML";
use "mktds/mktds_extension_rules.ML";
use "mktds/mktds_extension_sets.ML";
use "mktds/mktds_extension_substitution.ML";
use "mktds/mktds_extension_truth.ML";
use "mktds/mktds_extension_truth_clauses.ML";
use "mktds/mktds_extension_truths.ML";
use "mktds/mktds_truth_definitions.ML";
use "mktds/mktds_invariant_steps.ML";
use "mktds/mktds_invariant_assignments.ML";
use "mktds/mktds_invariant_terms.ML";
use "mktds/mktds_invariant_shapes.ML";
use "mktds/mktds_invariant_values.ML";
structure MKTDSInvariantFormulas =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure F = MKTDSArithmeticFormulas
    structure O = MKTDSExtensionOrder
    structure R = MKTDSExtensionTruth
    open MKTDSExtensionArithmetic MKTDSExtensionTruths MKTDSExtensionRules MKTDSExtensionInversion MKTDSExtensionProofs MKTDSExtensionProvability MKTDSExtensionNumerals
         MKTDSExtensionSets MKTDSExtensionAssignments MKTDSExtensionSubstitution MKTDSTruthDefinitions MKTDSExtensionTruthClauses
         MKTDSInvariantSteps MKTDSInvariantAssignments MKTDSInvariantTerms MKTDSInvariantShapes MKTDSInvariantValues
    (* [WHY] f0: the theorem that updates exist binds f' *)
    val names_ as [a, b, c, d, e, f, n, r, v, w, y] = List.map V ["a", "b", "c'", "d'", "e'", "f0", "n'", "r'", "v'", "w'", "y'"]
    val [va, vb, vc, vd, ve, vf, vn, vr, vv, vw, vy] = List.map Var names_
    val [ha, hb, hc, hd_, he, hf, hn, hr, hv, hw, hy] = List.map (point_of o Var) names_
    val vt = Var (V "t")
    val pair_ = R.point_pair
    fun split_or th = case concl th of Node ("Or", _, [p, q]) => (assume p, assume q) | _ => raise MKTDS "split_or"
    fun turned i = iffI (iffE2 i) (iffE1 i)
  in
    fun true_of c e = holds_at vt (pair_ c e)
    val h_agrees = assume (agrees_up_to vt vn)
    (* |- a part is at most n, from |- the whole is *)
    fun part_most hs small part = case concl small of
        Node (_, _, [_, whole, n]) => impEs (at_points O.most_most (List.map (point hs) [part, whole, n])) [O.most_by [] (part, whole), small]
      | _ => raise MKTDS "part_most"
    (* |- t is true of the shape i with the parts hs = [a, b] at e <-> Tarski's condition; small: |- the shape is at most n *)
    fun tarski i hs he small =
      let val whole = shape i (List.map element hs)
      in F.iff_trans (agreement h_agrees (point hs whole, he, small)) (at_points (List.nth ([true_equations, true_implications, true_generalisations], i)) (hs @ [he])) end
    fun is_shape i u = ex_in a points (ex_in b points (eq u (shape i [va, vb])))
    fun has_shape u = disj (is_shape 0 u) (disj (is_shape 1 u) (is_shape 2 u))
    val true_has_shape =                 (* what is true has a shape *)
      let
        val small = assume (at_most vc vn)
        val h = assume (true_of vc ve)
        val goal = has_shape vc
        val (p0, p12) = (case goal of Node (_, _, [p0, p12]) => (p0, p12) | _ => raise MKTDS "true_has_shape")
        val (p1, p2) = (case p12 of Node (_, _, [p1, p2]) => (p1, p2) | _ => raise MKTDS "true_has_shape")
        val th = by_shape goal (impE (iffE1 (agreement h_agrees (hc, he, small))) h) (fn (i, hs, e_, _) =>
              let val (u, f') = (case concl e_ of Node (_, _, [_, Node (_, _, [_, u, f'])]) => (u, f') | _ => raise MKTDS "true_has_shape")
                  val e_c = andE1 (impE (at_points pair_is_injective [hc, he, point hs u, point hs f']) e_)
                  val us = (case u of Node (_, _, _ :: us) => List.map (point hs) us | _ => raise MKTDS "true_has_shape")
                  val th = intro_ (is_shape i vc) us (fn _ => e_c)
              in if i = 0 then orI1 p12 th else orI2 p0 (if i = 1 then orI1 p2 th else orI2 p1 th) end)
      in all_points [n, c, e] (impIs (List.map concl [h_agrees, small, h]) th) end
    (* goal, from |- u has a shape: use gets i, the points of the parts and |- u = the shape *)
    fun by_shapes goal th use =
      let fun way i p = with_points_ 2 (assume p) (fn hs => fn e_ => use (i, hs, e_))
      in case concl th of
          Node (_, _, [p, q as Node (_, _, [q1, q2])]) => orE2 th (way 0 p) (orE2 (assume q) (way 1 q1) (way 2 q2)) | _ => raise MKTDS "by_shapes" end
    (* the variables of the formulas of the inductions *)
    val [xc, xe, xf, xy, xn, xd] = List.map A.variable [F.x_, F.v0, F.v1, F.v2, F.z_, F.y_]
    fun code_true c e = true_at vt (F.pa_pair c e)
    fun by_size env (c', says) prove =
      let val th = strong_induction env (F.x_, c') (fn (hm, below) =>
            renamed_to (R.says env F.x_ c' hm) (prove hm (fn (ha, less_) => renamed_to (says (element ha)) (impE (allInE below ha) less_))))
      in all_points [c] (renamed_to (says vc) (allInE th hc)) end
    fun part_is_less e_u a = move (less a) (sym e_u) (O.less_by [] (a, right_side e_u))
    fun with_update (he, hz, hw) use = cut_members (at_points assignments_have_updates [he, hz, hw], use)

    (* ---- absent variables ---- *)
    val h_agree = assume (agree_outside (ve, vf, vy))
    val absent_in_shape = List.map (fn f => absent_in_symbol f 2) ["pa_eq", "code_imp"]
    val absent_in_generalisation =           (* y is absent from "for all b, a": it is b, or it is absent from a *)
      let val h = assume (absent vy (shape 2 [vb, va]))
          val th = impE (at_points absent_in_binder [hy, hb, point [] (symbol "code_app" [symbol "universal_sign" [], va])]) (move (absent vy) (R.definition (shape 2 [vb, va])) h)
          val (p, q) = split_or th
          val inner = andE2 (impE (at_points absent_in_application [hy, point [] (symbol "universal_sign" []), ha]) q)
      in all_points [y, b, a] (impI (concl h) (orE2 th (orI1 (absent vy va) p) (orI2 (eq vy vb) inner))) end
    val truth_agrees =
      let
        val env = in_env [(F.v2, hy), (F.z_, hn)]
        fun one u (e, f) = imps [agree_outside (e, f, vy), does_not_matter (e, f, vy) u] (imp (true_of u e) (true_of u f))
        fun says u = imp (at_most u vn) (all_in e points (all_in f points (one u (ve, vf))))
        val code = oimp (code_most xc xn) (A.forall F.v0 (A.forall F.v1 (oimp (code_agree_outside (xe, xf, xy))
              (oimp (sy "code_or" [code_same_assignment (xe, xf), code_truth (number "says_absent" [xy, xc])]) (oimp (code_true xc xe) (code_true xc xf))))))
        val th = by_size env (code, says) (fn hm => fn ih =>
          let
            val m = element hm
            val small = assume (at_most m vn)
            val h_dnm = assume (does_not_matter (ve, vf, vy) m)
            val h = assume (true_of m ve)
            val goal = true_of m vf
            val shape_ = impEs (at_points true_has_shape [hn, hm, he]) [h_agrees, small, h]
            val th = by_shapes goal shape_ (fn (i, hs as [h1, h2], e_u) => (
              let
                val u = right_side e_u
                val small' = move (fn w => at_most w vn) e_u small
                val dnm = move (does_not_matter (ve, vf, vy)) e_u h_dnm
                val (same_, absent_) = split_or dnm
                fun back th = move (fn w => true_of w vf) (sym e_u) th
                val at_e = impE (iffE1 (tarski i hs he small')) (move (fn w => true_of w ve) e_u h)
                val to_f = iffE2 (tarski i hs hf small')
                val goal' = (case concl to_f of Node (_, _, [q, _]) => q | _ => raise MKTDS "truth_agrees")
                (* the induction hypothesis for a part *)
                fun at_part hx (he, hf) agree dnm th =
                  impE (impEs (at_points (impE (ih (hx, part_is_less e_u (element hx))) (part_most (h1 :: h2 :: [hn]) small' (element hx))) [he, hf]) [agree, dnm]) th
                fun for_part k = let val x = element (List.nth (hs, k)) val both = impE (at_points (List.nth (absent_in_shape, i)) (hy :: hs)) absent_
                      in orE2 dnm (orI1 (absent vy x) same_) (orI2 (concl same_) (if k = 0 then andE1 both else andE2 both)) end
              in back (impE to_f (case i of
                  0 => with_points_ 1 at_e (fn [hx] => (fn th =>
                         let fun value_ k p = impE (impEs (at_points values_agree [he, hf, hy, List.nth (hs, k), hx]) [h_agree, for_part k]) p
                         in intro_ goal' [hx] (fn _ => andI2 (value_ 0 (andE1 th)) (value_ 1 (andE2 th))) end) | _ => raise MKTDS "truth_agrees")
                | 1 =>
                    let val h_a = assume (true_of (element h1) vf)
                        val dnm_a = for_part 0
                        val (p, q) = split_or dnm_a
                        val turned_ = orE2 dnm_a (orI1 (concl q) (impE (at_points same_assignment_symmetric [he, hf]) p)) (orI2 (same_assignment (vf, ve)) q)
                        val a_e = at_part h1 (hf, he) (impE (at_points agree_symmetric [he, hf, hy]) h_agree) turned_ h_a
                    in impI (concl h_a) (at_part h2 (he, hf) h_agree (for_part 1) (impE at_e a_e)) end
                | _ =>
                    let val (hw, hg) = (new_point (), new_point ())
                        val u_f = assume (updates (element hg, vf, element h1, element hw))
                        val th = with_update (he, h1, hw) (fn (hk, u_e) =>
                              let
                                val agree = impEs (at_points updates_keep_agreement [he, hf, hy, h1, hw, hk, hg]) [h_agree, u_e, u_f]
                                val a1 = element h2
                                val same' = same_assignment (element hk, element hg)
                                val or_ = impE (at_points absent_in_generalisation [hy, h1, h2]) absent_
                                val (p, q) = split_or or_
                                val at_name = let fun at_y u_ = move (fn w => case concl u_ of Node (g, _, us) => Node (g, [], List.take (us, 3) @ [w, List.last us]) | _ => w) (sym p) u_
                                              in impEs (at_points updates_at_same_name [he, hf, hy, hw, hk, hg]) [h_agree, at_y u_e, at_y u_f] end
                                val dnm' = orE2 dnm (orI1 (absent vy a1) (impEs (at_points updates_keep_sameness [he, hf, h1, hw, hk, hg]) [same_, u_e, u_f]))
                                      (orE2 or_ (orI1 (absent vy a1) at_name) (orI2 same' q))
                              in at_part h2 (hk, hg) agree dnm' (impE (at_points at_e [hw, hk]) u_e) end)
                    in renamed_to goal' (allInI (name_of hw) points (allInI (name_of hg) points (impI (concl u_f) th))) end)) end)
              | _ => raise MKTDS "truth_agrees")
          in impI (concl small) (all_points [e, f] (impIs [concl h_agree, concl h_dnm, concl h] th)) end)
        val small = assume (at_most vc vn)
      in all_points [n, y, c, e, f] (impIs (List.map concl [h_agrees, small]) (at_points (impE (at_points th [hc]) small) [he, hf])) end

    (* ---- a term r put for the variable y ----
       d is c with r for y, and f gives to y the values of r at e. *)
    val r_is_term = assume (is_term vr)
    val substitution_is_true =
      let
        val h_agree = assume (agree_outside (ve, vf, vy))
        val h_gives = assume (gives_values_of (ve, vr) (vf, vy))
        val env = in_env [(F.v2, hy), (F.z_, hn), (F.u_, hr)]
        val x_r = A.variable F.u_
        val x_v = A.variable F.v3
        fun same d u (e, f) = iff (true_of d e) (true_of u f)
        fun says u = imp (at_most u vn) (all_in d points (imps [at_most vd vn, puts (vd, u, vy, vr)]
              (all_in e points (all_in f points (imps [concl h_agree, concl h_gives] (same vd u (ve, vf)))))))
        val code = oimp (code_most xc xn) (A.forall F.y_ (oimp (code_most xd xn) (oimp (code_truth (number "says_substitution" [xd, xc, xy, x_r]))
              (A.forall F.v0 (A.forall F.v1 (oimp (code_agree_outside (xe, xf, xy)) (oimp (A.forall F.v3 (code_iff (code_value_at (xe, x_r, x_v)) (code_assigns xf xy x_v)))
                 (code_iff (code_true xd xe) (code_true xc xf)))))))))
        val th = by_size env (code, says) (fn hm => fn ih =>
          let
            val m = element hm
            val small = assume (at_most m vn)
            val small_d = assume (at_most vd vn)
            val h_put = assume (puts (vd, m, vy, vr))
            val goal = same vd m (ve, vf)
            val hs0 = [hd_, hm, hy, hr, he, hf, hn]
            (* in the case of the shape i: d is the shape of hs_d, and c the shape of hs_c *)
            fun in_shapes i (hs_d, hs_c) (e_d, e_c) inner =
              let
                val hs = hs_d @ hs_c @ hs0
                val (small_d', small') = (move (fn w => at_most w vn) e_d small_d, move (fn w => at_most w vn) e_c small)
                val (i_d, i_c) = (tarski i hs_d he small_d', tarski i hs_c hf small')
                (* the parts q of d and a of c, from the substitution, and what is said of the assignments *)
                fun at_part (h_q, h_a) (he, hf) (put_ :: ths) =
                      let val (q, a) = (element h_q, element h_a)
                          val th = impE (ih (h_a, part_is_less e_c a)) (part_most hs small' a)
                      in impEs (at_points (impEs (allInE th h_q) [part_most hs small_d' q, put_]) [he, hf]) ths end
                  | at_part _ _ _ = raise MKTDS "substitution_is_true"
                val th = F.iff_trans i_d (F.iff_trans (inner (#2 (F.sides i_d), #2 (F.sides i_c)) at_part) (turned i_c))
              in move (fn w => iff (true_of w ve) (true_of m vf)) (sym e_d) (move (fn w => iff (true_of (right_side e_d) ve) (true_of w vf)) (sym e_c) th) end
            fun equation [hp, hq, ha, hb] (e_d, e_c, put1, put2) = in_shapes 0 ([hp, hq], [ha, hb]) (e_d, e_c) (fn (says_d, says_c) => fn _ =>
                  let fun part (h_q, h_a) put_ hw = impEs (at_points put_values [he, hf, hy, hr, h_a, h_q, hw]) [r_is_term, h_agree, h_gives, put_]
                      fun way (p, q) flip = impI p (with_points_ 1 (assume p) (fn hx => fn th => intro_ q hx (fn _ =>
                            andI2 (impE (flip (part (hp, ha) put1 (hd hx))) (andE1 th)) (impE (flip (part (hq, hb) put2 (hd hx))) (andE2 th)))))
                  in iffI (way (says_d, says_c) iffE1) (way (says_c, says_d) iffE2) end)
              | equation _ _ = raise MKTDS "substitution_is_true"
            fun implication [hp, hq, ha, hb] (e_d, e_c, put1, put2) = in_shapes 1 ([hp, hq], [ha, hb]) (e_d, e_c) (fn _ => fn at_part =>
                  R.iff_imp (at_part (hp, ha) (he, hf) [put1, h_agree, h_gives], at_part (hq, hb) (he, hf) [put2, h_agree, h_gives]))
              | implication _ _ = raise MKTDS "substitution_is_true"
            (* y is absent from c, and d = c *)
            fun unchanged e_d e_c absent_ e_q =
              let fun one (he, hf, agree) = impEs (at_points truth_agrees [hn, hy, hm, he, hf])
                        [h_agrees, small, agree, orI2 (same_assignment (element he, element hf)) (move (absent vy) (sym e_c) absent_)]
                  val z = (case right_side e_c of Node (_, _, [_, z, _]) => z | _ => raise MKTDS "substitution_is_true")
                  val e_dc = trans e_d (trans (cong (fn w => shape 2 [z, w]) e_q) (sym e_c))
              in move (fn w => iff (true_of w ve) (true_of m vf)) (sym e_dc)
                   (iffI (one (he, hf, h_agree)) (one (hf, he, impE (at_points agree_symmetric [he, hf, hy]) h_agree))) end
            (* another variable z is bound, and it is absent from r *)
            fun changed [hz, hq, ha] (e_d, e_c, different_, absent_, put_) = in_shapes 2 ([hz, hq], [hz, ha]) (e_d, e_c) (fn (says_d, says_c) => fn at_part =>
                  let
                    val z = element hz
                    val not_z = let val e_ = assume (eq vy z) in notI (concl e_) (notE (impE (at_points different_are_apart [hz, hy]) different_) (sym e_)) end
                    (* q and a at the updates k of e and g of f, with the value w for z *)
                    fun updated_part hw (hk, u_e) (hg, u_f) =
                      let
                        val agree = impEs (at_points updates_keep_agreement [he, hf, hy, hz, hw, hk, hg]) [h_agree, u_e, u_f]
                        (* r has the same values at e and k, and f and g give the same to y *)
                        val e_agree = impE (at_points updates_agree [hk, he, hz, hw]) u_e
                        fun values_ (h1, h2) agree = impEs (at_points values_agree [h1, h2, hz, hr, hv]) [agree, orI2 (same_assignment (element h1, element h2)) absent_]
                        val same_r = iffI (values_ (hk, he) (impE (at_points agree_symmetric [he, hk, hz]) e_agree)) (values_ (he, hk) e_agree)
                        val kept_ = impEs (at_points updates_keep [hg, hf, hz, hw, hy, hv]) [u_f, not_z]
                        val gives' = allInI v points (F.iff_trans same_r (F.iff_trans (allInE h_gives hv) (turned kept_)))
                      in at_part (hq, ha) (hk, hg) [put_, agree, gives'] end
                    fun way (p, q) (h1, h2) use =          (* from the updates of the assignment h1 to those of h2 *)
                      let val (hw, hg) = (new_point (), new_point ())
                          val u_ = assume (updates (element hg, element h2, z, element hw))
                          val th = with_update (h1, hz, hw) (fn (hk, u') => use hw (hk, u') (hg, u_) (impE (at_points (assume p) [hw, hk]) u'))
                      in impI p (renamed_to q (allInI (name_of hw) points (allInI (name_of hg) points (impI (concl u_) th)))) end
                  in iffI (way (says_d, says_c) (he, hf) (fn hw => fn k => fn g => impE (iffE1 (updated_part hw k g))))
                          (way (says_c, says_d) (hf, he) (fn hw => fn g => fn k => impE (iffE2 (updated_part hw k g)))) end)
              | changed _ _ = raise MKTDS "substitution_is_true"
            fun generalisation hs (e_d, e_c, scopes) =
              let val (p, q) = split_or scopes
                  val [d1, a1, p1] = parts 3 q
              in orE2 scopes (unchanged e_d e_c (andE1 p) (andE2 p)) (changed hs (e_d, e_c, d1, a1, p1)) end
            (* one of d and c has the shape i *)
            fun matched i from_d shape_ =
              let
                val law = impEs (at_points (List.nth ([equations_match, implications_match, generalisations_match], i)) [hd_, hm, hy, hr]) [r_is_term, h_put]
                val either = (case concl law of Node (_, _, [either, _]) => either | _ => raise MKTDS "substitution_is_true")
                val th = impE law (case either of Node (_, _, [p, q]) => if from_d then orI1 q (renamed_to p shape_) else orI2 p (renamed_to q shape_) | _ => raise MKTDS "")
              in if i = 2 then with_points_ 3 th (fn hs => fn th => let val [e_d, e_c, scopes] = parts 3 th in generalisation hs (e_d, e_c, scopes) end)
                 else with_points_ 4 th (fn hs => fn th => let val [e_d, e_c, p1, p2] = parts 4 th in (if i = 0 then equation else implication) hs (e_d, e_c, p1, p2) end) end
            fun by_truth from_d =
              let val (h1, h2, small) = if from_d then (hd_, he, small_d) else (hm, hf, small)
                  val h = assume (true_of (element h1) (element h2))
                  val some = impEs (at_points true_has_shape [hn, h1, h2]) [h_agrees, small, h]
                  fun go i th = (case concl th of
                        Node ("Or", _, [p, q]) => orE2 th (go i (assume p)) (go (i + 1) (assume q)) | _ => matched i from_d th)
              in impI (concl h) (impE ((if from_d then iffE1 else iffE2) (go 0 some)) h) end
            val th = iffI (by_truth true) (by_truth false)
            val th = allInI d points (impIs [concl small_d, concl h_put] (all_points [e, f] (impIs [concl h_agree, concl h_gives] th)))
          in impI (concl small) th end)
        val (small, small_d) = (assume (at_most vc vn), assume (at_most vd vn))
        val h_put = assume (puts (vd, vc, vy, vr))
        val th = impEs (allInE (impE (at_points th [hc]) small) hd_) [small_d, h_put]
        val th = impEs (at_points th [he, hf]) [h_agree, h_gives]
      in all_points [n, y, r, c, d, e, f] (impIs (List.map concl [h_agrees, r_is_term, small, small_d, h_put, h_agree, h_gives]) th) end
  end
end;
