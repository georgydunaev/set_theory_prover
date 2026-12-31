(* program/mktds/mktds_values_agreement.ML: only the values of its free variables matter for a code; and when a bounded quantification is true in a complete
   extension. Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_formula_levels.ML.dev.md. *)
use "mktds/mktds_extension_sentences.ML";
use "mktds/mktds_formula_levels.ML";
structure MKTDSValuesAgreement =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure F = MKTDSArithmeticFormulas
    structure Fr = MKTDSFreshNames
    structure K = MKTDSArithmeticBounds
    structure L = MKTDSFormulaLevels
    structure Model = MKTDSArithmeticModel
    structure P = MKTDSExtensionPoints
    structure R = MKTDSExtensionTruth
    structure V' = MKTDSMetalemmaVerifier
    structure W = MKTDSExtensionValues
    val (c, d, r, s, t, m, v, w, y, z) = (V "c'", V "d'", V "r'", V "s'", V "t'", V "m'", V "v'", V "w'", V "y'", V "z'")
    val [vc, vd, vr, vs, vt, vm, vv, vw, vy, vz] = List.map Var [c, d, r, s, t, m, v, w, y, z]
    val codes = V'.codes
    val (set_of, element, row, update) = (A.member_set, A.element, Model.row, Model.update)
    val zero_set = is_set [] zero
  in
    local
      val [r, s, z] = List.map V ["r_1", "s_1", "z_1"]           (* [WHY] names of their own, so that terms with r, s and z can be put into the theorem *)
      val [vr, vs, vz] = List.map Var [r, s, z]
    in
    fun agree_on c r s = all_set z (disj (eq (row r vz) (row s vz)) (not_free vz c))
    val free_values_matter =        (* all c in codes. for all sets r and s with the same values for the variables free in c: with_values(c, r) =
                                       with_values(c, s) *)
      let
        fun claim c = all r (all s (imps [set vr, set vs, agree_on c vr vs] (eq (W.with_values c vr) (W.with_values c vs))))
        val (sr, ss) = (assume (set vr), assume (set vs))
        fun enter c th = allIs [r, s] (impIs [set vr, set vs, agree_on c vr vs] th)
        fun given_ c = assume (agree_on c vr vs)
        fun use i (hr, hs, h) = impEs (alls [set_name hr, set_name hs] i) [hr, hs, h]
        val sz = assume (set vz)
        val same_z = eq (row vr vz) (row vs vz)
        fun parts_ i built sets us h = V'.part_of V'.not_free_parts [vz] i built sets us h
        fun part (c, sets) (f, goal) = allSetI z (orE2 (allSetE (given_ c) sz) (orI1 goal (assume same_z)) (orI2 same_z (f (assume (not_free vz c)))))
      in K.code_induction claim
        [Fr.leaf (fn hy =>
           let val yy = element hy val c = A.variable yy val sy_ = set_of hy
               val same = eq (row vr yy) (row vs yy)
               val both = orE2 (allSetE (given_ c) sy_) (assume same)
                     (raa same (notE (V'.part_of V'.not_free_parts [yy] 0 V'.built_var [sy_] [yy] (assume (not_free yy c))) (refl yy)))
               fun e hs = at_with [sy_, hs] [yy, set_name hs] W.values_of_variable
           in enter c (trans (e sr) (trans (cong (W.value_or yy) both) (sym (e ss)))) end),
         Fr.leaf (fn hy =>
           let fun e hs = at_with [set_of hy, hs] [element hy, set_name hs] W.values_of_constant in enter (code_const (element hy))
                 (trans (e sr) (sym (e ss))) end),
         K.binary (fn (ha, i1) => fn (hb, i2) =>
           let val (a, b) = (element ha, element hb) val c = code_app a b val sets = [set_of ha, set_of hb]
               fun both h = parts_ 1 V'.built_app (sz :: sets) [a, b] h
               val e1 = use i1 (sr, ss, part (c, sets) (andE1 o both, not_free vz a))
               val e2 = use i2 (sr, ss, part (c, sets) (andE2 o both, not_free vz b))
               fun e hs = at_with (sets @ [hs]) [a, b, set_name hs] W.values_of_application
           in enter c (trans (e sr) (trans (trans (cong (fn w => code_app w (W.with_values b vr)) e1) (cong (code_app (W.with_values a vs)) e2))
                 (sym (e ss)))) end),
         K.binder (fn hy => fn (ha, i) =>
           let val (yy, a) = (element hy, element ha) val c = code_bind yy a val sets = [set_of hy, set_of ha]
               val old = allSetE (given_ c) sz
               val (r', s') = (W.kept vr yy, W.kept vs yy)
               fun sets3 hs = [zero_set, hs, set_of hy]
               val same = eq (row r' vz) (row s' vz)
               val p = disj same (not_free vz a)
               val th = two_cases (eq vz yy)
                 (fn e => let fun at_y hs = trans (cong (row (W.kept (set_name hs) yy)) e) (at_with (sets3 hs) [set_name hs, yy, zero] Model.update_same)
                          in orI1 (not_free vz a) (trans (at_y sr) (sym (at_y ss))) end)
                 (fn no => let fun other hs = impE (at_with (sz :: sets3 hs) [set_name hs, yy, zero, vz] Model.update_other) no
                   in orE2 old (orI1 (not_free vz a) (trans (other sr) (trans (assume same_z) (sym (other ss)))))
                        (let val h = parts_ 2 V'.built_bind (sz :: sets) [yy, a] (assume (not_free vz c)) in by [h, no] p end) end)
               val e = use i (W.kept_set sr (set_of hy), W.kept_set ss (set_of hy), allSetI z th)
               fun e' hs = at_with (sets @ [hs]) [yy, a, set_name hs] W.values_of_binder
           in enter c (trans (e' sr) (trans (cong (code_bind yy) e) (sym (e' ss)))) end)] end
    end
    (* |- with_values(c, s with m for y) = with_values(c, s), if y is not free in c *)
    fun value_stays hc hs (hy, sm) no =
      let val (c, s, y, m) = (element hc, set_name hs, set_name hy, set_name sm)
          val z = V "z_1" val vz = Var z
          val sz = assume (set vz)
          val s1 = update s y m
          val sets = [hs, hy, sm]
          val same = eq (row s1 vz) (row s vz)
          val th = allSetI z (two_cases (eq vz y) (fn e => orI2 same (move (fn w => not_free w c) (sym e) no))
                (fn no => orI1 (not_free vz c) (impE (at_with (sz :: sets) [s, y, m, vz] Model.update_other) no)))
      in impEs (alls [s1, s] (allInE free_values_matter hc)) [at_with sets [s, y, m] Model.update_is_set, hs, th] end

    (* ---- "for all y and z, if y + z = t then d" ----
       m is the value of the bound t. *)
    val holds_bounded_all =
      let
        val (hy, hz) = (assume (mem vy R.plain), assume (mem vz R.plain))
        val (ht, hd_) = (assume (mem vt (L.bounds_for vy vz)), assume (mem vd R.plain_codes))
        val [ht', apart, no_y, no_z] = parts 4 (A.out_of ht)
        val (t_term, t_plain) = L.plain_term_parts ht'
        val hs = assume (R.assignment vs)
        val value_ = assume (R.has_value vt vs vm)
        val (hv, hw) = (assume (mem vv P.points), assume (mem vw P.points))
        val [sy_, sz, st, sd, sv, sw] = List.map set_of [hy, hz, ht, hd_, hv, hw]
        val ss = R.set_of_assignment hs
        val s1 = update vs vy vv
        val s2 = update s1 vz vw
        val h1 = R.updated hs sy_ hv
        val h2 = R.updated h1 sz hw
        val (ss1, ss2) = (R.set_of_assignment h1, R.set_of_assignment h2)
        val (yy, zz) = (A.variable vy, A.variable vz)
        val (py, pz) = (L.plain_variable hy, L.plain_variable hz)
        val sum = A.plus yy zz
        val c = oimp (A.equal sum vt) vd
        fun plain_ u = R.over [hy, hz, t_plain, hd_, py, pz] u
        val code = R.plain_is_code o plain_
        val t_code = P.term_code t_term
        val e_t = trans (value_stays t_code ss1 (sz, sw) no_z) (value_stays t_code ss (sy_, sv) no_y)
        val t_value = close_def_with [] (R.has_value vt s2 vm) (move (fn w => conj (mem w A.terms) (eq (P.point w) vm)) (sym e_t) (open_def_with [] value_))
        val row_y = trans (impE (at_with [ss1, sz, sw, sy_] [s1, vz, vw, vy] Model.update_other) apart) (at_with [ss, sy_, sv] [vs, vy, vv] Model.update_same)
        val row_z = at_with [ss1, sz, sw] [s1, vz, vw] Model.update_same
        val y_value = impEs (allInE (allSetE (allE s2 R.value_of_variable) sy_) hv) [h2, row_y]
        val z_value = impEs (allInE (allSetE (allE s2 R.value_of_variable) sz) hw) [h2, row_z]
        val sum_value = impEs (alls [vv, vw] (at_with [set_of (code yy), set_of (code zz), ss2] [yy, zz, s2] R.value_of_sum)) [y_value, z_value]
        val i_eq = impEs (alls [P.sum vv vw, vm] (at_with [set_of (code sum), st, ss2] [sum, vt, s2] R.holds_equation)) [sum_value, t_value]
        val i_c = F.iff_trans (impE (allE s2 (allInE (allInE R.holds_implication (code (A.equal sum vt))) (code vd))) h2)
              (R.iff_imp (i_eq, MKTDSExtensionArithmetic.iff_same (R.holds vd s2)))
        fun quantified (hx, c, h, x) i = F.iff_trans (R.renamed_all x (impE (allE (R.assignment_name h)
              (allInE (allInE R.holds_universal hx) (plain_ c))) h)) (R.all_iff (x, i))
        val th = quantified (hy, A.forall vz c, hs, v) (quantified (hz, c, h1, w) i_c)
        val u = sy F.bounded_all [vy, vz, vt, vd]
        val th = move (fn w => iff (R.holds w vs) (#2 (F.sides th))) (sym (unfold [] u)) th
      in allInI y R.plain (allInI z R.plain (allInI t (L.bounds_for vy vz) (allInI d R.plain_codes (allIs [s, m] (impIs [concl hs, concl value_] th))))) end
  end
end;
