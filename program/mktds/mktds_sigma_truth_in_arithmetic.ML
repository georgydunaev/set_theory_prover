(* program/mktds/mktds_sigma_truth_in_arithmetic.ML: Peano arithmetic proves for each formula c of the level Sigma_n: sigma_truth(n) says of c and a list of
   its variables what c says; the same for Pi_n; and falsity is never true. Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices:
   mktds_formula_levels.ML.dev.md. *)
use "mktds/mktds_variable_list_values.ML";
structure MKTDSSigmaTruthInArithmetic =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure F = MKTDSArithmeticFormulas
    structure Fr = MKTDSFreshNames
    structure K = MKTDSArithmeticBounds
    structure L = MKTDSFormulaLevels
    structure M = MKTDSArithmeticNumbers
    structure Model = MKTDSArithmeticModel
    structure P = MKTDSExtensionPoints
    structure Pr = MKTDSProvability
    structure R = MKTDSExtensionTruth
    val some_member = MKTDSExtensionSets.some_member
    structure W = MKTDSTheoryTowers
    open MKTDSExtensionArithmetic MKTDSExtensionRules MKTDSExtensionTrees MKTDSExtensionNumerals MKTDSEvaluationFormulas MKTDSEvaluationTruth
         MKTDSValuesAgreement MKTDSSigmaTruth MKTDSVariableLists MKTDSVariableListValues
    val zero = MKTDSProofCodes.zero
    val (a, c, m, n, q, r, t, y, z) = (V "a'", V "c'", V "m'", V "n'", V "q'", V "r'", V "t'", V "y'", V "z'")
    val [va, vc, vm, vn, vq, vr, vt, vy, vz] = List.map Var [a, c, m, n, q, r, t, y, z]
    val (set_of, omega, row, update, n_) = (A.member_set, W.omega, Model.row, Model.update, F.n_)
    val hn = assume (mem vn omega)
    val hr = assume (R.assignment vr)
    val hm = point_of vm
    val sz = assume (set vz)
    val pair_ = R.point_pair
    (* a closed theorem with the names of its bound variables without primes. [WHY] in the proofs the names must differ from those of older theorems *)
    fun unprimed th =
      let
        fun name (V x) = V (String.translate (fn #"'" => "" | c => String.str c) x)
        fun go (Node (f, bs, es)) = Node (f, List.map name bs, List.map go es) | go (Var x) = Var (name x) | go e = e
      in renamed_to (go (concl th)) th end
  in
    (* ---- the formula "c is true, with the values of the variables in the list t" ---- *)
    fun with_list c t = F.pa_pair (Pr.quotation c) t
    fun says_true truth_ c t = sy "code_for_term" [truth_, with_list c t]
    val closed_ = hd R.closed_variables                (* [WHY] a closed term in the place of the quotation; the tools for codes know it as a variable *)
    val r_ = element closed_
    fun at_quotation hc th = allInE (allInI (case r_ of Var x => x | _ => raise MKTDS "at_quotation") E.closed_terms th) (quotation_closed hc)
    val hc = assume (mem vc M.trees)
    val ht = assume (mem vt L.plain_terms)
    val argument_is_plain =
      let val q_plain = L.plain_term (allInE E.closed_terms_are_terms closed_) (R.over [] r_)
      in allInI c M.trees (allInI t L.plain_terms (at_quotation hc (L.plain_term_of [q_plain, ht] (F.pa_pair r_ vt)))) end
    val argument_without_n =
      let val h = assume (not_free n_ vt)
          val th = L.absent_from [closed_, ht, E.not_free_in (is_set [] n_) closed_, h] n_ (F.pa_pair r_ vt)
      in allInI c M.trees (allInI t L.plain_terms (impI (concl h) (at_quotation hc th))) end
    val said_is_plain =
      let val ha = assume (mem va R.plain_codes)
      in allInI a R.plain_codes (allInI t L.plain_terms (R.over [ha, #2 (L.plain_term_parts ht)] (sy "code_for_term" [va, vt]))) end
    val level_has_trees = fn own => fn (hn, hc) => M.code_tree (R.plain_is_code (allInE (open_def (own (allInE L.levels_are_plain hn))) hc))

    (* ---- in a complete extension ----
       n in omega, c in the level, t a list of variables with all that are free in c: at an assignment with points for these variables,
       "c is true with the values of t" holds <-> c holds *)
    fun is_said (truth_, own, level) (hn, hc, h_list, h_covers) hr h_valued =
      let
        val (n, c, t, r) = (element hn, element hc, element h_list, R.assignment_name hr)
        val c_tree = level_has_trees own (hn, hc)
        val c_code = R.plain_is_code (allInE (open_def (own (allInE L.levels_are_plain hn))) hc)
        val f = truth_ n
        val f_plain = own (allInE truths_are_plain hn)
        val b = with_list c t
        val b_term = allInE (allInE argument_is_plain c_tree) (term_of_list h_list)
        val b_code = R.plain_is_code (#2 (L.plain_term_parts b_term))
        val b_no = impE (allInE (allInE argument_without_n c_tree) (term_of_list h_list)) (without_n h_list)
        val sr = R.set_of_assignment hr
        val n_name = R.is_plain n_
        val n_set = is_set [] n_
        val u = says_true f c t
        val e_u = R.definition u
        val equation = A.equal (A.variable n_) b
        val eq_code = R.plain_is_code (R.over [#2 (L.plain_term_parts b_term)] equation)
        val f_code = R.plain_is_code f_plain
        val body_plain = R.over [#2 (L.plain_term_parts b_term), f_plain] (oimp equation f)
        fun with_e (he, th) = obtain (andE2 th) (fn (_, h) =>
          let
            val (hg, same) = (andE1 h, andE2 h)
            val s = (case concl hg of Node (_, _, [_, _, s]) => s | _ => raise MKTDS "is_said")
            val known_ = [value_of_quotation hr c_tree, andE1 th]
            fun leaf w = List.find (fn h => (case concl h of Node (_, _, [_, w', _, _]) => w' = w | _ => false)) known_
            val b_value = R.value_from (leaf, [set_of h_list, set_of (quotation_closed c_tree)], sr) b
            val v = R.value_name b_value
            val hv = point [tree_point_in c_tree, he] v
            val said_c = R.holds c s
            (* at the point m for n_ *)
            val each =
              let
                val r_m = update r n_ vm
                val h_rm = R.updated hr n_set hm
                val s_rm = R.set_of_assignment h_rm
                val same_b = value_stays b_code sr (n_set, set_of hm) b_no
                val b_value' = close_def_with [] (R.has_value b r_m v)
                      (move (fn w => conj (mem w A.terms) (eq (P.point w) v)) (sym same_b) (open_def_with [] b_value))
                val row_n = at_with [sr, n_set, set_of hm] [r, n_, vm] Model.update_same
                val n_value = impEs (allInE (allSetE (allE r_m R.value_of_variable) n_set) hm) [h_rm, row_n]
                val i_eq = impEs (at_with [is_set [n_set] (A.variable n_), set_of b_term, s_rm] [A.variable n_, b, r_m, vm, v] R.holds_equation)
                      [n_value, b_value']
                val i_imp = impE (allE r_m (allInE (allInE R.holds_implication eq_code) f_code)) h_rm
                val e = assume (eq vm v)
                val in_level = allE r_m (allE s (allInE (allInE (own (allInE truths_say_truth hn)) hc) he))
                val i_truth = impI (concl e) (impEs in_level [hg, h_rm, trans row_n e])
              in allInI m points (by [i_eq, i_imp, i_truth] (iff (R.holds (oimp equation f) r_m) (imp (eq vm v) said_c))) end
            val i_all = impE (allE r (allInE (allInE R.holds_universal n_name) body_plain)) hr
            val all_ = right_side i_all
            val out = impI all_ (impE (impE (iffE1 (allInE each hv)) (allInE (assume all_) hv)) (refl v))
            val back = let val h = assume said_c
                       in impI said_c (renamed_to all_ (allInI m points (impE (iffE2 (allInE each hm)) (impI (eq vm v) h)))) end
            val i_u = move (fn w => iff (R.holds w r) said_c) (sym e_u) (F.iff_trans i_all (iffI out back))
            (* c has the same value at r and at s *)
            val ss = R.set_of_assignment (assignment_given hg)
            val agree = allSetI z (orE2 (allSetE same sz)
                  (orI2 (eq (row r vz) (row s vz)) (impE (allSetE (open_def h_covers) sz) (assume (not_free vz t))))
                  (orI1 (not_free vz c) (assume (eq (row r vz) (row s vz)))))
            val z1 = V "z_1"                              (* the name in agree_on *)
            val e_c = impEs (allE s (allE r (allInE free_values_matter c_code))) [sr, ss, allSetI z1 (allSetE agree (assume (set (Var z1))))]
            fun in_h s = let val w = R.holds c s in iffI (unfold [] w) (fold [] w) end
            val i_c = F.iff_trans (move (fn w => iff (R.holds c r) (mem w vh_)) e_c (in_h r)) (symmetric_iff (in_h s))
          in F.iff_trans i_u (symmetric_iff i_c) end)
      in cut_members (impEs (allE r (allInE lists_have_values h_list)) [hr, h_valued], with_e) end
    val sigma_ = (sigma_truth, fn th => andE1 th, L.sigma)
    val pi_ = (pi_truth, fn th => andE2 th, L.pi)
    val said_in_extensions =
      let fun one (k as (truth_, own, level)) =
            let val hc = assume (mem vc (level vn)) val h_list = assume (mem vt lists) val h_covers = assume (covers vt vc)
                val h_valued = assume (valued vr vt)
            in allInI c (level vn) (allInI t lists (allI r (impIs [concl h_covers, concl hr, concl h_valued]
                  (is_said k (hn, hc, h_list, h_covers) hr h_valued)))) end
      in allInI n omega (andI2 (one sigma_) (one pi_)) end

    (* ---- in Peano arithmetic ---- *)
    fun said_plain (truth_, own, level) (hn, hc, h_list) =         (* |- "c is true with the values of t" in plain_codes *)
      allInE (allInE said_is_plain (own (allInE truths_are_plain hn))) (allInE (allInE argument_is_plain (level_has_trees own (hn, hc))) (term_of_list h_list))
    (* |- PA proves u, from |- u in plain_codes and |- u holds at r, for each r with points for the variables of t *)
    fun proved h_list hu th =
      let val u = element hu
          val h_valued = assume (valued vr (element h_list))
          val i = impE (allInE (allInE true_for_all_values h_list) hu) (allI r (impIs [concl hr, concl h_valued] (th h_valued)))
      in MKTDSExtensionProvability.by_completeness (R.plain_is_code hu) (impE (iffE1 (R.holds_is_member (R.plain_is_code hu))) i) end
    fun meaning th hs = impE (allE vr (List.foldl (fn (h, th) => allInE th (R.plain_is_code h)) th hs)) hr
    (* n in omega: for each formula c of the level and each list t of variables with all that are free in c,
       PA proves: c is true with the values of t <-> c *)
    val truth_is_correct =
      let
        fun one (k as (_, own, level)) =
          let
            val hc = assume (mem vc (level vn)) val h_list = assume (mem vt lists) val h_covers = assume (covers vt vc)
            val (ha, hb) = (said_plain k (hn, hc, h_list), allInE (open_def (own (allInE L.levels_are_plain hn))) hc)
            val (a, b) = (element ha, element hb)
            val (p, q) = (oimp a b, oimp b a)
            fun plain_ u = R.over [ha, hb] u
            fun at_r h_valued =
              let val th = by [meaning R.holds_conjunction [plain_ p, plain_ q], meaning R.holds_implication [ha, hb], meaning R.holds_implication [hb, ha],
                               is_said k (hn, hc, h_list, h_covers) hr h_valued] (R.holds (sy "code_and" [p, q]) vr)
              in move (fn w => R.holds w vr) (sym (R.definition (code_iff a b))) th end
          in allInI c (level vn) (allInI t lists (impI (concl h_covers) (proved h_list (plain_ (code_iff a b)) at_r))) end
      in unprimed (allInI n omega (andI2 (one sigma_) (one pi_))) end
    val bot_has_each_level =
      let fun at_ e = move (mem code_bot) (sym e) L.bot_is_bounded
          fun step hn h = let val both = allInE L.levels_grow hn in andI2 (allInE (open_def (andE1 both)) (andE1 h))
                (allInE (open_def (andE2 both)) (andE2 h)) end
      in allInI n omega (W.natural_induction (n, conj (mem code_bot (L.sigma vn)) (mem code_bot (L.pi vn)))
            (andI2 (at_ L.sigma_begins) (at_ L.pi_begins)) step hn) end
    (* n in omega: PA proves for each list t of variables: falsity is not true with the values of t *)
    val falsity_is_not_true =
      let
        fun one (k as (_, own, _)) =
          let
            val hc = own (allInE bot_has_each_level hn) val h_list = assume (mem vt lists)
            val h_covers = close_def_with [z] (covers vt code_bot) (allSetI z (impI (not_free vz vt) (L.absent_from [sz] vz code_bot)))
            val ha = said_plain k (hn, hc, h_list)
            val no = impE (allE vr R.holds_falsity) hr
            fun at_r h_valued = by [meaning R.holds_negation [ha], is_said k (hn, hc, h_list, h_covers) hr h_valued, no] (R.holds (oneg (element ha)) vr)
          in allInI t lists (proved h_list (R.over [ha] (oneg (element ha))) at_r) end
      in unprimed (allInI n omega (andI2 (one sigma_) (one pi_))) end

    (* ---- each formula has a list ----
       [WHY] without it the condition on t in truth_is_correct could be one that no t satisfies. *)
    fun with_names p = let val l = V "l'" in ex_in l lists (all_set z (p (not_free vz (Var l)))) end
    val lists_can_be_joined =
      let
        val (t1, t2) = (V "t1'", V "t2'") val (v1, v2) = (Var t1, Var t2)
        val h2 = assume (mem v2 lists)
        fun p u = with_names (fn no => imp no (conj (not_free vz u) (not_free vz v2)))
        val at_0 = some_member (p A.pa_zero) h2 (allSetI z (let val h = assume (not_free vz v2) in impI (concl h)
              (andI2 (L.absent_from [sz] vz A.pa_zero) h) end))
        val hy = assume (mem vy listed_names)
        fun step (ht, ih) = cut_members (ih, fn (h3, th) =>
          let val u = longer_list vy (element h3)
              val h = assume (not_free vz u)
              val (no, h') = names_of_longer (hy, set_of h3, sz) h
              val both = impE (allSetE th sz) h'
          in some_member (p (longer_list vy vt)) (one_more (hy, h3))
               (allSetI z (impI (concl h) (andI2 (not_in_longer (hy, term_of_list ht, sz) (no, andE1 both)) (andE2 both)))) end)
      in allInI t2 lists (list_induction p at_0 step) end
    val lists_cover_formulas =    (* c a formula over the plain names without n_ as a free variable: some t in variable_lists has all variables that
                                     are free in c *)
      let
        val not_n = assume (neg (eq vz n_))
        fun p u = with_names (fn no => imps [concl not_n, no] (not_free vz u))
        fun enter t th = allSetI z (impIs [concl not_n, not_free vz t] th)
        fun absent facts u = E.given (sz :: List.mapPartial (fn h => case concl h of Node ("In", _, _) => SOME (set_of h) | _ => NONE) facts)
              (MKTDSExtensionReflection.absent_in facts vz u)
        val cases =
          [Fr.leaf (fn hy =>
             let val y = element hy val u = A.variable y
                 fun other no = L.absent_from [sz, hy, no] vz u
             in two_cases (eq y n_)
                  (fn e => some_member (p u) empty_list (enter A.pa_zero (other (notI (eq vz y) (notE not_n (trans (assume (eq vz y)) e))))))
                  (fn no => let val h_listed = is_listed (hy, no)
                                val own = assume (not_free vz (longer_list y A.pa_zero))
                            in some_member (p u) (one_more (h_listed, empty_list)) (enter (longer_list y A.pa_zero)
                                 (other (#1 (names_of_longer (h_listed, set_of empty_list, sz) own)))) end) end),
           Fr.leaf (fn hy => some_member (p (code_const (element hy))) empty_list (enter A.pa_zero (absent [hy] (code_const (element hy))))),
           K.binary (fn (ha, i1) => fn (hb, i2) => cut_members (i1, fn (h1, n1) => cut_members (i2, fn (h2, n2) =>
             cut_members (allInE (allInE lists_can_be_joined h2) h1, fn (h3, n3) =>
               let val (a, b) = (element ha, element hb)
                   val both = impE (allSetE n3 sz) (assume (not_free vz (element h3)))
                   val facts = [ha, hb, impEs (allSetE n1 sz) [not_n, andE1 both], impEs (allSetE n2 sz) [not_n, andE2 both]]
               in some_member (p (code_app a b)) h3 (enter (element h3) (absent facts (code_app a b))) end)))),
           K.binder (fn hy => fn (ha, i) => cut_members (i, fn (h1, n1) =>
             let val u = code_bind (element hy) (element ha)
             in some_member (p u) h1 (enter (element h1) (absent [hy, ha, impEs (allSetE n1 sz) [not_n, assume (not_free vz (element h1))]] u)) end))]
        val hc = assume (mem vc R.plain_codes)
        val h_no = assume (not_free n_ vc)
        val th = cut_members (allInE (Fr.induction_over R.plain p cases) hc, fn (h1, th) =>
          let val h = assume (not_free vz (element h1))
              val th = two_cases (eq vz n_) (fn e => move (fn w => not_free w vc) (sym e) h_no) (fn no => impEs (allSetE th sz) [no, h])
          in some_member (ex_in t lists (covers vt vc)) h1 (close_def_with [z] (covers (element h1) vc) (allSetI z (impI (concl h) th))) end)
      in unprimed (allInI c R.plain_codes (impI (concl h_no) th)) end
  end
end;
