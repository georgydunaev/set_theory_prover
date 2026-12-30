(* program/mktds/mktds_extension_conditions.ML: each true number is reflected (mktds_extension_true_numbers.ML), and so the third condition of Hilbert, Bernays and Loeb for PA.
   Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_complete_extensions.ML.dev.md. *)
use "mktds/mktds_extension_true_numbers.ML";
structure MKTDSExtensionConditions =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure F = MKTDSArithmeticFormulas
    structure M = MKTDSArithmeticNumbers
    structure P = MKTDSExtensionPoints
    structure Pr = MKTDSProvability
    structure R = MKTDSExtensionTruth
    structure TP = MKTDSTreeProofs
    open MKTDSExtensionArithmetic MKTDSExtensionTruths MKTDSExtensionRules MKTDSExtensionInversion MKTDSExtensionProofs MKTDSExtensionQuotations
         MKTDSExtensionTrees MKTDSExtensionProvability MKTDSExtensionSubstitution MKTDSExtensionReflection MKTDSExtensionRulesProvable
    val v = A.variable
    val r_ = element R.closed_variable
    val point_in_r = allInE P.point_in (allInE E.closed_terms_are_terms R.closed_variable)
    val point_r = P.point r_
    open MKTDSExtensionTrueNumbers
  in
    (* ---- the third condition ---- *)
    val x_ = F.x_
    val proved_is_provable =           (* for each closed term r, PA proves: for all x, if T holds for "x is a proof of r", r is provable *)
      let
        val c = A.forall x_ (oimp (for_term (number "says_proof" [v x_, r_])) (Pr.provable r_))
        val hc = R.over [] c
        val i = R.reading (R.environment_of []) c
        val q = right_side i
        val (x, given_, goal) = (case q of Node (_, [x], [_, Node (_, _, [p, q])]) => (x, p, q) | _ => raise MKTDS "proved_is_provable")
        val hx = point_of (Var x)
        val h = assume given_
        val n = symbol "says_proof" [Var x, point_r]
        val p = impE (allInE h (point [hx, point_in_r] n)) (refl n)
        val holds_ = impE (iffE2 provable_reading) (provable_by hx p)
        val said = impE (iffE1 (R.reading (R.environment_of []) (Pr.provable r_))) holds_
        val th = allInI x points (impI given_ (renamed_to goal said))
        val th = E.given [A.member_set R.closed_variable] (shown (proved_by_completeness hc (impE (iffE2 i) th)))
      in allInI (V "r") E.closed_terms (andI2 (E.given [A.member_set R.closed_variable] hc) th) end
    val third_derivability_condition =              (* all sets a. PA proves box(a) --> box(box(a)) *)
      let
        val sa = assume (set va)
        val ta = TP.part_tree sa
        val a = TP.part va
        val r = Pr.quotation a
        val closed_r = closed_number (quotation_number ta)
        val t_r = M.code_tree (R.plain_is_code (allInE R.closed_are_plain closed_r))
        val both = allInE proved_is_provable closed_r
        val pb = move (fn w => mem w R.plain_codes) (box_def va) (box_is_plain sa)
        val b = Pr.provable r
        val t_b = M.code_tree (R.plain_is_code pb)
        val (whole, plain_whole) = (andE2 both, andE1 both)
        val code = element plain_whole
        val ts = [T_tree, t_r, t_b]
        val start = move provable_point (point_of_tree_term ts code) (impE (allInE theorem_is_provable (M.code_tree (R.plain_is_code plain_whole))) whole)
        val (hA, hr) = (tree_point_in ta, tree_point_in t_r)
        val hb = tree_point_in t_b
        val quoted_a = truth [t_r, ta] ("says_quotation", [r, a]) [andE2 (allInE Pr.quotation_of_tree ta)]
        val no_r = E.not_free_in (is_set [] x_) closed_r
        val nx = name_point x_
        fun apart c no tc = (tree_point c, truth [tc] ("says_absent", [x_, c]) [no], truth [tc] ("says_tree", [c]) [])
        val opaque = [T_opaque nx, apart r no_r t_r, apart b (absent_in (no_r :: step_facts) x_ b) t_b]
        val pa_ = box_is_plain sa
        val sb = A.member_set pa_
        val pbb = box_is_plain sb
        val th = holds_by_implication (pa_, pbb) (fn h =>
          with_proof (impE (iffE1 (box_meaning sa)) h) (fn (hf, p) =>
            let
              val (tf, _) = trees_of_proof hf hA p
            in cut_members (impE (at_points quotations_exist [hf]) tf, fn (hq, h) =>
              let
                val q = quoted_from [hf] hq h
                val hs = [hq, hf, hA, hr, hb, tree_point_in T_tree]
                val ih = impE (allInE true_is_reflected (point hs (element (point hs (case concl p of Node (_, _, [_, n]) => n | _ => raise MKTDS "third_derivability_condition"))))) p
                val inst = instantiated hs q (fn _ => opaque) start
                val t = (case concl inst of Node (_, _, [_, Node (_, _, [_, Node (_, _, [_, _, t]), _])]) => t | _ => raise MKTDS "third_derivability_condition")
                val n = (case concl p of Node (_, _, [_, n]) => n | _ => raise MKTDS "third_derivability_condition")
                val hq' = quote_by hs [h, quoted_a, #is_tree q, tf, truth [t_r] ("says_tree", [r]) [], truth [ta] ("says_tree", [a]) []] (t, n)
                val th = detached hs inst [use_reflected hs ih hq']                                (* the point of b is provable *)
                val th = move (fn w => provable_point (tree_point w)) (sym (box_def va)) th
                val th = move (fn w => provable_point (tree_point w)) (sym (TP.is_part (M.code_tree (R.plain_is_code pa_)))) th
              in impE (iffE2 (box_meaning sb)) th end) end))
      in allSetIs [V "a"] (E.given (sb :: List.map A.member_set [closed_r, ta, t_r, t_b]) (shown (proved_by_completeness (plain_implication (pa_, pbb)) th))) end
  end
end;
