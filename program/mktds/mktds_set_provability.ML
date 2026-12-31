(* program/mktds/mktds_set_provability.ML: ZF with the numbers of PA, set_theory, proves its own consistency scheme: for each number x, "x is no proof of
   falsity in set_theory" is provable in set_theory. Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_set_theory.ML.dev.md. *)
use "mktds/mktds_extension_set_proofs.ML";
use "mktds/mktds_consistency_selector.ML";
structure MKTDSSetProvability =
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
    structure ST = MKTDSSetTheory
    open MKTDSExtensionArithmetic MKTDSExtensionTruths MKTDSExtensionRules MKTDSExtensionInversion MKTDSExtensionProofs MKTDSExtensionQuotations MKTDSExtensionTrees
         MKTDSExtensionProvability MKTDSExtensionSubstitution MKTDSExtensionReflection MKTDSExtensionRulesProvable MKTDSExtensionNumerals MKTDSExtensionNumeralSums
         MKTDSExtensionNamed MKTDSExtensionTuples MKTDSExtensionSmaller MKTDSExtensionRefutation MKTDSExtensionInstances MKTDSExtensionOpenFormulas MKTDSOpenProvability
         MKTDSExtensionSetProofs
    open MKTDSExtensionTuples.Words
    val [hr, hr'] = List.take (R.closed_variables, 2)
    val [r, r'] = List.map element [hr, hr']
    val (k, n) = (V "k", V "n")
    val [vk, vn] = List.map Var [k, n]
    val given_absent = fn x => absent_from_r x :: step_facts
  in
    (* ---- the formulas ----
       n_ is a proof in set_theory of the formula with the number r; the formula with the number c is provable in set_theory; and, for a formula with the
       variable n_, it is provable there at the numeral of n_. *)
    val () = List.app define_term
      [("code_set_proof_of", ["r"], code_truth (number "says_set_proof" [xn, Var (V "r")])),
       ("code_set_provable", ["c"], R.exists F.t_ (code_truth (number "says_set_proof" [v F.t_, vc]))),
       ("code_set_provable_at", ["r"], R.exists F.u_ (sy "code_and" [sy "code_numeral_number" [F.pa_pair (v F.u_) xn],
          sy "code_set_provable" [number "code_for_term" [Var (V "r"), v F.u_]]]))]
    val () = constructors := !constructors @ ["code_set_proof_of", "code_set_provable", "code_set_provable_at"]
    fun set_proof_of r = sy "code_set_proof_of" [r]
    fun code_set_provable c = sy "code_set_provable" [c]
    fun code_set_provable_at r = sy "code_set_provable_at" [r]
    fun some_numeral (a, n) = ex_in k points (conj (numeral vk n) (set_provable (symbol "code_for_term" [a, vk])))
    val () = define_form ("isSetProvableAtNumeral", ["h", "a", "n"], some_numeral (va, vn))
    fun set_provable_at a n = sy "isSetProvableAtNumeral" [vh_, a, n]
    val () = atom "code_set_proof_of" (fn _ => fn _ => fn th => th)
    val () = atom "code_set_provable" (fn env => fn [c] => symbol_for (set_provable (closed_value_of env c)) | _ => raise MKTDS "code_set_provable")
    val () = atom "code_set_provable_at" (fn env => fn [r] => symbol_for (set_provable_at (closed_value_of env r) (value_at_n env)) | _ => raise MKTDS "code_set_provable_at")

    (* ---- each n_ is no proof of falsity, or this has a proof ---- *)
    val hbot = M.tree [] code_bot
    val scheme_of = fn r => oneg (set_proof_of r)
    val each_number_is_no_proof =        (* PA proves "n_ is no proof of falsity" is provable in set_theory at the numeral of n_. r is the quotation of falsity, r' that of this formula *)
      let
        val c = scheme_of r
        val statement = number "says_set_proof" [xx, r]
        val at_c = opaque_code given_absent (R.over [] c)
        val said_ = theorem_about [at_c, number_r, truth_] ("aiai", code_all_ [n1] (oimp (oneg (of_term truth_ statement)) (of_term at_c xx)))
              (fn ([hx, _], [h, e]) => (fn q => refute q (fn yes =>
                 let val u = symbol "says_set_proof" [element hx, P.point r]
                     val p = (case concl h of Node (_, _, [p]) => p | _ => raise MKTDS "each_number")
                     val yes = move (fn w => proves_set (w, P.point r)) e yes
                     val z = fresh () val e' = assume (eq (Var z) u)
                 in notE h (renamed_to p (allInI z points (impI (concl e') (move is_true (sym e') yes)))) end)) | _ => raise MKTDS "each_number")
        val e = trans (point_of_quotation (r, hbot)) (point_of_tree_term [] code_bot)
        val e' = point_of_quotation (r', plain_tree (R.over [] c))
        val pr = tree_point_in (#tree number_r)
        val name_r = name_of_r hbot
        val (_, th) = open_theorem (code_set_provable_at r') (fn hn => fn q => cut_members (at_points numerals_exist [hn], fn (hk, kk) =>
          let
            val hs = [hk, hn, pr, point_theorem hr, tree_point_in (#tree at_c)]
            val n = element hn
            val u = symbol "says_set_proof" [n, P.point r]
            val t = symbol "number_says_set_proof" [element hk, element pr]
            val name_n = name_of_numeral hs kk
            val instance_ = symbol "code_for_term" [#point at_c, element hk]
            val ti = true_tree hs [#is_tree (numeral_term hs kk), is_tree (#tree at_c)] instance_
            fun yes h = use_law falsity_gives_all hs [n, instance_] [ti, move (fn w => proves_set (n, w)) e h]
            fun no h =
              let val th = follow [at_c, number_r, truth_] hs said_ [name_n] [use_law untrue_is_refuted_at hs [u, t] [h, name_by hs [name_n, name_r] (t, u)]]
              in use_law provable_is_set_provable hs [instance_] [ti, th] end
            val th = two_cases (proves_set (n, P.point r)) yes no
            val goal = set_provable_at (#point at_c) n
            val th = folded_ goal (exInI k (conj (numeral vk n) (set_provable (symbol "code_for_term" [#point at_c, vk]))) hk (andI2 kk th))
          in renamed_to q (move (fn w => set_provable_at w n) (sym e') th) end))
      in for_closed [hr, hr'] (impIs [own (r, code_bot), own (r', c)] th) end
    (* what PA proves, set_theory proves *)
    val arithmetic_is_in_set_theory =
      let
        val h = assume (proves A.pa vc)
        val e = unfold [] ST.set_theory
        val stays = move (sub A.pa) (sym e) (allE ST.coded_axioms (allE A.pa (allIs [V "d", V "z"] MKTDSAddedAxioms.old_axioms_stay)))
      in allI c (impI (concl h) (MKTDSProofCodes.with_proof h (fn (w, hw) => proves_intro
           (impEs (at [Var w, vc, A.pa, ST.set_theory] (MKTDSArithmeticLaws.renamed MKTDSSelectorProofs.more_axioms)) [stays, hw])))) end
    fun in_set_theory th = case concl th of Node (_, _, [_, q]) => impE (allE q arithmetic_is_in_set_theory) th | _ => raise MKTDS "in_set_theory"
    val proofs_of_set_theory =           (* all sets c. set_theory proves c <-> some w is a proof of c from the axioms for sets, as the judgement says it *)
      let
        val sc = assume (set vc)
        val th = allSetE (impE (allE ST.coded_axioms (allE A.pa MKTDSAddedAxioms.deduction_theorem)) A.arithmetic_is_theory) sc
        val th = move (fn w => iff (proves w vc) (#2 (F.sides th))) (sym (unfold [] ST.set_theory)) th
        val (p, q) = F.sides th
        val w = fresh ()
        val some = ex w (ST.set_proof (Var w) vc)
        val h = assume some
        val out = impI q (members (assume q, fn (hk, th) => MKTDSProofCodes.with_proof th (fn (u, hu) =>
              exI w (ST.set_proof (Var w) vc) (pair (Var u) (element hk)) (ST.set_proof_intro (Var u, element hk, vc) [hk, hu]))))
        val back = impI some (obtain h (fn (_, th) => obtain (open_def th) (fn (_, th) => obtain th (fn (k, th) =>
              let val [_, hk, hu] = parts 3 th
                  val body = (case q of Node (_, [x], [_, p]) => (x, p) | _ => raise MKTDS "proofs_of_set_theory")
              in exInI (#1 body) (#2 body) hk (proves_intro hu) end))))
      in allSetI c (F.iff_trans th (iffI out back)) end
    val formula_is_plain = for_closed [hr] (R.over [] (scheme_of r))
    val set_theory_proves_consistency_scheme =       (* set_theory proves: "n_ is no proof of falsity in set_theory" is provable in set_theory at the numeral of n_ *)
      in_set_theory (at_quotations each_number_is_no_proof [hbot, plain_tree (allInE formula_is_plain (closed_number (quotation_number hbot)))])
  end
end;
