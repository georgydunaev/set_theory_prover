(* program/mktds/mktds_listed_provability.ML: section 4.1 of S. Artemov, arXiv:2403.12272, for each extension of PA by axioms that a program p lists: it
   proves its own consistency scheme: for each number x, "x is no proof of falsity in this theory" is provable in this theory. Untrusted: every theorem
   is a value of MKTDSPedestal.thm. Choices: mktds_program_runs.ML.dev.md. *)
use "mktds/mktds_extension_listed_proofs.ML";
use "mktds/mktds_consistency_selector.ML";
structure MKTDSListedProvability =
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
    structure PR = MKTDSProgramRuns
    structure T = MKTDSTreePrograms
    open MKTDSExtensionArithmetic MKTDSExtensionTruths MKTDSExtensionRules MKTDSExtensionInversion MKTDSExtensionProofs MKTDSExtensionQuotations MKTDSExtensionTrees
         MKTDSExtensionProvability MKTDSExtensionSubstitution MKTDSExtensionReflection MKTDSExtensionRulesProvable MKTDSExtensionNumerals MKTDSExtensionNumeralSums
         MKTDSExtensionNamed MKTDSExtensionTuples MKTDSExtensionSmaller MKTDSExtensionRefutation MKTDSExtensionInstances MKTDSExtensionOpenFormulas MKTDSOpenProvability
         MKTDSExtensionListedProofs
    open MKTDSExtensionTuples.Words
    val [hr, hr', hs] = List.take (R.closed_variables, 3)                    (* s stands for the quotation of the program p *)
    val [r, r', s] = List.map element [hr, hr', hs]
    val hp = assume (mem (Var (V "p")) M.trees)
    val (k, n) = (V "k", V "n")
    val [vk, vn] = List.map Var [k, n]
    fun absent_from h x = E.not_free_in (is_set [] x) h
    val given_absent = fn x => absent_from_r x :: absent_from hs x :: step_facts
    val number_s = opaque_code (fn x => [absent_from hs x]) (R.over [] s)
  in
    (* ---- the formulas ----
       s is the number of a program p. n_ is a proof of the formula with the number r from the axioms that p lists; the formula with the number c is provable
       from them; and, for a formula with the variable n_, it is provable from them at the numeral of n_. *)
    val (code_s, code_r, code_c) = (Var (V "s"), Var (V "r"), Var (V "c"))
    val () = List.app define_term
      [("code_listed_proof_of", ["s", "r"], code_truth (number "says_listed_proof" [xn, code_s, code_r])),
       ("code_listed_provable", ["s", "c"], R.exists F.t_ (code_truth (number "says_listed_proof" [v F.t_, code_s, code_c]))),
       ("code_listed_provable_at", ["s", "r"], R.exists F.u_ (sy "code_and" [sy "code_numeral_number" [F.pa_pair (v F.u_) xn],
          sy "code_listed_provable" [code_s, number "code_for_term" [code_r, v F.u_]]]))]
    val () = constructors := !constructors @ ["code_listed_proof_of", "code_listed_provable", "code_listed_provable_at"]
    fun listed_proof_of (s, r) = sy "code_listed_proof_of" [s, r]
    fun code_listed_provable (s, c) = sy "code_listed_provable" [s, c]
    fun code_listed_provable_at (s, r) = sy "code_listed_provable_at" [s, r]
    fun some_numeral (p, a, n) = ex_in k points (conj (numeral vk n) (listed_provable (p, symbol "code_for_term" [a, vk])))
    val () = define_form ("isListedProvableAtNumeral", ["h", "p", "a", "n"], some_numeral (Var (V "p"), va, vn))
    fun listed_provable_at (p, a) n = sy "isListedProvableAtNumeral" [vh_, p, a, n]
    val () = atom "code_listed_proof_of" (fn _ => fn _ => fn th => th)
    val () = atom "code_listed_provable" (fn env => fn [s, c] => symbol_for (listed_provable (closed_value_of env s, closed_value_of env c)) | _ => raise MKTDS "code_listed_provable")
    val () = atom "code_listed_provable_at" (fn env => fn [s, r] => symbol_for (listed_provable_at (closed_value_of env s, closed_value_of env r) (value_at_n env))
                                                     | _ => raise MKTDS "code_listed_provable_at")

    fun name_of_quotation (hr, number_) ht = (* |- the quotation of r is a name of r, for r the quotation of the tree ht *)
      let val (r, u) = (element hr, element ht)
          val tr = #tree (number_ : predicate)
          val e = point_of_quotation (r, ht)
          val hq = truth [tr, ht] ("says_quotation", [r, u]) [move (fn w => MKTDSJudgements.quotes w u) (sym (assume (own (r, u)))) (andE2 (allInE Pr.quotation_of_tree ht))]
          val (pr, pa) = (tree_point_in tr, tree_point_in ht)
      in move (fn w => named (element pr) w) (sym e) (use_law quotation_is_named [pr, pa] [element pr, element pa] [hq]) end

    (* ---- each n_ is no proof of falsity, or this has a proof ---- *)
    val hbot = M.tree [] code_bot
    fun scheme_of (s, r) = oneg (listed_proof_of (s, r))
    val each_number_is_no_proof =      (* p in trees. PA proves: "n_ is no proof of falsity from the axioms that p lists" is provable from these axioms at the numeral of n_.
         r is the quotation of falsity, r' that of this formula, and s that of p *)
      let
        val c = scheme_of (s, r)
        val statement = number "says_listed_proof" [xx, s, r]
        val at_c = opaque_code given_absent (R.over [] c)
        val said_ = theorem_about [at_c, number_r, number_s, truth_] ("aiai", code_all_ [n1] (oimp (oneg (of_term truth_ statement)) (of_term at_c xx)))
              (fn ([hx, _], [h, e]) => (fn q => refute q (fn yes =>
                 let val u = symbol "says_listed_proof" [element hx, P.point s, P.point r]
                     val p = (case concl h of Node (_, _, [p]) => p | _ => raise MKTDS "each_number")
                     val yes = move (fn w => proves_listed (w, P.point s, P.point r)) e yes
                     val z = fresh () val e' = assume (eq (Var z) u)
                 in notE h (renamed_to p (allInI z points (impI (concl e') (move is_true (sym e') yes)))) end)) | _ => raise MKTDS "each_number")
        val e = trans (point_of_quotation (r, hbot)) (point_of_tree_term [] code_bot)
        val e' = point_of_quotation (r', plain_tree (R.over [] c))
        val ep = point_of_quotation (s, hp)
        val (pr, ps) = (tree_point_in (#tree number_r), tree_point_in (#tree number_s))
        val (name_r, name_s) = (name_of_quotation (hr, number_r) hbot, name_of_quotation (hs, number_s) hp)
        val tp = move tree (sym ep) (is_tree hp)
        val q0 = P.point s
        val (_, th) = open_theorem (code_listed_provable_at (s, r')) (fn hn => fn q => cut_members (at_points numerals_exist [hn], fn (hk, kk) =>
          let
            val hs = [hk, hn, pr, ps, point_theorem hr, point_theorem hs, tree_point_in (#tree at_c)]
            val n = element hn
            val u = symbol "says_listed_proof" [n, q0, P.point r]
            val t = symbol "number_says_listed_proof" [element hk, element ps, element pr]
            val name_n = name_of_numeral hs kk
            val instance_ = symbol "code_for_term" [#point at_c, element hk]
            val ti = true_tree hs [#is_tree (numeral_term hs kk), is_tree (#tree at_c)] instance_
            fun yes h = use_law falsity_gives_listed hs [n, q0, instance_] [ti, move (fn w => proves_listed (n, q0, w)) e h]
            fun no h =
              let val th = follow [at_c, number_r, number_s, truth_] hs said_ [name_n] [use_law untrue_is_refuted_at hs [u, t] [h, name_by hs [name_n, name_s, name_r] (t, u)]]
              in use_law provable_is_listed_provable hs [q0, instance_] [tp, ti, th] end
            val th = two_cases (proves_listed (n, q0, P.point r)) yes no
            val goal = listed_provable_at (q0, #point at_c) n
            val th = folded_ goal (exInI k (conj (numeral vk n) (listed_provable (q0, symbol "code_for_term" [#point at_c, vk]))) hk (andI2 kk th))
          in renamed_to q (move (fn w => listed_provable_at (q0, w) n) (sym e') th) end))
      in allInI (V "p") M.trees (for_closed [hr, hr', hs] (impIs [own (r, code_bot), own (r', c), own (s, element hp)] th)) end
    (* what PA proves, each of these theories proves *)
    val hprog = assume (mem (Var (V "p")) T.programs)
    val the_theory = PR.listed_theory (Var (V "p"))
    val arithmetic_is_in_listed_theory =
      let
        val h = assume (proves A.pa vc)
        val e = unfold [] the_theory
        val stays = move (sub A.pa) (sym e) (allE (PR.listed_axioms (Var (V "p"))) (allE A.pa (allIs [V "d", V "z"] MKTDSAddedAxioms.old_axioms_stay)))
      in allI (V "p") (allI c (impI (concl h) (MKTDSProofCodes.with_proof h (fn (w, hw) => proves_intro
           (impEs (at [Var w, vc, A.pa, the_theory] (MKTDSArithmeticLaws.renamed MKTDSSelectorProofs.more_axioms)) [stays, hw]))))) end
    fun in_listed_theory p th = case concl th of Node (_, _, [_, q]) => impE (allE q (allE p arithmetic_is_in_listed_theory)) th | _ => raise MKTDS "in_listed_theory"
    val formula_is_plain = for_closed [hr, hr', hs] (R.over [] (scheme_of (s, r)))
    fun at_programs th = allInI (V "p") T.programs (th (allInE PR.programs_are_trees hprog))
    val listed_scheme_in_arithmetic =
      at_programs (fn tp => at_quotations (allInE each_number_is_no_proof tp)
        [hbot, plain_tree (List.foldl (fn (h, th) => allInE th h) formula_is_plain [closed_number (quotation_number hbot), E.closed_numeral E.zero_numeral, closed_number (quotation_number tp)]), tp])
    (* p in programs. PA with the axioms that p lists proves: "n_ is no proof of falsity in this theory" is provable in this theory at the numeral of n_ *)
    val listed_theory_proves_consistency_scheme = at_programs (fn _ => in_listed_theory (Var (V "p")) (allInE listed_scheme_in_arithmetic hprog))
  end
end;
