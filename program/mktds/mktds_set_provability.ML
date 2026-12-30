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
    val [hr, hr', _] = R.closed_variables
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
    val other_numbers_are_refuted =      (* |- for each point n that is no proof of r: PA proves "n_ is no proof of r" at the numeral of n_ *)
      let
        val c = scheme_of r
        val statement = number "says_set_proof" [xx, r]
        val at_c = opaque_code given_absent (R.over [] c)
        val said_ = theorem_about [at_c, number_r, truth_] ("aiai", code_all_ [n1] (oimp (oneg (of_term truth_ statement)) (of_term at_c xx)))
              (fn ([hx, _], [h, e]) => (fn q => refute q (fn yes =>
                 let val u = symbol "says_set_proof" [element hx, P.point r]
                     val p = (case concl h of Node (_, _, [p]) => p | _ => raise MKTDS "refuted")
                     val yes = move (fn w => proves_set (w, P.point r)) e yes
                     val z = fresh () val e' = assume (eq (Var z) u)
                 in notE h (renamed_to p (allInI z points (impI (concl e') (move is_true (sym e') yes)))) end)) | _ => raise MKTDS "refuted")
      in (at_c, said_) end
  end
end;
