(* program/mktds/mktds_refuted_steps.ML: PA refutes each step to a number that is not true, one theorem for each rule (mktds_extension_refutation.ML). Untrusted:
   every theorem is a value of MKTDSPedestal.thm. Choices: mktds_complete_extensions.ML.dev.md. *)
use "mktds/mktds_extension_refutation.ML";
structure MKTDSRefutedSteps =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure J = MKTDSJudgements
    open MKTDSExtensionArithmetic MKTDSExtensionTruths MKTDSExtensionRules MKTDSExtensionInversion MKTDSExtensionProofs MKTDSExtensionQuotations MKTDSExtensionTrees
         MKTDSExtensionProvability MKTDSExtensionSubstitution MKTDSExtensionReflection MKTDSExtensionRulesProvable MKTDSExtensionNumerals MKTDSExtensionNumeralSums
         MKTDSExtensionNamed MKTDSExtensionTuples
    open MKTDSExtensionTuples.Words
    val (a, b, k, n, p, s, t) = (V "a", V "b", V "k", V "n", V "p", V "s", V "t")
    open MKTDSExtensionSmaller MKTDSExtensionRefutation
  in
    fun named_error (r : J.rule) f x = f x handle MKTDS m => raise MKTDS (#name r ^ ": " ^ m)
    val steps_are_refuted = List.map (fn (r, c, p) => (r, p, named_error r step_is_refuted (r, c, p))) no_steps
  end
end;
