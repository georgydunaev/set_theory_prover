(* program/mktds/mktds_listed_selector.ML: section 4.1 of S. Artemov, arXiv:2403.12272, for each theory of PA and axioms that a program p lists: the selector for its
   consistency scheme is primitive recursive, and PA proves that it gives the least proof. Untrusted: every theorem is a value of MKTDSPedestal.thm.
   Choices: mktds_program_runs.ML.dev.md. *)
use "mktds/mktds_least_proof_search.ML";
use "mktds/mktds_least_proofs.ML";
use "mktds/mktds_listed_proof_notion.ML";
structure MKTDSListedSelector =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure R = MKTDSExtensionTruth
    structure Least = MKTDSLeastProofs (MKTDSListedProofNotion)
    structure Search = MKTDSLeastProofSearch (MKTDSListedProofNotion)
    val p = V "p"
    val hp = assume (mem (Var p) MKTDSTreePrograms.programs)
    val is_a_tree = allInE MKTDSProgramRuns.programs_are_trees hp
    (* the theorem for the program p, from one for the tree p *)
    fun for_programs th = allInI p MKTDSTreePrograms.programs (impE (impI (hd (List.map concl MKTDSListedProofNotion.programs)) th) is_a_tree)
    (* PA proves "n_ is no proof of falsity in this theory" to be provable in it at the numeral of n_; so there is exactly one least proof *)
    val total =
      let
        val scheme = allInE MKTDSListedProvability.listed_scheme_in_arithmetic hp
      in impE (List.foldl (fn (h, th) => allInE th h) (MKTDSArithmeticLaws.renamed Least.everywhere_exactly_one)
                 [Search.statement_quotation, MKTDSExtensionTrees.quotation_closed is_a_tree]) scheme end
  in
    val listed_selector_is_primitive_recursive = for_programs Search.selector_is_primitive_recursive
    val listed_selector_gives_least_proofs = for_programs Search.selector_gives_least_proofs
    val least_listed_proof_is_unique = for_programs Search.least_consistency_proof_is_unique
    val listed_selector_is_total = for_programs total
  end
end;
