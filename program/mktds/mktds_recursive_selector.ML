(* program/mktds/mktds_recursive_selector.ML: the selector for the consistency of PA is primitive recursive: one program gives for each numeral n the least
   proof in PA of "n is no proof of falsity". Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_decision_programs.ML.dev.md. *)
use "mktds/mktds_least_proof_search.ML";
structure MKTDSRecursiveSelector = MKTDSLeastProofSearch (MKTDSArithmeticProofNotion);
