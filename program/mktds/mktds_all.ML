(* program/mktds/mktds_all.ML: loads MKTDS in order. Only mktds_pedestal.ML is trusted; BASE serves as a source of proofs, which
   the pedestal of MKTDS checks again. Load after shared/libs/000_use_all_libs.ML, from program/. *)
use "mktds/mktds_pedestal.ML";
use "shared/libs/display_name.ML";
use "mktds/mktds_print.ML";
use "mktds/mktds_deduction.ML";
use "mktds/mktds_schemes.ML";
use "base/base_pedestal.ML";
use "mktds/mktds_base_recorder.ML";
use "base/base_deduction.ML";
use "base/base_theorems.ML";
use "base/base_trees.ML";
use "base/base_prover.ML";
use "base/base_pairs.ML";
use "mktds/mktds_from_base.ML";
use "mktds/mktds_side_conditions.ML";
use "mktds/mktds_reader.ML";
use "mktds/mktds_prover.ML";
use "mktds/mktds_proof_codes.ML";
use "mktds/mktds_selector_proofs.ML";
use "mktds/mktds_truth_classes.ML";
use "mktds/mktds_arithmetic.ML";
use "mktds/mktds_arithmetic_equations.ML";
use "mktds/mktds_theory_towers.ML";
use "mktds/mktds_metalemma_verifier.ML";
use "mktds/mktds_arithmetic_bounds.ML";
use "mktds/mktds_theorems.ML";
