(* program/mktds/mktds_base_proofs.ML: the pedestal and the theorems of BASE, loaded with a record of each proof, for mktds_from_base.ML.
   [WHY] One library, loaded with PolyML.use: the files of BASE load nothing themselves, and here they mean the BasePedestal of
   mktds_base_recorder.ML. *)
use "shared/libs/display_name.ML";
val () = PolyML.use "shared/libs/marked_names.ML";
val () = PolyML.use "base/base_pedestal.ML";
val () = PolyML.use "mktds/mktds_base_recorder.ML";
val () = PolyML.use "base/base_deduction.ML";
val () = PolyML.use "base/base_theorems.ML";
val () = PolyML.use "base/base_trees.ML";
val () = PolyML.use "base/base_prover.ML";
val () = PolyML.use "base/base_print.ML";
val () = PolyML.use "base/class_prover.ML";
val () = PolyML.use "base/base_library.ML";
val () = PolyML.use "base/base_syntax.ML";
val () = PolyML.use "base/base_reader.ML";
val () = PolyML.use "base/base_pairs.ML";
