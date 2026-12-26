(* examples/tutorial/mktd1_wrong_proof.ML
   A proof step the pedestal rejects: andE1 needs a conjunction, and h is a membership.
   bash tools/mktd1_check.sh examples/tutorial/mktd1_wrong_proof.ML   (exit code 1) *)
local
  open GlobVar ThmWithPrf SeqKit
  val z = EVar vz and A = EVar vA
in
val t_wrong =
  let val h = In z A
  in DefGen.verify "t_wrong" (impI (andE1 (hyp [h] h))) end
end;
