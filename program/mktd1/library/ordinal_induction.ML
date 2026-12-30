(* Membership induction on ON for proofs in SML, by lem_ordinal_induction at the class {k | property k}. *)
use "mktd1/theories/mktd1_reader.ML";
use "mktd1/library/seq_kit.ML";
use "mktd1/theories/ordinal_comparison.mktd1";
use "mktd1/theories/mktd1_reader.ML";
local
  open GlobVar ThmWithPrf SeqKit
in
  (* step onA earlier : |- property a, from onA : a in ON and earlier : (z in a |- z in a) |-> |- property z.
     Result: base |- forall resultVar. resultVar in ON --> property resultVar *)
  fun ordinalInduction base resultVar property step =
    let
      val kv = DefGen.fresh_var ()
      val stages = CKappa (ClassBound kv (property (EVar kv)))
      val rule = allE (Mktd1Reader.theorem "lem_ordinal_induction") [stages]
      val (av,body) = dest_fora (#1 (dest_impl (concl rule)))
      val a = EVar av
      val (ordinal,rest) = dest_impl body
      val below = #1 (dest_impl rest)
      val g = below :: ordinal :: base
      fun earlier member =
        let val t = #1 (dest_in (concl member))
        in andE2 (fwd (kappa_iff stages t) (use (allE (lift (gl_of member) (hyp g below)) [t]) member)) end
      val onA = hyp g ordinal
      val closed = allI av (impI (impI (bwd (kappa_iff stages a) (andI (in_set onA) (step onA earlier)))))
      val all = use (lift base rule) closed
      val t = EVar resultVar
      val gg = In t on :: base
    in allI resultVar (impI (andE2 (fwd (kappa_iff stages t) (subE (lift gg all) (hyp gg (In t on)))))) end
end;
