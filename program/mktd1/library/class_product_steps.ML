(* Steps with members of a class product (mktd1/theories/cardinal_products.mktd1) for the SML files. *)
use "mktd1/theories/cardinal_products.mktd1";
use "mktd1/library/size_steps.ML";
structure ClassProduct = struct
local
  open GlobVar ThmWithPrf SeqKit DunaevPairRules CardinalKit CardinalMaps
in
  fun prod (A,B) = EInject (HC (CpSymbol ("ClassProduct", false, [lo A, lo B])))
  fun prodParts c = case c of
      EInject (HC (CpSymbol ("ClassProduct",_,[EInject (HLO (VClass A)),EInject (HLO (VClass B))]))) => (A,B)
    | _ => err "not a class product"

  fun pairIn ma mb =
    let val (a,A) = dest_in (concl ma) and (b,B) = dest_in (concl mb)
    in bwd (allE (Mktd1Reader.theorem "thm_pair_in_class_product") [A,B,a,b]) (both ma mb) end
  (* m : z in A x B  ==>  {first : pr1 z in A, second : pr2 z in B, whole : z = (pr1 z, pr2 z)} *)
  fun projections m =
    let val (z,P) = dest_in (concl m)
        val (A,B) = prodParts P
        val h = use (allE (Mktd1Reader.theorem "lem_class_product_projections") [A,B,z]) m
    in {first = andE1 h, second = andE1 (andE2 h), whole = andE2 (andE2 h)} end
  (* (a, b) = (c, d)  ==>  a = c,  b = d *)
  fun pairSplit same = let val h = equalParts same in (andE1 h,andE2 h) end
  (* u, v in products with equal projections are equal *)
  fun samePair mu mv e1 e2 =
    eqTrans (at (#whole (projections mu)) e1) (eqTrans (equalPairs e1 e2) (eqSym (at (#whole (projections mv)) e1)))
  (* Same cardinality from two injections. *)
  fun sameSize xy yx =
    let val (a,b) = leParts xy
    in use (use (allE (Mktd1Reader.theorem "thm_cantor_bernstein") [a,b]) xy) yx end
  fun sizeParts e =
    let val (a,b) = dest_eq (concl e)
        fun k t = case t of EInject h => valOf (destCHCard h) | _ => err "cardinality"
        val h = fwd (allE (Mktd1Reader.theorem "thm_cardinality_eq_iff") [k a,k b]) e
    in (andE1 h,andE2 h) end
end
end;
