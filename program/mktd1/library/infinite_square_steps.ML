(* Steps with injections of infinite classes, for the proofs that are still in Standard ML. The laws are proved in
   theories/cardinal_infinite_squares.mktd1. *)
use "mktd1/library/ordinal_arithmetic_steps.ML";
use "mktd1/theories/cardinal_infinite_squares.mktd1";
use "mktd1/library/class_product_steps.ML";
use "mktd1/library/class_sum_steps.ML";
structure InfiniteSquares = struct
local
  open GlobVar ThmWithPrf SeqKit VonNeumannStageKit OrdinalIterationKit OrdinalArithmeticKit CardinalKit
in
  val oneOm = succOm zeroOm
  (* same : 0 = 1 ==> Bot *)
  fun zeroOne same =
    let val g = gl_of same
    in negE (lift g (allE (Mktd1Reader.theorem "lem_empty_set_has_no_member") [emp])) (rw (eqSym same) (In emp emp) (lift g (selfInSucc zeroSet))) end
  (* A <~ C, B <~ D  ==>  A x B <~ C x D *)
  fun productLe ac bd =
    let val (A,C) = leParts ac and (B,D) = leParts bd
        val g = gl_of (both ac bd)
    in use (use (allE (Mktd1Reader.theorem "thm_class_product_monotone") [A,B,C,D]) (lift g ac)) (lift g bd) end
  (* omega <~ X  ==>  X x X <~ X *)
  fun squareLe inf =
    use (allE (Mktd1Reader.theorem "lem_infinite_square_injects") [#2 (leParts inf)]) inf
end
end;
