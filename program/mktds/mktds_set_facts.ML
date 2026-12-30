(* program/mktds/mktds_set_facts.ML: the facts about sets, pairs and the empty class on which the proofs of side conditions rest
   (mktds_side_conditions.ML). Untrusted: a result is a theorem of the pedestal of MKTDS. *)
use "mktds/mktds_from_base.ML";
structure MKTDSSetFacts =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction
    val (a, b, c, d) = (V "a", V "b", V "c", V "d")
    val (va, vb, vc, vd) = (Var a, Var b, Var c, Var d)
    val zero = sy "empty_class" []
    fun one t = sy "singleton" [t]
    fun pair s t = sy "pair" [s, t]
    fun closed xs ps q = List.foldr (fn (x, p) => all x p) (imps ps q) xs
    structure B = BaseLanguage
    fun from_base p s = convert p (MKTDSFromBase.theorem s)
    fun not_equal s t = neg (eq s t)
  in
    (* ---- facts about sets ---- *)
    val empty_is_set = from_base (set zero) BasePairs.empty_is_set
    val pair_is_set = from_base (closed [a, b] [set va, set vb] (set (pair va vb))) BasePairs.pair_set
    val pair_injective =
      from_base (closed [a, b, c, d] [set va, set vb, set vc, set vd, eq (pair va vb) (pair vc vd)] (conj (eq va vc) (eq vb vd)))
        BasePairs.pair_inj
    val singleton_is_set = from_base (closed [a] [set va] (set (one va))) BasePairs.singleton_set
    val zero_is_not_one = impE (from_base (imp (set zero) (not_equal zero (one zero))) BasePairs.one_not_zero) empty_is_set
    val pair_is_not_empty =
      let
        val (a', b') = (B.v "a", B.v "b")
        val p = B.pair a' b'
        val h = BaseTrees.assume (B.set a')
        val elements = BaseTrees.allE B.empty (BaseTrees.allE p BasePairs.eq_mem)
        val th = BaseTableau.by [B.singleton_def] [elements, BaseTrees.impE (BaseTrees.allE a' BasePairs.singleton_set) h]
                   (B.neg (B.eq p B.empty))
      in from_base (closed [a, b] [set va] (not_equal (pair va vb) zero))
           (BaseTrees.allI "a" (BaseTrees.allI "b" (BaseTrees.impI (B.set a') th))) end
  end
end;
