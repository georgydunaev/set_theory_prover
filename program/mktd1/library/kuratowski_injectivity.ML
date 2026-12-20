(* Ordinary unordered pairing suffices for this encoding in a pair-closed
   class. Its cancellation law needs set components. *)
local
  open GlobVar ThmWithPrf SeqKit
  fun kpair a b = EInject (CHSymClass "opairK" [a,b])
  fun split fm = case fm of EInject (HP (TpAnd pair)) => pair | _ => err "conjunction"
  fun branches t f g = let
    val (a,b) = dest_or (concl t)
    val context = gl_of t
    in orE t (f (hyp (a :: context) a)) (g (hyp (b :: context) b)) end
  fun memberLeft a b setA = bwd (elem def_upair_cert [a,b] a)
    (andI setA (orI1 (Eq a b) (eqRefl (gl_of setA) a)))
  fun memberRight a b setB = bwd (elem def_upair_cert [a,b] b)
    (andI setB (orI2 (Eq b a) (eqRefl (gl_of setB) b)))
  fun setPair a b setA setB =
    andE1 (use (allE (EqSubst.freshen (Mktd1Reader.theorem "thm_unordered_set_pair")) [a,b]) (andI setA setB))
  fun pairFacts a b setA setB = let
    val aa = up (a,a) and ab = up (a,b)
    val raw = up (aa,ab)
    val code = kpair a b
    val rule = unf def_kuratowski_pair_cert [a,b]
    val index = rw (eqSym rule) (In aa code) (memberLeft aa ab (setPair a a setA setA))
    val body = rw (eqSym rule) (In ab code) (memberRight aa ab (setPair a b setA setB))
    fun alternatives m =
      let val (z,_) = dest_in (concl m)
      in andE2 (fwd (elem def_upair_cert [aa,ab] z) (rw rule (In z raw) m)) end
    fun first m = let
      val (z,_) = dest_in (concl m)
      fun member b eq = rw (eqSym eq) (In a z) (memberLeft a b (lift (gl_of eq) setA))
      in branches (alternatives m) (member a) (member b) end
    fun flatten m inside = let
      val (z,_) = dest_in (concl m)
      val (t,_) = dest_in (concl inside)
      fun decode second eq = andE2 (fwd (elem def_upair_cert [a,second] t)
        (rw eq (In t (up (a,second))) (lift (gl_of eq) inside)))
      fun indexCase eq = branches (decode a eq) (orI1 (Eq t b)) (orI1 (Eq t b))
      in branches (alternatives m) indexCase (decode b) end
  in {index=index,body=body,first=first,flatten=flatten,tail=memberRight a b setB} end

  val law = let
    val a = EVar va and b = EVar vb and c = EVar vc and d = EVar vd
    val condition = And (And (Set a) (Set b)) (And (Set c) (Set d))
    val equal = Eq (kpair a b) (kpair c d)
    val g = [equal,condition]
    val sets = hyp g condition
    val left = pairFacts a b (andE1 (andE1 sets)) (andE2 (andE1 sets))
    val right = pairFacts c d (andE1 (andE2 sets)) (andE2 (andE2 sets))
    val eq = hyp g equal
    val aInCC = #first left (rw (eqSym eq) (In (up (c,c)) (kpair a b)) (#index right))
    val first = branches (andE2 (fwd (elem def_upair_cert [c,c] a) aInCC)) (fn t => t) (fn t => t)
    val bOptions = #flatten right (rw eq (In (up (a,b)) (kpair c d)) (#body left)) (#tail left)
    val dOptions = #flatten left (rw (eqSym eq) (In (up (c,d)) (kpair a b)) (#body right)) (#tail right)
    val second = branches bOptions (fn bc =>
      branches (lift (gl_of bc) dOptions)
        (fn da => eqTrans (lift (gl_of da) bc)
             (eqTrans (eqSym (lift (gl_of da) first)) (eqSym da))) eqSym) (fn bd => bd)
  in allI va (allI vb (allI vc (allI vd (impI (impI (andI first second)))))) end
in
  val lem_kuratowski_pair_injective = DefGen.verify "lem_kuratowski_pair_injective" law
end;
