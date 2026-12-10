(* Cantor's diagonal argument for the universal class. If f injected V into
   a set B, form the subset D of B containing y exactly when y is outside
   every set x with f(x) = y. Then f(D) belongs to D exactly when it does not. *)
local
  open GlobVar ThmWithPrf SeqKitBase
  val B = EVar vB
  val comparison = EInject (HPLessEq (eSets,B))
  val bInV = In B eSets
  val gl = [comparison,bInV]
  val injection = fwd (unf def_card_lesseq_cert [eSets,B]) (hyp gl comparison)
  val fv = DefGen.fresh_var ()
  val f = EVar fv
  fun at x = EInject (CHValOf (f,x))
  fun forall v p = Fora (TyVariable_id (v,TClass)) p

  val absurd = exE_as fv injection (fn witness =>
    let
      val g = witness :: gl
      val mapping = fwd (unf def_class_map_cert [f,eSets,B]) (andE1 (hyp g witness))
      val domain = eq_sub2 (andE2 (andE1 mapping))
      val range = andE2 mapping
      val single = andE2 (fwd (unf def_injective_cert [f]) (andE2 (hyp g witness)))
      val setValues = fwd (unf def_set_valued_cert [f])
        (andE2 (fwd (unf def_class_function_cert [f]) (andE1 (andE1 mapping))))

      val xv = DefGen.fresh_var () and yv = DefGen.fresh_var ()
      val x = EVar xv and y = EVar yv
      val bound = ClassBound yv (And (In y B)
        (forall xv (Impl (In x eSets) (Impl (Eq (at x) y) (Neg (In y x))))))
      val d = CKappa bound
      val diagonal = allI yv (ComprAx bound)
      val subContext = In y d :: g
      val dSubB = subI d B yv (andE1 (andE2 (fwd (allE diagonal [y]) (hyp subContext (In y d)))))
      val setB = andE1 (fwd (elem def_universal_class_cert [] B) (hyp g bInV))
      val setD = use (allE (Thm.HeredityAx (DefGen.fresh_lvar ()) (DefGen.fresh_lvar ())) [d,B])
                     (andI dSubB setB)
      val dInV = bwd (elem def_universal_class_cert [] d) (andI setD (lift g (A13 (cx []))))
      val dInDom = subE domain dInV
      val value = at d
      val setValue = use (allE setValues [d]) dInDom
      val image = elem def_relational_image_cert [f,eSets] value
      val existsPair = case concl image of EInject (HP (TpIff (_,EInject (HP (TpAnd (_,e)))))) => e
                                          | _ => err "image membership"
      val equal = lift g (allE thm_eq_refl [value])
      val valueInB = subE range (bwd image (andI setValue (exI existsPair d (andI dInV equal))))

      val member = In value d
      val gi = member :: g
      val criterion = allE diagonal [value]
      val avoids = andE2 (andE2 (fwd criterion (hyp gi member)))
      val impossible = use (use (allE avoids [d]) (lift gi dInV)) (lift gi equal)
      val outside = negI (negE impossible (hyp gi member))

      val xInV = In x eSets
      val same = Eq (at x) value
      val gx = In value x :: same :: xInV :: g
      val xInDom = subE (lift gx domain) (hyp gx xInV)
      val xEqD = use (allE single [x,d]) (andI (andI xInDom (lift gx dInDom)) (hyp gx same))
      val valueInD = subE (eq_sub1 xEqD) (hyp gx (In value x))
      val allAvoid = allI xv (impI (impI (negI (negE (lift gx outside) valueInD))))
      val inside = bwd criterion (andI setValue (andI valueInB allAvoid))
    in negE outside inside end)
in
  val thm_set_less_than_universal_class = DefGen.verify "thm_set_less_than_universal_class"
    (allI vB (impI (bwd (unf def_card_less_cert [B,eSets]) (negI absurd))))
end;
