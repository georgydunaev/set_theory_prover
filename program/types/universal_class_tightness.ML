(* Tightness at V splits into Cantor's inequality for sets and the global
   assertion that every proper class admits an injection from all sets. *)
local
  open GlobVar ThmWithPrf SeqKit
  val tight = EInject (HPTight eSets)
  val b = EVar vB
  fun acceptsV t = EInject (HPLessEq (eSets,t))
  val proper = EInject (HPProper b)
  val globalSize = Fa vB (Impl proper (acceptsV b))
  val properDef = allE (Thm.ProperClassDef (DefGen.fresh_lvar ())) [b]
  val strict = unf def_card_less_cert [b,eSets]
  val tightDef = allE (Thm.KernelDef def_tight_class_cert [LVariable_id vU,LVariable_id vB]) [eSets]
  fun inV sethood =
    let val t = case concl sethood of EInject e => valOf (destHPSet e) | _ => err "sethood"
    in bwd (elem def_universal_class_cert [] t) (andI sethood (lift (gl_of sethood) (A13 (cx [])))) end

  val subclass = subI b eSets vx (inV (in_set (Ident Fau (In (EVar vx) b))))
  val gp = [proper,tight]
  val noInjection = Neg (acceptsV b)
  val gn = noInjection :: gp
  val criterion = use (allE (fwd tightDef (hyp gn tight)) [b]) (lift gn subclass)
  val smaller = bwd strict (hyp gn noInjection)
  val setB = in_set (fwd criterion smaller)
  val contradiction = negE (fwd properDef (hyp gn proper)) setB
  val injection = cases gp (acceptsV b) (hyp (acceptsV b :: gp) (acceptsV b))
                    (botE contradiction (acceptsV b))
  val necessary = impI (allI vB (impI injection))

  val less = EInject (HPLess (b,eSets))
  val base = [Sub b eSets,globalSize]
  val g = less :: base
  val notSet = Neg (Set b)
  val noSet = notSet :: g
  val reverseInjection = use (allE (hyp noSet globalSize) [b]) (bwd properDef (hyp noSet notSet))
  val impossible = negE (fwd strict (hyp noSet less)) reverseInjection
  val member = cases g (Set b) (inV (hyp (Set b :: g) (Set b))) (botE impossible (In b eSets))
  val equivalent = DefGen.iff_intro (impI member) (lift base (allE thm_set_less_than_universal_class [b]))
  val sufficient = impI (bwd tightDef (allI vB (impI equivalent)))
in
  val thm_universal_tightness_iff_proper_class_injections =
    DefGen.verify "thm_universal_tightness_iff_proper_class_injections" (DefGen.iff_intro necessary sufficient)
  val thm_universal_tightness_implies_ordinal_injection = let
    val allProper = fwd thm_universal_tightness_iff_proper_class_injections (Ident Fau tight)
    val intoOn = use (allE allProper [on]) (lift [tight] thm_burali_forti_on_proper)
  in DefGen.verify "thm_universal_tightness_implies_ordinal_injection" (impI intoOn) end
end;
