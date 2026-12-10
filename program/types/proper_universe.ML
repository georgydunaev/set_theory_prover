(* Every set-sized subclass of a proper tight class belongs to it.
   Membership induction then puts every set in the class. *)
local
  open GlobVar ThmWithPrf SeqKit
  val u = EVar vU
  val x = EVar vx
  val proper = EInject (HPProper u)
  val tight = EInject (HPTight u)
  val universe = EInject (HPClassUniverse u)

  val properTight = let
    val h = And proper tight
    val g = [h]
    val notSet = fwd (unf def_proper_class_cert [u]) (andE1 (hyp g h))
    val power = EInject (CHPower u)
    val carrier = EInject (CHBinInter (eSets,power))
    val inside = In x carrier
    val gx = inside :: g
    val both = andE2 (fwd (elem def_bininter_cert [eSets,power] x) (hyp gx inside))
    val subset = andE2 (fwd (elem def_power_class_cert [u] x) (andE2 both))
    val setX = in_set (andE1 both)
    val injects = EInject (HPLessEq (u,x))
    val gi = injects :: gx
    val impossible = use (use (allE (EqSubst.freshen thm_set_from_injection_into_set) [u,x])
                                   (hyp gi injects)) (lift gi setX)
    val smaller = bwd (unf def_card_less_cert [x,u]) (negI (negE (lift gi notSet) impossible))
    val criterion = fwd (unf def_tight_class_cert [u]) (andE2 (hyp gx h))
    val xIn = fwd (use (allE criterion [x]) subset) smaller
    val closed = subI carrier u vx xIn
    val transV = lift g (v_universe_lemma_2_transitive ())
    val everySet = use (allE (EqSubst.freshen thm_3_71_transitive_class_induction) [eSets,u]) (andI transV closed)
    val member = In x u
    val intoV = subI u eSets vx (use (allE (v_universe_lemma_set_to_in_v ()) [x])
                                          (in_set (hyp (member :: g) member)))
  in allI vU (impI (eqI intoV everySet)) end

  val stageAtTrace = let
    val h = And proper universe
    val args = hyp [h] h
    val eqV = use (allE properTight [u]) (andI (andE1 args) (universe_elim_tight u (andE2 args)))
    val trace = EInject (CHBinInter (u,on))
    val inTrace = In x trace
    val both = andE2 (fwd (elem def_bininter_cert [u,on] x) (Ident Fau inTrace))
    val forward = lift [h] (subI trace on vx (andE2 both))
    val xOn = In x on
    val g = [xOn,h]
    val m = hyp g xOn
    val setX = in_set m
    val xV = use (allE (v_universe_lemma_set_to_in_v ()) [x]) setX
    val xu = rw (eqSym (lift g eqV)) (In x u) xV
    val reverse = subI on trace vx (bwd (elem def_bininter_cert [u,on] x) (andI setX (andI xu m)))
    val traceOn = eqI forward reverse
    val uStage = eqTrans eqV (eqSym (lift [h] thm_von_neumann_stage_at_on))
    val atTrace = rw (eqSym traceOn) (Eq u (EInject (CHValOf (eVStageGraph,trace)))) uStage
  in allI vU (impI (andI (use (allE thm_step1c_kappa_is_limit_ord [u]) (andE2 args)) atTrace)) end
in
  val thm_proper_tight_class_is_universal = DefGen.verify "thm_proper_tight_class_is_universal" properTight
  val thm_proper_universe_eq_von_neumann_stage =
    DefGen.verify "thm_proper_universe_eq_von_neumann_stage" stageAtTrace
end;
