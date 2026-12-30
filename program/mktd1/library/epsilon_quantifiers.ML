(* The quantifiers through Hilbert's epsilon (epsilon calculus):
     exists x. A(x)  <->  A(eps x. A)          forall x. A(x)  <->  A(eps x. ~A)
   In MKTD1A, eps is global choice on sets (EpsChoiceAx, axm_global_choice): when some set
   satisfies A, eps x. A is such a set; otherwise nothing is said. The laws therefore hold for
   quantifiers over sets, with the set guard on both sides. thm_exists_via_epsilon and
   thm_forall_via_epsilon state them once, for every formula phi (PLAN_9 step 8, #8239):
     forall (phi : Fm). (exists x. (x set) /\ [[phi]])  <->  let x = eps x. [[phi]] in (x set) /\ [[phi]]
     forall (phi : Fm). (forall x. (x set) --> [[phi]])  <->  let x = eps x. ~[[phi]] in (x set) --> [[phi]]
   [WHY] let, not [[phi]] with the eps-term for x: substitution does not enter [[phi]].
   thm_class_comprehension_at_class states comprehension (ComprIff) at an arbitrary class k in the
   same let form; it needs no "k is free for x in phi", since the let keeps k outside [[phi]].
   thm_forall_at_class states in the same form that what holds for all classes holds at a class k:
     forall (phi : Fm) (k : Class). (forall x. [[phi]]) --> let x = k in [[phi]]
   The two are here because their proofs use the same helpers (let_intro, let_elim).
   For the class epsilon epsC (axm_class_epsilon, no sethood anywhere) the laws hold for
   quantifiers over all classes, unguarded:
     (exists x. A)  <->  A(|epsC x. A / x|)        (forall x. A)  <->  A(|epsC x. ~A / x|)
   (eps_class_exists_iff, eps_class_forall_iff; *_let give let x = epsC x. ... in A). They are
   functions of A, because SigmaAx is not yet closed over a formula; the index states them for
   A(x) = (x c= P).
   [WHY] The quantifiers stay primitive: these are theorems, not
   definitions to unfold, since eliminating nested quantifiers into eps-terms copies the
   matrix at each level and grows formulas exponentially. *)
use "mktd1/library/let_subst.ML";
use "mktd1/library/seq_kit.ML";
local
  open GlobVar ThmWithPrf SeqKit
  fun setP t = EInject (HPSet t)
  fun iffRight th = case concl th of EInject (HP (TpIff (_, q))) => q | _ => err "epsilon: iff"
  fun bound x phi = Fm_TyBound_id (TyBound_id (TyVariable_id (x, TClass), phi))
  fun parts bphi = case bphi of
      Fm_TyBound_id (TyBound_id (TyVariable_id (x, _), phi)) => (x, phi)
in
  local
    val x = vx
    val X = EVar vx
    val xSet = setP X
    val phi : Truth.Expression = EAnti (EVar vphi)
    (* |- forall a b c. (a = b) --> ((b in c) --> (a in c))
       [WHY] The bound names are reserved eigenvariable names, which [[phi]] cannot contain:
       with ordinary names an instance at eps x. [[phi]] is refused as a possible capture. *)
    val transfer =
      let
        val (A, B, C) = (EVar vx, EVar vy, EVar vz)
        val eq = Eq A B
        val m = In B C
        val g = [m, eq]
        val th = allI vx (allI vy (allI vz (impI (impI
                   (bwd (EqSubst.eq_subst_fm [hyp g eq] (In A C) m) (hyp g m))))))
        val (a, b, c) = (eigen_name "1", eigen_name "2", eigen_name "3")
      in allI a (allI b (allI c (allE th [EVar a, EVar b, EVar c]))) end
    (* gl |- x = eps x. A  and  gl |- exists x. (x set) /\ A   ==>   gl |- (x set) /\ A *)
    fun at_choice A thEq thSome =
      let
        val b = bound x A
        val K = CKappa b
        val inK = use (EpsChoiceAx b) thSome
        val xInK = use (use (allE transfer [X, CEps b, K]) thEq) inK
      in fwd (ComprIff b) xInK end
    (* The two rules of let, each shown as one step. x is not free in gl, nor in C. *)
    val let_intro_alias = alias_rule "let_intro" "x = t, gl |- B  ==>  gl |- let x = t in B"
    fun let_intro body t thBody =
      let_intro_alias (fn [th] =>
          let
            val (eq, gl) = case gl_of th of eq :: gl => (eq, gl) | [] => err "let_intro"
            val some = exI (Ex x eq) t (allE thm_eq_refl [t])
          in bwd (ZetaAx body t x) (exE (lift gl some) (exI (Ex x (And eq body)) X (andI (hyp (eq :: gl) eq) th))) end
        | _ => bad "let_intro") [thBody]
    fun elet body t : Truth.Expression = ELet (body, EInject (HLO (VClass t)), x)
    val let_elim_alias = alias_rule "let_elim" "gl |- let x = t in B,  (x = t) /\\ B, gl |- C  ==>  gl |- C"
    fun let_elim body t thLet thC =
      let_elim_alias (fn [l, th] => exE (fwd (ZetaAx body t x) l) th | _ => bad "let_elim") [thLet, thC]
    fun close th = ForaR (Fm_EQuote (concl th)) vphi vphi TTruth_Expression th
    fun proof_exists () =
      let
        val t = CEps (bound x phi)
        val body = And xSet phi
        val lhs = Ex x body
        val rhs = elet body t
        val eq = Eq X t
        val g = [eq, lhs]
        val forward = let_intro body t (at_choice phi (hyp g eq) (hyp g lhs))
        val inner = And eq body
        val backward = let_elim body t (hyp [rhs] rhs) (exI lhs X (andE2 (hyp [inner, rhs] inner)))
      in close (DefGen.iff_intro (impI forward) (impI backward)) end
    fun proof_forall () =
      let
        val n = Neg phi
        val t = CEps (bound x n)
        val body = Impl xSet phi
        val lhs = Fa x body
        val rhs = elet body t
        val eq = Eq X t
        val forward = let_intro body t (allE (hyp [eq, lhs] lhs) [X])
        (* a set x with ~phi gives a counterexample at the chosen set *)
        val some = Ex x (And xSet n)
        val inner = And eq body
        val gi = [inner, some, rhs]
        val hi = hyp gi inner
        val chosen = at_choice n (andE1 hi) (hyp gi some)
        val bot = let_elim body t (hyp [some, rhs] rhs) (negE (andE2 chosen) (use (andE2 hi) (andE1 chosen)))
        val gn = [n, xSet, rhs]
        val witness = exI some X (andI (hyp gn xSet) (hyp gn n))
        val absurd = use (lift gn (impI bot)) witness
        val g = [xSet, rhs]
        val backward = allI x (impI (cases g phi (hyp (phi :: g) phi) (botE absurd phi)))
      in close (DefGen.iff_intro (impI forward) (impI backward)) end
    (* Comprehension at an arbitrary class k:
         forall (phi : Fm) (k : Class). (k in {x | [[phi]]}) <-> ((k set) /\ (let x = k in [[phi]]))
       Let K = {x | [[phi]]}. Both directions take an x with x = k. Equal classes are members of the same classes, here of
       K and of V, so k can be replaced by x, and thm_class_comprehension says when x is in K.
       [WHY] V, not a rewriting of "k set": the congruence of "set" opens an existential quantifier with an ordinary
       name, which is refused when [[phi]] is among the hypotheses. *)
    fun proof_comprehension () =
      let
        val k = EVar vk
        val b = bound x phi
        val K = CKappa b
        val lhs = In k K
        val rhs = And (setP k) (elet phi k)
        val eq = Eq X k
        (* x in W <-> k in W *)
        fun same thEq W = allE (use (allE RightInSound_closed [X, k]) thEq) [W]
        val g = [eq, lhs]
        val xInK = bwd (same (hyp g eq) K) (hyp g lhs)
        val forward = andI (in_set (hyp [lhs] lhs)) (let_intro phi k (andE2 (fwd (ComprIff b) xInK)))
        val h = hyp [rhs] rhs
        val inner = And eq phi
        val hi = hyp [inner, rhs] inner
        val same = same (andE1 hi)
        val kInV = use (allE thm_set_in_universal_class [k]) (andE1 (lift [inner, rhs] h))
        val xSet = in_set (bwd (same eSets) kInV)
        val backward = let_elim phi k (andE2 h) (fwd (same K) (bwd (ComprIff b) (andI xSet (andE2 hi))))
      in close (allI vk (DefGen.iff_intro (impI forward) (impI backward))) end
    (* The instance of a universal statement at an arbitrary class k; no condition "k is a set", since the quantifier is over classes *)
    fun proof_forall_at_class () =
      let
        val all = Fa x phi
        val k = EVar vk
      in close (allI vk (impI (let_intro phi k (allE (hyp [Eq X k, all] all) [X])))) end
  in
    val thm_forall_at_class = DefGen.verify "thm_forall_at_class" (proof_forall_at_class ())
    val thm_class_comprehension_at_class = DefGen.verify "thm_class_comprehension_at_class" (proof_comprehension ())
    val thm_exists_via_epsilon = DefGen.verify "thm_exists_via_epsilon" (proof_exists ())
    val thm_forall_via_epsilon = DefGen.verify "thm_forall_via_epsilon" (proof_forall ())
  end

  (* gl |- P <-> Q,  gl |- Q <-> R  ==>  gl |- P <-> R   (closed theorems here) *)
  fun iffTrans pq qr =
    let
      val (p, _) = case concl pq of EInject (HP (TpIff pair)) => pair | _ => err "epsilon: iff"
      val r = iffRight qr
      val forward = fwd (lift [p] qr) (fwd (lift [p] pq) (hyp [p] p))
      val backward = bwd (lift [r] pq) (bwd (lift [r] qr) (hyp [r] r))
    in DefGen.iff_intro (impI forward) (impI backward) end
  fun iffSym th =
    let val (p, q) = case concl th of EInject (HP (TpIff pair)) => pair | _ => err "epsilon: iff"
    in DefGen.iff_intro (impI (bwd (lift [q] th) (hyp [q] q))) (impI (fwd (lift [p] th) (hyp [p] p))) end

  (* |- (exists x. A) <-> A(|epsC x. A / x|) *)
  fun eps_class_exists_iff bphi =
    let
      val (x, phi) = parts bphi
      val t = CEpsClass bphi
      val lhs = Ex x phi
      val sigma = Thm.SigmaAx phi t x
      val rhs = case concl sigma of EInject (HP (TpIff (l, _))) => l | _ => err "epsilon: sigma"
      val forward = use (lift [lhs] (EpsClassAx bphi)) (hyp [lhs] lhs)
      val backward = exI lhs t (fwd (lift [rhs] sigma) (hyp [rhs] rhs))
    in DefGen.iff_intro (impI forward) (impI backward) end

  (* |- (forall x. A) <-> A(|epsC x. ~A / x|) *)
  fun eps_class_forall_iff bphi =
    let
      val (x, phi) = parts bphi
      val nb = bound x (Neg phi)
      val t = CEpsClass nb
      val lhs = Fa x phi
      val sigma = Thm.SigmaAx phi t x
      val rhs = case concl sigma of EInject (HP (TpIff (l, _))) => l | _ => err "epsilon: sigma"
      val forward = bwd (lift [lhs] sigma) (allE (hyp [lhs] lhs) [t])
      val g = [rhs]
      val atT = fwd (lift g sigma) (hyp g rhs)
      fun counter notPhi =
        let
          val gn = gl_of notPhi
          val witness = exI (Ex x (Neg phi)) (EVar x) notPhi
          val chosen = use (lift gn (EpsClassAx nb)) witness
          val notAtT = fwd (lift gn (Thm.SigmaAx (Neg phi) t x)) chosen
        in botE (negE notAtT (lift gn atT)) phi end
      val byCases = cases g phi (hyp (phi :: g) phi) (counter (hyp (Neg phi :: g) (Neg phi)))
    in DefGen.iff_intro (impI forward) (impI (allI x byCases)) end

  (* the same with let x = epsC x. ... in A on the right (let_iff_subst) *)
  fun eps_class_exists_iff_let bphi = let val (x, phi) = parts bphi
    in iffTrans (eps_class_exists_iff bphi) (iffSym (LetSubst.let_iff_subst phi (CEpsClass bphi) x)) end
  fun eps_class_forall_iff_let bphi = let val (x, phi) = parts bphi
    in iffTrans (eps_class_forall_iff bphi)
                (iffSym (LetSubst.let_iff_subst phi (CEpsClass (bound x (Neg phi))) x)) end

  local
    val P = EVar vP
    (* A(x) = (x c= P), a property that proper classes can have *)
    fun subP x = bound x (Sub (EVar x) P)
  in
    val thm_exists_via_class_epsilon =
      DefGen.verify "thm_exists_via_class_epsilon" (allI vP (eps_class_exists_iff (subP vx)))
    val thm_forall_via_class_epsilon =
      DefGen.verify "thm_forall_via_class_epsilon" (allI vP (eps_class_forall_iff (subP vx)))
    val lem_class_epsilon_quantifiers_by_let =
      DefGen.verify "lem_class_epsilon_quantifiers_by_let"
        (allI vP (andI (eps_class_exists_iff_let (subP vx)) (eps_class_forall_iff_let (subP vx))))
  end
end;
