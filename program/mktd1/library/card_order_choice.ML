(* Global choice compares classes by their cardinalities.  Transfinite recursion
   with an epsilon step enumerates any class X by the ordinals of |X| (so |X| <~ X),
   and enumerates V by all ordinals with a breadth-first choice (so V <~ ON).
   Together with X <~ |X| this gives |X| <~ |Y| --> X <~ Y and the cardinal order
   theorem thm_card_less_order. *)
use "mktd1/theories/universal_class_tightness.mktd1";
use "mktd1/library/omega_cardinal.ML";
use "mktd1/library/class_injection_bounds.ML";
use "mktd1/library/von_neumann_stages.ML";
local
  open GlobVar ThmWithPrf SeqKit DunaevPairRules
  fun le a b = EInject (HPLessEq (a,b))
  fun app f x = EInject (CHValOf (f,x))
  fun img f t = EInject (CHImage (f,t))
  fun dom t = EInject (CHDom t)
  fun proper t = EInject (HPProper t)
  fun conj fm = case fm of EInject (HP (TpConj [a,b])) => (a,b) | _ => err "conjunction"
  fun rhsOf th = case concl th of EInject (HP (TpIff (_,r))) => r | _ => err "equivalence"
  fun choose thEx k =
    let val v = DefGen.fresh_var ()
    in exE_as v thEx (fn h => k (EVar v) (hyp (h :: gl_of thEx) h)) end
  fun ctxOf th = gl_of th
  val properDef = Thm.ProperClassDef (DefGen.fresh_lvar ())
  val emptySet = in_set (andE1 (fwd (unf def_inductive_class_cert [om]) thm_3_59_omega_inductive))
  fun onSub m = use (allE thm_on_member_subclass [#1 (dest_in (concl m))]) m
  fun inside m n = use (use (allE lem_ordinal_member_is_subclass [#1 (dest_in (concl n)), #1 (dest_in (concl m))]) n) m
  fun inOn m n = subE (onSub n) m
  fun absurdSelf m = negE (lift (ctxOf m) (allE thm_not_in_self [#1 (dest_in (concl m))])) m
  fun trichotomy ma mb =
    let val (a,_) = dest_in (concl ma) and (b,_) = dest_in (concl mb)
    in use (allE (use (allE lem_ordinal_trichotomy [a]) ma) [b]) mb end
  fun inV m =
    let val (t,_) = dest_in (concl m)
    in use (allE thm_set_in_universal_class [t]) (in_set m) end
  fun setInV s =
    let val t = valOf (setPart (concl s))
    in use (allE thm_set_in_universal_class [t]) s end
  (* Equality of set parameters transports any formula through its comprehension. *)
  fun transport property eq setLeft fact =
    let val (left,right) = dest_eq (concl eq)
        val v = DefGen.fresh_var ()
        val carrier = CKappa (ClassBound v (property (EVar v)))
        val member = bwd (kappa_iff carrier left) (andI setLeft fact)
        val moved = rw eq (In right carrier) member
    in andE2 (fwd (kappa_iff carrier right) moved) end
  fun notProper th s = negE (fwd (allE properDef [valOf (setPart (concl s))]) (lift (ctxOf s) th)) s

  (* epsilon a.(a in D /\ f(a) = u) is a preimage of each u in f[D]; with it every
     subclass of an image injects into the index class. *)
  fun surjection base f D X sub =
    let
      val av = DefGen.fresh_var ()
      fun pred u = ClassBound av (And (In (EVar av) D) (Eq (app f (EVar av)) u))
      fun inv u = CEps (pred u)
      fun preimage m =
        let
          val (u,_) = dest_in (concl m)
          val image = subE (lift (ctxOf m) sub) m
          val reps = andE2 (fwd (elem def_relational_image_cert [f,D] u) image)
          val choice = EpsChoiceAx (pred u)
          val wanted = #1 (dest_impl (concl choice))
          val nonempty = choose reps (fn w => fn info => exI wanted w (andI (in_set (andE1 info)) info))
        in andE2 (fwd (kappa_iff (CKappa (pred u)) (inv u)) (use choice nonempty)) end
      fun range m = andE1 (preimage m)
      fun distinct one two same =
        let val p = preimage one and q = preimage two
            val (u,_) = dest_in (concl one)
            val moved = transport (fn w => Eq (app f w) u) same (in_set (andE1 p)) (andE2 p)
        in eqTrans (eqSym moved) (andE2 q) end
    in classInjectionGraph base X D inv range distinct end

  type recursion = {F:Class.Expression,cf:Thm,dom:Thm,valueSet:Thm->Thm,step:Thm->Thm->Thm,
                    ctx:Truth.Expression list,exists:Class.Expression->Truth.Expression}
  (* Transfinite recursion whose step at the restriction g = F|b chooses an x with
     psi(g,x) whenever some set satisfies psi(g,-).  k receives F and its facts. *)
  fun withEpsRecursion base psi k =
    let
      val xv = DefGen.fresh_var () and yv = DefGen.fresh_var ()
      fun exists g = Ex yv (And (Set (EVar yv)) (psi g (EVar yv)))
      fun cand g = ClassBound xv (Or (psi g (EVar xv)) (Neg (exists g)))
      fun term g = CEps (cand g)
      fun selected gl g =
        let
          val choice = EpsChoiceAx (cand g)
          val wanted = #1 (dest_impl (concl choice))
          val e = exists g
          val yes = choose (hyp (e :: gl) e) (fn w => fn info =>
                      exI wanted w (andI (andE1 info) (orI1 (Neg e) (andE2 info))))
          val noC = Neg e :: gl
          val no = exI wanted emp (andI (lift noC emptySet) (orI2 (psi g emp) (hyp noC (Neg e))))
        in use (lift gl choice) (cases gl e yes no) end
      (* [WHY] the choice proof and the recursion equation enter as hypotheses, proved once:
         the proof checker walks proofs as trees, so a subproof used n times is checked n times. *)
      val sv = DefGen.fresh_var ()
      val selFm = Fa sv (Impl (Set (EVar sv)) (In (term (EVar sv)) (CKappa (cand (EVar sv)))))
      val selAll = allI sv (impI (selected [Set (EVar sv)] (EVar sv)))
      val b0 = selFm :: base
      fun selectedAt setG = use (allE (hyp b0 selFm) [valOf (setPart (concl setG))]) setG
      fun setAt m = in_set (selectedAt (in_set m))
      val {graph,cf,value,inDomain,fromDomain,...} = classFunctionGraph b0 eSets term setAt
      val dv = DefGen.fresh_var ()
      fun inclusion A B move = subI A B dv (move (hyp (In (EVar dv) A :: b0) (In (EVar dv) A)))
      val domEq = eqI (inclusion (dom graph) eSets fromDomain) (inclusion eSets (dom graph) inDomain)
      val recursion = use (allE thm_transfinite_recursion [graph]) (andI cf domEq)
      val (existsF,_) = TypeFormerModels.eu_parts recursion
      val fv = DefGen.fresh_var ()
      val built = exE_as fv existsF (fn h =>
      let
        val F = EVar fv
        val gh = h :: b0
        val facts = fwd (unf def_recursion_solution_cert [graph,F]) (hyp gh h)
        val Fcf = andE1 (andE1 facts)
        val Fdom = andE2 (andE1 facts)
        val law = fwd (unf def_recursion_law_cert [F,graph,on]) (andE2 facts)
        val qv = DefGen.fresh_var ()
        val q = EVar qv
        val gq = In q on :: gh
        val mq = hyp gq (In q on)
        val Rq = eRestrict (F,q)
        val eq1 = use (allE (lift gq law) [q,Rq]) (andI mq (eqRefl gq Rq))
        val Rset = use (use (allE thm_set_restriction [F,q]) (lift gq Fcf)) (in_set mq)
        val valFm = Fa qv (Impl (In q on) (Eq (app F q) (term Rq)))
        val valAll = allI qv (impI (eqTrans eq1 (value (setInV Rset))))
        val gk = valFm :: gh
        fun valueAt m = use (allE (hyp gk valFm) [#1 (dest_in (concl m))]) m
        fun chosenAt m =
          let val (b,_) = dest_in (concl m)
          in selectedAt (use (use (allE thm_set_restriction [F,b]) (lift (ctxOf m) Fcf)) (in_set m)) end
        fun valueSet m =
          let val (b,_) = dest_in (concl m)
          in rw (eqSym (valueAt m)) (Set (app F b)) (in_set (chosenAt m)) end
        fun step m wit =
          let
            val (b,_) = dest_in (concl m)
            val gl = ctxOf m
            val R = eRestrict (F,b)
            val chosen = chosenAt m
            val sel = andE2 (fwd (kappa_iff (CKappa (cand R)) (term R)) chosen)
            val A = psi R (term R)
            val e = exists R
            val fact = orE sel (hyp (A :: gl) A)
                         (botE (negE (hyp (Neg e :: gl) (Neg e)) (lift (Neg e :: gl) wit)) A)
          in transport (fn w => psi R w) (eqSym (valueAt m)) (in_set chosen) fact end
        val result = k {F=F,cf=lift gk Fcf,dom=lift gk Fdom,valueSet=valueSet,step=step,ctx=gk,
                        exists=exists}
      in use (impI result) valAll end)
    in use (impI built) selAll end

  (* below(g,d): second components of the pairs in g whose first component lies in d. *)
  val bu = GlobVar.vu and ba = GlobVar.vb   (* no fresh names: below occurs in the statement of a lemma *)
  fun belowBody g d u = Ex ba (And (In (EVar ba) d) (In (pr (EVar ba,u)) g))
  fun below g d = CKappa (ClassBound bu (belowBody g d (EVar bu)))
  (* F a class function with Dom F = ON.  aD : a in d, aA : a in alpha, alpha in ON. *)
  fun belowIntro (r : recursion)
                 aD aA alphaOn =
    let
      val F = #F r
      val (a,d) = dest_in (concl aD)
      val (_,alpha) = dest_in (concl aA)
      val gl = ctxOf aD
      val aOn = inOn aA alphaOn
      val aDom = rw (eqSym (lift gl (#dom r))) (In a (dom F)) aOn
      val reps = andE2 (fwd (elem def_big_domain_cert [F] a) aDom)
      val pairs = use (allE classFunctionMemberPair [F]) (lift gl (#cf r))
      val pF = choose reps (fn b => fn pab =>
        let
          val pe = use (allE pairs [pr (a,b)]) pab
          val p1 = lift (ctxOf pab) (firstOf (a,b))
          val eq = rw p1 (Eq (pr (a,b)) (pr (a,app F a))) pe
        in rw eq (In (pr (a,app F a)) F) pab end)
      val p = pr (a,app F a)
      val R = eRestrict (F,alpha)
      val p1 = lift gl (firstOf (a,app F a))
      val pR = bwd (elem def_domain_restriction_cert [F,alpha] p)
                   (andI (in_set pF) (andI pF (rw (eqSym p1) (In (CPr1 p) alpha) aA)))
      val K = below R d
    in bwd (kappa_iff K (app F a))
           (andI (#valueSet r aOn) (exI (belowBody R d (app F a)) a (andI aD pR))) end
  (* mem : u in below(F|alpha, d) ==> k a (a in d) (a in alpha) (F(a) = u) *)
  fun belowElim (r : recursion)
                alpha mem k =
    let
      val F = #F r
      val (u,K) = dest_in (concl mem)
      val reps = andE2 (fwd (kappa_iff K u) mem)
    in choose reps (fn a => fn info =>
      let
        val gl = ctxOf info
        val p = pr (a,u)
        val parts = andE2 (fwd (elem def_domain_restriction_cert [F,alpha] p) (andE2 info))
        val p1 = lift gl (firstOf (a,u))
        val aA = rw p1 (In a alpha) (andE2 parts)
        val pe = use (allE (use (allE classFunctionMemberPair [F]) (lift gl (#cf r))) [p]) (andE1 parts)
        val pe' = rw p1 (Eq p (pr (a,app F a))) pe
        val comps = equalParts pe'
      in k a (andE1 info) aA (eqSym (andE2 comps)) end)
    end

  (* (F|alpha) collects F below alpha: below(F|alpha,V) c= F[alpha]. *)
  fun belowImage r alpha gl =
    let
      val F = #F r
      val K = below (eRestrict (F,alpha)) eSets
      val uv = DefGen.fresh_var ()
      val u = EVar uv
      val m = hyp (In u K :: gl) (In u K)
      val rule = elem def_relational_image_cert [F,alpha] u
      val ex = #2 (conj (rhsOf rule))
      val inImg = belowElim r alpha m (fn a => fn _ => fn aA => fn eq =>
        bwd rule (andI (lift (ctxOf eq) (in_set m)) (exI ex a (andI aA eq))))
    in subI K (img F alpha) uv inImg end
  (* aOn, bOn : a, b in ON;  novel x : ~(F(x) in below(F|x,V));  F(a) = F(b)  ==>  a = b *)
  fun novel F x = Neg (In (app F x) (below (eRestrict (F,x)) eSets))
  val lem_new_values_distinct = lawUnder "lem_new_values_distinct" [vF,vx,vy]
    (fn [F,a,b] => [EInject (HPClassFunc F),Eq (dom F) on,In a on,In b on,novel F a,novel F b,Eq (app F a) (app F b)]
      | _ => err "novelty")
    (fn [F,a,b] => (fn [cf,domain,aOn,bOn,novelA,novelB,same] =>
        let
          fun valueSet m =
            let val t = #1 (dest_in (concl m))
            in citeLaw VonNeumannStageKit.thm_class_function_value_is_set [F,t]
                 [lift (ctxOf m) cf,rw (eqSym (lift (ctxOf m) domain)) (In t (dom F)) m] end
          val r = {F=F,cf=cf,dom=domain,valueSet=valueSet,step=fn _ => fn _ => err "novelty",ctx=ctxOf same,
                   exists=fn _ => err "novelty"}
          val target = Eq a b
          fun lower gl inner outer outerOn novelOuter eq =
            let val gi = In inner outer :: gl
                val m = hyp gi (In inner outer)
                val v = belowIntro r (inV m) m (lift gi outerOn)
                val moved = rw (lift gi eq) (In (app F outer) (below (eRestrict (F,outer)) eSets)) v
            in botE (negE (lift gi novelOuter) moved) target end
          val tri = trichotomy aOn bOn
          val gl = ctxOf tri
          val rest = #2 (dest_or (concl tri))
          val g2 = rest :: gl
        in orE tri (lower gl a b bOn novelB same)
             (orE (hyp g2 rest) (hyp (target :: g2) target)
                  (lower g2 b a aOn novelA (eqSym (lift g2 same)))) end
      | _ => err "novelty") | _ => err "novelty")
  fun distinctByNovelty (r : recursion) aOn bOn novelA novelB same =
    citeLaw lem_new_values_distinct [#F r,#1 (dest_in (concl aOn)),#1 (dest_in (concl bOn))]
      [#cf r,#dom r,aOn,bOn,novelA,novelB,same]

  (* |X| c= ON and each alpha in |X| lies in every ordinal that X injects into. *)
  fun cardParts X m =
    let
      val (z,_) = dest_in (concl m)
      val cardDef = unf def_cardinality_cert [X]
      val (_,rhs) = dest_eq (concl cardDef)
      val inter = case rhs of EInject e => #2 (valOf (destCHBinInter e)) | _ => err "cardinality"
      val eligible = case inter of EInject e => valOf (destCHInter e) | _ => err "ordinal bounds"
      val decomposed = rw (lift (ctxOf m) cardDef) (In z rhs) m
      val parts = fwd (allE thm_in_bininter_iff [on,inter,z]) decomposed
      fun notBelow aOn le =
        let val (a,_) = dest_in (concl aOn)
            val el = bwd (kappa_iff eligible a) (andI (in_set aOn) (andI aOn le))
            val all = andE2 (fwd (elem def_unary_intersection_cert [eligible] z) (andE2 parts))
        in use (allE all [a]) el end
    in (andE1 parts, notBelow) end

  val cardInjects =
    let
      val X = EVar vX
      fun psi g x = And (In x X) (Neg (In x (below g eSets)))
    in withEpsRecursion [] psi (fn r =>
      let
        val F = #F r
        val C = CCard X
        fun noveltyAt m =
          let
            val gl = ctxOf m
            val (alpha,_) = dest_in (concl m)
            val (alphaOn,bound) = cardParts X m
            val R = eRestrict (F,alpha)
            val K = below R eSets
            val e = #exists r R
            val gn = Neg e :: gl
            val xv = DefGen.fresh_var ()
            val x = EVar xv
            val gx = In x X :: gn
            val xX = hyp gx (In x X)
            val notIn = Neg (In x K)
            val covered = cases gx (In x K) (hyp (In x K :: gx) (In x K))
                (botE (negE (lift (notIn :: gx) (hyp gn (Neg e)))
                   (exI e x (andI (lift (notIn :: gx) (in_set xX))
                     (andI (lift (notIn :: gx) xX) (hyp (notIn :: gx) notIn))))) (In x K))
            val sub = subI X K xv covered
            val onto = surjection gn F alpha X
                         (bwd (sub_iff X (img F alpha) xv) (allI xv (impI
                           (subE (lift gx (belowImage r alpha gn)) (subE (lift gx sub) xX)))))
            val self = bound (lift gn alphaOn) onto
            val wit = cases gl e (hyp (e :: gl) e) (botE (absurdSelf self) e)
          in #step r alphaOn wit end
        (* [WHY] proved once at a fresh point: the members passed in by the graph
           builders are named after library binders, which the comprehensions above reuse. *)
        val qv = DefGen.fresh_var ()
        val gq = In (EVar qv) C :: #ctx r
        val novelAll = allI qv (impI (noveltyAt (hyp gq (In (EVar qv) C))))
        val gn = concl novelAll :: #ctx r
        fun novelty m = (#1 (cardParts X m), use (allE (hyp gn (concl novelAll)) [#1 (dest_in (concl m))]) m)
        fun range m = andE1 (#2 (novelty m))
        fun distinct u v same =
          let val (uOn,nu) = novelty u and (vOn,nv) = novelty v
          in distinctByNovelty r uOn vOn (andE2 nu) (andE2 nv) same end
      in use (impI (classInjectionGraph gn C X (app F) range distinct)) novelAll end)
    end
  val thm_cardinality_injects = DefGen.verify "thm_cardinality_injects" (allI vX cardInjects)

  fun pw t = EInject (CHPower t)
  fun union t = EInject (CHUnion t)
  fun hereditary sub setY =
    let val (A,Y) = dest_sub (concl sub)
    in use (allE (HeredityAx (DefGen.fresh_lvar ()) (DefGen.fresh_lvar ())) [A,Y]) (andI sub setY) end
  fun powSet setD = use (PowSetAx (valOf (setPart (concl setD)))) setD
  fun imageSet F d setD = use (allE thm_set_image [F,d]) setD
  fun subTrans s1 s2 =
    let val (A,_) = dest_sub (concl s1) and (_,C) = dest_sub (concl s2)
        val v = DefGen.fresh_var ()
        val m = hyp (In (EVar v) A :: ctxOf s1) (In (EVar v) A)
    in subI A C v (subE (lift (ctxOf m) s2) (subE (lift (ctxOf m) s1) m)) end
  fun powIntro sub setX =
    let val (x,d) = dest_sub (concl sub)
    in bwd (elem def_power_class_cert [d] x) (andI setX sub) end
  fun powParts m =
    let val (x,P) = dest_in (concl m)
        val d = case P of EInject h => valOf (destCHPower h) | _ => err "power class"
    in fwd (elem def_power_class_cert [d] x) m end
  fun eqSub eq =
    let val (a,b) = dest_eq (concl eq)
        val v = DefGen.fresh_var ()
        val m = hyp (In (EVar v) a :: ctxOf eq) (In (EVar v) a)
    in subI a b v (rw (lift (ctxOf m) eq) (In (EVar v) b) m) end
  (* sub : c c= d  ==>  F[c] c= F[d] *)
  val lem_image_monotone = lawUnder "lem_image_monotone" [vF,vA,vB]
    (fn [F,c,d] => [Sub c d] | _ => err "image")
    (fn [F,c,d] => (fn [sub] =>
        let val v = DefGen.fresh_var ()
            val u = EVar v
            val m = hyp (In u (img F c) :: ctxOf sub) (In u (img F c))
            val parts = fwd (elem def_relational_image_cert [F,c] u) m
            val rule = elem def_relational_image_cert [F,d] u
            val ex = #2 (conj (rhsOf rule))
            val moved = choose (andE2 parts) (fn a => fn info =>
              bwd rule (andI (andE1 (lift (ctxOf info) parts))
                             (exI ex a (andI (subE (lift (ctxOf info) sub) (andE1 info)) (andE2 info)))))
        in subI (img F c) (img F d) v moved end
      | _ => err "image") | _ => err "image")
  fun imageMono F sub = let val (c,d) = dest_sub (concl sub) in citeLaw lem_image_monotone [F,c,d] [sub] end
  (* aD : a in d, aOn : a in ON  ==>  F(a) in F[d] *)
  fun imageIntro (r : recursion) aD aOn =
    let val (a,d) = dest_in (concl aD)
    in citeLaw (Thm.named_theorem "lem_value_in_image") [#F r,d,a] [aD,#valueSet r aOn] end
  (* below(F|alpha,d) c= F[d] (atAlpha = false) or c= F[alpha] (atAlpha = true) *)
  fun belowInto (r : recursion) alpha d atAlpha gl =
    let
      val F = #F r
      val K = below (eRestrict (F,alpha)) d
      val target = if atAlpha then alpha else d
      val uv = DefGen.fresh_var ()
      val u = EVar uv
      val m = hyp (In u K :: gl) (In u K)
      val rule = elem def_relational_image_cert [F,target] u
      val ex = #2 (conj (rhsOf rule))
      val inImg = belowElim r alpha m (fn a => fn aD => fn aA => fn eq =>
        bwd rule (andI (lift (ctxOf eq) (in_set m)) (exI ex a (andI (if atAlpha then aA else aD) eq))))
    in subI K (img F target) uv inImg end

  (* V <~ ON.  Stage alpha (C = below(F|alpha,V), the values so far) picks a new set
     x c= below(F|alpha,beta) for the least beta at which a new subset of earlier values exists;
     the least beta keeps every set of earlier values from being passed over for ever. *)
  val universeInjects =
    let
      val bv = DefGen.fresh_var () and cv = DefGen.fresh_var () and zv = DefGen.fresh_var ()
      val lv = DefGen.fresh_var () and lz = DefGen.fresh_var ()
      fun C g = below g eSets
      fun minimal g beta = Fa cv (Impl (In (EVar cv) beta) (Fa zv (Impl (Set (EVar zv))
                             (Impl (Sub (EVar zv) (below g (EVar cv))) (In (EVar zv) (C g))))))
      fun psi g x = And (Neg (In x (C g)))
                        (Ex bv (And (In (EVar bv) on) (And (Sub x (below g (EVar bv))) (minimal g (EVar bv)))))
    in withEpsRecursion [] psi (fn r =>
      let
        val F = #F r
        fun R a = eRestrict (F,a)
        fun existsAt m =
          let
            val gl = ctxOf m
            val (alpha,_) = dest_in (concl m)
            val Rr = R alpha
            val CR = C Rr
            fun newAt beta = Ex lz (And (Set (EVar lz)) (And (Sub (EVar lz) (below Rr beta)) (Neg (In (EVar lz) CR))))
            val L = CKappa (ClassBound lv (And (In (EVar lv) on) (newAt (EVar lv))))
            val toAlpha =
              let val uv = DefGen.fresh_var ()
                  val u = EVar uv
                  val mu = hyp (In u CR :: gl) (In u CR)
              in subI CR (below Rr alpha) uv (belowElim r alpha mu (fn a => fn _ => fn aA => fn eq =>
                   rw eq (In u (below Rr alpha)) (belowIntro r aA aA (lift (ctxOf eq) m)))) end
            val CRset = hereditary (belowInto r alpha eSets true gl) (imageSet F alpha (in_set m))
            (* alpha is in L: otherwise P(C) c= C, regularity gives V c= C, and V would be a set *)
            val na = newAt alpha
            val gn = Neg na :: gl
            val wv = DefGen.fresh_var ()
            val w = EVar wv
            val P = pw CR
            val gw = In w P :: gn
            val wparts = powParts (hyp gw (In w P))
            val gx = Neg (In w CR) :: gw
            val wIn = cases gw (In w CR) (hyp (In w CR :: gw) (In w CR))
                        (botE (negE (hyp gx (Neg na))
                           (exI na w (andI (lift gx (andE1 wparts))
                             (andI (subTrans (lift gx (andE2 wparts)) (lift gx toAlpha)) (hyp gx (Neg (In w CR)))))))
                           (In w CR))
            val vSub = use (EpsIndAx CR) (subI P CR wv wIn)
            val vSet = hereditary vSub (lift gn CRset)
            val alphaNew = cases gl na (hyp (na :: gl) na) (botE (notProper thm_v_is_proper_class vSet) na)
            val alphaInL = bwd (kappa_iff L alpha) (andI (in_set m) (andI m alphaNew))
            val lm = hyp (In (EVar lv) L :: gl) (In (EVar lv) L)
            val LsubOn = subI L on lv (andE1 (andE2 (fwd (kappa_iff L (EVar lv)) lm)))
            val leastL = use (allE lem_nonempty_ordinal_subclass_has_least_element [L]) LsubOn
            val least = use leastL (exI (#1 (dest_impl (concl leastL))) alpha alphaInL)
          in choose least (fn beta => fn info =>
            let
              val bL = andE1 info
              val bParts = andE2 (fwd (kappa_iff L beta) bL)
              val bOn = andE1 bParts
            in choose (andE2 bParts) (fn z => fn zi =>
              let
                val g2 = ctxOf zi
                val c = EVar cv and z' = EVar zv
                val g3 = Sub z' (below Rr c) :: Set z' :: In c beta :: g2
                val mc = hyp g3 (In c beta)
                val zs = hyp g3 (Set z')
                val zsub = hyp g3 (Sub z' (below Rr c))
                val notIn = Neg (In z' CR)
                val g4 = notIn :: g3
                val cOn = inOn (lift g4 mc) (lift g4 bOn)
                val cL = bwd (kappa_iff L c) (andI (in_set cOn) (andI cOn
                           (exI (newAt c) z' (andI (lift g4 zs) (andI (lift g4 zsub) (hyp g4 notIn))))))
                val ord = use (allE (andE2 (lift g4 info)) [c]) cL
                val g5 = Eq beta c :: g4
                val g6 = In beta c :: g4
                val selfC = rw (hyp g5 (Eq beta c)) (In c c) (lift g5 mc)
                val selfB = subE (inside (lift g6 mc) (lift g6 bOn)) (hyp g6 (In beta c))
                val absurd = orE ord (botE (absurdSelf selfC) (In z' CR)) (botE (absurdSelf selfB) (In z' CR))
                val body = cases g3 (In z' CR) (hyp (In z' CR :: g3) (In z' CR)) absurd
                val minimality = allI cv (impI (allI zv (impI (impI body))))
                val pz = psi Rr z
                val bodyB = #2 (conj pz)
                val chosen = andI (andE2 (andE2 zi))
                               (exI bodyB beta (andI (lift g2 bOn) (andI (andE1 (andE2 zi)) minimality)))
              in exI (#exists r Rr) z (andI (andE1 zi) chosen) end)
            end)
          end
        val qv = DefGen.fresh_var ()
        val q = EVar qv
        val mq = hyp (In q on :: #ctx r) (In q on)
        val stepAll = allI qv (impI (#step r mq (existsAt mq)))
        val stepFm = concl stepAll
        val g1 = stepFm :: #ctx r
        fun stepAt m = use (allE (hyp (ctxOf m) stepFm) [#1 (dest_in (concl m))]) m
        fun distinctOn aOn bOn same =
          distinctByNovelty r aOn bOn (andE1 (stepAt aOn)) (andE1 (stepAt bOn)) same
        val K = img F on
        (* every set of values is a value *)
        val wv = DefGen.fresh_var ()
        val w = EVar wv
        val gw = In w (pw K) :: g1
        val wparts = powParts (hyp gw (In w (pw K)))
        val wSet = andE1 wparts and wSubK = andE2 wparts
        val gn = Neg (In w K) :: gw
        val jv = DefGen.fresh_var ()
        val J = CKappa (ClassBound jv (And (In (EVar jv) on) (In (app F (EVar jv)) w)))
        fun jParts m = andE2 (fwd (kappa_iff J (#1 (dest_in (concl m)))) m)
        val JtoW = classInjectionGraph gn J w (app F) (fn m => andE2 (jParts m))
                     (fn u => fn v => fn same => distinctOn (andE1 (jParts u)) (andE1 (jParts v)) same)
        val Jset = use (use (allE thm_set_from_injection_into_set [J,w]) JtoW) (lift gn wSet)
        val U = union J
        val PU = pw U
        val PUset = powSet (use (allE thm_union_set_from_tarski [J]) Jset)
        (* an ordinal b outside P(U(J)); then J c= b *)
        val sv = DefGen.fresh_var ()
        val S = CKappa (ClassBound sv (And (In (EVar sv) on) (Neg (In (EVar sv) PU))))
        val ez = DefGen.fresh_var ()
        val nonempty = Ex ez (In (EVar ez) S)
        val gs = Neg nonempty :: gn
        val tv = DefGen.fresh_var ()
        val t = EVar tv
        val gt = In t on :: gs
        val mt = hyp gt (In t on)
        val gt2 = Neg (In t PU) :: gt
        val tIn = cases gt (In t PU) (hyp (In t PU :: gt) (In t PU))
                    (botE (negE (hyp gt2 (Neg nonempty))
                       (exI nonempty t (bwd (kappa_iff S t) (andI (in_set (lift gt2 mt)) (andI (lift gt2 mt) (hyp gt2 (Neg (In t PU))))))))
                       (In t PU))
        val onSet = hereditary (subI on PU tv tIn) (lift gs PUset)
        val someB = cases gn nonempty (hyp (nonempty :: gn) nonempty)
                      (botE (notProper thm_burali_forti_on_proper onSet) nonempty)
        val bot = choose someB (fn b => fn bS =>
          let
            val g2 = ctxOf bS
            val bParts = andE2 (fwd (kappa_iff S b) bS)
            val bOn = andE1 bParts
            val bNot = andE2 bParts
            (* J c= b *)
            val iv = DefGen.fresh_var ()
            val i = EVar iv
            val gi = In i J :: g2
            val mi = hyp gi (In i J)
            val iOn = andE1 (jParts mi)
            val iSubU =
              let val yv = DefGen.fresh_var ()
                  val y = EVar yv
                  val gy = In y i :: gi
                  val my = hyp gy (In y i)
                  val rule = elem def_unary_union_cert [J] y
                  val ex = #2 (conj (rhsOf rule))
              in subI i U yv (bwd rule (andI (in_set my) (exI ex i (andI (lift gy mi) my)))) end
            fun intoPU sub = botE (negE (lift (ctxOf sub) bNot) (powIntro sub (in_set (lift (ctxOf sub) bOn)))) (In i b)
            val tri = trichotomy iOn (lift gi bOn)
            val rest = #2 (dest_or (concl tri))
            val g3 = rest :: gi
            val gEq = Eq i b :: g3 and gIn = In b i :: g3
            val iInB = orE tri (hyp (In i b :: gi) (In i b))
                         (orE (hyp g3 rest)
                            (intoPU (subTrans (eqSub (eqSym (hyp gEq (Eq i b)))) (lift gEq iSubU)))
                            (intoPU (subTrans (inside (hyp gIn (In b i)) (lift gIn iOn)) (lift gIn iSubU))))
            val JsubB = subI J b iv iInB
            (* w c= F[b] *)
            val uv = DefGen.fresh_var ()
            val u = EVar uv
            val gu = In u w :: g2
            val mu = hyp gu (In u w)
            val uK = subE (lift gu wSubK) mu
            val ruleK = elem def_relational_image_cert [F,on] u
            val ruleB = elem def_relational_image_cert [F,b] u
            val exB = #2 (conj (rhsOf ruleB))
            val uB = choose (andE2 (fwd ruleK uK)) (fn a => fn info =>
              let val gl = ctxOf info
                  val aJ = bwd (kappa_iff J a) (andI (in_set (andE1 info)) (andI (andE1 info)
                             (rw (eqSym (andE2 info)) (In (app F a) w) (lift gl mu))))
              in bwd ruleB (andI (lift gl (in_set mu)) (exI exB a (andI (subE (lift gl JsubB) aJ) (andE2 info)))) end)
            val wSubB = subI w (img F b) uv uB
            val FbSet = imageSet F b (in_set bOn)
            (* every value lies in P(F[b]) *)
            val av = DefGen.fresh_var ()
            val al = EVar av
            val ga = In al on :: g2
            val ma = hyp ga (In al on)
            val st = stepAt ma
            val FaSub = choose (andE2 st) (fn beta => fn info =>
              let
                val gl = ctxOf info
                val betaOn = andE1 info
                val inBelow = andE1 (andE2 info)
                val minimality = andE2 (andE2 info)
                val Ra = R al
                val target = Sub (app F al) (img F b)
                (* F(alpha) c= below(F|alpha,beta) c= F[alpha] or F[beta], then c= F[b] *)
                fun via atAlpha sub =
                  let val X = ctxOf sub
                  in subTrans (subTrans (lift X inBelow) (belowInto r al beta atAlpha X)) (imageMono F sub) end
                val tri = trichotomy (lift gl ma) (lift gl bOn)
                val rest = #2 (dest_or (concl tri))
                val gA = In al b :: gl
                val caseIn = via true (inside (hyp gA (In al b)) (lift gA bOn))
                val gR = rest :: gl
                val gE = Eq al b :: gR
                val caseEq = via true (eqSub (hyp gE (Eq al b)))
                (* b in alpha: w c= below(F|alpha,b), and the least beta is at most b *)
                val gB = In b al :: gR
                val bSubA = inside (hyp gB (In b al)) (lift gB ma)
                val wBelow =
                  let val xv = DefGen.fresh_var ()
                      val x = EVar xv
                      val gx = In x w :: gB
                      val mx = hyp gx (In x w)
                      val parts = fwd (elem def_relational_image_cert [F,b] x) (subE (lift gx wSubB) mx)
                  in subI w (below Ra b) xv (choose (andE2 parts) (fn a => fn info2 =>
                       let val g' = ctxOf info2
                           val aA = subE (lift g' bSubA) (andE1 info2)
                       in rw (andE2 info2) (In x (below Ra b)) (belowIntro r (andE1 info2) aA (lift g' ma)) end)) end
                val tri2 = trichotomy (lift gB betaOn) (lift gB bOn)
                val rest2 = #2 (dest_or (concl tri2))
                val gB1 = In beta b :: gB
                val caseB1 = via false (inside (hyp gB1 (In beta b)) (lift gB1 bOn))
                val gB2 = rest2 :: gB
                val gB3 = Eq beta b :: gB2
                val caseB3 = via false (eqSub (hyp gB3 (Eq beta b)))
                val gB4 = In b beta :: gB2
                val passed = use (use (allE (use (allE (lift gB4 minimality) [b]) (hyp gB4 (In b beta))) [w])
                                      (lift gB4 wSet)) (lift gB4 wBelow)
                val wInK = subE (subTrans (belowInto r al eSets true gB4) (imageMono F (onSub (lift gB4 ma)))) passed
                val caseB4 = botE (negE (hyp gB4 (Neg (In w K))) wInK) target
                val caseB = orE tri2 caseB1 (orE (hyp gB2 rest2) caseB3 caseB4)
              in orE tri caseIn (orE (hyp gR rest) caseEq caseB) end)
            val valAll = allI av (impI (powIntro FaSub (#valueSet r ma)))
            fun range m = use (allE (lift (ctxOf m) valAll) [#1 (dest_in (concl m))]) m
            val onInj = classInjectionGraph g2 on (pw (img F b)) (app F) range distinctOn
            val onSet = use (use (allE thm_set_from_injection_into_set [on, pw (img F b)]) onInj) (powSet FbSet)
          in notProper thm_burali_forti_on_proper onSet end)
        val wInK = cases gw (In w K) (hyp (In w K :: gw) (In w K)) (botE bot (In w K))
        val vSubK = use (EpsIndAx K) (subI (pw K) K wv wInK)
        val vOn = surjection g1 F on eSets vSubK
      in use (impI vOn) stepAll end)
    end
  val thm_universe_injects_into_ordinals =
    DefGen.verify "thm_universe_injects_into_ordinals" universeInjects

  fun lt a b = EInject (HPLess (a,b))
  fun leTrans (a,b,c) ab bc = use (use (allE thm_card_less_eq_transitive [a,b,c]) ab) bc
  fun injectsCard t gl = lift gl (allE thm_cardinality_injects [t])
  fun intoV gl X = classInjectionGraph gl X eSets (fn u => u) inV (fn _ => fn _ => fn same => same)

  (* every proper class B: V <~ ON = |B| <~ B *)
  val properInjections =
    let
      val B = EVar vB
      val gl = [proper B]
      val cardOn = fwd (allE thm_proper_class_iff_cardinality_ordinals [B]) (hyp gl (proper B))
      val onB = rw cardOn (le on B) (injectsCard B gl)
    in allI vB (impI (leTrans (eSets,on,B) (lift gl thm_universe_injects_into_ordinals) onB)) end
  val thm_universal_class_is_tight = DefGen.verify "thm_universal_class_is_tight"
    (bwd (Mktd1Reader.theorem "thm_universal_tightness_iff_proper_class_injections") properInjections)
  (* [WHY] assembled here, not with the other closure facts in universe_definitions.ML:
     tightness needs V <~ ON, which needs the choice-driven enumeration above. *)
  val thm_universal_class_is_class_universe = DefGen.verify "thm_universal_class_is_class_universe"
    (bwd (unf def_class_universe_cert [eSets])
      (andI (v_universe_lemma_1_omega_in_v ())
        (bwd (unf def_class_preuniverse_cert [eSets])
          (andI (andI (andI (v_universe_lemma_2_transitive ()) (v_universe_lemma_3_hereditary ()))
                      (andI (v_universe_lemma_4_powerful ()) thm_universal_class_is_tight))
                (v_universe_lemma_6_pairful ())))))

  (* X <~ |X|: a set into its cardinal ordinal; a proper class into V <~ ON = |X| *)
  val injectsIntoCard =
    let
      val X = EVar vX
      val sX = Set X
      val setCase = andE2 (use (allE lem_set_injects_into_ordinal_cardinal [X]) (hyp [sX] sX))
      val gp = [Neg sX]
      val isProper = bwd (allE properDef [X]) (hyp gp (Neg sX))
      val cardOn = fwd (allE thm_proper_class_iff_cardinality_ordinals [X]) isProper
      val intoOn = leTrans (X,eSets,on) (intoV gp X) (lift gp thm_universe_injects_into_ordinals)
    in allI vX (cases [] sX setCase (rw (eqSym cardOn) (le X (CCard X)) intoOn)) end
  val lem_class_injects_into_cardinality =
    DefGen.verify "lem_class_injects_into_cardinality" injectsIntoCard

  (* |X| < |Y|  <->  X < Y *)
  val cardLessOrder =
    let
      val X = EVar vX and Y = EVar vY
      val strictCard = unf def_card_less_cert [CCard X, CCard Y]
      val strict = unf def_card_less_cert [X,Y]
      val forward = allE lem_strict_cardinal_comparison_implies_class_comparison [X,Y]
      val g2 = [lt X Y]
      val h2 = le (CCard Y) (CCard X) :: g2
      val back = leTrans (Y,CCard X,X) (leTrans (Y,CCard Y,CCard X) (lift h2 (allE lem_class_injects_into_cardinality [Y])) (hyp h2 (le (CCard Y) (CCard X))))
                         (injectsCard X h2)
      val backward = impI (bwd strictCard (negI (negE (fwd (lift h2 strict) (hyp h2 (lt X Y))) back)))
    in allI vX (allI vY (DefGen.iff_intro forward backward)) end
  val thm_card_less_order = DefGen.verify "thm_card_less_order" cardLessOrder

in
  val thm_cardinality_injects = thm_cardinality_injects
  val thm_universal_class_is_tight = thm_universal_class_is_tight
  val thm_universal_class_is_class_universe = thm_universal_class_is_class_universe
  val lem_class_injects_into_cardinality = lem_class_injects_into_cardinality
  val thm_card_less_order = thm_card_less_order
  val thm_universe_injects_into_ordinals = thm_universe_injects_into_ordinals
  val surjection = surjection
  val withEpsRecursion = withEpsRecursion
  val below = below
  val belowIntro = belowIntro
  val belowElim = belowElim
end;
