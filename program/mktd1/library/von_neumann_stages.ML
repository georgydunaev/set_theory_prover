(* The canonical von Neumann hierarchy without hypotheses.
   Transfinite recursion (thm_transfinite_recursion) with the step
   f |-> U {P(f(b)) | b in Dom f} gives a class function H on ON with
   H(A) = U {P(H(b)) | b in A}.  Every set is a subclass of some H(a), so the
   same equation holds at the proper class ON.  H agrees with every class
   function satisfying isVStageSequence, hence H is the graph VStageGraph. *)

(* A member of ON is a subclass of ON: ON is transitive. *)
local
  open GlobVar ThmWithPrf SeqKit DunaevPairRules
in
  val thm_on_member_subclass = DefGen.verify "thm_on_member_subclass"
    (fwd (unf def_transitive_class_cert [on]) thm_on_is_transitive)
end;

(* A member of an ordinal in ON is a subclass of it: an ordinal is transitive. *)
local
  open GlobVar ThmWithPrf SeqKit DunaevPairRules
  val a = EVar va
  val b = EVar vb
  val g = [In b a, In a on]
  val ordA = use (allE (EqSubst.freshen thm_in_on_to_ordinal) [a]) (hyp g (In a on))
  val trans = fwd (unf def_transitive_class_cert [a]) (andE1 (fwd (unf def_ordinal_class_cert [a]) ordA))
in
  val lem_ordinal_member_is_subclass = DefGen.verify "lem_ordinal_member_is_subclass"
    (allI va (allI vb (impI (impI (use (allE trans [b]) (hyp g (In b a)))))))
end;

(* Helpers shared with mktd1/library/set_rank.ML and mktd1/library/class_universe_stages.ML. *)
structure VonNeumannStageKit =
struct
local
  open GlobVar ThmWithPrf SeqKit DunaevPairRules
in
  val stageGraph = eVStageGraph
  fun app f x = EInject (CHValOf (f,x))
  fun dom f = EInject (CHDom f)
  fun pow t = EInject (CHPower t)
  fun cup t = EInject (CHUnion t)
  fun classFn f = EInject (HPClassFunc f)
  fun conj fm = case fm of EInject (HP (TpConj [a,b])) => (a,b) | _ => err "conjunction"
  fun rhsOf th = case concl th of EInject (HP (TpIff (_,r))) => r | _ => err "equivalence"
  fun choose thEx k =
    let val v = DefGen.fresh_var ()
    in exE_as v thEx (fn h => k (EVar v) (hyp (h :: gl_of thEx) h)) end
  fun freshAll th ts = allE (EqSubst.freshen th) ts
  (* Give the leading universal quantifiers of a closed theorem stable names (#8211). *)
  fun renamed names th = List.foldr (fn (v,t) => allI v t) (allE th (map EVar names)) names
  (* forall v. P(v) from a proof k of P(w) at a fresh w: v may be spelled like a binder of the
     definitions unfolded in k. *)
  fun generalize v k =
    let val w = DefGen.fresh_var ()
    in allI v (allE (allI w (k (EVar w))) [EVar v]) end
  (* Conjunction of two facts, one context being a suffix of the other. *)
  fun both a b =
    let val ga = gl_of a and gb = gl_of b
        val g = if length ga >= length gb then ga else gb
    in andI (lift g a) (lift g b) end
  (* sub : A c= B,  m : t in A  ==>  t in B  in the context of m *)
  fun into sub m = subE (lift (gl_of m) sub) m
  fun setInV s =
    let val t = valOf (setPart (concl s))
    in use (allE (EqSubst.freshen thm_set_in_universal_class) [t]) s end
  val properDef = Thm.ProperClassDef (DefGen.fresh_lvar ())
  fun hereditary sub setY =
    let val (A,Y) = dest_sub (concl sub)
    in use (allE (HeredityAx (DefGen.fresh_lvar ()) (DefGen.fresh_lvar ())) [A,Y])
           (both sub setY) end

  (* ex : exists v. body(v) with body(v) = (v in D /\ ...),  pred = the class bound v. body  ==>  body(eps v. body) *)
  fun epsFact pred ex =
    let val choice = EpsChoiceAx pred
        val wanted = #1 (dest_impl (concl choice))
        val nonempty = choose ex (fn w => fn fact =>
          exI wanted w (andI (in_set (andE1 fact)) fact))
    in andE2 (fwd (kappa_iff (CKappa pred) (CEps pred)) (use choice nonempty)) end
  (* Equality of set parameters transports any formula through its comprehension. *)
  fun transport property eq setLeft fact =
    let val (left,right) = dest_eq (concl eq)
        val v = DefGen.fresh_var ()
        val carrier = CKappa (ClassBound v (property (EVar v)))
        val member = bwd (kappa_iff carrier left) (andI setLeft fact)
        val moved = rw eq (In right carrier) member
    in andE2 (fwd (kappa_iff carrier right) moved) end

  (* Powers and unions. *)
  fun powSet setX = use (freshAll lem_power_set_from_tarski [valOf (setPart (concl setX))]) setX
  fun powIntro sub setX =
    let val (x,d) = dest_sub (concl sub)
    in bwd (elem def_power_class_cert [d] x) (both setX sub) end
  fun powSub m =
    let val (x,p) = dest_in (concl m)
        val d = case p of EInject h => valOf (destCHPower h) | _ => err "power"
    in andE2 (fwd (elem def_power_class_cert [d] x) m) end
  val thm_member_subclass_of_union = lawUnder "thm_member_subclass_of_union" [vK,vx]
    (fn [K,y] => [In y K] | _ => err "union")
    (fn [K,y] => (fn [m] =>
        let val v = DefGen.fresh_var () val x = EVar v
            val g = In x y :: gl_of m val n = hyp g (In x y)
            val rule = elem def_unary_union_cert [K] x
        in subI y (EInject (CHUnion K)) v
             (bwd rule (andI (in_set n) (exI (#2 (conj (rhsOf rule))) y (andI (lift g m) n)))) end
      | _ => err "union") | _ => err "union")
  (* sub : A c= B,  m : t in A  ==>  t in B  in the longer context *)
  fun intoLonger sub m = let val h = both sub m in subE (andE1 h) (andE2 h) end
  (* m : y in K,  n : x in y  ==>  x in U K *)
  fun unionIntro m n =
    let val (y,K) = dest_in (concl m) in intoLonger (citeLaw thm_member_subclass_of_union [K,y] [m]) n end
  (* m : x in U K ==> k y (y in K /\ x in y) *)
  fun unionElim m k =
    let val (x,u) = dest_in (concl m)
        val K = case u of EInject h => valOf (destCHUnion h) | _ => err "union"
    in choose (andE2 (fwd (elem def_unary_union_cert [K] x) m)) k end

  (* Ordinals. *)
  fun ordOf m = use (allE thm_in_on_to_ordinal [#1 (dest_in (concl m))]) m
  fun transOrd ord =
    let val b = case concl ord of EInject h => valOf (destHPOrd h) | _ => err "ordinal"
    in fwd (unf def_transitive_class_cert [b]) (andE1 (fwd (unf def_ordinal_class_cert [b]) ord)) end
  fun onSub m = use (allE (EqSubst.freshen thm_on_member_subclass) [#1 (dest_in (concl m))]) m
  (* m : a in b,  n : b in ON  ==>  a c= b;  a in ON *)
  fun inside m n = use (use (allE (EqSubst.freshen lem_ordinal_member_is_subclass) [#1 (dest_in (concl n)), #1 (dest_in (concl m))]) n) m
  fun inOn m n = into (onSub n) m
  fun trichotomy ma mb =
    let val (a,_) = dest_in (concl ma) and (b,_) = dest_in (concl mb)
    in use (allE (use (allE lem_ordinal_trichotomy [a]) ma) [b]) mb end
  (* m : a in a  ==>  Bot *)
  fun absurdSelf m = negE (lift (gl_of m) (allE thm_not_in_self [#1 (dest_in (concl m))])) m
  (* a in b \/ (a = b \/ b in a) *)
  fun byCases th left equal right =
    let val g = gl_of th
        val (l,rest) = dest_or (concl th)
        val (e,r) = dest_or rest
        val gr = rest :: g
    in orE th (left (hyp (l :: g) l))
              (orE (hyp gr rest) (equal (hyp (e :: gr) e)) (right (hyp (r :: gr) r))) end
  val thm_ordinal_member_or_includes = lawUnder "thm_ordinal_member_or_includes" [va,vb]
    (fn [a,b] => [In a on,In b on] | _ => err "ordinals")
    (fn [a,b] => (fn [ma,mb] =>
        byCases (trichotomy ma mb) (fn l => orI1 (Sub b a) l) (fn e => orI2 (In a b) (eq_sub2 e))
          (fn r => orI2 (In a b) (inside r (lift (gl_of r) ma)))
      | _ => err "ordinals") | _ => err "ordinals")
  val onInductive = andE2 (fwd (unf def_inductive_class_cert [on]) thm_3_60_on_inductive)
  fun succOn m = use (allE onInductive [#1 (dest_in (concl m))]) m
  val thm_in_own_successor = lawUnder "thm_in_own_successor" [va]
    (fn [a] => [EInject (HPSet a)] | _ => err "successor")
    (fn [a] => (fn [s] =>
        let val single = bwd (elem def_singleton_cert [a] a) (andI s (eqRefl (gl_of s) a))
        in bwd (elem def_binunion_cert [a,sng a] a) (andI s (orI2 (In a a) single)) end
      | _ => err "successor") | _ => err "successor")
  val thm_subclass_of_successor = lawUnder "thm_subclass_of_successor" [va] (fn _ => [])
    (fn [a] => (fn _ =>
        let val v = DefGen.fresh_var () val x = EVar v val m = hyp [In x a] (In x a)
        in subI a (succ a) v (bwd (elem def_binunion_cert [a,sng a] x) (andI (in_set m) (orI1 (In x (sng a)) m))) end)
      | _ => err "successor")
  val thm_successor_member_cases = lawUnder "thm_successor_member_cases" [va,vx]
    (fn [a,x] => [In x (succ a)] | _ => err "successor")
    (fn [a,x] => (fn [m] =>
        let val g = gl_of m
            val either = andE2 (fwd (elem def_binunion_cert [a,sng a] x) m)
            val (l,r) = dest_or (concl either)
        in orE either (orI1 (Eq x a) (hyp (l :: g) l))
             (orI2 (In x a) (andE2 (fwd (elem def_singleton_cert [a] x) (hyp (r :: g) r)))) end
      | _ => err "successor") | _ => err "successor")
  (* s : a set  ==>  a in succ a *)
  fun selfInSucc s = citeLaw thm_in_own_successor [valOf (setPart (concl s))] [s]
  (* m : x in a  ==>  x in succ a *)
  fun oldInSucc m = into (citeLaw thm_subclass_of_successor [#2 (dest_in (concl m))] []) m
  (* m : x in succ a  ==>  x in a \/ x = a *)
  fun succCases a m left equal =
    let val either = citeLaw thm_successor_member_cases [a,#1 (dest_in (concl m))] [m]
        val g = gl_of m
        val (l,r) = dest_or (concl either)
    in orE either (left (hyp (l :: g) l)) (equal (hyp (r :: g) r)) end

  (* Class functions.  cf : F is a class function. *)
  val thm_class_function_value_is_set = lawUnder "thm_class_function_value_is_set" [vF,vx]
    (fn [F,x] => [predicateAt def_class_function_cert [F],In x (EInject (CHDom F))] | _ => err "class function")
    (fn [F,x] => (fn [cf,m] =>
        use (allE (fwd (unf def_set_valued_cert [F]) (andE2 (fwd (unf def_class_function_cert [F]) cf))) [x]) m
      | _ => err "class function") | _ => err "class function")
  val thm_class_function_pair_value = lawUnder "thm_class_function_pair_value" [vF,vx,vy]
    (fn [F,x,y] => [predicateAt def_class_function_cert [F],In (pr (x,y)) F] | _ => err "class function")
    (fn [F,x,y] => (fn [cf,m] =>
        let val eq = use (allE (use (allE classFunctionMemberPair [F]) cf) [pr (x,y)]) m
            val p1 = firstOf (x,y)
            val eq' = rw p1 (Eq (pr (x,y)) (pr (x,app F x))) eq
        in andE2 (equalParts eq') end
      | _ => err "class function") | _ => err "class function")
  val thm_class_function_graph_pair = lawUnder "thm_class_function_graph_pair" [vF,vx]
    (fn [F,x] => [predicateAt def_class_function_cert [F],In x (EInject (CHDom F))] | _ => err "class function")
    (fn [F,x] => (fn [cf,m] =>
        choose (andE2 (fwd (elem def_big_domain_cert [F] x) m)) (fn y => fn xy =>
          rw (citeLaw thm_class_function_pair_value [F,x,y] [cf,xy]) (In (pr (x,app F x)) F) xy)
      | _ => err "class function") | _ => err "class function")
  fun valueIsSet F cf m = citeLaw thm_class_function_value_is_set [F,#1 (dest_in (concl m))] [cf,m]
  (* m : (t,u) in F  ==>  u = F(t) *)
  fun pairValue F cf m =
    let val (t,u) = pairParts (#1 (dest_in (concl m)))
    in citeLaw thm_class_function_pair_value [F,t,u] [cf,m] end
  (* m : t in Dom F  ==>  (t,F(t)) in F *)
  fun pairIn F cf m = citeLaw thm_class_function_graph_pair [F,#1 (dest_in (concl m))] [cf,m]
  (* m : p in F  ==>  pr1 p in Dom F *)
  fun firstInDomain F cf m =
    let val (p,_) = dest_in (concl m)
        val k = CPr1 p
        val eq = use (allE (use (allE classFunctionMemberPair [F]) cf) [p]) m
        val pair = rw eq (In (pr (k,app F k)) F) m
        val pure = andE2 (andE2 (fwd (unf def_family_cert [F])
                     (andE1 (fwd (unf def_class_function_cert [F]) (lift (gl_of m) cf)))))
        val rule = elem def_big_domain_cert [F] k
        val ex = #2 (conj (rhsOf rule))
    in TypeFormerModels.pure_comps pure pair (fn g => fn small => fn _ =>
         bwd rule (andI small (exI ex (app F k) (lift g pair)))) end
  (* [WHY] #8448: proved once; classFnSub built this derivation again for each of its uses
     (lem_stage_function_unique, lem_set_rank_function_unique,
     lem_ordinal_iteration_solution_unique: 261731 symbols each, MKTD1A_PROOF_REPETITIONS).
     H, F class functions, Dom H = D, H(t) = F(t) for every t in D  ==>  H c= F. *)
  (* the bound variable of the agreement premise: MP compares formulas with their bound names, so
     classFnSub states the premise with this one *)
  val agreementVar = DefGen.fresh_var ()
  val lem_class_function_sub =
    let
      val (hv, fv, dv, tv) = (DefGen.fresh_var (), DefGen.fresh_var (), DefGen.fresh_var (), agreementVar)
      val (H, F, D, t) = (EVar hv, EVar fv, EVar dv, EVar tv)
      val agreeOn = Fa tv (Impl (In t D) (Eq (app H t) (app F t)))
      val g = [agreeOn, Eq (dom H) D, classFn F, classFn H]
      val cfH = hyp g (classFn H)
      val agreement = use (use (freshAll lem_class_function_agreement [H,F]) cfH) (hyp g (classFn F))
      val pv = DefGen.fresh_var ()
      val p = EVar pv
      val m = hyp (In p H :: g) (In p H)
      val k = CPr1 p
      val kD = rw (lift (gl_of m) (hyp g (Eq (dom H) D))) (In k D) (firstInDomain H cfH m)
      val same = use (allE (hyp (gl_of kD) agreeOn) [k]) kD
      val sub = subI H F pv (fwd (use (allE agreement [p]) same) m)
    in DefGen.verify "lem_class_function_sub"
         (allI hv (allI fv (allI dv (impI (impI (impI (impI sub))))))) end
  (* cfH, cfF : class functions;  domH : Dom H = D;  same m : H(t) = F(t) for m : t in D.
     Then H c= F. *)
  fun classFnSub H F cfH cfF D domH same =
    let val t = EVar agreementVar
        val agree = allI agreementVar (impI (same (hyp (In t D :: gl_of cfH) (In t D))))
    in use (use (use (use (freshAll lem_class_function_sub [H,F,D]) cfH) cfF) domH) agree end

  (* The collected family {P(H(b)) | b in A}, with the binders of def_v_stage_laws. *)
  fun family H A = CKappa (ClassBound vy
    (Ex vb (And (In (EVar vb) A) (Eq (EVar vy) (pow (app H (EVar vb)))))))
  fun stageEquation H A = Eq (app H A) (cup (family H A))
  fun stageLaws H = EInject (HP (TpSymbol ("isVStageSequence",false,[lo H])))
  (* laws : isVStageSequence(H),  ord : A ordinal  ==>  stageEquation H A *)
  fun lawAt H laws ord =
    let val A = case concl ord of EInject h => valOf (destHPOrd h) | _ => err "ordinal"
    in use (allE (fwd (unf def_v_stage_laws_cert [H]) laws) [A]) ord end
  (* bIn : b in A,  xIn : x in P(H(b)),  pSet : P(H(b)) set  ==>  x in U {P(H(b)) | b in A} *)
  fun familyIntro H bIn xIn pSet =
    let val (b,A) = dest_in (concl bIn)
    in citeLaw (Thm.named_theorem "lem_member_of_stage_family") [H,A,b,#1 (dest_in (concl xIn))] [bIn,xIn,pSet] end
  fun familyElim H m k =
    unionElim m (fn y => fn info =>
      let val parts = fwd (kappa_iff (case dest_in (concl (andE1 info)) of (_,K) => K) y) (andE1 info)
          val (x,_) = dest_in (concl m)
      in choose (andE2 parts) (fn b => fn bInfo =>
           let val g = gl_of bInfo
               val eq = andE2 bInfo
               val P = pow (app H b)
           in k b (andE1 bInfo) (rw eq (In x P) (lift g (andE2 info)))
                  (rw eq (Set P) (lift g (andE1 parts))) end) end)
  (* law : stageEquation H A *)
  fun stageParts law =
    let val (value,_) = dest_eq (concl law)
    in case value of EInject h => (value, #1 (valOf (destCHValOf h))) | _ => err "stage value" end
  fun stageIntro law bIn xIn pSet =
    let val (value,H) = stageParts law
        val (x,_) = dest_in (concl xIn)
    in rw (eqSym law) (In x value) (familyIntro H bIn xIn pSet) end
  (* m : x in H(A) ==> k b (b in A) (x in P(H(b))) (P(H(b)) set) *)
  fun stageElim law m k =
    let val (_,H) = stageParts law
        val (x,_) = dest_in (concl m)
    in familyElim H (rw law (In x (#2 (dest_eq (concl law)))) m) k end

  (* H is a class function on ON satisfying the stage equation at every member of ON. *)
  fun stageFunction H = And (And (classFn H) (Eq (dom H) on))
    (Fa vA (Impl (In (EVar vA) on) (stageEquation H (EVar vA))))
  fun equationAt core m = use (allE (andE2 core) [#1 (dest_in (concl m))]) m
  (* m : a in ON  ==>  H(a) set *)
  fun stageIsSet H core m =
    valueIsSet H (andE1 (andE1 core))
      (rw (eqSym (andE2 (andE1 core))) (In (#1 (dest_in (concl m))) (dom H)) m)
end
end;

local
  open GlobVar ThmWithPrf SeqKit DunaevPairRules VonNeumannStageKit

  val stepSet =
    let
      val fv = DefGen.fresh_var ()
      val f = EVar fv
      val g = [Set f]
      val law = unf def_von_neumann_step_g_cert [f]
      val (stepTerm,united) = dest_eq (concl law)
      val K = case united of EInject h => valOf (destCHUnion h) | _ => err "step union"
      val domSet = use (freshAll thm_set_domain [f]) (hyp g (Set f))
      fun operation b = pow (app f b)
      val wv = DefGen.fresh_var ()
      fun representatives m =
        let val (y,_) = dest_in (concl m)
            val target = Ex wv (And (In (EVar wv) (dom f)) (Eq (operation (EVar wv)) y))
        in choose (andE2 (fwd (kappa_iff K y) m)) (fn b => fn info =>
             exI target b (andI (andE1 info) (eqSym (andE2 info)))) end
      val familySet = setOfRange domSet K operation representatives
      val unionSet = use (freshAll thm_union_set_from_tarski [K]) familySet
    in renamed [vF] (allI fv (impI (rw (eqSym law) (Set stepTerm) unionSet))) end

  (* Restriction of a class function to a part of its domain. *)
  val fv = DefGen.fresh_var () and av = DefGen.fresh_var () and bv = DefGen.fresh_var ()
  val F = EVar fv and a = EVar av and b = EVar bv
  val R = eRestrict (F,a)
  val lem_restriction_graph_pair = lawUnder "lem_restriction_graph_pair" [vF,va,vx]
    (fn [F,a,t] => [classFn F,In t a,In t (dom F)] | _ => err "restriction")
    (fn [F,a,t] => (fn [cf,mA,mDom] =>
        let val p = pr (t,app F t)
            val pF = pairIn F cf mDom
            val first = rw (eqSym (firstOf (t,app F t))) (In (CPr1 p) a) mA
        in bwd (elem def_domain_restriction_cert [F,a] p) (andI (in_set pF) (andI pF first)) end
      | _ => err "restriction") | _ => err "restriction")
  fun inRestriction cf mA mDom =       (* t in a, t in Dom F  ==>  (t,F(t)) in F|a *)
    citeLaw lem_restriction_graph_pair [F,a,#1 (dest_in (concl mA))] [cf,mA,mDom]

  val restrictionDomain =
    let
      val h = And (classFn F) (Sub a (dom F))
      val g = [h]
      val facts = hyp g h
      val tv = DefGen.fresh_var ()
      val t = EVar tv
      val rule = elem def_big_domain_cert [R] t
      val g1 = In t (dom R) :: g
      val down = choose (andE2 (fwd rule (hyp g1 (In t (dom R))))) (fn u => fn tu =>
        let val parts = andE2 (fwd (elem def_domain_restriction_cert [F,a] (pr (t,u))) tu)
        in rw (firstOf (t,u)) (In t a) (andE2 parts) end)
      val g2 = In t a :: g
      val m = hyp g2 (In t a)
      val member = inRestriction (lift g2 (andE1 facts)) m (into (andE2 facts) m)
      val ex = #2 (conj (rhsOf rule))
      val up = bwd rule (andI (in_set m) (exI ex (app F t) member))
    in renamed [vF,va] (allI fv (allI av (impI
         (eqI (subI (dom R) a tv down) (subI a (dom R) tv up))))) end

  val restrictionValue =
    let
      val h = And (classFn F) (And (In b a) (In b (dom F)))
      val g = [h]
      val facts = hyp g h
      val cf = andE1 facts
      val member = inRestriction cf (andE1 (andE2 facts)) (andE2 (andE2 facts))
      fun valueOf m =
        pairValue F cf (andE1 (andE2 (fwd
          (elem def_domain_restriction_cert [F,a] (#1 (dest_in (concl m)))) m)))
      fun unique _ _ one two = eqTrans (valueOf one) (eqSym (valueOf two))
      val value = TypeFormerModels.eval_at member unique (valueIsSet F cf (andE2 (andE2 facts)))
    in renamed [vF,va,vb] (allI fv (allI av (allI bv (impI value)))) end

  (* An ordinal class that is not a set contains every member of ON. *)
  val ordinalCases =
    let
      val Av = DefGen.fresh_var ()
      val A = EVar Av
      val g = [ordP A]
      val ordA = hyp g (ordP A)
      val gs = Set A :: g
      val small = orI1 (Eq A on) (use (allE thm_set_ord_to_in_on [A])
                    (andI (hyp gs (Set A)) (lift gs ordA)))
      val gp = Neg (Set A) :: g
      val large = hyp gp (Neg (Set A))
      fun memberOn m =
        use (allE thm_set_ord_to_in_on [#1 (dest_in (concl m))])
            (andI (in_set m) (use (freshAll thm_elem_of_ordinal_is_ordinal [A,#1 (dest_in (concl m))])
                                  (both ordA m)))
      val tv = DefGen.fresh_var () and zv = DefGen.fresh_var ()
      val t = EVar tv and z = EVar zv
      val down = subI A on tv (memberOn (hyp (In t A :: gp) (In t A)))
      val gt = In t on :: gp
      val tOn = hyp gt (In t on)
      val gn = Neg (In t A) :: gt
      val absent = hyp gn (Neg (In t A))
      val gz = In z A :: gn
      val zA = hyp gz (In z A)
      fun impossible m = botE (negE (lift (gl_of m) absent) m) (In z t)
      val zt = byCases (trichotomy (memberOn zA) (lift gz tOn))
        (fn m => m)
        (fn same => impossible (rw same (In t A) (lift (gl_of same) zA)))
        (fn m => impossible (into (use (allE (transOrd ordA) [z]) (lift (gl_of m) zA)) m))
      val smallA = hereditary (subI A t zv zt) (lift gn (in_set tOn))
      val contradiction = botE (negE (lift gn large) smallA) (In t A)
      val up = subI on A tv (cases gt (In t A) (hyp (In t A :: gt) (In t A)) contradiction)
    in renamed [vA] (allI Av (impI (cases g (Set A) small (orI2 (In A on) (eqI down up))))) end

  val unionOfOrdinals =
    let
      val Tv = DefGen.fresh_var ()
      val T = EVar Tv
      val S = cup T
      val h = And (Set T) (Sub T on)
      val g = [h]
      val facts = hyp g h
      val ruleT = unf def_transitive_class_cert [S]
      val (tv,_) = dest_fora (rhsOf ruleT)
      val zv = DefGen.fresh_var ()
      val z = EVar zv
      val transitive = bwd ruleT (generalize tv (fn t =>
        impI (unionElim (hyp (In t S :: g) (In t S)) (fn y => fn info =>
          let val yOn = into (andE2 facts) (andE1 info)
              val gz = In z t :: gl_of info
              val zy = into (inside (andE2 info) yOn) (hyp gz (In z t))
          in subI t S zv (unionIntro (lift gz (andE1 info)) zy) end))))
      val rule = unf def_ordinal_class_cert [S]
      val (bv,_) = dest_fora (#2 (conj (rhsOf rule)))
      val memberTransitive = generalize bv (fn b =>
        impI (unionElim (hyp (In b S :: g) (In b S)) (fn _ => fn info =>
          let val bOn = inOn (andE2 info) (into (andE2 facts) (andE1 info))
          in andE1 (fwd (unf def_ordinal_class_cert [b]) (ordOf bOn)) end)))
      val ordS = bwd rule (andI transitive memberTransitive)
      val setS = use (freshAll thm_union_set_from_tarski [T]) (andE1 facts)
    in renamed [vA] (allI Tv (impI (use (allE thm_set_ord_to_in_on [S]) (andI setS ordS)))) end
in
  val lem_von_neumann_step_set = DefGen.verify "lem_von_neumann_step_set" stepSet
  val lem_restriction_domain = DefGen.verify "lem_restriction_domain" restrictionDomain
  val lem_restriction_value = DefGen.verify "lem_restriction_value" restrictionValue
  val lem_ordinal_class_cases = DefGen.verify "lem_ordinal_class_cases" ordinalCases
  val lem_union_of_ordinal_set_in_on =
    DefGen.verify "lem_union_of_ordinal_set_in_on" unionOfOrdinals
end;

(* Existence of the stage function on ON. *)
local
  open GlobVar ThmWithPrf SeqKit DunaevPairRules VonNeumannStageKit
  fun setAt m = use (freshAll lem_von_neumann_step_set [#1 (dest_in (concl m))]) (in_set m)
  val {graph,cf,value,inDomain,fromDomain,...} = classFunctionGraph [] eSets eVonNeumannStepG setAt
  val dv = DefGen.fresh_var ()
  fun inclusion A B move = subI A B dv (move (hyp [In (EVar dv) A] (In (EVar dv) A)))
  val domEq = eqI (inclusion (dom graph) eSets fromDomain) (inclusion eSets (dom graph) inDomain)
  val recursion = use (allE thm_transfinite_recursion [graph]) (andI cf domEq)
  val (existsF,_) = TypeFormerModels.eu_parts recursion
  val target = Ex vH (stageFunction (EVar vH))
  val fv = DefGen.fresh_var ()
  val built = exE_as fv existsF (fn h =>
    let
      val F = EVar fv
      val g = [h]
      val facts = fwd (unf def_recursion_solution_cert [graph,F]) (hyp g h)
      val Fcf = andE1 (andE1 facts)
      val Fdom = andE2 (andE1 facts)
      val law = fwd (unf def_recursion_law_cert [F,graph,on]) (andE2 facts)
      val qv = DefGen.fresh_var ()
      val q = EVar qv
      val gq = In q on :: g
      val mq = hyp gq (In q on)
      val Rq = eRestrict (F,q)
      val step1 = use (allE (lift gq law) [q,Rq]) (andI mq (eqRefl gq Rq))
      val Rset = use (use (allE thm_set_restriction [F,q]) (lift gq Fcf)) (in_set mq)
      val step2 = value (setInV Rset)
      val qDom = rw (eqSym Fdom) (Sub q (dom F)) (onSub mq)
      val domR = use (freshAll lem_restriction_domain [F,q]) (both Fcf qDom)
      val onStage = freshAll thm_von_neumann_step_g_on_stage [Rq,F,q]
      val (bv,body) = dest_fora (#2 (conj (#1 (dest_impl (concl onStage)))))
      val values = generalize bv (fn b =>
        let val mb = hyp (In b q :: gq) (In b q)
        in impI (use (freshAll lem_restriction_value [F,q,b])
                     (both Fcf (andI mb (into qDom mb)))) end)
      val step3 = use onStage (andI domR values)
      val equation = allI qv (impI (eqTrans step1 (eqTrans step2 step3)))
      val stable = allI vA (allE equation [EVar vA])
    in exI target F (andI (andI Fcf Fdom) stable) end)
in
  val lem_von_neumann_stage_function_exists =
    DefGen.verify "lem_von_neumann_stage_function_exists" built
end;

(* Facts about any stage function H. *)
local
  open GlobVar ThmWithPrf SeqKit DunaevPairRules VonNeumannStageKit
  val hv = DefGen.fresh_var ()
  val H = EVar hv
  val g0 = [stageFunction H]
  val core = hyp g0 (stageFunction H)

  (* By epsilon-induction every set is a subclass of some stage.  For a set x the least upper
     bound of the successors of stages chosen for its members is again a member of ON. *)
  val covers =
    let
      fun body y = And (In (EVar va) on) (Sub y (app H (EVar va)))
      fun someStage y = Ex va (body y)
      fun candidates y = ClassBound va (body y)
      fun chosen y = CEps (candidates y)
      val wv = DefGen.fresh_var ()
      val W = CKappa (ClassBound wv (someStage (EVar wv)))
      val xv = DefGen.fresh_var ()
      val x = EVar xv
      val gx = In x (pow W) :: g0
      val parts = fwd (elem def_power_class_cert [W] x) (hyp gx (In x (pow W)))
      (* m : y in x  ==>  chosen y in ON /\ y c= H(chosen y) *)
      fun chosenAt m =
        let val (y,_) = dest_in (concl m)
        in epsFact (candidates y) (andE2 (fwd (kappa_iff W y) (into (andE2 parts) m))) end
      fun operation y = succ (chosen y)
      val tv = DefGen.fresh_var () and yv = DefGen.fresh_var ()
      val t = EVar tv and y = EVar yv
      val uv = DefGen.fresh_var ()   (* not yv: succ (chosen y) is substituted for t below *)
      val T = CKappa (ClassBound tv (Ex uv (And (In (EVar uv) x) (Eq (operation (EVar uv)) t))))
      fun representatives m = andE2 (fwd (kappa_iff T (#1 (dest_in (concl m)))) m)
      val setT = setOfRange (andE1 parts) T operation representatives
      val ordinalsT = subI T on tv
        (choose (representatives (hyp (In t T :: gx) (In t T))) (fn _ => fn info =>
           rw (andE2 info) (In t on) (succOn (andE1 (chosenAt (andE1 info))))))
      val S = cup T
      val onS = use (freshAll lem_union_of_ordinal_set_in_on [T]) (andI setT ordinalsT)
      val gy = In y x :: gx
      val my = hyp gy (In y x)
      val at = chosenAt my
      val c = chosen y
      val rule = kappa_iff T (succ c)
      val ex = #2 (conj (rhsOf rule))
      val inT = bwd rule (andI (in_set (succOn (andE1 at)))
                  (exI ex y (andI my (eqRefl gy (succ c)))))
      val inS = unionIntro inT (selfInSucc (in_set (andE1 at)))
      val inStage = stageIntro (equationAt core onS) inS (powIntro (andE2 at) (in_set my))
                      (powSet (stageIsSet H core (andE1 at)))
      val sub = subI x (app H S) yv inStage
      val xW = bwd (kappa_iff W x) (andI (andE1 parts) (exI (someStage x) S (andI onS sub)))
      val all = use (EpsIndAx W) (subI (pow W) W xv xW)
      val X = EVar vx
      val g = Set X :: g0
      val result = andE2 (fwd (kappa_iff W X) (into all (setInV (hyp g (Set X)))))
    in renamed [vH] (allI hv (impI (allI vx (impI result)))) end
  val lem_stage_function_covers = DefGen.verify "lem_stage_function_covers" covers

  (* At the proper class ON both sides of the stage equation are V. *)
  val laws =
    let
      val value = use (freshAll (Mktd1Reader.theorem "lem_value_at_proper_class") [H,on]) thm_burali_forti_on_proper
      val U = cup (family H on)
      val tv = DefGen.fresh_var ()
      val t = EVar tv
      val gu = In t U :: g0 and gt = In t eSets :: g0
      val down = setInV (in_set (hyp gu (In t U)))
      val mt = hyp gt (In t eSets)
      val covered = use (allE (use (freshAll lem_stage_function_covers [H]) core) [t]) (in_set mt)
      val up = choose covered (fn _ => fn info =>
        familyIntro H (andE1 info) (powIntro (andE2 info) (lift (gl_of info) (in_set mt)))
                    (powSet (stageIsSet H core (andE1 info))))
      val atOn = eqTrans (lift g0 value) (eqSym (eqI (subI U eSets tv down) (subI eSets U tv up)))
      val rule = unf def_v_stage_laws_cert [H]
      val (Av,_) = dest_fora (rhsOf rule)
      fun equation A =
        let
          val g = ordP A :: g0
          val split = use (freshAll lem_ordinal_class_cases [A]) (hyp g (ordP A))
          val (l,r) = dest_or (concl split)
        in orE split (equationAt core (hyp (l :: g) l))
             (rw (eqSym (hyp (r :: g) r)) (stageEquation H A) (lift (r :: g) atOn)) end
    in renamed [vH] (allI hv (impI (bwd rule (generalize Av (fn A => impI (equation A)))))) end

  (* Ordinal induction: a stage function agrees with every class function satisfying the laws. *)
  val unique =
    let
      val fv = DefGen.fresh_var ()
      val F = EVar fv
      val h = And (classFn F) (stageLaws F)
      val g = h :: g0
      val facts = hyp g h
      val tv = DefGen.fresh_var ()
      fun step onA earlier =
        let
          val (a,_) = dest_in (concl onA)
          val lawH = equationAt core onA
          val lawF = lawAt F (andE2 facts) (ordOf onA)
          val zv = DefGen.fresh_var ()
          val z = EVar zv
          fun side X Y lawX lawY same =
            let val m = hyp (In z (app X a) :: gl_of onA) (In z (app X a))
            in subI (app X a) (app Y a) zv (stageElim lawX m (fn b => fn bIn => fn zP => fn pSet =>
                 let val eq = same bIn
                     val P = pow (app Y b)
                 in stageIntro lawY bIn (rw eq (In z P) zP) (rw eq (Set P) pSet) end)) end
        in eqI (side H F lawH lawF earlier) (side F H lawF lawH (fn m => eqSym (earlier m))) end
      val agree = ordinalInduction g tv (fn t => Eq (app H t) (app F t)) step
      fun same m = use (allE agree [#1 (dest_in (concl m))]) m
      val sub = classFnSub H F (lift g (andE1 (andE1 core))) (andE1 facts) on
                           (lift g (andE2 (andE1 core))) same
      val everyF = allI fv (impI sub)
    in renamed [vH] (allI hv (impI (allI vF (allE everyF [EVar vF])))) end
in
  val lem_stage_function_covers = lem_stage_function_covers
  val lem_stage_function_laws = DefGen.verify "lem_stage_function_laws" laws
  val lem_stage_function_unique = DefGen.verify "lem_stage_function_unique" unique
end;

(* The canonical graph is the stage function: it contains H because H is contained in every
   class function satisfying the laws, and it is contained in H because H satisfies them. *)
local
  open GlobVar ThmWithPrf SeqKit DunaevPairRules VonNeumannStageKit
  val hv = DefGen.fresh_var ()
  val core = exE_as hv lem_von_neumann_stage_function_exists (fn h =>
    let
      val H = EVar hv
      val g = [h]
      val coreH = hyp g h
      val lawsH = use (freshAll lem_stage_function_laws [H]) coreH
      val uniqueH = use (freshAll lem_stage_function_unique [H]) coreH
      val below = use (freshAll thm_v_stage_graph_sub_witness [H])
                      (andI (andE1 (andE1 coreH)) lawsH)
      val zv = DefGen.fresh_var ()
      val z = EVar zv
      val gz = In z H :: g
      val mz = hyp gz (In z H)
      val rule = elem def_v_stage_graph_cert [] z
      val (Vv,_) = dest_fora (#2 (conj (rhsOf rule)))
      val inEvery = generalize Vv (fn V =>
        let val premise = And (classFn V) (stageLaws V)
            val gp = premise :: gz
        in impI (into (use (allE uniqueH [V]) (hyp gp premise)) (lift gp mz)) end)
      val above = subI H stageGraph zv (bwd rule (andI (in_set mz) inEvery))
    in rw (eqI above below) (stageFunction stageGraph) coreH end)
  val lem_canonical = DefGen.verify "lem_von_neumann_stage_graph_function" core
  val a = EVar va
  val ga = [In a on]
  val stageSet = allI va (impI (stageIsSet stageGraph lem_canonical (hyp ga (In a on))))
in
  val lem_von_neumann_stage_graph_function = lem_canonical
  val thm_von_neumann_stage_graph_is_class_function =
    DefGen.verify "thm_von_neumann_stage_graph_is_class_function" (andE1 lem_canonical)
  val thm_von_neumann_stage_graph_laws = DefGen.verify "thm_von_neumann_stage_graph_laws"
    (use (freshAll lem_stage_function_laws [stageGraph]) lem_canonical)
  (* forall a. a in ON --> VStageGraph(a) set *)
  val lem_von_neumann_stage_set = DefGen.verify "lem_von_neumann_stage_set" stageSet
  (* forall x. x set --> exists a. a in ON /\ x c= VStageGraph(a) *)
  val thm_every_set_in_von_neumann_stage = DefGen.verify "thm_every_set_in_von_neumann_stage"
    (use (freshAll lem_stage_function_covers [stageGraph]) lem_canonical)
end;
