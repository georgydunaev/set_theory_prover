(**
  program/types/m_type_coinduction.ML

  Coinduction for the MKTD1 M-type (GitLab #8201): a bisimulation on MType(B) relates only equal
  trees. Untrusted library code; every step goes through ThmWithPrf.

  Proof (foundations, section "Formal counterparts in MKTD1"): for a bisimulation R let K be the
  class of keys k with (k, a) in t -> (k, a) in u for every pair (t, u) in R (one class per
  direction). K contains the empty word: both roots are the unique values at the empty key. K is
  closed under k -> <c, k>: a key <c, q> of t starts with an enabled letter <t(emp), i> (the key
  clause of MInvariant), so (q, a) lies in MTail(t, <t(emp), i>), and that tail is R-related to
  the corresponding tail of u. MPaths is the least class with these closure properties, and every
  key of a tree lies in MPaths, so each member of t lies in u and conversely.

  [WHY] Eigenvariables are fresh (DefGen.fresh_var) and renamed to the statement's names only by
  instantiation at the end: the definitions involved bind t, b, p, q, i, a, z, c, X, and an
  eigenvariable spelled like one of those binders would be captured on instantiation.
**)
structure MTypeCoinduction =
struct
local
  open GlobVar
  open ThmWithPrf
  open SeqKit
  open TypeFormerModels
  exception MTypeCoinductionError of string
  fun err s = raise MTypeCoinductionError s
  fun kap v body = EInject (HC (CpKappa (ClassBound v body)))
  fun app (f, x) = EInject (CHValOf (f, x))
  fun dest_iff f = case f of EInject (HP (TpIff (a, b))) => (a, b) | _ => err "dest_iff"
  fun dest_and f = case f of EInject (HP (TpAnd (a, b))) => (a, b) | _ => err "dest_and"
  fun dest_pair t =
    case t of EInject h__ => (case destCHOPair h__ of SOME pq => pq | NONE => err "dest_pair")
            | _ => err "dest_pair"
  fun substv w v phi =
    case Truth_Expression_subst (mk_tyvar_large_obj TClass w) Nat.zero v phi of
        SOME h => h
      | NONE => err "substv"
  val opair_inj_l = EqSubst.freshen thm_dunaev_opair_injective
  val pair_set_l = EqSubst.freshen thm_dunaev_pair_set
  fun fresh () = DefGen.fresh_var ()
  fun root t = app (t, emp)
  fun mType B = mSymbol "MType" [B]
  fun tailAt t b = mTail t (pr (root t, b))
  fun conj n th = if n = 0 then andE1 th else conj (n - 1) (andE2 th)
  fun last n th = if n = 0 then th else last (n - 1) (andE2 th)

  (* gl |- t in MType(B),  k : (gl' |- invariant step for t) -> (gl' |- C)  ==>  gl |- C.
     The step is: root in Dom(B) /\ branches /\ function /\ PureGraph /\ emp in Dom(t) /\ keys. *)
  fun invFacts B thMem k =
    let
      val (t, _) = dest_in (concl thMem)
      val witness = andE2 (fwd (elem def_m_type [B] t) thMem)
      val w = fresh ()
    in
      exE_as w witness (fn H =>
        let
          val g1 = H :: gl_of thMem
          val facts = hyp g1 H
          val inv = andE2 facts
        in
          k (use (allE (fwd (unf def_m_invariant [B, EVar w]) inv) [t]) (andE1 facts))
        end)
    end
  val sFunc = conj 2
  val sPure = conj 3
  val sEmp = conj 4
  val sKeys = last 5

  (* gl |- t function,  gl |- PureGraph(t),  gl |- (x, y) in t  ==>  gl |- t(x) = y *)
  fun evalPair thFunc thPure thPair =
    pure_comps thPure thPair (fn g => fn setX => fn setY =>
      let
        val L = lift g
        val (pxy, t) = dest_in (concl thPair)
        val (x, y) = dest_pair pxy
        val cf = andE1 (fwd (unf def_function_cert [t]) (L thFunc))
        val cfu = fwd (unf def_class_function_cert [t]) cf
        val fam = fwd (unf def_family_cert [t]) (andE1 cfu)
        val sv = fwd (unf def_set_valued_cert [t]) (andE2 cfu)
        val thDomIff = elem def_big_domain_cert [t] x
        val (_, drhs) = dest_iff (concl thDomIff)
        val (_, exfm) = dest_and drhs
        val xDom = bwd thDomIff (andI setX (exI exfm y (L thPair)))
        val setTx = use (allE sv [x]) xDom
        val (_, amo) = eu_parts (use (use (allE (fwd (unf def_has_concentrated_cert [t]) (andE1 fam)) [x]) xDom) setTx)
      in
        eval_at (L thPair) amo setY
      end)

  (* gl |- (emp, a) in s, function and purity of s and d, gl |- emp in Dom(d), gl |- s(emp) = d(emp)
     ==>  gl |- (emp, a) in d *)
  fun baseStep d thPair sF sP dF dP dEmp eqSD =
    let
      val (pa, _) = dest_in (concl thPair)
      val (_, a) = dest_pair pa
      val e1 = evalPair sF sP thPair
      val exb = andE2 (fwd (elem def_big_domain_cert [d] emp) dEmp)
      val w = fresh ()
    in
      exE_as w exb (fn h =>
        let
          val g1 = h :: gl_of thPair
          val L = lift g1
          val ph = hyp g1 h
          val e2 = evalPair (L dF) (L dP) ph
          val aw = eqTrans (eqSym (L e1)) (eqTrans (L eqSD) e2)
        in
          rw (eqSym aw) (In (pr (emp, a)) d) ph
        end)
    end
in
  (* |- forall B R. (forall t u. (t, u) in R -> t in MType(B) /\ u in MType(B) /\ t(emp) = u(emp)
                       /\ forall b. b in B(t(emp)) -> (MTail(t, (t(emp), b)), MTail(u, (u(emp), b))) in R)
                    -> forall t u. (t, u) in R -> t = u *)
  val thm_m_bisimulation : Thm =
    let
      val B = EVar vF
      val R = EVar vR
      val t0 = EVar vt and u0 = EVar vu and b0 = EVar vb
      val bisimFm =
        Fa vt (Fa vu (Impl (In (pr (t0, u0)) R)
          (And (In t0 (mType B)) (And (In u0 (mType B)) (And (Eq (root t0) (root u0))
            (Fa vb (Impl (In b0 (app (B, root t0))) (In (pr (tailAt t0 b0, tailAt u0 b0)) R))))))))
      val g0 = [bisimFm]
      val hB = hyp g0 bisimFm
      fun bis thR =
        let val (xy, _) = dest_in (concl thR)
            val (x, y) = dest_pair xy
        in use (allE (lift (gl_of thR) hB) [x, y]) thR end

      (* K for one direction: keys on which the source graph is included in the target graph *)
      fun inclusion dir =
        let
          val kv = fresh () and xv = fresh () and yv = fresh () and av = fresh ()
          fun sd (x, y) = if dir then (x, y) else (y, x)
          fun body k =
            let val (s, d) = sd (EVar xv, EVar yv)
            in Fa xv (Fa yv (Fa av (Impl (In (pr (EVar xv, EVar yv)) R)
                 (Impl (In (pr (k, EVar av)) s) (In (pr (k, EVar av)) d))))) end
          val K = kap kv (body (EVar kv))
          (* g |- the K-body at k, from a proof of the inner implication for a generic pair *)
          fun forPair g stepFn =
            let
              val h = In (pr (EVar xv, EVar yv)) R
              val g1 = h :: g
            in
              allI xv (allI yv (allI av (impI (stepFn (hyp g1 h)))))
            end
          fun sides thR =
            let
              val bs = bis thR
              val eqXY = conj 2 bs
            in
              if dir then (conj 0 bs, conj 1 bs, eqXY) else (conj 1 bs, conj 0 bs, eqSym eqXY)
            end
          (* gl ends in (x,y) in R; proves (emp, a) in S -> (emp, a) in D *)
          fun baseFor thR =
            let
              val (sMem, dMem, eqSD) = sides thR
              val (s, _) = dest_in (concl sMem)
              val (d, _) = dest_in (concl dMem)
              val hp = In (pr (emp, EVar av)) s
              val g2 = hp :: gl_of thR
            in
              impI (invFacts B (lift g2 sMem) (fn ss =>
                invFacts B (lift (gl_of ss) dMem) (fn ds =>
                  let val L = lift (gl_of ds)
                  in baseStep d (L (hyp g2 hp)) (L (sFunc ss)) (L (sPure ss)) (sFunc ds) (sPure ds)
                              (sEmp ds) (L eqSD) end)))
            end
          fun emptyIn setEmp =
            bwd (kappa_iff K emp) (andI setEmp (forPair (gl_of setEmp) baseFor))
          (* closure under (c, q) -> <c, q> for sets c, stated with fresh names *)
          fun closure g =
            let
              val cv = fresh () and qv = fresh ()
              val c = EVar cv and q = EVar qv
              val hc = And (Set c) (In q K)
              val g1 = hc :: g
              val setC = andE1 (hyp g1 hc)
              val qK = andE2 (hyp g1 hc)
              val qIff = fwd (kappa_iff K q) qK
              val setQ = andE1 qIff
              val qBody = andE2 qIff
              val k = pr (c, q)
              val setK = use (allE pair_set_l [c, q]) (andI setC setQ)
              fun closeFor thR =
                let
                  val (xy, _) = dest_in (concl thR)
                  val (x, _) = dest_pair xy
                  val bs = bis thR
                  val eqXY = conj 2 bs
                  val brx = last 3 bs
                  val (sMem, dMem, eqSD) = sides thR
                  val (s, _) = dest_in (concl sMem)
                  val (d, _) = dest_in (concl dMem)
                  val a = EVar av
                  val hp = In (pr (k, a)) s
                  val g2 = hp :: gl_of thR
                in
                  impI (invFacts B (lift g2 sMem) (fn ss =>
                    invFacts B (lift (gl_of ss) dMem) (fn ds =>
                      let
                        val g3 = gl_of ds
                        val L = lift g3
                        val ss = L ss
                        val php = L (hyp g2 hp)
                      in
                        pure_comps (sPure ss) php (fn g4 => fn setK4 => fn setA =>
                          let
                            val L4 = lift g4
                            val php4 = L4 php
                            val domIff = elem def_big_domain_cert [s] k
                            val (_, drhs) = dest_iff (concl domIff)
                            val (_, exfm) = dest_and drhs
                            val kDom = bwd domIff (andI setK4 (exI exfm a php4))
                            val keys = use (allE (L4 (sKeys ss)) [k]) kDom
                            val disj = andE2 keys
                            val (kIsEmp, kIsCons) = (fn f => case f of EInject (HP (TpOr ab)) => ab | _ => err "or") (concl disj)
                            (* the key is emp *)
                            val gE = kIsEmp :: g4
                            val keq = hyp gE kIsEmp
                            val ph0 = rw keq (In (pr (emp, a)) s) (lift gE php4)
                            val base = baseStep d ph0 (lift gE (sFunc ss)) (lift gE (sPure ss))
                                         (lift gE (L (sFunc ds))) (lift gE (L (sPure ds)))
                                         (lift gE (L (sEmp ds))) (lift gE (L eqSD))
                            val caseE = rw (eqSym keq) (In (pr (k, a)) d) base
                            (* the key starts with an enabled letter *)
                            val gC = kIsCons :: g4
                            val wi = fresh () and wq = fresh ()
                            val caseC =
                              exE_as wi (hyp gC kIsCons) (fn h1 =>
                                exE_as wq (hyp (h1 :: gC) h1) (fn h2 =>
                                  let
                                    val g5 = h2 :: h1 :: gC
                                    val L5 = lift g5
                                    val hh = hyp g5 h2
                                    val i = EVar wi
                                    val letter = pr (root s, i)
                                    val inj = use (allE opair_inj_l [c, q, letter, EVar wq]) (andE2 hh)
                                    val cEq = andE1 inj
                                    val iIn = andE1 hh
                                    val iInX = if dir then iIn
                                               else rw (eqSym (L5 eqXY)) (In i (app (B, root x))) iIn
                                    val pairR = use (allE (L5 brx) [i]) iInX
                                    val hp' = rw cEq (In (pr (pr (letter, q), a)) s) (L5 php4)
                                    val tailIff = elem def_m_tail [s, letter] (pr (q, a))
                                    val (_, trhs) = dest_iff (concl tailIff)
                                    val (_, exq) = dest_and trhs
                                    val (qb, qbody) = dest_ex exq
                                    val innerFm = substv qv qb qbody
                                    val setQA = use (allE pair_set_l [q, a]) (andI (L5 setQ) (L5 setA))
                                    val inSrcTail =
                                      bwd tailIff (andI setQA (exI exq q (exI innerFm a
                                        (andI (eqRefl g5 (pr (q, a))) hp'))))
                                    val (tx, ty) = (tailAt x i, #2 (dest_pair (#1 (dest_in (concl pairR)))))
                                    val inDstTail = use (use (allE (L5 qBody) [tx, ty, a]) pairR) inSrcTail
                                    val dLetter = pr (root d, i)
                                    val dIff = elem def_m_tail [d, dLetter] (pr (q, a))
                                    val exD = andE2 (fwd dIff inDstTail)
                                    val w1 = fresh () and w2 = fresh ()
                                  in
                                    exE_as w1 exD (fn h3 =>
                                      exE_as w2 (hyp (h3 :: g5) h3) (fn h4 =>
                                        let
                                          val g6 = h4 :: h3 :: g5
                                          val L6 = lift g6
                                          val hh2 = hyp g6 h4
                                          val inj2 = use (allE opair_inj_l [q, a, EVar w1, EVar w2]) (andE1 hh2)
                                          val m1 = rw (eqSym (andE1 inj2)) (In (pr (pr (dLetter, q), EVar w2)) d) (andE2 hh2)
                                          val m2 = rw (eqSym (andE2 inj2)) (In (pr (pr (dLetter, q), a)) d) m1
                                          val m3 = rw (eqSym (L6 (L5 (L eqSD)))) (In (pr (pr (letter, q), a)) d) m2
                                        in
                                          rw (eqSym (L6 cEq)) (In (pr (k, a)) d) m3
                                        end))
                                  end))
                          in
                            orE disj caseE caseC
                          end)
                      end)))
                end
              val kInK = bwd (kappa_iff K k) (andI setK (forPair g1 closeFor))
            in
              (cv, qv, hc, kInK)
            end
        in
          (K, body, emptyIn, closure)
        end

      (* final step for fresh t, u *)
      val tv = fresh () and uv = fresh ()
      val t = EVar tv and u = EVar uv
      val hR = In (pr (t, u)) R
      val gR = hR :: g0
      val thR = hyp gR hR
      val bs = bis thR
      fun sub dir =
        let
          val (K, _, emptyIn, closure) = inclusion dir
          val (sMem, dMem) = if dir then (conj 0 bs, conj 1 bs) else (conj 1 bs, conj 0 bs)
          val (s, _) = dest_in (concl sMem)
          val (d, _) = dest_in (concl dMem)
          val zv = fresh ()
          val z = EVar zv
          val hz = In z s
          val gz = hz :: gR
        in
          subI s d zv (invFacts B (lift gz sMem) (fn ss =>
            let
              val g1 = gl_of ss
              val L = lift g1
              val zIn = L (hyp gz hz)
              val setEmp = in_set (sEmp ss)
              val thEx = use (allE (fwd (unf def_pure_graph_cert [s]) (sPure ss)) [z]) zIn
              val w1 = fresh () and w2 = fresh ()
            in
              exE_as w1 thEx (fn h1 =>
                exE_as w2 (hyp (h1 :: g1) h1) (fn h2 =>
                  let
                    val g2 = h2 :: h1 :: g1
                    val L2 = lift g2
                    val hh = hyp g2 h2
                    val kk = EVar w1 and aa = EVar w2
                    val zEq = andE2 (andE2 hh)
                    val ph = rw zEq (In (pr (kk, aa)) s) (L2 zIn)
                    val domIff = elem def_big_domain_cert [s] kk
                    val (_, drhs) = dest_iff (concl domIff)
                    val (_, exfm) = dest_and drhs
                    val kDom = bwd domIff (andI (andE1 hh) (exI exfm aa ph))
                    val kMP = andE1 (use (allE (L2 (sKeys ss)) [kk]) kDom)
                    val thAll = andE2 (fwd (elem def_m_paths [] kk) kMP)
                    val inst = allE thAll [K]
                    val (prem, _) = dest_impl (concl inst)
                    val (_, closFm) = dest_and prem
                    (* closure in the eigenvariable names of def_m_paths *)
                    val (cv, qv, _, kInK) = closure g2
                    val freshClos = allI cv (allI qv (impI kInK))
                    val (cb, r1) = dest_fora closFm
                    val (qb, _) = dest_fora r1
                    val clos = allI cb (allI qb (allE freshClos [EVar cb, EVar qb]))
                    val kK = use inst (andI (emptyIn (L2 setEmp)) clos)
                    val kBody = andE2 (fwd (kappa_iff K kk) kK)
                    val inD = use (use (allE kBody [t, u, aa]) (lift g2 thR)) ph
                  in
                    rw (eqSym zEq) (In z d) inD
                  end))
            end))
        end
      val eqTU = eqI (sub true) (sub false)
      val lemma = allI tv (allI uv (impI eqTU))
      val final = allI vt (allI vu (allE lemma [EVar vt, EVar vu]))
    in
      allI vF (allI vR (impI final))
    end
  val thm_m_bisimulation = DefGen.verify "thm_m_bisimulation" thm_m_bisimulation  (* #8221: named where defined, so thm_m_corecursion_unique cites it *)

  (* |- forall B X a s h k.
          (forall x. x in X -> h(x) in MType(B) /\ k(x) in MType(B) /\ h(x)(emp) = a(x)
             /\ k(x)(emp) = a(x) /\ forall b. b in B(a(x)) -> s(x)(b) in X
             /\ MTail(h(x), (a(x), b)) = h(s(x)(b)) /\ MTail(k(x), (a(x), b)) = k(s(x)(b)))
       -> forall x. x in X -> h(x) = k(x)
     Uniqueness of corecursion: two maps from the states X of the coalgebra x |-> (a(x), s(x))
     into MType(B) that both commute with observation agree. R = {(h(x), k(x)) : x in X} is a
     bisimulation. *)
  val thm_m_corecursion_unique : Thm =
    let
      val B = EVar vF and X = EVar vX and aF = EVar va and sF = EVar vs
      val hF = EVar vh and kF = EVar vk
      val M = mType B
      fun aAt y = app (aF, y)
      fun sAt y b = app (app (sF, y), b)
      fun hAt y = app (hF, y)
      fun kAt y = app (kF, y)
      fun lawsAt y b =
        And (In (sAt y b) X)
          (And (Eq (mTail (hAt y) (pr (aAt y, b))) (hAt (sAt y b)))
               (Eq (mTail (kAt y) (pr (aAt y, b))) (kAt (sAt y b))))
      val x0 = EVar vx and b0 = EVar vb
      val hypFm =
        Fa vx (Impl (In x0 X)
          (And (In (hAt x0) M) (And (In (kAt x0) M) (And (Eq (root (hAt x0)) (aAt x0))
            (And (Eq (root (kAt x0)) (aAt x0))
              (Fa vb (Impl (In b0 (app (B, aAt x0))) (lawsAt x0 b0))))))))
      val g0 = [hypFm]
      val hH = hyp g0 hypFm
      fun facts thYX = let val (y, _) = dest_in (concl thYX)
                       in use (allE (lift (gl_of thYX) hH) [y]) thYX end
      val rv = fresh () and xw = fresh ()
      val R = kap rv (Ex xw (And (In (EVar xw) X) (Eq (EVar rv) (pr (hAt (EVar xw), kAt (EVar xw))))))
      (* g |- y in X  ==>  g |- (h(y), k(y)) in R *)
      fun memR thYX =
        let
          val g = gl_of thYX
          val (y, _) = dest_in (concl thYX)
          val p = pr (hAt y, kAt y)
          val fs = facts thYX
          val setP = use (allE pair_set_l [hAt y, kAt y]) (andI (in_set (conj 0 fs)) (in_set (conj 1 fs)))
          val iff = kappa_iff R p
          val (_, rhs) = dest_iff (concl iff)
          val (_, exfm) = dest_and rhs
        in
          bwd iff (andI setP (exI exfm y (andI thYX (eqRefl g p))))
        end
      val inst = allE (EqSubst.freshen thm_m_bisimulation) [B, R]
      (* the bisimulation hypothesis for R, proved for fresh t, u *)
      val tv = fresh () and uv = fresh ()
      val t = EVar tv and u = EVar uv
      val hR = In (pr (t, u)) R
      val gR = hR :: g0
      val exw = andE2 (fwd (kappa_iff R (pr (t, u))) (hyp gR hR))
      val wv = fresh ()
      val body =
        exE_as wv exw (fn h1 =>
          let
            val g1 = h1 :: gR
            val w = EVar wv
            val hh = hyp g1 h1
            val fs = facts (andE1 hh)
            val inj = use (allE opair_inj_l [t, u, hAt w, kAt w]) (andE2 hh)
            val tEq = eqSym (andE1 inj) and uEq = eqSym (andE2 inj)
            val memT = rw tEq (In t M) (conj 0 fs)
            val memU = rw uEq (In u M) (conj 1 fs)
            val rootT = rw tEq (Eq (root t) (aAt w)) (conj 2 fs)
            val rootU = rw uEq (Eq (root u) (aAt w)) (conj 3 fs)
            val rootTU = eqTrans rootT (eqSym rootU)
            (* [WHY] fresh b: facts instantiates the hypothesis, which binds b, with s(w)(b) *)
            val bv = fresh ()
            val b1 = EVar bv
            val hb = In b1 (app (B, root t))
            val gb = hb :: g1
            val L = lift gb
            val bIn = rw (L rootT) (In b1 (app (B, aAt w))) (hyp gb hb)
            val laws = use (allE (L (last 4 fs)) [b1]) bIn
            val y = sAt w b1
            val m0 = memR (andE1 laws)
            val m1 = rw (eqSym (andE1 (andE2 laws))) (In (pr (mTail (hAt w) (pr (aAt w, b1)), kAt y)) R) m0
            val m2 = rw (eqSym (andE2 (andE2 laws)))
                       (In (pr (mTail (hAt w) (pr (aAt w, b1)), mTail (kAt w) (pr (aAt w, b1)))) R) m1
            val m3 = rw (eqSym (L rootT))
                       (In (pr (mTail (hAt w) (pr (root t, b1)), mTail (kAt w) (pr (aAt w, b1)))) R) m2
            val m4 = rw (eqSym (L rootU))
                       (In (pr (mTail (hAt w) (pr (root t, b1)), mTail (kAt w) (pr (root u, b1)))) R) m3
            val m5 = rw (L tEq) (In (pr (tailAt t b1, mTail (kAt w) (pr (root u, b1)))) R) m4
            val m6 = rw (L uEq) (In (pr (tailAt t b1, tailAt u b1)) R) m5
            val branch = allI vb (allE (allI bv (impI m6)) [EVar vb])
          in
            andI memT (andI memU (andI rootTU branch))
          end)
      val lemma = allI tv (allI uv (impI body))
      val bisimR = allI vt (allI vu (allE lemma [EVar vt, EVar vu]))
      val eqAll = use inst bisimR
      (* conclusion for a fresh x *)
      val xv = fresh ()
      val hx = In (EVar xv) X
      val gx = hx :: g0
      val mx = memR (hyp gx hx)
      val eqx = use (allE (lift gx eqAll) [hAt (EVar xv), kAt (EVar xv)]) mx
      val concl0 = allI vx (allE (allI xv (impI eqx)) [EVar vx])
    in
      allI vF (allI vX (allI va (allI vs (allI vh (allI vk (impI concl0))))))
    end

  fun fmMCoalgHom (B, X, a, s, h) =
    EInject (HP (TpSymbol ("MCoalgHom", false, [lo B, lo X, lo a, lo s, lo h])))

  val def_m_coalgebra_hom_cert : KernelDefinitions.def_cert =
    KernelDefinitions.new_pred_definition {
      name = "def_m_coalgebra_hom",
      params = [LVariable_id vF, LVariable_id vX, LVariable_id va, LVariable_id vs, LVariable_id vH],
      extra_bound = [LVariable_id vx, LVariable_id vb],
      lhs = fn [B, X, a, s, h] => fmMCoalgHom (B, X, a, s, h)
             | _ => err "def_m_coalgebra_hom: arity",
      rhs = fn [B, X, a, s, h] => (fn [LVariable_id x, LVariable_id b] =>
        let
          val ex = EVar x and eb = EVar b
          val ax = app (a, ex)
          val hx = app (h, ex)
          val sxb = app (app (s, ex), eb)
        in
          Fa x (Impl (In ex X)
            (And (In hx (mType B))
              (And (Eq (root hx) ax)
                (Fa b (Impl (In eb (app (B, ax)))
                  (And (In sxb X) (Eq (mTail hx (pr (ax, eb))) (app (h, sxb)))))))))
        end
       | _ => err "def_m_coalgebra_hom: bound")
       | _ => err "def_m_coalgebra_hom: params"
    }

  val lem_m_corecursion_unique = DefGen.verify "lem_m_corecursion_unique" thm_m_corecursion_unique

  (* [WHY] Operator 2026-12-10: stated with MCoalgHom(B, X, a, s, _) and FamEqOver(h, k, X) *)
  val thm_m_corecursion_unique : Thm =
    let
      val B = EVar vF and X = EVar vX and a = EVar va and s = EVar vs
      val h = EVar vH and k = EVar vG
      val both = And (fmMCoalgHom (B, X, a, s, h)) (fmMCoalgHom (B, X, a, s, k))
      val g0 = [both]
      val hh = hyp g0 both
      val homH = fwd (unf def_m_coalgebra_hom_cert [B, X, a, s, h]) (andE1 hh)
      val homK = fwd (unf def_m_coalgebra_hom_cert [B, X, a, s, k]) (andE2 hh)
      val xv = fresh () and bv = fresh ()
      val ex = EVar xv and eb = EVar bv
      val gx = In ex X :: g0
      val hInX = hyp gx (In ex X)
      val fxH = use (allE (lift gx homH) [ex]) hInX
      val fxK = use (allE (lift gx homK) [ex]) hInX
      val ax = app (a, ex)
      val gb = In eb (app (B, ax)) :: gx
      val hInB = hyp gb (In eb (app (B, ax)))
      val fbH = use (allE (lift gb (andE2 (andE2 fxH))) [eb]) hInB
      val fbK = use (allE (lift gb (andE2 (andE2 fxK))) [eb]) hInB
      val lawsB = allI vb (allE (allI bv (impI (andI (andE1 fbH) (andI (andE2 fbH) (andE2 fbK))))) [EVar vb])
      val combinedX =
        andI (andE1 fxH)
          (andI (andE1 fxK)
            (andI (andE1 (andE2 fxH))
              (andI (andE1 (andE2 fxK)) lawsB)))
      val hypCombined = allI vx (allE (allI xv (impI combinedX)) [EVar vx])
      val raw = use (allE lem_m_corecursion_unique [B, X, a, s, h, k]) hypCombined
      val uFam = unf def_family_equality_over_cert [h, k, X]
      val (uv, _) = dest_fora (#2 (dest_iff (concl uFam)))
      val famEq = bwd uFam (allI uv (allE raw [EVar uv]))
    in
      allI vF (allI vX (allI va (allI vs (allI vH (allI vG (impI famEq))))))
    end
end
end;

fun m_coalgebra_hom_def_entry_fm () = KernelDefinitions.def_formula MTypeCoinduction.def_m_coalgebra_hom_cert;
val thm_m_bisimulation = MTypeCoinduction.thm_m_bisimulation;  (* named in the structure *)
val thm_m_corecursion_unique = DefGen.verify "thm_m_corecursion_unique" MTypeCoinduction.thm_m_corecursion_unique;
