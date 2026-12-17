(**
  program/mktd1/library/m_type_corecursion.ML

  Corecursion into the MKTD1 M-type (GitLab #8201, step 3), by reachability in a coalgebra.
  Untrusted library code; every step goes through ThmWithPrf. Uniqueness of the map is
  thm_m_corecursion_unique (m_type_coinduction.ML).

  A coalgebra on a class X of states gives each state x a label a(x) in Dom(B) and, for each
  branch b in B(a(x)), a next state s(x)(b) in X. Reach is the least class of quadruples
  (x, (p, (y, n))) that contains (x, (emp, (x, emp))) for x in X and is closed under
      (s(x)(b), (q, (y, n)))  |->  (x, (((a(x), b), q), (y, succ n)))   (b in B(a(x)), q, y sets,
                                                                          n in omega),
  so (x, (p, (y, n))) in Reach says: the word p of length n leads from x to y. Proved here:
    - closure (reachBase, reachStep) and induction (reachInd) for Reach;
    - inversion: a reachable quadruple is a base or a step quadruple, its word lies in MPaths,
      and its endpoints lie in X;
    - functionality: a word leads from x to at most one state;
    - the unfolded tree T(x) = {(p, a(y)) : (x, (p, (y, n))) in Reach} is a pure set-valued graph
      with root a(x) and MTail(T(x), (a(x), b)) = T(s(x)(b));
    - given that every T(x) is a set (hypothesis `small`), T(x) in MType(B) and
      H = {(x, T(x)) : x in X} satisfies the root and tail laws;
    - `small` holds when every fibre B(a) is a set: by induction on n, the words of length n
      that start at x form a set (a union over the branches b in B(a(x))), and T(x) is the image
      of their union over n in omega. If some fibre used by x is a proper class, so is T(x).

  [WHY] The statement parameters B, X, a, s are fresh variables (Bf, Xf, af, sf) inside the proof:
  MPaths binds X, the Dunaev pair binds a and x, and MInvariant binds t, b, p, q, i, so a
  parameter spelled like one of those binders would be captured when a definition is unfolded
  (compare m_type_coinduction.ML). Statements are renamed by instantiation at the end.
**)
structure MTypeCorecursion =
struct
local
  open GlobVar
  open ThmWithPrf
  open SeqKit
  open TypeFormerModels
  exception MTypeCorecursionError of string
  fun err s = raise MTypeCorecursionError s
  fun kap v body = EInject (HC (CpKappa (ClassBound v body)))
  fun app (f, x) = EInject (CHValOf (f, x))
  fun dom t = EInject (CHDom t)
  fun dest_iff f = case f of EInject (HP (TpIff (a, b))) => (a, b) | _ => err "dest_iff"
  fun dest_and f = case f of EInject (HP (TpAnd (a, b))) => (a, b) | _ => err "dest_and"
  fun dest_pair t =
    case t of EInject h__ => (case destCHOPair h__ of SOME pq => pq | NONE => err "dest_pair")
            | _ => err "dest_pair"
  fun dest_bunion t =
    case t of EInject h__ => (case destCHBinUnion h__ of SOME ab => ab | NONE => err "dest_bunion")
            | _ => err "dest_bunion"
  fun root t = app (t, emp)
  fun mType Bc = mSymbol "MType" [Bc]
  fun dest_set f = case setPart f of SOME t => t | NONE => err "dest_set"
  fun fresh () = DefGen.fresh_var ()
  fun conj n th = if n = 0 then andE1 th else conj (n - 1) (andE2 th)
  fun last n th = if n = 0 then th else last (n - 1) (andE2 th)
  (* the formula of an existential after instantiating its binder with t *)
  fun witnessed fm t =
    let val (v, body) = dest_ex fm
    in case Truth_Expression_subst (lo t) Nat.zero v body of SOME f => f | NONE => err "witnessed" end
  (* exI for n nested existentials: exIn fm [t1, ..., tn] th *)
  fun exIn fm [] th = th
    | exIn fm (t :: ts) th = exI fm t (exIn (witnessed fm t) ts th)
  (* exE for n nested existentials; k receives the eigenvariables and the body *)
  fun exEn 0 th k = k [] th
    | exEn n th k =
        let val w = fresh ()
        in exE_as w th (fn h =>
             exEn (n - 1) (hyp (h :: gl_of th) h) (fn ws => fn body => k (EVar w :: ws) body))
        end

  val opair_inj_l = EqSubst.freshen thm_dunaev_opair_injective
  val pair_set_l = EqSubst.freshen thm_dunaev_pair_set
  (* gl |- (a, b) = (c, d)  ==>  gl |- a = c /\ b = d *)
  fun pairInj thEq =
    let val (l, r) = dest_eq (concl thEq)
        val (a, b) = dest_pair l and (c, d) = dest_pair r
    in use (allE opair_inj_l [a, b, c, d]) thEq end
  fun pairSet thA thB =
    use (allE pair_set_l [dest_set (concl thA), dest_set (concl thB)]) (andI thA thB)

  val omegaInductive = fwd (unf def_inductive_class_cert [om]) thm_3_59_omega_inductive
  val setEmp0 = in_set (andE1 omegaInductive)
  fun setEmp gl = lift gl setEmp0

  (* gl |- emp = (c, q)  ==>  gl |- Bot.  The header {0, 1} of mark(c, 1) lies in (c, q). *)
  fun pairNotEmpty thEq =
    let
      val gl = gl_of thEq
      val (_, p) = dest_eq (concl thEq)
      val (c, q) = dest_pair p
      val thDef = lift gl (unf def_dunaev_opair_cert [c, q])
      val (_, rhs) = dest_eq (concl thDef)
      val (m1, m2) = dest_bunion rhs
      val (hdr, k1) = dest_bunion m1
      val e = case hdr of EInject h__ => (case destCHSingleton h__ of SOME t => t | NONE => err "hdr")
                        | _ => err "hdr"
      val (c0, c1) = case e of EInject h__ => (case destCHUPair h__ of SOME ab => ab | NONE => err "tag")
                             | _ => err "tag"
      val pairAx = EqSubst.freshen (PairSetAx (vA) (vB))
      val s0 = setEmp gl
      val c0c0 = use (allE pairAx [c0, c0]) (andI s0 s0)
      val s1 = rw (lift gl (allE (EqSubst.freshen thm_upair_diag_eq_singleton) [c0])) (Set c1) c0c0
      val sE = use (allE pairAx [c0, c1]) (andI s0 s1)
      val inHdr = bwd (elem def_singleton_cert [e] e) (andI sE (eqRefl gl e))
      val inM1 = bwd (elem def_binunion_cert [hdr, k1] e) (andI sE (orI1 (In e k1) inHdr))
      val inRhs = bwd (elem def_binunion_cert [m1, m2] e) (andI sE (orI1 (In e m2) inM1))
      val inP = rw (eqSym thDef) (In e p) inRhs
      val inEmp = rw (eqSym thEq) (In e emp) inP
    in
      negE (lift gl (allE thm_not_in_emptyset [e])) inEmp
    end

  val mpaths = mSymbol "MPaths" []
  (* gl |- emp in MPaths *)
  fun mpathsEmp gl =
    let
      val iff = elem def_m_paths [] emp
      val (_, rhs) = dest_iff (concl iff)
      val (_, allX) = dest_and rhs
      val (xv, body) = dest_fora allX
      val (cl, _) = dest_impl body
      val gc = cl :: gl
    in bwd (lift gl iff) (andI (setEmp gl) (allI xv (impI (andE1 (hyp gc cl))))) end
  (* gl |- c set,  gl |- q in MPaths  ==>  gl |- (c, q) in MPaths *)
  fun mpathsCons thC thQ =
    let
      val gl = gl_of thC
      val c = dest_set (concl thC)
      val (q, _) = dest_in (concl thQ)
      val iff = elem def_m_paths [] (pr (c, q))
      val (_, rhs) = dest_iff (concl iff)
      val (_, allX) = dest_and rhs
      val (xv, body) = dest_fora allX
      val (cl, _) = dest_impl body
      val gc = cl :: gl
      val hc = hyp gc cl
      val qX = use (allE (andE2 (fwd (elem def_m_paths [] q) (lift gc thQ))) [EVar xv]) hc
      val cqX = use (allE (andE2 hc) [c, q]) (andI (lift gc thC) qX)
      val setCQ = pairSet thC (in_set thQ)
    in bwd (lift gl iff) (andI setCQ (allI xv (impI cqX))) end

  (* ---- the coalgebra ---- *)
  val Bf = fresh () and Xf = fresh () and af = fresh () and sf = fresh ()
  val B = EVar Bf and X = EVar Xf and aF = EVar af and sF = EVar sf
  fun lab y = app (aF, y)
  fun nxt y b = app (app (sF, y), b)
  fun enabled y = app (B, lab y)
  fun word y b q = pr (pr (lab y, b), q)
  (* (x, (p, (y, n))): the word p of length n leads from x to y *)
  fun tr (x, p, y, n) = pr (x, pr (p, pr (y, n)))
  fun dest_tr t =
    let val (x, r1) = dest_pair t
        val (p, r2) = dest_pair r1
        val (y, n) = dest_pair r2
    in (x, p, y, n) end
  (* gl |- (x, (p, (y, n))) = (x', (p', (y', n')))  ==>  the four component equations *)
  fun trInj thEq =
    let val i1 = pairInj thEq
        val i2 = pairInj (andE2 i1)
        val i3 = pairInj (andE2 i2)
    in (andE1 i1, andE1 i2, andE1 i3, andE2 i3) end
  (* bound in the statement of the theorem, so they have names to read *)
  val coalg =
    Fa GlobVar.vx (Impl (In (EVar GlobVar.vx) X)
      (And (In (lab (EVar GlobVar.vx)) (dom B))
           (Fa GlobVar.vb (Impl (In (EVar GlobVar.vb) (enabled (EVar GlobVar.vx)))
                                (In (nxt (EVar GlobVar.vx) (EVar GlobVar.vb)) X)))))
  val g0 = [coalg]
  val hCoalg = hyp g0 coalg
  (* gl |- x in X  ==>  gl |- a(x) in Dom(B) /\ forall b. b in B(a(x)) -> s(x)(b) in X *)
  fun coalgAt thX = use (allE (lift (gl_of thX) hCoalg) [#1 (dest_in (concl thX))]) thX
  fun setLab thX = in_set (andE1 (coalgAt thX))
  fun nextIn thX thB = use (allE (andE2 (coalgAt thX)) [#1 (dest_in (concl thB))]) thB
  fun setWord thX thB thQ = pairSet (pairSet (setLab thX) (in_set thB)) thQ
  fun setTr thX thP thY thN = pairSet thX (pairSet thP (pairSet thY thN))
  (* omega: emp in omega, n in omega -> succ(n) in omega *)
  fun empOmega gl = lift gl (andE1 omegaInductive)
  fun succOmega thN = use (allE (andE2 omegaInductive) [#1 (dest_in (concl thN))]) thN

  (* ---- Reach ---- *)
  val cxv = fresh () and cbv = fresh () and cqv = fresh () and cyv = fresh () and cnv = fresh ()
  fun stepHyp C x b q y n =
    And (In x X) (And (In b (enabled x)) (And (Set q) (And (Set y) (And (In n om)
      (In (tr (nxt x b, q, y, n)) C)))))
  fun closed C =
    let val x = EVar cxv and b = EVar cbv and q = EVar cqv and y = EVar cyv and n = EVar cnv
    in And (Fa cxv (Impl (In x X) (In (tr (x, emp, x, emp)) C)))
           (Fa cxv (Fa cbv (Fa cqv (Fa cyv (Fa cnv (Impl (stepHyp C x b q y n)
              (In (tr (x, word x b q, y, succ n)) C)))))))
    end
  val rzv = fresh () and rCv = fresh ()
  val Reach = kap rzv (Fa rCv (Impl (closed (EVar rCv)) (In (EVar rzv) (EVar rCv))))

  (* gl |- z set and, for every closed C, (context with closed(C)) |- z in C  ==>  gl |- z in Reach *)
  fun intoReach setZ k =
    let
      val gl = gl_of setZ
      val z = dest_set (concl setZ)
      val iff = kappa_iff Reach z
      val (_, rhs) = dest_iff (concl iff)
      val (_, allC) = dest_and rhs
      val (cv, body) = dest_fora allC
      val (cl, _) = dest_impl body
      val gc = cl :: gl
    in bwd iff (andI setZ (allI cv (impI (k gc (EVar cv) (hyp gc cl))))) end

  (* gl |- x in X  ==>  gl |- (x, (emp, (x, emp))) in Reach *)
  fun reachBase thX =
    let val (x, _) = dest_in (concl thX)
        val gl = gl_of thX
    in intoReach (setTr (in_set thX) (setEmp gl) (in_set thX) (setEmp gl)) (fn gc => fn _ => fn hc =>
         use (allE (andE1 hc) [x]) (lift gc thX))
    end

  (* gl |- closed(C),  gl |- z in Reach  ==>  gl |- z in C *)
  fun reachInd thClosed thR =
    let val (z, _) = dest_in (concl thR)
        val (first, _) = dest_and (concl thClosed)
        val (_, body) = dest_fora first
        val (_, m) = dest_impl body
        val C = #2 (dest_in m)
    in use (allE (andE2 (fwd (kappa_iff Reach z) thR)) [C]) (lift (gl_of thR) thClosed) end

  (* gl |- x in X, b in B(a(x)), q set, y set, n in omega, (s(x)(b), (q, (y, n))) in Reach
     ==>  gl |- (x, (((a(x), b), q), (y, succ(n)))) in Reach *)
  fun reachStep thX thB thQ thY thN thR =
    let
      val (x, _) = dest_in (concl thX)
      val (b, _) = dest_in (concl thB)
      val q = dest_set (concl thQ) and y = dest_set (concl thY)
      val (n, _) = dest_in (concl thN)
      val setZ = setTr (in_set thX) (setWord thX thB thQ) thY (in_set (succOmega thN))
    in
      intoReach setZ (fn gc => fn C => fn hc =>
        let
          val L = lift gc
          val prev = use (allE (andE2 (fwd (kappa_iff Reach (tr (nxt x b, q, y, n))) (L thR))) [C]) hc
        in use (allE (andE2 hc) [x, b, q, y, n])
             (andI (L thX) (andI (L thB) (andI (L thQ) (andI (L thY) (andI (L thN) prev))))) end)
    end

  (* gl |- closed(C) from base : (g |- x in X) -> g |- (x, (emp, (x, emp))) in C and
     step : g |- x in X -> b in B(a(x)) -> q set -> y set -> n in omega
            -> (s(x)(b), (q, (y, n))) in C -> g |- (x, (((a(x), b), q), (y, succ(n)))) in C *)
  fun proveClosed gl C base step =
    let
      val x = EVar cxv and b = EVar cbv and q = EVar cqv and y = EVar cyv and n = EVar cnv
      val hx = In x X
      val gx = hx :: gl
      val thBase = allI cxv (impI (base (hyp gx hx)))
      val hs = stepHyp C x b q y n
      val gs = hs :: gl
      val hh = hyp gs hs
      val thStep = allI cxv (allI cbv (allI cqv (allI cyv (allI cnv (impI
                     (step (conj 0 hh) (conj 1 hh) (conj 2 hh) (conj 3 hh) (conj 4 hh) (last 5 hh)))))))
    in andI thBase thStep end

  (* ---- inversion ---- *)
  (* body of a step case: b in B(a(x)), q set, m in omega, p = ((a(x), b), q), n = succ(m),
     (s(x)(b), (q, (y, m))) in Reach;  conj 0..4 and last 5 *)
  val sbv = fresh () and sqv = fresh () and smv = fresh ()
  fun stepCase x p y n =
    Ex sbv (Ex sqv (Ex smv (And (In (EVar sbv) (enabled x)) (And (Set (EVar sqv)) (And (In (EVar smv) om)
      (And (Eq p (word x (EVar sbv) (EVar sqv))) (And (Eq n (succ (EVar smv)))
        (In (tr (nxt x (EVar sbv), EVar sqv, y, EVar smv)) Reach))))))))
  fun baseCase x p y n = And (Eq p emp) (And (Eq y x) (Eq n emp))
  (* shape: conj 0 x in X, conj 1 y in X, conj 2 p set, conj 3 p in MPaths, conj 4 n in omega,
     last 5 the two cases *)
  fun shape x p y n =
    And (In x X) (And (In y X) (And (Set p) (And (In p mpaths) (And (In n om)
      (Or (baseCase x p y n) (stepCase x p y n))))))
  val izv = fresh () and ixv = fresh () and ipv = fresh () and iyv = fresh () and inv' = fresh ()
  val Inv = kap izv (And (In (EVar izv) Reach) (Ex ixv (Ex ipv (Ex iyv (Ex inv'
              (And (Eq (EVar izv) (tr (EVar ixv, EVar ipv, EVar iyv, EVar inv')))
                   (shape (EVar ixv) (EVar ipv) (EVar iyv) (EVar inv'))))))))
  fun intoInv thReach thShape =
    let
      val (z, _) = dest_in (concl thReach)
      val (x, p, y, n) = dest_tr z
      val iff = kappa_iff Inv z
      val (_, rhs) = dest_iff (concl iff)
      val (_, inner) = dest_and rhs
      val (_, exs) = dest_and inner
      val gl = gl_of thReach
    in
      bwd iff (andI (in_set thReach) (andI thReach (exIn exs [x, p, y, n] (andI (eqRefl gl z) thShape))))
    end
  val invClosed =
    proveClosed g0 Inv
      (fn thX =>
         let
           val gl = gl_of thX
           val (x, _) = dest_in (concl thX)
           val sh = andI thX (andI thX (andI (setEmp gl) (andI (mpathsEmp gl) (andI (empOmega gl)
                      (orI1 (stepCase x emp x emp)
                        (andI (eqRefl gl emp) (andI (eqRefl gl x) (eqRefl gl emp))))))))
         in intoInv (reachBase thX) sh end)
      (fn thX => fn thB => fn thQ => fn thY => fn thN => fn thPrev =>
         let
           val gl = gl_of thX
           val (x, _) = dest_in (concl thX)
           val (b, _) = dest_in (concl thB)
           val q = dest_set (concl thQ) and y = dest_set (concl thY)
           val (n, _) = dest_in (concl thN)
           val w = word x b q
           val (zPrev, _) = dest_in (concl thPrev)
           val unf = fwd (kappa_iff Inv zPrev) thPrev
           val reachPrev = andE1 (andE2 unf)
           val thR = reachStep thX thB thQ thY thN reachPrev
         in
           exEn 4 (andE2 (andE2 unf)) (fn [x', p', y', n'] => fn body =>
             let
               val g = gl_of body
               val L = lift g
               val (_, qp, yy, _) = trInj (andE1 body)
               val sh' = andE2 body
               val yX = rw (eqSym yy) (In y X) (conj 1 sh')
               val qPaths = rw (eqSym qp) (In q mpaths) (conj 3 sh')
               val wPaths = mpathsCons (pairSet (setLab (L thX)) (in_set (L thB))) qPaths
               val sn = succ n
               val sc = exIn (stepCase x w y sn) [b, q, n]
                          (andI (L thB) (andI (L thQ) (andI (L thN) (andI (eqRefl g w)
                            (andI (eqRefl g sn) (L reachPrev))))))
               val sh = andI (L thX) (andI yX (andI (setWord (L thX) (L thB) (L thQ)) (andI wPaths
                          (andI (succOmega (L thN)) (orI2 (baseCase x w y sn) sc)))))
             in intoInv (L thR) sh end
             | _ => err "invClosed")
         end)

  (* gl |- (x, (p, (y, n))) in Reach  ==>  gl |- shape(x, p, y, n) *)
  fun inversion thR =
    let
      val (z, _) = dest_in (concl thR)
      val (x, p, y, n) = dest_tr z
      val thInv = reachInd (lift (gl_of thR) invClosed) thR
      val unf = fwd (kappa_iff Inv z) thInv
    in
      exEn 4 (andE2 (andE2 unf)) (fn [x', p', y', n'] => fn body =>
        let
          val (ex, ep, ey, en) = trInj (andE1 body)
          val sh1 = rw (eqSym ex) (shape x p' y' n') (andE2 body)
          val sh2 = rw (eqSym ep) (shape x p y' n') sh1
          val sh3 = rw (eqSym ey) (shape x p y n') sh2
        in rw (eqSym en) (shape x p y n) sh3 end
        | _ => err "inversion")
    end

  (* ---- functionality: a word leads from x to one state, whatever its index ---- *)
  val fzv = fresh () and fxv = fresh () and fpv = fresh () and fyv = fresh () and fnv = fresh ()
  val fov = fresh () and fmv = fresh ()
  fun unique x p y =
    Fa fov (Fa fmv (Impl (In (tr (x, p, EVar fov, EVar fmv)) Reach) (Eq (EVar fov) y)))
  val Fn = kap fzv (Ex fxv (Ex fpv (Ex fyv (Ex fnv
             (And (Eq (EVar fzv) (tr (EVar fxv, EVar fpv, EVar fyv, EVar fnv)))
                  (unique (EVar fxv) (EVar fpv) (EVar fyv)))))))
  fun intoFn setZ thUnique =
    let
      val z = dest_set (concl setZ)
      val (x, p, y, n) = dest_tr z
      val iff = kappa_iff Fn z
      val (_, rhs) = dest_iff (concl iff)
      val (_, exs) = dest_and rhs
    in bwd iff (andI setZ (exIn exs [x, p, y, n] (andI (eqRefl (gl_of setZ) z) thUnique))) end
  (* gl |- (x, (p, (y, n))) in Fn,  gl' |- (x, (p, (y', m))) in Reach  ==>  gl' |- y' = y
     (gl' extends gl).
     [WHY] unique(x, p, y) is instantiated before anything is rewritten: rewriting under its binder
     fov needs a forall introduction on fov, which the kernel refuses (ForaR) when fov is free in
     the context, as it is inside uniqueI. *)
  fun fnApply thF thR =
    let
      val (z, _) = dest_in (concl thF)
      val (x, p, y, _) = dest_tr z
      val (zr, _) = dest_in (concl thR)
      val (_, _, y', m) = dest_tr zr
      val thF' = lift (gl_of thR) thF
    in
      exEn 4 (andE2 (fwd (kappa_iff Fn z) thF')) (fn [x', p', _, _] => fn body =>
        let
          val (ex, ep, ey, _) = trInj (andE1 body)
          val r1 = rw ex (In (tr (x', p, y', m)) Reach) (lift (gl_of body) thR)
          val r2 = rw ep (In (tr (x', p', y', m)) Reach) r1
          val e = use (allE (andE2 body) [y', m]) r2
        in rw (eqSym ey) (Eq y' y) e end
        | _ => err "fnApply")
    end
  (* proves unique(x, p, y) from k : (g |- (x, (p, (y', m))) in Reach) -> g |- y' = y *)
  fun uniqueI gl x p y k =
    let val h = In (tr (x, p, EVar fov, EVar fmv)) Reach
        val g = h :: gl
    in allI fov (allI fmv (impI (k (hyp g h)))) end

  val fnClosed =
    proveClosed g0 Fn
      (fn thX =>
         let
           val gl = gl_of thX
           val (x, _) = dest_in (concl thX)
           val u = uniqueI gl x emp x (fn thR =>
             let
               val (z, _) = dest_in (concl thR)
               val (_, _, y', m) = dest_tr z
               val sh = inversion thR
               val g = gl_of thR
               val target = Eq y' x
               val hb = baseCase x emp y' m
               val gb = hb :: g
               val hs = stepCase x emp y' m
               val gs = hs :: g
             in
               orE (last 5 sh)
                 (andE1 (andE2 (hyp gb hb)))
                 (exEn 3 (hyp gs hs) (fn _ => fn body => botE (pairNotEmpty (conj 3 body)) target))
             end)
         in intoFn (setTr (in_set thX) (setEmp gl) (in_set thX) (setEmp gl)) u end)
      (fn thX => fn thB => fn thQ => fn thY => fn thN => fn thPrev =>
         let
           val gl = gl_of thX
           val (x, _) = dest_in (concl thX)
           val (b, _) = dest_in (concl thB)
           val q = dest_set (concl thQ) and y = dest_set (concl thY)
           val w = word x b q
           val u = uniqueI gl x w y (fn thR =>
             let
               val g = gl_of thR
               val (z, _) = dest_in (concl thR)
               val (_, _, y', m) = dest_tr z
               val sh = inversion thR
               val target = Eq y' y
               val hb = baseCase x w y' m
               val gb = hb :: g
               val hs = stepCase x w y' m
               val gs = hs :: g
             in
               orE (last 5 sh)
                 (botE (pairNotEmpty (eqSym (andE1 (hyp gb hb)))) target)
                 (exEn 3 (hyp gs hs) (fn [b', q', m'] => fn body =>
                    let
                      val g2 = gl_of body
                      val L = lift g2
                      val inj = pairInj (conj 3 body)
                      val bb = andE2 (pairInj (andE1 inj))
                      val qq = andE2 inj
                      val r1 = rw (eqSym bb) (In (tr (nxt x b, q', y', m')) Reach) (last 5 body)
                      val r2 = rw (eqSym qq) (In (tr (nxt x b, q, y', m')) Reach) r1
                    in fnApply (L thPrev) r2 end
                    | _ => err "fnClosed"))
             end)
         in intoFn (setTr (in_set thX) (setWord thX thB thQ) thY (in_set (succOmega thN))) u end)

  (* gl |- (x, (p, (y, n))) in Reach,  gl |- (x, (p, (y', n'))) in Reach  ==>  gl |- y' = y *)
  fun functional thR thR' =
    fnApply (reachInd (lift (gl_of thR) fnClosed) thR) thR'
  (* ---- part 2: the unfolded tree of a state ---- *)
  fun substTerm v t c =
    case Truth_Expression_subst (lo t) Nat.zero v (In emp c) of
        SOME f => #2 (dest_in f)
      | NONE => err "substTerm"
  val tx0 = fresh ()
  val x0 = EVar tx0
  val hX0 = In x0 X
  val g1 = hX0 :: g0
  val thX0 = hyp g1 hX0
  (* keys of the tree of x0: the words that lead somewhere from x0 *)
  val dkv = fresh () and dyv = fresh () and dnv = fresh ()
  val D0 = kap dkv (Ex dyv (Ex dnv (In (tr (x0, EVar dkv, EVar dyv, EVar dnv)) Reach)))
  (* the state reached along k: a choice term, unique by functionality *)
  val sev = fresh () and snv = fresh ()
  fun stBound k = ClassBound sev (Ex snv (In (tr (x0, k, EVar sev, EVar snv)) Reach))
  fun st k = CEps (stBound k)
  fun term k = lab (st k)
  (* g |- (x0, (k, (y, n))) in Reach  ==>  g |- k in D0 *)
  fun inD thR =
    let val (z, _) = dest_in (concl thR)
        val (_, k, y, n) = dest_tr z
        val iff = kappa_iff D0 k
        val (_, rhs) = dest_iff (concl iff)
        val (_, exFm) = dest_and rhs
    in bwd iff (andI (conj 2 (inversion thR)) (exIn exFm [y, n] thR)) end
  (* g |- k in D0  ==>  g |- exists n. (x0, (k, (st(k), n))) in Reach *)
  fun reachStEx thK =
    let
      val (k, _) = dest_in (concl thK)
      val ex = andE2 (fwd (kappa_iff D0 k) thK)
      val choice = EpsChoiceAx (stBound k)
      val exFm = #1 (dest_impl (concl choice))
      val exists = exEn 2 ex (fn [y, n] => fn hw =>
          let val inner = #2 (dest_and (witnessed exFm y))
          in exIn exFm [y] (andI (in_set (conj 1 (inversion hw))) (exIn inner [n] hw)) end
          | _ => err "reachStEx")
    in andE2 (fwd (kappa_iff (CKappa (stBound k)) (st k)) (use choice exists)) end
  (* g |- k in D0, k n : (g' |- (x0, (k, (st(k), n))) in Reach) -> g' |- F  ==>  g |- F
     (F must not mention n) *)
  fun withSt thK k = exEn 1 (reachStEx thK) (fn [n] => fn hR => k n hR | _ => err "withSt")
  fun setAt thK = withSt thK (fn _ => fn hR => setLab (conj 1 (inversion hR)))
  (* g |- (x0, (k, (y, n))) in Reach  ==>  g |- st(k) = y *)
  fun stEq thR = withSt (inD thR) (fn _ => fn hR => functional (lift (gl_of hR) thR) hR)
  val FG = classFunctionGraph g1 D0 term setAt
  val T0 = #graph FG
  fun Tat t = substTerm tx0 t T0

  (* the template facts C1..C7 about T0, proved under x0 in X *)
  val c1n = fresh ()
  val c1k = fresh () and c1y = fresh () and c2e = fresh () and c7p = fresh () and c7b = fresh () and c7q = fresh ()
  val C1 = Fa c1k (Fa c1y (Fa c1n (Impl (In (tr (x0, EVar c1k, EVar c1y, EVar c1n)) Reach)
             (In (pr (EVar c1k, lab (EVar c1y))) T0))))
  val C2 = Fa c2e (Impl (In (EVar c2e) T0) (Ex c1k (Ex c1y (Ex c1n
             (And (In (tr (x0, EVar c1k, EVar c1y, EVar c1n)) Reach) (Eq (EVar c2e) (pr (EVar c1k, lab (EVar c1y)))))))))
  val C7 = Fa c7p (Impl (In (EVar c7p) (dom T0)) (And (In (EVar c7p) mpaths)
             (Or (Eq (EVar c7p) emp) (Ex c7b (Ex c7q (And (In (EVar c7b) (enabled x0))
               (Eq (EVar c7p) (word x0 (EVar c7b) (EVar c7q)))))))))
  val thC1 =
    let val h = In (tr (x0, EVar c1k, EVar c1y, EVar c1n)) Reach
        val g = h :: g1
        val hR = hyp g h
        val m = (#pairAt FG) (inD hR)
    in allI c1k (allI c1y (allI c1n (impI (rw (stEq hR) (In (pr (EVar c1k, lab (EVar c1y))) T0) m)))) end
  val thC2 =
    let val E = EVar c2e
        val h = In E T0
        val g = h :: g1
        val ex = andE2 (fwd (kappa_iff T0 E) (hyp g h))
        val (_, body) = dest_impl (#2 (dest_fora C2))
    in allI c2e (impI (exEn 1 ex (fn [k] => fn b =>
         withSt (andE1 b) (fn n => fn hR => exIn body [k, st k, n] (andI hR (lift (gl_of hR) (andE2 b))))
         | _ => err "thC2")))
    end
  val base0 = reachBase thX0
  val empD = inD base0
  val thC3 = rw (stEq base0) (Eq (app (T0, emp)) (lab x0)) ((#value FG) empD)
  val thC4 = #cf FG
  val thC5 = #pureGraph FG
  val thC6 = (#inDomain FG) empD
  val thC7 =
    let
      val P = EVar c7p
      val h = In P (dom T0)
      val g = h :: g1
      val thK = (#fromDomain FG) (hyp g h)
      val (_, kb) = dest_impl (#2 (dest_fora C7))
      val (_, orFm) = dest_and kb
      val (leftFm, rightFm) = dest_or orFm
      val res = withSt thK (fn n => fn hR =>
        let
          val sh = inversion hR
          val gk = gl_of hR
          val y = st P
          val hl = baseCase x0 P y n
          val hs = stepCase x0 P y n
          val gl' = hl :: gk and gs = hs :: gk
          val key =
            orE (last 5 sh)
              (orI1 rightFm (andE1 (hyp gl' hl)))
              (exEn 3 (hyp gs hs) (fn [b, q, _] => fn body =>
                 orI2 leftFm (exIn rightFm [b, q] (andI (conj 0 body) (conj 3 body)))
                 | _ => err "thC7"))
        in andI (conj 3 sh) key end)
    in allI c7p (impI res) end
  val template = allI tx0 (impI (andI thC1 (andI thC2 (andI thC3 (andI thC4 (andI thC5 (andI thC6 thC7)))))))
  (* g |- x in X  ==>  g |- C1(x) /\ ... /\ C7(x) *)
  fun tmplAt thX = use (allE (lift (gl_of thX) template) [#1 (dest_in (concl thX))]) thX

  (* g |- x in X,  g |- b in B(a(x))  ==>  g |- MTail(T(x), (a(x), b)) = T(s(x)(b)) *)
  fun tailEq thX thB =
    let
      val gl = gl_of thX
      val (x, _) = dest_in (concl thX)
      val (b, _) = dest_in (concl thB)
      val c = pr (lab x, b)
      val Tx = Tat x
      val y = nxt x b
      val Ty = Tat y
      val Mt = mTail Tx c
      val thY = nextIn thX thB
      val zv = fresh ()
      val z = EVar zv
      val sub1 =
        let
          val h = In z Mt
          val g = h :: gl
          val L = lift g
          val ex = andE2 (fwd (elem def_m_tail [Tx, c] z) (hyp g h))
        in
          subI Mt Ty zv (exEn 2 ex (fn [q', a'] => fn body =>
            let
              val g2 = gl_of body
              val L2 = lift g2
              val mem = andE2 body
              val (e, _) = dest_in (concl mem)
              val ex2 = use (allE (conj 1 (tmplAt (L2 thX))) [e]) mem
            in
              exEn 3 ex2 (fn [k, y', n'] => fn body2 =>
                let
                  val g3 = gl_of body2
                  val L3 = lift g3
                  val inj = pairInj (andE2 body2)
                  val r0 = rw (eqSym (andE1 inj)) (In (tr (x, pr (c, q'), y', n')) Reach) (andE1 body2)
                  val sh = inversion r0
                  val target = In z Ty
                  val hl = baseCase x (pr (c, q')) y' n'
                  val gl' = hl :: g3
                  val hs = stepCase x (pr (c, q')) y' n'
                  val gs = hs :: g3
                in
                  orE (last 5 sh)
                    (botE (pairNotEmpty (eqSym (andE1 (hyp gl' hl)))) target)
                    (exEn 3 (hyp gs hs) (fn [b2, q2, m2] => fn body3 =>
                       let
                         val L4 = lift (gl_of body3)
                         val inj3 = pairInj (conj 3 body3)
                         val bb = andE2 (pairInj (andE1 inj3))
                         val qq = andE2 inj3
                         val r1 = rw (eqSym bb) (In (tr (nxt x b, q2, y', m2)) Reach) (last 5 body3)
                         val r2 = rw (eqSym qq) (In (tr (y, q', y', m2)) Reach) r1
                         val m1 = use (allE (conj 0 (tmplAt (L4 thY))) [q', y', m2]) r2
                         val m2 = rw (eqSym (L4 (andE2 inj))) (In (pr (q', a')) Ty) m1
                       in rw (eqSym (L4 (andE1 body))) target m2 end
                       | _ => err "tailEq sub1"))
                end
                | _ => err "tailEq sub1")
            end
            | _ => err "tailEq sub1"))
        end
      val sub2 =
        let
          val h = In z Ty
          val g = h :: gl
          val L = lift g
          val ex = use (allE (conj 1 (tmplAt (L thY))) [z]) (hyp g h)
        in
          subI Ty Mt zv (exEn 3 ex (fn [k, y', n'] => fn body =>
            let
              val g2 = gl_of body
              val L2 = lift g2
              val reach = andE1 body
              val sh = inversion reach
              val setK = conj 2 sh
              val thY' = conj 1 sh
              val r = reachStep (L2 thX) (L2 thB) setK (in_set thY') (conj 4 sh) reach
              val m = use (allE (conj 0 (tmplAt (L2 thX))) [word x b k, y', succ n']) r
              val zz = pr (k, lab y')
              val iff = elem def_m_tail [Tx, c] zz
              val (_, rhs) = dest_iff (concl iff)
              val (_, exFm) = dest_and rhs
              val memT = bwd iff (andI (pairSet setK (setLab thY'))
                           (exIn exFm [k, lab y'] (andI (eqRefl g2 zz) m)))
            in rw (eqSym (andE2 body)) (In z Mt) memT end
            | _ => err "tailEq sub2"))
        end
    in eqI sub1 sub2 end

  (* ---- MType membership, given that every unfolded tree is a set ---- *)
  val slv = fresh ()
  val small = Fa slv (Impl (In (EVar slv) X) (Set (Tat (EVar slv))))
  val gS = small :: g0
  val hSmall = hyp gS small
  fun setT thX = use (allE (lift (gl_of thX) hSmall) [#1 (dest_in (concl thX))]) thX
  val xuv = fresh () and xwv = fresh ()
  val Xt = kap xuv (Ex xwv (And (In (EVar xwv) X) (Eq (EVar xuv) (Tat (EVar xwv)))))
  fun inXt thX =
    let val (x, _) = dest_in (concl thX)
        val iff = kappa_iff Xt (Tat x)
        val (_, rhs) = dest_iff (concl iff)
        val (_, exFm) = dest_and rhs
    in bwd iff (andI (setT thX) (exI exFm x (andI thX (eqRefl (gl_of thX) (Tat x))))) end
  val invariantXt =
    let
      val iffI = unf def_m_invariant [B, Xt]
      val (_, rhs) = dest_iff (concl iffI)
      val (tv, body) = dest_fora rhs
      val (hIn, _) = dest_impl body
      val g = hIn :: gS
      val ex = andE2 (fwd (kappa_iff Xt (EVar tv)) (hyp g hIn))
      fun goalAt t =
        case Truth_Expression_subst (lo t) Nat.zero tv body of
            SOME f => #2 (dest_impl f)
          | NONE => err "goalAt"
      val step = exEn 1 ex (fn [w] => fn wb =>
        let
          val g2 = gl_of wb
          val thW = andE1 wb
          val eqT = andE2 wb
          val Tw = Tat w
          val Cw = tmplAt thW
          val rootEq = conj 2 Cw
          val goal = goalAt Tw
          val (rootFm, rest) = dest_and goal
          val (branchFm, graphFm) = dest_and rest
          val p1 = rw (eqSym rootEq) rootFm (andE1 (coalgAt thW))
          val p2 =
            let
              val (bv, bbody) = dest_fora branchFm
              val (hb, concl2) = dest_impl bbody
              val gb = hb :: g2
              val Lb = lift gb
              val thB = rw (Lb rootEq) (In (EVar bv) (enabled w)) (hyp gb hb)
              val mem = inXt (nextIn (Lb thW) thB)
              val m1 = rw (eqSym (tailEq (Lb thW) thB)) (In (mTail Tw (pr (lab w, EVar bv))) Xt) mem
            in allI bv (impI (rw (eqSym (Lb rootEq)) concl2 m1)) end
          val (_, g3) = dest_and graphFm
          val (_, g4) = dest_and g3
          val (_, keysFm) = dest_and g4
          val funcT = bwd (unf def_function_cert [Tw]) (andI (conj 3 Cw) (setT thW))
          val p4 =
            let
              val (pv, pbody) = dest_fora keysFm
              val (hp, kconcl) = dest_impl pbody
              val gp = hp :: g2
              val Lp = lift gp
              val k7 = use (allE (Lp (last 6 Cw)) [EVar pv]) (hyp gp hp)
              val (_, validKey) = dest_and kconcl
              val (leftFm, rightFm) = dest_or validKey
              val (hl, hr) = dest_or (#2 (dest_and (concl k7)))
              val gl' = hl :: gp and gr = hr :: gp
              val key =
                orE (andE2 k7)
                  (orI1 rightFm (hyp gl' hl))
                  (exEn 2 (hyp gr hr) (fn [b, q] => fn body =>
                     let
                       val Lq = lift (gl_of body)
                       val fm = witnessed (witnessed rightFm b) q
                       val (memFm, eqFm) = dest_and fm
                       val m = rw (eqSym (Lq rootEq)) memFm (andE1 body)
                       val e = rw (eqSym (Lq rootEq)) eqFm (andE2 body)
                     in orI2 leftFm (exIn rightFm [b, q] (andI m e)) end
                     | _ => err "invariant keys"))
            in allI pv (impI (andI (andE1 k7) key)) end
          val p3 = andI funcT (andI (conj 4 Cw) (andI (conj 5 Cw) p4))
          val atW = andI p1 (andI p2 p3)
        in rw (eqSym eqT) (goalAt (EVar tv)) atW end
        | _ => err "invariantXt")
    in bwd iffI (allI tv (impI step)) end
  (* gS |- x in X  ==>  T(x) in MType(B) *)
  fun inMType thX =
    let val Tx = Tat (#1 (dest_in (concl thX)))
        val iff = elem def_m_type [B] Tx
        val (_, rhs) = dest_iff (concl iff)
        val (_, exFm) = dest_and rhs
    in bwd iff (andI (setT thX) (exI exFm Xt (andI (inXt thX) (lift (gl_of thX) invariantXt)))) end

  (* the corecursion map h = {(x, T(x)) : x in X} *)
  val HG = classFunctionGraph gS X Tat setT
  val H = #graph HG
  (* ---- part 3: the unfolded trees are sets when every fibre of B is a set ---- *)
  structure V = VonNeumannStageKit
  structure O = OrdinalArithmeticKit
  val fibres = EInject (HPSetValued B)
  val gF = fibres :: g0
  (* gl |- x in X  ==>  gl |- B(a(x)) set *)
  fun setFibre thX =
    use (allE (fwd (unf def_set_valued_cert [B]) (lift (gl_of thX) (hyp gF fibres))) [lab (#1 (dest_in (concl thX)))])
        (andE1 (coalgAt thX))
  fun pr1 u = CPr1 u
  fun pr2 u = CPr2 u
  fun pr1Eq gl (a, b) = lift gl (allE (EqSubst.freshen thm_dunaev_first_projection) [a, b])
  fun pr2Eq gl (a, b) = lift gl (allE (EqSubst.freshen thm_dunaev_second_projection) [a, b])
  open TermRangeKit
  fun setRange thI f = let val K = rangeClass (dest_set (concl thI)) f in (K, rangeSet thI K f) end

  (* The word-state pairs of length n from x. *)
  val wuv = fresh () and wkv = fresh () and wyv = fresh ()
  fun words (x, n) =
    kap wuv (Ex wkv (Ex wyv (And (Eq (pr (EVar wkv, EVar wyv)) (EVar wuv)) (In (tr (x, EVar wkv, EVar wyv, n)) Reach))))
  fun intoWords thR =
    let val (z, _) = dest_in (concl thR)
        val (x, k, y, n) = dest_tr z
        val sh = inversion thR
        val iff = kappa_iff (words (x, n)) (pr (k, y))
        val exFm = #2 (dest_and (#2 (dest_iff (concl iff))))
    in bwd iff (andI (pairSet (conj 2 sh) (in_set (conj 1 sh)))
                 (exIn exFm [k, y] (andI (eqRefl (gl_of thR) (pr (k, y))) thR))) end

  (* a in b, succ b = succ a  ==>  Bot *)
  fun succLess onA onB lt eq =
    let
      val g = gl_of lt
      val (a, b) = dest_in (concl lt)
      val mem = rw (lift g eq) (In b (succ a)) (V.selfInSucc (in_set (lift g onB)))
    in V.succCases a mem
         (fn l => V.absurdSelf (O.transIn l (lift (gl_of l) lt) (lift (gl_of l) onB)))
         (fn e => V.absurdSelf (rw e (In a a) (lift (gl_of e) lt)))
    end
  (* gl |- m in omega,  gl |- n in omega,  gl |- succ n = succ m  ==>  gl |- m = n *)
  fun succInj thM thN thEq =
    let
      val (m, _) = dest_in (concl thM) and (n, _) = dest_in (concl thN)
      val onM = O.omToOn thM and onN = O.omToOn thN
      val goal = Eq m n
    in V.byCases (V.trichotomy onM onN)
         (fn lt => botE (succLess onM onN lt thEq) goal)
         (fn e => e)
         (fn gt => botE (succLess onN onM gt (eqSym thEq)) goal)
    end
  (* gl |- succ m = emp,  gl |- m in omega  ==>  gl |- Bot *)
  fun succNotEmp thM thEq =
    let val (m, _) = dest_in (concl thM)
    in negE (lift (gl_of thM) (allE thm_not_in_emptyset [m]))
            (rw thEq (In m emp) (V.selfInSucc (in_set thM))) end

  val axv = fresh ()
  fun allWords n = Fa axv (Impl (In (EVar axv) X) (Set (words (EVar axv, n))))
  val wordsZero =
    let
      val x = EVar axv
      val hx = In x X
      val g = hx :: gF
      val one = succ emp
      val thOne = in_set (succOmega (empOmega g))
      val K = words (x, emp)
      fun f _ = pr (emp, x)
      val rv = fresh ()
      fun reps m =
        let
          val (z, _) = dest_in (concl m)
          val target = Ex rv (And (In (EVar rv) one) (Eq (pr (emp, x)) z))
        in
          exEn 2 (unpack K m) (fn [k, y] => fn body =>
            let
              val gb = gl_of body
              val sh = inversion (andE2 body)
              val hb = baseCase x k y emp and hs = stepCase x k y emp
              val g1' = hb :: gb and g2' = hs :: gb
              val b = hyp g1' hb
              val e1 = rw (andE1 b) (Eq (pr (emp, y)) z) (lift g1' (andE1 body))
              val e2 = rw (andE1 (andE2 b)) (Eq (pr (emp, x)) z) e1
            in
              orE (last 5 sh)
                (exI target emp (andI (V.selfInSucc (setEmp g1')) e2))
                (exEn 3 (hyp g2' hs) (fn _ => fn st' =>
                   botE (succNotEmp (conj 2 st') (eqSym (conj 4 st'))) target))
            end
            | _ => err "wordsZero")
        end
    in allI axv (impI (setOfRange thOne K f reps)) end
  fun wordsStep thN ih =
    let
      val gl = gl_of thN
      val (n, _) = dest_in (concl thN)
      val x = EVar axv
      val hx = In x X
      val g = hx :: gl
      val thX = hyp g hx
      val sn = succ n
      val W = words (x, sn)
      fun extend b u = pr (word x b (pr1 u), pr2 u)
      fun ext b = rangeClass (words (nxt x b, n)) (extend b)
      (* [WHY] one class expression for ext(b): its bound names are chosen once *)
      val ebv = fresh ()
      val extTemplate = ext (EVar ebv)
      fun ext b = substTerm ebv b extTemplate
      fun setExt thB =
        let val b = #1 (dest_in (concl thB))
            val gb = gl_of thB
            val setW = use (allE (lift gb ih) [nxt x b]) (nextIn (lift gb thX) thB)
        in rangeSet setW (ext b) (extend b) end
      val thFib = setFibre thX
      val Img = rangeClass (enabled x) ext
      val setImg = rangeSet thFib Img ext
      val U = EInject (CHUnion Img)
      val setU = use (allE (EqSubst.freshen thm_union_set_from_tarski) [Img]) setImg
      val zv = fresh ()
      val z = EVar zv
      val hz = In z W
      val target = In z U
      val cover = subI W U zv (exEn 2 (unpack W (hyp (hz :: g) hz)) (fn [k, y] => fn body =>
        let
          val gb = gl_of body
          val sh = inversion (andE2 body)
          val hb = baseCase x k y sn and hs = stepCase x k y sn
          val g1' = hb :: gb and g2' = hs :: gb
        in
          orE (last 5 sh)
            (botE (succNotEmp (lift g1' thN) (andE2 (andE2 (hyp g1' hb)))) target)
            (exEn 3 (hyp g2' hs) (fn [b, q, m] => fn st' =>
              let
                val gs = gl_of st'
                val L = lift gs
                val mn = succInj (conj 2 st') (L thN) (conj 4 st')
                val r = rw mn (In (tr (nxt x b, q, y, n)) Reach) (last 5 st')
                val inW = intoWords r
                val thB = conj 0 st'
                val e0 = rw (conj 3 st') (Eq (pr (word x b q, y)) z) (L (andE1 body))
                val e1 = rw (eqSym (pr1Eq gs (q, y))) (Eq (pr (word x b (pr1 (pr (q, y))), y)) z) e0
                val e2 = rw (eqSym (pr2Eq gs (q, y))) (Eq (extend b (pr (q, y))) z) e1
                val inExt = intoRange (ext b) (in_set (L (hyp (hz :: g) hz))) inW e2
              in V.unionIntro (valueInRange Img (setExt thB) thB) inExt end
              | _ => err "wordsStep"))
        end
        | _ => err "wordsStep"))
    in allI axv (impI (V.hereditary cover setU)) end
  val onv = fresh ()
  val wordsAll = O.omegaInduction gF onv allWords wordsZero wordsStep

  (* gF |- forall x. x in X -> T(x) set *)
  val thSmall =
    let
      val x = EVar slv
      val hx = In x X
      val g = hx :: gF
      val thX = hyp g hx
      val setOm = lift g (Thm.OmegaSetAx ())
      fun f n = words (x, n)
      fun setWordsAt thN = 
        let val g' = gl_of thN
            val atN = use (allE (lift g' wordsAll) [#1 (dest_in (concl thN))]) thN
        in use (allE atN [x]) (lift g' thX) end
      val (Img, setImg) = setRange setOm f
      val U = EInject (CHUnion Img)
      val setU = use (allE (EqSubst.freshen thm_union_set_from_tarski) [Img]) setImg
      val Tx = Tat x
      fun node u = pr (pr1 u, lab (pr2 u))
      val rv = fresh ()
      fun reps m =
        let
          val (e, _) = dest_in (concl m)
          val gm = gl_of m
          val target = Ex rv (And (In (EVar rv) U) (Eq (node (EVar rv)) e))
          val ex = use (allE (conj 1 (tmplAt (lift gm thX))) [e]) m
        in
          exEn 3 ex (fn [k, y, n] => fn body =>
            let
              val gb = gl_of body
              val r = andE1 body
              val thN = conj 4 (inversion r)
              val inU = V.unionIntro (valueInRange Img (setWordsAt thN) thN) (intoWords r)
              val e0 = eqSym (andE2 body)
              val e1 = rw (eqSym (pr1Eq gb (k, y))) (Eq (pr (pr1 (pr (k, y)), lab y)) e) e0
              val e2 = rw (eqSym (pr2Eq gb (k, y))) (Eq (node (pr (k, y))) e) e1
            in exI target (pr (k, y)) (andI inU e2) end
            | _ => err "thSmall")
        end
    in allI slv (impI (setOfRange setU Tx node reps)) end

  (* The map H = {(x, T(x)) : x in X} is a homomorphism into the M-type. *)
  val uv' = fresh ()
  val domH = eqI (subI (dom H) X uv' ((#fromDomain HG) (hyp (In (EVar uv') (dom H) :: gS) (In (EVar uv') (dom H)))))
                 (subI X (dom H) uv' ((#inDomain HG) (hyp (In (EVar uv') X :: gS) (In (EVar uv') X))))
  (* the body of a universal formula at t *)
  fun forAt fm t =
    let val (v, body) = dest_fora fm
    in case Truth_Expression_subst (lo t) Nat.zero v body of SOME f => f | NONE => err "forAt" end
  val homH =
    let
      val iff = unf MTypeCoinduction.def_m_coalgebra_hom_cert [B, X, aF, sF, H]
      val (_, rhs) = dest_iff (concl iff)
      val (xv, _) = dest_fora rhs
    in bwd iff (V.generalize xv (fn x =>
         let
           val h = In x X
           val g = h :: gS
           val thX = hyp g h
           val Cx = tmplAt thX
           val vx = (#value HG) thX
           val goal = #2 (dest_impl (forAt rhs x))
           val (memFm, rest) = dest_and goal
           val (rootFm, branchFm) = dest_and rest
           val m = rw (eqSym vx) memFm (inMType thX)
           val r = rw (eqSym vx) rootFm (conj 2 Cx)
           val (bv, _) = dest_fora branchFm
         in impI (andI m (andI r (V.generalize bv (fn b =>
              let
                val hb = In b (enabled x)
                val gb = hb :: g
                val Lb = lift gb
                val thB = hyp gb hb
                val thY = nextIn (Lb thX) thB
                val y = nxt x b
                val vy = (#value HG) thY
                val t1 = rw (eqSym (Lb vx)) (Eq (mTail (app (H, x)) (pr (lab x, b))) (Tat y)) (tailEq (Lb thX) thB)
                val t2 = rw (eqSym vy) (Eq (mTail (app (H, x)) (pr (lab x, b))) (app (H, y))) t1
              in impI (andI thY t2) end)))) end))
    end
  (* |- forall F X a s. (F set-valued /\ coalgebra)  -->
          exists H. (H class-function /\ Dom(H) = X) /\ MCoalgHom(F, X, a, s, H) *)
  val corecursion =
    let
      val hom = And (And (EInject (HPClassFunc (EVar vH))) (Eq (dom (EVar vH)) X))
                    (MTypeCoinduction.fmMCoalgHom (B, X, aF, sF, EVar vH))
      val given = impI (impI (exI (Ex vH hom) H (andI (andI (#cf HG) domH) homH)))   (* coalg --> small --> exists H *)
      val both = And fibres coalg
      val g = [both]
      val h = hyp g both
      val smallTh = use (use (impI (impI thSmall)) (andE2 h)) (andE1 h)
      val th = use (use given (andE2 h)) smallTh
      val closed = allI Bf (allI Xf (allI af (allI sf (impI th))))
    in List.foldr (fn (v, t) => allI v t) (allE closed (map EVar [vF, vX, va, vs])) [vF, vX, va, vs] end

in
  val thm_m_corecursion = corecursion
end
end;
val thm_m_corecursion = DefGen.verify "thm_m_corecursion" MTypeCorecursion.thm_m_corecursion;
