(**
  program/mktd1/library/m_type_reachability.ML

  The states that a word reaches in a coalgebra (GitLab #8201, step 3): the first part of the corecursion into the M-type
  (m_type_corecursion.ML). Untrusted library code; every step goes through ThmWithPrf.

  A coalgebra on a class X of states gives each state x a label a(x) in Dom(B) and, for each
  branch b in B(a(x)), a next state s(x)(b) in X. Reach is the least class of quadruples
  (x, (p, (y, n))) that contains (x, (emp, (x, emp))) for x in X and is closed under
      (s(x)(b), (q, (y, n)))  |->  (x, (((a(x), b), q), (y, succ n)))   (b in B(a(x)), q, y sets,
                                                                          n in omega),
  so (x, (p, (y, n))) in Reach says: the word p of length n leads from x to y. Proved here:
    - closure (reachBase, reachStep) and induction (reachInd) for Reach;
    - inversion: a reachable quadruple is a base or a step quadruple, its word lies in MPaths,
      and its endpoints lie in X;
    - functionality: a word leads from x to at most one state.

  [WHY] The statement parameters B, X, a, s are fresh variables (Bf, Xf, af, sf) inside the proof:
  MPaths binds X, the Dunaev pair binds a and x, and MInvariant binds t, b, p, q, i, so a
  parameter spelled like one of those binders would be captured when a definition is unfolded
  (compare m_type_coinduction.ML). Statements are renamed by instantiation at the end.
**)
use "mktd1/library/m_type_coinduction.ML";
structure MTypeReachability =
struct
local
  open GlobVar
  open ThmWithPrf
  open SeqKit
  open SeqKit.Steps
  open TypeFormerModels
  open DunaevPairRules
  exception MTypeCorecursionError of string
in
  fun err s = raise MTypeCorecursionError s
  fun kap v body = EInject (HC (CpKappa (ClassBound v body)))
  fun app (f, x) = EInject (CHValOf (f, x))
  fun dom t = EInject (CHDom t)
  fun root t = app (t, emp)
  fun mType Bc = mSymbol "MType" [Bc]
  fun dest_set f = case setPart f of SOME t => t | NONE => err "dest_set"
  fun fresh () = DefGen.fresh_var ()
  fun conj n th = if n = 0 then andE1 th else conj (n - 1) (andE2 th)
  fun last n th = if n = 0 then th else last (n - 1) (andE2 th)

  val omegaInductive = fwd (unf def_inductive_class_cert [om]) (Mktd1Reader.theorem "thm_omega_inductive")
  val setEmp0 = in_set (andE1 omegaInductive)
  fun setEmp gl = lift gl setEmp0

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
      val setCQ = pairIsSet thC (in_set thQ)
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
    let val (x, r1) = pairParts t
        val (p, r2) = pairParts r1
        val (y, n) = pairParts r2
    in (x, p, y, n) end
  (* gl |- (x, (p, (y, n))) = (x', (p', (y', n')))  ==>  the four component equations *)
  fun trInj thEq =
    let val i1 = equalParts thEq
        val i2 = equalParts (andE2 i1)
        val i3 = equalParts (andE2 i2)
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
  fun setWord thX thB thQ = pairIsSet (pairIsSet (setLab thX) (in_set thB)) thQ
  fun setTr thX thP thY thN = pairIsSet thX (pairIsSet thP (pairIsSet thY thN))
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
               val wPaths = mpathsCons (pairIsSet (setLab (L thX)) (in_set (L thB))) qPaths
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
     fov needs a forall introduction on fov, which the pedestal refuses (ForaR) when fov is free in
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
                 (exEn 3 (hyp gs hs) (fn _ => fn body => botE (emptyIsNoPair (conj 3 body)) target))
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
                 (botE (emptyIsNoPair (eqSym (andE1 (hyp gb hb)))) target)
                 (exEn 3 (hyp gs hs) (fn [b', q', m'] => fn body =>
                    let
                      val g2 = gl_of body
                      val L = lift g2
                      val inj = equalParts (conj 3 body)
                      val bb = andE2 (equalParts (andE1 inj))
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
end
end;
