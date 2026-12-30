(**
  program/mktd1/library/m_type_unfolded_tree.ML

  The unfolded tree of a state x of a coalgebra (m_type_reachability.ML), GitLab #8201, step 3:
  T(x) = {(p, a(y)) : (x, (p, (y, n))) in Reach} is a pure set-valued graph with root a(x) and
  MTail(T(x), (a(x), b)) = T(s(x)(b)).
**)
use "mktd1/library/set_images.ML";
use "mktd1/library/m_type_reachability.ML";
structure MTypeUnfoldedTree =
struct
local
  open GlobVar
  open ThmWithPrf
  open SeqKit
  open SeqKit.Steps
  open TypeFormerModels
  open DunaevPairRules
  open MTypeReachability
in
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
                  val inj = equalParts (andE2 body2)
                  val r0 = rw (eqSym (andE1 inj)) (In (tr (x, pr (c, q'), y', n')) Reach) (andE1 body2)
                  val sh = inversion r0
                  val target = In z Ty
                  val hl = baseCase x (pr (c, q')) y' n'
                  val gl' = hl :: g3
                  val hs = stepCase x (pr (c, q')) y' n'
                  val gs = hs :: g3
                in
                  orE (last 5 sh)
                    (botE (emptyIsNoPair (eqSym (andE1 (hyp gl' hl)))) target)
                    (exEn 3 (hyp gs hs) (fn [b2, q2, m2] => fn body3 =>
                       let
                         val L4 = lift (gl_of body3)
                         val inj3 = equalParts (conj 3 body3)
                         val bb = andE2 (equalParts (andE1 inj3))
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
              val memT = bwd iff (andI (pairIsSet setK (setLab thY'))
                           (exIn exFm [k, lab y'] (andI (eqRefl g2 zz) m)))
            in rw (eqSym (andE2 body)) (In z Mt) memT end
            | _ => err "tailEq sub2"))
        end
    in eqI sub1 sub2 end
end
end;
