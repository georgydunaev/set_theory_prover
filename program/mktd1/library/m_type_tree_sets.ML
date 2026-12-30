(**
  program/mktd1/library/m_type_tree_sets.ML

  The unfolded trees T(x) (m_type_unfolded_tree.ML) are sets, `small`, when every fibre B(a) is a set (GitLab #8201, step 3):
  by induction on n, the words of length n that start at x form a set (a union over the branches b in B(a(x))), and T(x) is
  the image of their union over n in omega. If some fibre used by x is a proper class, so is T(x).
**)
use "mktd1/library/m_type_unfolded_tree.ML";
use "mktd1/library/ordinal_arithmetic_steps.ML";
structure MTypeTreeSets =
struct
local
  open GlobVar
  open ThmWithPrf
  open SeqKit
  open SeqKit.Steps
  open TypeFormerModels
  open DunaevPairRules
  open MTypeReachability MTypeUnfoldedTree
in
  val slv = fresh ()
  val small = Fa slv (Impl (In (EVar slv) X) (Set (Tat (EVar slv))))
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
    in bwd iff (andI (pairIsSet (conj 2 sh) (in_set (conj 1 sh)))
                 (exIn exFm [k, y] (andI (eqRefl (gl_of thR) (pr (k, y))) thR))) end

  (* gl |- m in omega,  gl |- n in omega,  gl |- succ n = succ m  ==>  gl |- m = n *)
  fun succInj thM thN thEq = O.by (Mktd1Reader.theorem "thm_ordinal_successor_injective") [O.omToOn thM, O.omToOn thN] [eqSym thEq]
  (* gl |- succ m = emp,  gl |- m in omega  ==>  gl |- Bot *)
  val lem_successor_not_empty = lawUnder "lem_successor_not_empty" [vm] (fn [m] => [Set m] | _ => err "successor")
    (fn [m] => (fn [s] =>
        let val e = Eq (succ m) emp
            val g = e :: gl_of s
        in negI (negE (lift g (allE (Mktd1Reader.theorem "lem_empty_set_has_no_member") [m])) (rw (hyp g e) (In m emp) (V.selfInSucc (lift g s)))) end
      | _ => err "successor") | _ => err "successor")
  fun succNotEmp thM thEq =
    negE (lift (gl_of thM) (citeLaw lem_successor_not_empty [#1 (dest_in (concl thM))] [in_set thM])) thEq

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
      val setU = use (allE (Mktd1Reader.theorem "lem_union_set_from_tarski") [Img]) setImg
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
                val e1 = rw (eqSym (lift gs (firstOf (q, y)))) (Eq (pr (word x b (pr1 (pr (q, y))), y)) z) e0
                val e2 = rw (eqSym (lift gs (secondOf (q, y)))) (Eq (extend b (pr (q, y))) z) e1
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
      val setU = use (allE (Mktd1Reader.theorem "lem_union_set_from_tarski") [Img]) setImg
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
              val e1 = rw (eqSym (lift gb (firstOf (k, y)))) (Eq (pr (pr1 (pr (k, y)), lab y)) e) e0
              val e2 = rw (eqSym (lift gb (secondOf (k, y)))) (Eq (node (pr (k, y))) e) e1
            in exI target (pr (k, y)) (andI inU e2) end
            | _ => err "thSmall")
        end
    in allI slv (impI (setOfRange setU Tx node reps)) end
end
end;
