(* Induction on cardinals by the three cases zero, successor and limit.

   thm_cardinal_induction_by_cases:  if {} is in P, if SuccCard(k) is in P for every cardinal k in P,
     and if every limit cardinal k is in P as soon as all smaller cardinals are in P, then every
     cardinal that is a set is in P.
   thm_limit_cardinal_closed:  for a limit cardinal k, for every cardinal m in k,
     SuccCard(m) is in k.  *)

(* isLimitCard(k): k is a cardinal, not empty, and not SuccCard(m) for any cardinal m in ON. *)
local
  open GlobVar ThmWithPrf SeqKit CardinalKit
in
  fun eSuccessorOf m k = Ex m (And (In (EVar m) on) (And (isCard (EVar m)) (Eq k (eSuccCard (EVar m)))))
  fun eLimitCard k = EInject (HP (TpSymbol ("isLimitCard", false, [lo k])))
  val def_limit_cardinal_cert = PedestalDefinitions.new_pred_definition {
    name = "def_limit_cardinal", params = [vX], extra_bound = [vm],
    lhs = fn [k] => eLimitCard k | _ => err "isLimitCard arity",
    rhs = fn [k] => (fn [m] =>
        And (isCard k) (And (Neg (Eq k emp)) (Neg (eSuccessorOf m k)))
      | _ => err "isLimitCard binder") | _ => err "isLimitCard argument"
  }
end;

(* An ordinal is a member of its successor cardinal. *)
local
  open GlobVar ThmWithPrf SeqKit CardinalKit
in
  val thm_in_own_successor_cardinal = law1 "thm_in_own_successor_cardinal" vX (fn a =>
    suppose [] (In a on) (fn onA =>
      bwd (elem def_successor_cardinal_cert [a] a) (andI (in_set onA) (andI onA (leRefl (gl_of onA) a)))))
end;

local
  open GlobVar ThmWithPrf SeqKit CardinalKit
  val S = eSuccCard
  val onTrans = fwd (unf def_transitive_class_cert [on]) thm_on_is_transitive
  fun subject m = #1 (dest_in (concl m))
  val successorOf = eSuccessorOf vm
  fun limitLaw k = unf def_limit_cardinal_cert [k]
  fun inOwnSuccessor onA = use (freshAll thm_in_own_successor_cardinal [subject onA]) onA
in
  val thm_cardinal_induction_by_cases = law1 "thm_cardinal_induction_by_cases" vP (fn P =>
    let
      val k = EVar vk and m = EVar vm
      val zero = In emp P
      val succ = Fa vk (Impl (In k on) (Impl (isCard k) (Impl (In k P) (In (S k) P))))
      val smaller = Fa vm (Impl (In m k) (Impl (isCard m) (In m P)))
      val lim = Fa vk (Impl (In k on) (Impl (eLimitCard k) (Impl smaller (In k P))))
    in suppose [] zero (fn hz => suppose (gl_of hz) succ (fn hs => suppose (gl_of hs) lim (fn hl =>
      let
        val g0 = gl_of hl
        val step = generalize vk (fn a =>
          suppose g0 (In a on) (fn onA => suppose (gl_of onA) (isCard a) (fn cardA =>
            let
              val below = Fa vm (Impl (In m a) (Impl (isCard m) (In m P)))
            in suppose (gl_of cardA) below (fn earlier =>
              let
                val g = gl_of earlier
                val isZero = Eq a emp and isSucc = successorOf a
                val g1 = Neg isZero :: g
              in cases g isZero
                (let val e = hyp (isZero :: g) isZero in rw (eqSym e) (In a P) (at hz e) end)
                (cases g1 isSucc
                  (choose (hyp (isSucc :: g1) isSucc) (fn b => fn info =>
                    let
                      val onB = andE1 info and cardB = andE1 (andE2 info) and e = andE2 (andE2 info)
                      val bInA = rw (eqSym e) (In b a) (inOwnSuccessor onB)
                      val bP = use (use (allE (at earlier info) [b]) bInA) cardB
                      val next = use (use (use (allE (at hs info) [b]) onB) cardB) bP
                    in rw (eqSym e) (In a P) next end))
                  (let
                     val g2 = Neg isSucc :: g1
                     val limitA = bwd (limitLaw a)
                       (andI (lift g2 cardA) (andI (hyp g2 (Neg isZero)) (hyp g2 (Neg isSucc))))
                   in use (use (use (allE (at hl limitA) [a]) (at onA limitA)) limitA) (at earlier limitA) end)) end) end)))
      in use (allE (at thm_cardinal_induction hl) [P]) step end))) end)

  val thm_limit_cardinal_closed = law1 "thm_limit_cardinal_closed" vk (fn k =>
    suppose [] (In k on) (fn hk => suppose (gl_of hk) (eLimitCard k) (fn hl =>
      generalize vm (fn m => suppose (gl_of hl) (And (In m k) (isCard m)) (fn hm =>
        let
          val g = gl_of hm
          val onK = at hk hm
          val limitK = fwd (limitLaw k) hl
          fun own c h = fwd (freshAll thm_cardinal_iff_own_cardinality [c]) h
          val eqK = own k (at (andE1 limitK) hm) and eqM = own m (andE2 hm)
          val member = rw (eqSym eqK) (In (CCard m) (CCard k)) (rw (eqSym eqM) (In (CCard m) k) (andE1 hm))
          val less = bwd (freshAll thm_class_less_iff_cardinality_member [m,k]) member
          val above = use (freshAll thm_successor_cardinal_least [m,k]) less
          val T = S m
          val eqT = own T (at (freshAll thm_successor_cardinal_is_cardinal [m]) hm)
          val sub0 = fwd (freshAll thm_class_le_iff_cardinality_sub [T,k]) above
          val sub = rw eqK (Sub T k) (rw eqT (Sub T (CCard k)) sub0)
          val onT = use (freshAll thm_successor_cardinal_in_on [m]) (in_set (andE1 hm))
          val onM = andE1 (andE2 (fwd (elem def_successor_cardinal_cert [m] m)
                      (inOwnSuccessor (into (use (allE (at onTrans onK) [k]) onK) (andE1 hm)))))
          val tri = use (allE (use (freshAll lem_ordinal_trichotomy [T]) onT) [k]) onK
          val (l,rest) = dest_or (concl tri)
          val (e,r) = dest_or rest
          val gr = rest :: g
          val goal = In T k
        in orE tri (hyp (l :: g) l)
             (orE (hyp gr rest)
               (let val h = hyp (e :: gr) e
                in botE (negE (andE2 (andE2 (at limitK h))) (exI (successorOf k) m (andI (at onM h) (andI (at (andE2 hm) h) (eqSym h))))) goal end)
               (let val h = hyp (r :: gr) r
                in botE (negE (lift (gl_of h) (freshAll thm_not_in_self [k])) (into sub h)) goal end)) end)))))
end;
