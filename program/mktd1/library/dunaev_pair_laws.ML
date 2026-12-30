(**
  program/mktd1/library/dunaev_pair_laws.ML

  Laws of the Dunaev pair proved from its definition (def_dunaev_ordered_pair). They are stated, and cited by other
  files, in mktd1/library/ordered_pairs.ML.

    lem_dunaev_pair_marks            (A, B) = mark(A, set1) u+ mark(B, set2), the definition as a law
    lem_dunaev_pair_in_powers        a pair lies in four powers of a class that contains both parts
    lem_dunaev_pair_not_empty        a pair is not empty
    lem_dunaev_pair_no_empty_member  no member of a pair is empty
    lem_dunaev_pair_set              a pair of sets is a set
**)
use "mktd1/theories/union_from_tarski.mktd1";
use "mktd1/theories/empty_set.mktd1";
use "mktd1/theories/power_and_union_members.mktd1";
use "mktd1/theories/omega_inductive.mktd1";
use "mktd1/theories/unordered_set_pair.mktd1";
exception DunaevPairLawsError of string

local
  open GlobVar ThmWithPrf SeqKit
  fun err s = raise DunaevPairLawsError s
  (* the parts of a term *)
  fun ofTerm what dest t = case t of EInject h => (case dest h of SOME parts => parts | NONE => err what) | _ => err what
  val unionParts = ofTerm "binary union" destCHBinUnion
  (* ---------------- (d, e) lies in four powers of a class that contains d and e ---------------- *)
  (* [WHY] (d, e) is made of two marks (def_dunaev_ordered_pair), and every member of mark(d, n) is
     {0, n} or {{{{a}}}, n} with a in d; all of them lie in P(P(P(P(w)))).  With heredity this gives that (d, e) is
     a set; at a finite stage it gives that V_omega is closed under pairs (thm_hf_pair_closed). *)
  val th_emp_set = in_set (andE1 (fwd (unf def_inductive_class_cert [om]) (Mktd1Reader.theorem "thm_omega_inductive")))
  fun pow_in thSet thSub =
    let val (t, S) = dest_sub (concl thSub) in bwd (allE (Mktd1Reader.theorem "lem_member_of_power_class") [S, t]) (andI thSet thSub) end
  fun pair_set thA thB =
    let
      val ta = case setPart (concl thA) of SOME t => t | NONE => err "pair_set"
      val tb = case setPart (concl thB) of SOME t => t | NONE => err "pair_set"
    in
      use (allE (PairSetAx (vA) (vB)) [ta, tb]) (andI thA thB)
    end
  fun sng_set thA =
    let val ta = case setPart (concl thA) of SOME t => t | NONE => err "sng_set"
    in use (allE (Mktd1Reader.theorem "thm_singleton_is_set") [ta]) thA end
  (* gl |- a in S  ==>  gl |- {a} c= S *)
  val lem_singleton_of_member_is_subclass = lawUnder "lem_singleton_of_member_is_subclass" [va,vS]
    (fn [a,S] => [In a S] | _ => err "singleton")
    (fn [a,S] => (fn [m] =>
        let
          val v = DefGen.fresh_var ()
          val g = In (EVar v) (sng a) :: gl_of m
          val same = andE2 (fwd (elem def_singleton_cert [a] (EVar v)) (hyp g (In (EVar v) (sng a))))
        in subI (sng a) S v (rw (eqSym same) (In (EVar v) S) (lift g m)) end
      | _ => err "singleton") | _ => err "singleton")
  fun sng_sub thA = let val (a, S) = dest_in (concl thA) in citeLaw lem_singleton_of_member_is_subclass [a, S] [thA] end
  val lem_pair_of_members_is_subclass = lawUnder "lem_pair_of_members_is_subclass" [va,vb,vS]
    (fn [a,b,S] => [In a S,In b S] | _ => err "pair")
    (fn [a,b,S] => (fn [thA,thB] =>
        let
          val v = DefGen.fresh_var ()
          val z = EVar v
          val g = In z (up (a,b)) :: gl_of thA
          val either = andE2 (fwd (elem def_upair_cert [a,b] z) (hyp g (In z (up (a,b)))))
          fun case' e m = let val g2 = e :: g in rw (eqSym (hyp g2 e)) (In z S) (lift g2 m) end
        in subI (up (a,b)) S v (orE either (case' (Eq z a) thA) (case' (Eq z b) thB)) end
      | _ => err "pair") | _ => err "pair")
  (* gl |- a in S,  gl |- b in S  ==>  gl |- {a,b} c= S *)
  fun pair_sub thA thB =
    let val (a, S) = dest_in (concl thA) and (b, _) = dest_in (concl thB)
    in citeLaw lem_pair_of_members_is_subclass [a, b, S] [thA, thB] end
  fun in_pow_sng thA = pow_in (sng_set (in_set thA)) (sng_sub thA)
  fun in_pow_pair thA thB = pow_in (pair_set (in_set thA) (in_set thB)) (pair_sub thA thB)
  fun emp_in_pow gl S = pow_in (lift gl th_emp_set) (lift gl (allE (Mktd1Reader.theorem "thm_empty_set_is_subclass") [S]))
  fun union_sub thA thB =
    let
      val (A, S) = dest_sub (concl thA)
      val (B, _) = dest_sub (concl thB)
      val v = DefGen.fresh_var ()
      val zv = EVar v
      val g = In zv (EInject (CHBinUnion (A, B))) :: gl_of thA
      val th_or = andE2 (fwd (elem def_binunion_cert [A, B] zv) (hyp g (In zv (EInject (CHBinUnion (A, B))))))
    in
      subI (EInject (CHBinUnion (A, B))) S v
        (orE th_or
           (subE (lift (In zv A :: g) thA) (hyp (In zv A :: g) (In zv A)))
           (subE (lift (In zv B :: g) thB) (hyp (In zv B :: g) (In zv B))))
    end
  val c0 = emp
  val c1 = sng c0
  val c2 = up (c0, c1)

in
  (* [WHY] unf writes the marks and tags out (EqSubst.expand_on_unfold, mktd1/library/numerals.ML), so the proofs in
     mktd1/theories/dunaev_pair_parts.mktd1 cite the definition in this form. *)
  val lem_dunaev_pair_marks = DefGen.verify "lem_dunaev_pair_marks" (Thm.PedestalDef def_dunaev_opair_cert [vA, vB])
  val lem_dunaev_pair_in_powers =
    let
      val d = EVar vd
      val e = EVar ve
      val w = EVar vk
      val parts = And (Sub d w) (Sub e w)
      val gl = [parts]
      val th_opair = unf def_dunaev_opair_cert [d, e]
      val (_, rhs) = dest_eq (concl th_opair)
      val S1 = Power w
      val S2 = Power S1
      val S3 = Power S2
      val S4 = Power S3
      val e2 = emp_in_pow gl S1
      val e3 = emp_in_pow gl S2
      val c1_2 = in_pow_sng (emp_in_pow gl w)
      val c1_3 = in_pow_sng e2
      val c2_3 = in_pow_pair e2 c1_2
      fun mark_sub (M, thN3, thCw) =
        let
          val K = #2 (unionParts M)
          val v = DefGen.fresh_var ()
          val zv = EVar v
          val g = In zv K :: gl
          val th_ex = andE2 (fwd (kappa_iff K zv) (hyp g (In zv K)))
          val th_K =
            exE_as (DefGen.fresh_var ()) th_ex (fn h =>
              let
                val g2 = h :: g
                val th_a = subE (lift g2 thCw) (andE1 (hyp g2 h))
                val th_tag = in_pow_pair (in_pow_sng (in_pow_sng (in_pow_sng th_a))) (lift g2 thN3)
              in
                rw (eqSym (andE2 (hyp g2 h))) (In zv S4) th_tag
              end)
        in
          union_sub (sng_sub (in_pow_pair e3 thN3)) (subI K S4 v th_K)
        end
      val (M1, M2) = unionParts rhs
      val both_marks = union_sub (mark_sub (M1, c1_3, andE1 (hyp gl parts))) (mark_sub (M2, c2_3, andE2 (hyp gl parts)))
    in
      DefGen.verify "lem_dunaev_pair_in_powers"
        (allI vd (allI ve (allI vk (impI (rw (eqSym (lift gl th_opair)) (Sub (pr (d, e)) S4) both_marks)))))
    end
  (* |- forall d e. ~((d, e) = EmptySet):  {set0, set1} is a member of (d, e) *)
  val lem_dunaev_pair_not_empty =
    let
      val d = EVar vd
      val e = EVar ve
      val th_opair = unf def_dunaev_opair_cert [d, e]
      val (M1, M2) = unionParts (#2 (dest_eq (concl th_opair)))
      val (header, tagged) = unionParts M1
      val x = c2
      val th_x = pair_set th_emp_set (sng_set th_emp_set)
      fun left (A, B) th = bwd (elem def_binunion_cert [A, B] x) (andI th_x (orI1 (In x B) th))
      val th_in = left (M1, M2) (left (header, tagged) (bwd (elem def_singleton_cert [x] x) (andI th_x (eqRefl [] x))))
      val th_in = rw (eqSym th_opair) (In x (pr (d, e))) th_in
      val h = Eq (pr (d, e)) emp
    in
      DefGen.verify "lem_dunaev_pair_not_empty" (allI vd (allI ve
        (negI (negE (lift [h] (allE (Mktd1Reader.theorem "lem_empty_set_has_no_member") [x])) (rw (hyp [h] h) (In x emp) (lift [h] th_in))))))
    end
  (* |- forall d e. ~(EmptySet in (d, e)):  each member of mark(A, n) is {set0, n} or {{{{a}}}, n}, so n is in it.
     [WHY] Every numeral after set0 has the member EmptySet, so a pair is no numeral. *)
  val lem_dunaev_pair_no_empty_member =
    let
      val d = EVar vd
      val e = EVar ve
      val th_opair = unf def_dunaev_opair_cert [d, e]
      val rhs = #2 (dest_eq (concl th_opair))
      val h = In emp (pr (d, e))
      fun split th = andE2 (fwd (elem def_binunion_cert (let val (A, B) = unionParts (#2 (dest_in (concl th))) in [A, B] end) emp) th)
      fun sides th = let val (a, b) = dest_or (concl th) val g = gl_of th in (hyp (a :: g) a, hyp (b :: g) b) end
      (* same : EmptySet = {p, n},  setN : n set  ==>  Bot *)
      fun absurd (n, setN) same =
        let
          val g = gl_of same
          val t = #2 (dest_eq (concl same))
          val p = #1 (ofTerm "tagged element" destCHUPair t)
          val th_n = bwd (elem def_upair_cert [p, n] n) (andI setN (orI2 (Eq n p) (eqRefl [] n)))
        in negE (lift g (allE (Mktd1Reader.theorem "lem_empty_set_has_no_member") [n])) (rw (eqSym same) (In n emp) (lift g th_n)) end
      fun mark tag th =
        let
          val or = split th
          val (header, tagged) = sides or
          val A = ofTerm "header" destCHSingleton (#2 (dest_in (concl header)))
          val K = #2 (dest_in (concl tagged))
        in
          orE or (absurd tag (andE2 (fwd (elem def_singleton_cert [A] emp) header)))
            (exE_as (DefGen.fresh_var ()) (andE2 (fwd (kappa_iff K emp) tagged)) (fn a =>
              absurd tag (andE2 (hyp (a :: gl_of tagged) a))))
        end
      val th_c1 = sng_set th_emp_set
      val or = split (rw (lift [h] th_opair) (In emp rhs) (hyp [h] h))
      val (first, second) = sides or
    in
      DefGen.verify "lem_dunaev_pair_no_empty_member" (allI vd (allI ve
        (negI (orE or (mark (c1, th_c1) first) (mark (c2, pair_set th_emp_set th_c1) second)))))
    end
  (* ---------------- (d, e) is a set when d and e are sets ---------------- *)
  (* [WHY] The law above with w = U{d, e}, a set by PairSetAx and lem_union_set_from_tarski. *)
  val lem_dunaev_pair_set =
    let
      val d = EVar vd
      val e = EVar ve
      val gl = [And (Set d) (Set e)]
      val th_de = hyp gl (And (Set d) (Set e))
      val th_d = andE1 th_de
      val th_e = andE2 th_de
      val P = up (d, e)
      val W = EInject (CHUnion P)
      val th_W_set = use (allE (Mktd1Reader.theorem "lem_union_set_from_tarski") [P]) (pair_set th_d th_e)
      (* gl |- C c= W for C one of d, e (thC : gl |- C set, thCP : C in {d, e} under any g) *)
      fun comp_sub C thC orC =
        let
          val zv = DefGen.fresh_var ()
          val zz = EVar zv
          val g1 = In zz C :: gl
          val e_uu = elem def_unary_union_cert [P] zz
          val exf = case concl e_uu of EInject (HP (TpIff (_, EInject (HP (TpConj [_, r]))))) => r | _ => err "comp_sub exf"
          val th_CP = bwd (elem def_upair_cert [d, e] C) (andI (lift g1 thC) (orC (eqRefl g1 C)))
          val th_z = hyp g1 (In zz C)
        in
          subI C W zv (bwd e_uu (andI (in_set th_z) (exI exf C (andI th_CP th_z))))
        end
      val th_dW = comp_sub d th_d (orI1 (Eq d e))
      val th_eW = comp_sub e th_e (orI2 (Eq e d))
      val powers = List.foldl (fn (_, S) => Power S) W [1, 2, 3, 4]
      val th_powers_set = #1 (List.foldl (fn (_, (th, S)) => (use (PowSetAx S) th, Power S)) (th_W_set, W) [1, 2, 3, 4])
      val th_sub = use (allE lem_dunaev_pair_in_powers [d, e, W]) (andI th_dW th_eW)
    in
      DefGen.verify "lem_dunaev_pair_set" (allI vd (allI ve (impI
        (use (allE (HeredityAx (vA) (vB)) [pr (d, e), powers]) (andI th_sub th_powers_set)))))
    end
end;

