(* program/mktds/mktds_truth_rules.ML: programs for the steps of a proof in PA that the truth formula says what a formula says. Untrusted: every theorem is a
   value of MKTDSPedestal.thm. Choices: mktds_truth_program.ML.dev.md.

   Each theorem says: some k in programs. for all inputs, if u1 ... un are proofs in PA of the premises, k gives for (inputs, (u1, ..., un)) a proof of the
   conclusion. All inputs are trees, but y, z, e are names, and t is a term that only the statement has. g is the formula that is assumed. decided(p1, p0, a)
   is (p1 <-> a) and (p0 <-> not a): the values 1 and 0 of a formula are decided by a.

   rule                    inputs, in their order              premises                                                conclusion
   weakened                g a                                 a                                                       g --> a
   detached                a b                                 a --> b; a                                              b
   chained                 g a b                               g --> a; a --> b                                        g --> b
   chained_two             g a b c                             g --> a; g --> b; a --> (b --> c)                       g --> c
   joined                  g a b                               g --> a; g --> b                                        g --> (a and b)
   first_part              g a b                               g --> (a and b)                                         g --> a
   second_part             g a b                               g --> (a and b)                                         g --> b
   first_assumption        g h                                 none                                                    (g and h) --> g
   second_assumption       g h                                 none                                                    (g and h) --> h
   iff_right               g x y z                             g --> (x <-> y); y <-> z                                g --> (x <-> z)
   iff_right_turned        g x y z                             g --> (x <-> y); z <-> y                                g --> (x <-> z)
   iff_left                g q x y                             g --> (x <-> y); q <-> x                                g --> (q <-> y)
   iff_left_turned         g q x y                             g --> (x <-> y); x <-> q                                g --> (q <-> y)
   iff_joined              g x y z                             g --> (x <-> y); g --> (y <-> z)                        g --> (x <-> z)
   iff_turned              g x y                               g --> (x <-> y)                                         g --> (y <-> x)
   iff_chained             x y z                               x <-> y; y <-> z                                        x <-> z
   iff_turned_alone        x y                                 x <-> y                                                 y <-> x
   decided_implication     g p1 p0 a q1 q0 b r1 r0             g --> decided(p1, p0, a); g --> decided(q1, q0, b);     g --> decided(r1, r0, a --> b)
                                                               (r1 <-> (p0 or q1)) and (r0 <-> (p1 and q0))
   itself                  g                                   none                                                    g --> g
   syllogism               g a b c                             g --> (a --> b); g --> (b --> c)                        g --> (a --> c)
   iff_negated             g x y                               g --> (x <-> y)                                         g --> (not x <-> not y)
   negation_moved          g x y                               g --> (x <-> not y)                                     g --> (not x <-> y)
   guarded                 g i x y                             g --> (x <-> y)                                         g --> ((i --> x) <-> (i --> y))
   value_one               g p0 a q1 b                         g --> (p0 <-> not a); g --> (q1 <-> b)                  g --> ((p0 or q1) <-> (a --> b))
   value_zero              g p1 a q0 b                         g --> (p1 <-> a); g --> (q0 <-> not b)                  g --> ((p1 and q0) <-> not (a --> b))
   into_all                y g f c                             g --> for all y, f; f --> c                             g --> for all y, c
   under_two               y z g d p q                         g --> for all y, for all z, d; d --> (p <-> q)          g --> ((for all y, for all z, p) <->
                                                                                                                               for all y, for all z, q)
   decided_bounded_all     y z g h i q1 q0 a r1 r0             g --> for all y, for all z, decided(q1, q0, a);         g --> decided(r1, r0, for all y,
                                                               g --> h; h --> (r1 <-> for all y, for all z,                    for all z, (i --> a))
                                                               (i --> q1)); h --> (r0 <-> not for all y,
                                                               for all z, (i --> not q0))
   at_term                 e a a'       (a' = a[t/e])          a                                                       a'
   implication_at_term     e g a g' a'  (the same)             g --> a                                                 g' --> a' *)
use "mktds/mktds_quantifier_rules.ML";
structure MKTDSTruthRules =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSQuantifierRules
    structure A = MKTDSArithmetic
    structure M = MKTDSArithmeticNumbers
    structure R = MKTDSRulePrograms
    val names_ = ["y", "z", "e"]
    fun formulas s = List.map (fn s => Var (V s)) (String.tokens (fn c => c = #" ") s)
    fun input_ x = assume (mem x (if List.exists (fn s => x = Var (V s)) names_ then A.names else M.trees))
    fun typed xs = List.map (fn x => assume (mem x M.trees)) xs
    fun and_ (c, d) = sy "code_and" [c, d]
    fun or_ (c, d) = sy "code_or" [c, d]
    val [vg, vh, vp1, vp0, vq1, vq0, vr1, vr0, vq, vi, vf, ve_, va', vg', vt] = formulas "g h p1 p0 q1 q0 r1 r0 q i f e a' g' t"
    fun bad () = raise MKTDS "truth rules"
    (* a rule under the assumption g: each premise is used under g *)
    fun under_g s = Lam (vg, s)
    fun from_g i = App (Premise i, Assumed vg)
    fun rule xs premises c s = R.proof_rule (typed xs) [] premises c s
  in
    fun decided_ (p1, p0, a) = and_ (iff_ (p1, a), iff_ (p0, oneg a))

    (* ---- implications ---- *)
    val weakened = rule [vg, va] [va] (oimp vg va) (under_g (Premise 1))
    val detached = rule [va, vb] [oimp va vb, va] vb (App (Premise 1, Premise 2))
    val chained = rule [vg, va, vb] [oimp vg va, oimp va vb] (oimp vg vb) (under_g (App (Premise 2, from_g 1)))
    val chained_two = rule [vg, va, vb, vc] [oimp vg va, oimp vg vb, oimp va (oimp vb vc)] (oimp vg vc) (under_g (App (App (Premise 3, from_g 1), from_g 2)))
    val joined = rule [vg, va, vb] [oimp vg va, oimp vg vb] (oimp vg (and_ (va, vb))) (under_g (and_intro (va, vb) (from_g 1) (from_g 2)))
    val first_part = rule [vg, va, vb] [oimp vg (and_ (va, vb))] (oimp vg va) (under_g (and_first (va, vb) (from_g 1)))
    val second_part = rule [vg, va, vb] [oimp vg (and_ (va, vb))] (oimp vg vb) (under_g (and_second (va, vb) (from_g 1)))
    val (first_assumption, second_assumption) =
      let val gh = and_ (vg, vh)
      in (rule [vg, vh] [] (oimp gh vg) (Lam (gh, and_first (vg, vh) (Assumed gh))), rule [vg, vh] [] (oimp gh vh)
          (Lam (gh, and_second (vg, vh) (Assumed gh)))) end

    (* ---- equivalences ----
       [WHY] A long rule is made of short ones: the time for one derivation grows with the square of its length. by_rules hs premises c ths body: body gets
       the function that applies a rule, the opened rules ths, the made proofs of the premises, and the function for the last proof. *)
    fun by_rules hs premises c ths body = with_rules ths (fn rules => composed [] hs [] premises c (fn {apply, ...} => fn us => fn done =>
          body (fn r => fn xs => fn ps => apply r xs [] ps, rules, us, done)))
    (* a made proof of the same formula with other names for its connectives *)
    fun as_ q ((r, th) : made) : made = (r, R.up_to_connectives (proof (#1 (R.proof_facts th)) q A.pa) th)
    (* p <-> r from the derivations s of p <-> q and t of q <-> r *)
    fun iff_after (p, q, r) s t = iff_intro (p, r) (Lam (p, App (iff_forth (q, r) t, App (iff_forth (p, q) s, Assumed p))))
                                                   (Lam (r, App (iff_back (p, q) s, App (iff_back (q, r) t, Assumed r))))
    fun turned (p, q) s = iff_intro (q, p) (iff_back (p, q) s) (iff_forth (p, q) s)
    fun both_ways (a, b) = and_ (oimp a b, oimp b a)
    fun given (a, b) = oimp vg (iff_ (a, b))
    val (gxyz, gqxy) = (typed [vg, vx, vy, vz], typed [vg, vq, vx, vy])
    val syllogism = rule [vg, va, vb, vc] [oimp vg (oimp va vb), oimp vg (oimp vb vc)] (oimp vg (oimp va vc))
        (under_g (Lam (va, App (from_g 2, App (from_g 1, Assumed va)))))
    val two_ways = [first_part, second_part, joined]
    val iff_turned = by_rules (typed [vg, vx, vy]) [given (vx, vy)] (given (vy, vx)) two_ways
          (fn (apply, [left, right, join], [u1], done) =>
             let val (p, q) = (oimp vx vy, oimp vy vx) val u1 = as_ (oimp vg (both_ways (vx, vy))) u1
             in apply left [vg, p, q] [u1] (fn s => apply right [vg, p, q] [u1] (fn t => apply join [vg, q, p] [t, s] (done o as_
                 (given (vy, vx))))) end | _ => bad ())
    val iff_turned_alone = rule [vx, vy] [iff_ (vx, vy)] (iff_ (vy, vx)) (turned (vx, vy) (Premise 1))
    (* use gets the made proofs of g --> (a --> b) and g --> (b --> a), from u: g --> (a <-> b) *)
    fun halves apply (left, right) (a, b) u use =
      let val xs = [vg, oimp a b, oimp b a] val u = as_ (oimp vg (both_ways (a, b))) u
      in apply left xs [u] (fn s => apply right xs [u] (fn t => use (s, t))) end
    val iff_joined = by_rules gxyz [given (vx, vy), given (vy, vz)] (given (vx, vz)) (syllogism :: two_ways)
          (fn (apply, [chain, left, right, join], [u1, u2], done) =>
             let val parts = halves apply (left, right)
             in parts (vx, vy) u1 (fn (s1, t1) => parts (vy, vz) u2 (fn (s2, t2) =>
                  apply chain [vg, vx, vy, vz] [s1, s2] (fn s => apply chain [vg, vz, vy, vx] [t2, t1] (fn t =>
                    apply join [vg, oimp vx vz, oimp vz vx] [s, t] (done o as_ (given (vx, vz))))))) end | _ => bad ())
    val iff_chained = rule [vx, vy, vz] [iff_ (vx, vy), iff_ (vy, vz)] (iff_ (vx, vz)) (iff_after (vx, vy, vz) (Premise 1) (Premise 2))
    val iff_right = by_rules gxyz [given (vx, vy), iff_ (vy, vz)] (given (vx, vz)) [weakened, iff_joined] (fn (apply, [weak, join], [u1, u2], done) =>
          apply weak [vg, iff_ (vy, vz)] [u2] (fn p => apply join [vg, vx, vy, vz] [u1, p] done) | _ => bad ())
    val iff_right_turned = by_rules gxyz [given (vx, vy), iff_ (vz, vy)] (given (vx, vz)) [iff_turned_alone, iff_right]
        (fn (apply, [turn, right], [u1, u2], done) =>
          apply turn [vz, vy] [u2] (fn p => apply right [vg, vx, vy, vz] [u1, p] done) | _ => bad ())
    val iff_left = by_rules gqxy [given (vx, vy), iff_ (vq, vx)] (given (vq, vy)) [weakened, iff_joined] (fn (apply, [weak, join], [u1, u2], done) =>
          apply weak [vg, iff_ (vq, vx)] [u2] (fn p => apply join [vg, vq, vx, vy] [p, u1] done) | _ => bad ())
    val iff_left_turned = by_rules gqxy [given (vx, vy), iff_ (vx, vq)] (given (vq, vy)) [iff_turned_alone, iff_left]
        (fn (apply, [turn, left], [u1, u2], done) =>
          apply turn [vx, vq] [u2] (fn p => apply left [vg, vq, vx, vy] [u1, p] done) | _ => bad ())

    (* ---- the values of an implication ----
       replaced xs one two c forth back: from one: g --> (a1 <-> b1) and two: g --> (a2 <-> b2) a proof of g --> (p <-> q), for c = (p, q). forth proves p --> q
       from g, g --> (a1 --> b1) and g --> (a2 --> b2); back proves q --> p from the same with b1 --> a1 and b2 --> a2 *)
    fun replaced xs (one as (a1, b1)) (two as (a2, b2)) (p, q) forth back =
      let val go = rule xs [oimp vg (oimp a1 b1), oimp vg (oimp a2 b2)] (oimp vg (oimp p q)) (under_g forth)
          val return = rule xs [oimp vg (oimp b1 a1), oimp vg (oimp b2 a2)] (oimp vg (oimp q p)) (under_g back)
      in by_rules (typed xs) [given one, given two] (given (p, q)) (go :: return :: two_ways) (fn (apply, [go, return, left, right, join], [u1, u2], done) =>
           halves apply (left, right) one u1 (fn (s1, t1) => halves apply (left, right) two u2 (fn (s2, t2) =>
             apply go xs [s1, s2] (fn s => apply return xs [t1, t2] (fn t => apply join [vg, oimp p q, oimp q p] [s, t]
                 (done o as_ (given (p, q))))))) | _ => bad ()) end
    val implies = oimp va vb
    val either = or_ (vp0, vq1)          (* p0 or q1 is a --> b, if p0 is "not a" and q1 is b *)
    val value_one = replaced [vg, vp0, va, vq1, vb] (vp0, oneg va) (vq1, vb) (either, implies)
          (Lam (either, Lam (va, App (from_g 2, App (Assumed either, Lam (vp0, App (App (from_g 1, Assumed vp0), Assumed va)))))))
          (Lam (implies, Lam (oneg vp0, App (from_g 2, App (Assumed implies, App (Classical va, Lam (oneg va, App
              (Assumed (oneg vp0), App (from_g 1, Assumed (oneg va))))))))))
    val both = and_ (vp1, vq0)           (* p1 and q0 is not (a --> b), if p1 is a and q0 is "not b" *)
    val value_zero =
      let val no = oimp vp1 (oneg vq0)
      in replaced [vg, vp1, va, vq0, vb] (vp1, va) (vq0, oneg vb) (both, oneg implies)
          (Lam (both, Lam (implies, App (Assumed both, Lam (vp1, Lam (vq0, App (App (from_g 2, Assumed vq0), App (Assumed implies, App
              (from_g 1, Assumed vp1)))))))))
          (Lam (oneg implies, Lam (no, App (Assumed (oneg implies), Lam (va, App (Classical vb, Lam (oneg vb,
             App (App (Assumed no, App (from_g 1, Assumed va)), App (from_g 2, Assumed (oneg vb)))))))))) end
    fun iffs (x1, y1) (x0, y0) = and_ (iff_ (x1, y1), iff_ (x0, y0))
    (* from u: g --> decided(p1, p0, a) the two equivalences under g *)
    fun values apply (left, right) (p1, p0, a) u use =
      let val xs = [vg, iff_ (p1, a), iff_ (p0, oneg a)]
      in apply left xs [u] (fn s => apply right xs [u] (fn t => use (s, t))) end
    val decided_implication =
      let
        val (one, two, three) = ((vp1, vp0, va), (vq1, vq0, vb), (vr1, vr0, implies))
        val entries = iffs (vr1, either) (vr0, both)
      in by_rules (typed [vg, vp1, vp0, va, vq1, vq0, vb, vr1, vr0]) [oimp vg (decided_ one), oimp vg (decided_ two), entries] (oimp vg (decided_ three))
           ([value_one, value_zero, weakened, iff_joined] @ two_ways) (fn (apply, [v1, v0, weak, chain, left, right, join], [u1, u2, u3], done) =>
             values apply (left, right) one u1 (fn (s1, s0) => values apply (left, right) two u2 (fn (t1, t0) =>
             apply weak [vg, entries] [u3] (fn u3 =>
             let val xs = [vg, iff_ (vr1, either), iff_ (vr0, both)] in apply left xs [u3] (fn e1 => apply right xs [u3] (fn e0 =>
               apply v1 [vg, vp0, va, vq1, vb] [s0, t1] (fn r1 => apply v0 [vg, vp1, va, vq0, vb] [s1, t0] (fn r0 =>
               apply chain [vg, vr1, either, implies] [e1, r1] (fn r1 => apply chain [vg, vr0, both, oneg implies] [e0, r0] (fn r0 =>
                 apply join [vg, iff_ (vr1, implies), iff_ (vr0, oneg implies)] [r1, r0] done)))))) end))) | _ => bad ()) end

    (* ---- "for all" with a bound ---- *)
    val hs_yz = List.map (fn x => assume (mem x A.names)) [vy, vz]
    val into_all = composed [] (hd hs_yz :: typed [vg, vf, vc]) [] [oimp vg (A.forall vy vf), oimp vf vc] (oimp vg (A.forall vy vc)) (fn {made, general, ...} =>
          fn us => fn done => general (hd hs_yz) (List.last us) (fn p =>
            made [hd us, p] (under_g (App (App (distribution (hd hs_yz) (M.name_tree (hd hs_yz) :: typed [vf, vc]) (vf, vc), Premise 2), from_g 1)))
                (oimp vg (A.forall vy vc)) done))
    val itself = rule [vg] [] (oimp vg vg) (under_g (Assumed vg))
    (* mapped xs (a, b) (p, q) forth back: from g --> (a <-> b) a proof of g --> (p <-> q). forth proves p --> q and back q --> p, from g, g --> (a -->
       b) and g --> (b --> a) *)
    fun mapped xs one (p, q) forth back =
      let val (a, b) = one
          val premises = [oimp vg (oimp a b), oimp vg (oimp b a)]
          val (go, return) = (rule xs premises (oimp vg (oimp p q)) (under_g forth), rule xs premises (oimp vg (oimp q p)) (under_g back))
      in by_rules (typed xs) [given one] (given (p, q)) (go :: return :: two_ways) (fn (apply, [go, return, left, right, join], [u1], done) =>
           halves apply (left, right) one u1 (fn (s, t) => apply go xs [s, t] (fn p1 => apply return xs [s, t] (fn p2 =>
             apply join [vg, oimp p q, oimp q p] [p1, p2] (done o as_ (given (p, q)))))) | _ => bad ()) end
    val iff_negated = mapped [vg, vx, vy] (vx, vy) (oneg vx, oneg vy)
          (Lam (oneg vx, Lam (vy, App (Assumed (oneg vx), App (from_g 2, Assumed vy))))) (Lam (oneg vy, Lam
              (vx, App (Assumed (oneg vy), App (from_g 1, Assumed vx)))))
    val negation_moved = mapped [vg, vx, vy] (vx, oneg vy) (oneg vx, vy)
          (Lam (oneg vx, App (Classical vy, Lam (oneg vy, App (Assumed (oneg vx), App (from_g 2, Assumed (oneg vy)))))))
          (Lam (vy, Lam (vx, App (App (from_g 1, Assumed vx), Assumed vy))))
    val guarded = mapped [vg, vi, vx, vy] (vx, vy) (oimp vi vx, oimp vi vy)
          (Lam (oimp vi vx, Lam (vi, App (from_g 1, App (Assumed (oimp vi vx), Assumed vi)))))
              (Lam (oimp vi vy, Lam (vi, App (from_g 2, App (Assumed (oimp vi vy), Assumed vi)))))
    (* from g --> for all y, for all z, d and d --> (p <-> q) a proof of g --> ((for all y, for all z, p) <-> for all y, for all z, q) *)
    val (vd', vp, vq') = (Var (V "d"), Var (V "p"), vq)
    fun all_z c = A.forall vz c
    fun all_yz c = A.forall vy (all_z c)
    val under_two = by_rules (hs_yz @ typed [vg, vd', vp, vq']) [oimp vg (all_yz vd'), oimp vd' (iff_ (vp, vq'))] (oimp vg (iff_ (all_yz vp, all_yz vq')))
          [itself, into_all, under_all] (fn (apply, [same, into, under], [u1, u2], done) =>
            let val f = all_z vd'
            in apply same [f] [] (fn p => apply into [vz, f, vd', iff_ (vp, vq')] [p, u2] (fn p => apply under [vz, vp, vq', f] [p] (fn p =>
                 apply into [vy, vg, f, iff_ (all_z vp, all_z vq')] [u1, p] (fn p => apply under [vy, all_z vp, all_z vq', vg] [p] done)))) end | _ => bad ())
    val decided_bounded_all =
      let
        val (d, b) = (decided_ (vq1, vq0, va), all_yz (oimp vi va))
        val (x1, x0) = (all_yz (oimp vi vq1), all_yz (oimp vi (oneg vq0)))
      in by_rules (hs_yz @ typed [vg, vh, vi, vq1, vq0, va, vr1, vr0]) [oimp vg (all_yz d), oimp vg vh, oimp vh (iff_ (vr1, x1)), oimp vh (iff_ (vr0, oneg x0))]
           (oimp vg (decided_ (vr1, vr0, b)))
           [itself, first_part, second_part, guarded, negation_moved, under_two, chained, iff_joined, iff_negated, joined]
           (fn (apply, [same, left, right, guard, moved, under, chain, join_iff, negate, join], [u1, u2, u3, u4], done) =>
             apply same [d] [] (fn p => apply left [d, iff_ (vq1, va), iff_ (vq0, oneg va)] [p]
                 (fn s1 => apply right [d, iff_ (vq1, va), iff_ (vq0, oneg va)] [p] (fn s0 =>
             apply moved [d, vq0, va] [s0] (fn s0 =>
             apply guard [d, vi, vq1, va] [s1] (fn s1 => apply guard [d, vi, oneg vq0, va] [s0] (fn s0 =>
             apply under [vy, vz, vg, d, oimp vi vq1, oimp vi va] [u1, s1] (fn e1 => apply under [vy, vz, vg, d, oimp vi (oneg vq0), oimp vi va] [u1, s0]
                 (fn e0 =>
             apply negate [vg, x0, b] [e0] (fn e0 =>
             apply chain [vg, vh, iff_ (vr1, x1)] [u2, u3] (fn r1 => apply chain [vg, vh, iff_ (vr0, oneg x0)] [u2, u4] (fn r0 =>
             apply join_iff [vg, vr1, x1, b] [r1, e1] (fn r1 => apply join_iff [vg, vr0, oneg x0, oneg b] [r0, e0] (fn r0 =>
               apply join [vg, iff_ (vr1, b), iff_ (vr0, oneg b)] [r1, r0] done))))))))))))) | _ => bad ()) end

    (* ---- a term for a variable ---- *)
    val (he, ht) = (assume (mem ve_ A.names), assume (mem vt A.terms))
    fun substituted_ b a = assume (A.substitution b a ve_ vt)
    val at_term =
      composed [ht] (he :: typed [va, va']) [concl (substituted_ va' va)] [va] va' (fn {made, general, ...} => fn us => fn done =>
        general he (hd us) (fn p => made [p] (App (Axiom (A.instantiation_member he ht (substituted_ va' va)), Premise 1)) va' done))
    val implication_at_term =
      let
        val (s1, s2) = (substituted_ vg' vg, substituted_ va' va)
        val hs = he :: typed [vg, va, vg', va']
        val s = A.substituted_with ([], [s1, s2]) (List.map A.member_set (ht :: hs)) (oimp vg' va') (oimp vg va) ve_ vt
      in composed [ht] hs [concl s1, concl s2] [oimp vg va] (oimp vg' va') (fn {made, general, ...} => fn us => fn done =>
           general he (hd us) (fn p => made [p] (App (Axiom (A.instantiation_member he ht s), Premise 1)) (oimp vg' va') done)) end
  end
end;
