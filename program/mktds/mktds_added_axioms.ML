(* program/mktds/mktds_added_axioms.ML: a theory d with a class z of axioms. It proves c exactly if d proves k --> c for a conjunction k of members of z
   (the deduction theorem). Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_added_axioms.ML.dev.md. *)
use "mktds/mktds_added_axiom.ML";
use "mktds/mktds_arithmetic_bounds.ML";
structure MKTDSAddedAxioms =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure K = MKTDSArithmeticBounds
    val element = A.element
    val (c, d, k, m, r, z) = (V "c", V "d", V "k", V "m", V "r", V "z")
    val [vc, vd, vk, vm, vr, vz] = List.map Var [c, d, k, m, r, z]
  in
    (* ---- the conjunctions of members of z ----
       The least class with code_true and each member of z, that has the conjunction of any two of its members. *)
    val code_true = oimp code_bot code_bot
    fun both p q = oneg (oimp p (oneg q))
    val () = List.app define_term
      [("code_true", [], code_true), ("theory_with_axioms", ["d", "z"], class x (disj (mem vx vd) (mem vx vz)))]
    val code_true = sy "code_true" []
    val () = constructors := !constructors @ ["code_true"]
    fun with_axioms d z = sy "theory_with_axioms" [d, z]
    val () = define_form ("isConjunctionClosed", ["r", "z"], conjs
      [mem code_true vr, all_in a vz (mem va vr), all_in a vr (all_in b vr (mem (both va vb) vr))])
    val () = define_term ("conjunctions", ["z"], class x (all r (imp (sy "isConjunctionClosed" [vr, vz]) (mem vx vr))))
    fun conjunctions z = sy "conjunctions" [z]
    val own = conjunctions vz
    val nothing_is_conjunction = allI z (A.in_least (code_true, own) (is_set [] code_true) (fn (cs, _) => hd cs))
    val axiom_is_conjunction = allI z (allInI a vz (let val h = assume (mem va vz) in A.in_least (va, own) (A.member_set h) (fn (cs, _) => allInE (List.nth (cs, 1)) h) end))
    val two_are_conjunction =
      let val (ha, hb) = (assume (mem va own), assume (mem vb own))
      in allI z (allInI a own (allInI b own (A.in_least (both va vb, own) (is_set (List.map A.member_set [ha, hb]) (both va vb))
           (fn (cs, lift) => allInE (allInE (List.nth (cs, 2)) (lift ha)) (lift hb))))) end
    fun at_z th z = allE z th
    (* |- all k in conjunctions(z). p(k), from |- p(code_true), and from |- a in z |- p(a), and p(a), p(b) |- p(a and b) for members a and b *)
    fun conjunction_induction p (at_true, at_axiom, at_both) =
      let
        val w = fresh ()
        val body = conj (mem (Var w) own) (p (Var w))
        val whole = class w body
        fun inside u h1 h2 = impEs (class_intro w body u) [A.member_set h1, andI2 h1 h2]
        fun parts_of u h = let val th = impE (class_elim w body u) h in (andE1 th, andE2 th) end
        val one = inside code_true (at_z nothing_is_conjunction vz) at_true
        val two = allInI a vz (let val h = assume (mem va vz) in inside va (allInE (at_z axiom_is_conjunction vz) h) (at_axiom h) end)
        val three =
          let val (ha, hb) = (assume (mem va whole), assume (mem vb whole))
              val ((a1, a2), (b1, b2)) = (parts_of va ha, parts_of vb hb)
          in allInI a whole (allInI b whole (inside (both va vb) (allInE (allInE (at_z two_are_conjunction vz) a1) b1) (at_both (a1, a2) (b1, b2)))) end
        val h = assume (mem vk own)
      in allInI k own (#2 (parts_of vk (A.least_in h (close_def_with [a, b] (sy "isConjunctionClosed" [whole, vz]) (andIs [one, two, three]))))) end

    (* ---- the deduction theorem ---- *)
    val whole = with_axioms vd vz
    val h_theory = assume (theory vd)
    fun member_by su facts u = A.into_class (u, whole) su (by facts)
    val old_axioms_stay = close_def_with [x] (sub vd whole) (allInI x vd (let val h = assume (mem vx vd) in member_by (A.member_set h) [h] vx end))
    val still_a_theory =
      let val h = assume (mem vx propositional)
          val m = allInE (open_def (open_def h_theory)) h
      in close_def_with [] (theory whole) (close_def_with [x] (sub propositional whole) (allInI x propositional (member_by (A.member_set h) [m] vx))) end
    val theory_with_axioms_is_theory = allIs [d, z] (impI (theory vd) still_a_theory)
    fun in_theory (t, h) sets q p = impE (impI (theory t) (derive sets t q p)) h
    val conjunctions_are_provable =          (* d with z proves each conjunction of members of z *)
      let
        fun shows q = proves whole q
        val at_true = up_to ["code_true"] (shows code_true) (in_theory (whole, still_a_theory) [] (oimp code_bot code_bot) (Lam (code_bot, Hyp code_bot)))
        fun at_axiom h = impE (at_with [A.member_set h] [whole, element h] (MKTDSArithmeticLaws.renamed proves_axiom)) (member_by (A.member_set h) [h] (element h))
        fun at_both (ha, pa) (hb, pb) =
          let val (p, q) = (element ha, element hb) val i = oimp p (oneg q)
          in in_theory (whole, still_a_theory) (List.map A.member_set [ha, hb]) (both p q) (Lam (i, App (App (Hyp i, Known pa), Known pb))) end
      in conjunction_induction shows (at_true, at_axiom, at_both) end
    (* derivations of p and of q from one of "p and q" *)
    fun first_of (p, q) t = App (Classical p, Lam (oneg p, App (t, Lam (p, Lam (q, App (Hyp (oneg p), Hyp p))))))
    fun second_of (p, q) t = App (Classical q, Lam (oneg q, App (t, Lam (p, Hyp (oneg q)))))
    fun shows_from k q = proves vd (oimp k q)
    fun provable q = ex_in k own (shows_from vk q)
    val deduction_theorem =
      let
        fun in_d sets q p = in_theory (vd, h_theory) sets q p
        fun found q (hk, th) = exInI k (shows_from vk q) hk th
        fun base q h =
          let val sq = A.member_set h
              val old = let val m = assume (mem q vd)
                        in found q (at_z nothing_is_conjunction vz, in_d [sq] (oimp code_true q) (Lam (code_true, Known (impE (at_with [sq] [vd, q] (MKTDSArithmeticLaws.renamed proves_axiom)) m)))) end
              val new = let val m = assume (mem q vz) in found q (allInE (at_z axiom_is_conjunction vz) m, in_d [sq] (oimp q q) (Lam (q, Hyp q))) end
          in orE2 (A.out_of h) old new end
        fun step (p, q) h1 h2 = members (h1, fn (ha, ta) => members (h2, fn (hb, tb) =>
          let val (k1, k2) = (element ha, element hb)
              val k' = both k1 k2
              val sets = [assume (set p), assume (set q), A.member_set ha, A.member_set hb]
              val th = in_d sets (oimp k' q) (Lam (k', App (App (Known ta, first_of (k1, k2) (Hyp k')), App (Known tb, second_of (k1, k2) (Hyp k')))))
          in found q (allInE (allInE (at_z two_are_conjunction vz) ha) hb, th) end))
        val h = assume (proves whole vc)
        val forth = MKTDSProofCodes.induction whole (x, provable vx) base step h
        val sc = assume (set vc)
        val back = members (assume (provable vc), fn (hk, th) =>
          let val more = with_proof th (fn (w, hw) => proves_intro (impEs (at [Var w, oimp (element hk) vc, vd, whole] (MKTDSArithmeticLaws.renamed MKTDSSelectorProofs.more_axioms)) [old_axioms_stay, hw]))
          in in_theory (whole, still_a_theory) [sc, A.member_set hk] vc (App (Known more, Known (allInE conjunctions_are_provable hk))) end)
      in allIs [d, z] (impI (theory vd) (allSetI c (iffI (impI (concl h) forth) (impI (provable vc) back)))) end
    val () = Q_.show deduction_theorem
  end
end;
