(* program/mktds/mktds_added_axiom.ML: a theory with one more axiom a. It proves c exactly if the theory proves a --> c (the deduction theorem).
   Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_added_axiom.ML.dev.md. *)
use "mktds/mktds_selector_proofs.ML";
use "mktds/mktds_arithmetic.ML";
use "mktds/mktds_arithmetic_laws.ML";
structure MKTDSAddedAxiom =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    val renamed = MKTDSArithmeticLaws.renamed
  in
    (* ---- d with the axiom a ---- *)
    val () = define_term ("theory_with_axiom", ["d", "a"], class x (disj (mem vx vd) (eq vx va)))
    fun with_axiom d a = sy "theory_with_axiom" [d, a]
    val whole = with_axiom vd va
    val (sa, sc) = (assume (set va), assume (set vc))
    val h_theory = assume (theory vd)
    fun member_by su facts u = A.into_class (u, whole) su (by facts)
    val old_axioms_stay = close_def_with [x] (sub vd whole) (allInI x vd (let val h = assume (mem vx vd) in member_by (A.member_set h) [h] vx end))
    val new_axiom_is_there = member_by sa [refl va] va
    val still_a_theory =
      let val h = assume (mem vx propositional)
          val m = allInE (open_def (open_def h_theory)) h
      in close_def_with [] (theory whole) (close_def_with [x] (sub propositional whole) (allInI x propositional (member_by (A.member_set h) [m] vx))) end

    val theory_with_axiom_is_theory = allIs [d, a] (impI (theory vd) still_a_theory)

    (* ---- the deduction theorem ----
       the class of pairs (u, c) of sets with "d proves a --> c" is closed under the axioms and modus ponens *)
    fun shows p = proves vd (oimp va p)
    val use_of_axiom =              (* [WHY] for a variable d first: the names in "d with a" would be caught *)
      let val (m, h) = (assume (mem va vd), assume (shows vc))
      in allI d (allSetIs [a, c] (impIs [theory vd, concl m, concl h] (derive [sa, sc] vd vc (App (Known h, Known (impE (at_with [sa] [vd, va] proves_axiom) m)))))) end
    val deduction_theorem =         (* a theory d, sets a and c: d with a proves c iff d proves a --> c *)
      let
        val spec = (u, x, shows vx)
        val r = pairs_with u x (shows vx)
        fun into sets (s, p) th = impE (#1 (in_pairs sets spec (s, p))) th
        fun out sets (s, p) th = impE (#2 (in_pairs sets spec (s, p))) th
        val closed_ = prove_closed r whole
          (fn b => fn h =>
             let val sb = A.member_set h
                 val goal = shows b
                 val old = let val m = assume (mem b vd) in derive [sa, sb] vd (oimp va b) (Lam (va, Known (impE (at_with [sb] [vd, b] (renamed proves_axiom)) m))) end
                 val new = let val e = assume (eq b va) in move shows (sym e) (derive [sa] vd (oimp va va) (Lam (va, Hyp va))) end
             in into [sb] (by_axiom b, b) (orE2 (A.out_of h) old new) end)
          (fn (u, v, a', b) => fn h1 => fn h2 =>
             let val [su, sv, sa', sb] = List.map (assume o set) [u, v, a', b]
                 val sets = [sa, su, sv, sa', sb]
                 val f = out sets (u, oimp a' b) h1 val g = out sets (v, a') h2
             in into sets (by_mp u v, b) (derive sets vd (oimp va b) (Lam (va, App (App (Known f, Hyp va), App (Known g, Hyp va))))) end)
        val h = assume (proves whole vc)
        val forth = with_proof h (fn (w, hw) => let val (sw, _) = proof_sets hw in out [sw, sc] (Var w, vc) (proof_member hw closed_) end)
        val k = assume (shows vc)
        val more = with_proof k (fn (w, hw) => proves_intro (impEs (at [Var w, oimp va vc, vd, whole] (renamed MKTDSSelectorProofs.more_axioms)) [old_axioms_stay, hw]))
        val back = impEs (at_with [sa, sc] [whole, va, vc] (renamed use_of_axiom)) [still_a_theory, new_axiom_is_there, more]
      in allI d (impI (theory vd) (allSetIs [a, c] (iffI (impI (concl h) forth) (impI (concl k) back)))) end
  end
end;
