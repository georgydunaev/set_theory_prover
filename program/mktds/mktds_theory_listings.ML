(* program/mktds/mktds_theory_listings.ML: section 4.1 of S. Artemov, arXiv:2403.12272, for each class d of axioms that a program lists besides those of PA.
   Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_program_runs.ML.dev.md. *)
use "mktds/mktds_arithmetic_formulas.ML";
use "mktds/mktds_program_runs.ML";
use "mktds/mktds_listed_provability.ML";
use "mktds/mktds_listed_consistency.ML";
structure MKTDSTheoryListings =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    val member_set = A.member_set
    val (d, p) = (V "d", V "p")
    val (vd, vp) = (Var d, Var p)
    val programs = MKTDSTreePrograms.programs
    val (listed_theory, listed_axioms) = (MKTDSProgramRuns.listed_theory, MKTDSProgramRuns.listed_axioms)
    fun wrong s = raise MKTDS ("theory_listings: " ^ s)
  in
    (* isListingOf(p, d): p is a program, and PA with the axioms that p lists has the same elements as d *)
    val () = define_form ("isListingOf", ["p", "d"], conj (mem vp programs) (all_set a (iff (mem va vd) (mem va (listed_theory vp)))))
    fun is_listing p d = sy "isListingOf" [p, d]
    (* |- isListingOf(p, d), from |- p is a program and a proof of "a in d <-> a in PA or a in the class of the results of p" for the set a of sa *)
    fun listing hp d same =
      let
        val p = A.element hp
        val sa = assume (set va)
        val listed_is = unfold [] (listed_theory p)
        val inside = mem va (listed_theory p)
        val cases = disj (mem va A.pa) (mem va (listed_axioms p))
        val out = impI inside (A.out_of (move (mem va) listed_is (assume inside)))
        val into = impI cases (move (mem va) (sym listed_is) (A.into_class (va, definiens listed_is) sa (fn _ => assume cases)))
      in close_def_with [a] (is_listing p d) (andI2 hp (allSetI a (by [same sa, out, into] (iff (mem va d) inside)))) end

    (* ---- what holds for the theory that p lists holds for d ---- *)
    val h = assume (is_listing vp vd)
    val (hp, same) = (andE1 (open_def h), andE2 (open_def h))
    fun included (d, e, f) = let val z = fresh () val hz = assume (mem (Var z) d)
      in close_def_with [z] (sub d e) (allInI z d (impE (f (allSetE same (member_set hz))) hz)) end
    val out_ = included (vd, listed_theory vp, iffE1)
    val into_ = included (listed_theory vp, vd, iffE2)
    val carried = MKTDSSelectorProofs.larger_proves
    val proofs_of_listing =                         (* all p d. if p lists d: d proves a set c <-> some w is a proof of c from the axioms that p lists *)
      let
        val sc = assume (set vc)
        val th = allSetE (allInE MKTDSProgramRuns.proofs_of_listed_theory hp) sc
        fun way w t = impI (proves t vc) (carried w (assume (proves t vc)))
      in allIs [p, d] (impI (concl h) (allSetI c (by [th, way out_ vd, way into_ (listed_theory vp)]
           (iff (proves vd vc) (#2 (MKTDSArithmeticFormulas.sides th)))))) end
    val listing_proves_consistency_scheme =         (* all p d. if p lists d: d proves its consistency scheme *)
      allIs [p, d] (impI (concl h) (carried into_ (allInE MKTDSListedProvability.listed_theory_proves_consistency_scheme hp)))
    val listing_does_not_prove_consistency =        (* all p d. if p lists d and d is consistent: d does not prove its consistency as one formula *)
      let
        val sane_ = assume (sy "isConsistent" [vd])
        val listed = listed_theory vp
        val k = assume (proves listed code_bot)
        val sane = close_def_with [] (sy "isConsistent" [listed]) (notI (concl k) (notE (open_def sane_) (carried into_ k)))
        val silent = impE (allInE MKTDSListedConsistency.listed_theory_does_not_prove_consistency hp) sane
        val formula = case concl silent of Node (_, _, Node (_, _, [_, c]) :: _) => c | _ => wrong "silent"
        val k = assume (proves vd formula)
      in allIs [p, d] (impIs [concl h, concl sane_] (notI (concl k) (notE silent (carried out_ k)))) end
  end
end;
