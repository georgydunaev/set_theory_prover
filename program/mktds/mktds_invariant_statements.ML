(* program/mktds/mktds_invariant_statements.ML: the formulas of Peano arithmetic by which it verifies the selector of Artemov's article for all proofs
   at once. Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_invariant_statements.ML.dev.md.

   t is a formula that says of its variable n_, the pair of a formula and an assignment, that the formula is true at the assignment.
   agrees_up_to(t, u): t meets Tarski's conditions for each formula whose number is at most u. *)
use "mktds/mktds_extension_truth_clauses.ML";
structure MKTDSInvariantStatements =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure F = MKTDSArithmeticFormulas
    structure Pr = MKTDSProvability
    structure R = MKTDSExtensionTruth
    open MKTDSExtensionArithmetic MKTDSExtensionAssignments MKTDSTruthDefinitions
    val [vt, vp, vu] = List.map (Var o V) ["t", "p", "u"]
    val [xc, xe, xi] = List.map A.variable [F.x_, F.y_, F.z_]
  in
    val level_name = F.z_                                   (* the variable for the number up to which t meets the conditions *)
    val level_variable = xi
    fun agrees_up_to t u = sy "code_agrees_up_to" [t, u]
    fun wrapped p t = sy "code_wrapped" [p, t]
    fun next_truth p t = sy "next_truth" [p, t]
    val () = List.app define_term
      [("letter_sign", [], A.sign "T" 1),                   (* a new sign of a formula with one term *)
       ("letter", [], code_app (sy "letter_sign" []) (A.variable F.n_)),
       ("code_agrees_up_to", ["t", "u"], A.forall F.x_ (A.forall F.y_ (oimp (code_most xc vu)
          (code_iff (true_at vt (F.pa_pair xc xe)) (true_at (truth_from vt) (F.pa_pair xc xe)))))),
       (* the same as t, with n_ as its only free variable: for all p, if p = n_, t is true of p *)
       ("code_wrapped", ["p", "t"], A.forall vp (oimp (A.equal (A.variable vp) (A.variable F.n_)) (true_at vt (A.variable vp))))]
    val () = constructors := !constructors @ ["letter_sign", "letter", "code_agrees_up_to", "code_wrapped"]
    val () = define_term ("next_truth", ["p", "t"], wrapped vp (truth_from vt))
    val () = constructors := !constructors @ ["next_truth"]
    val letter = sy "letter" []
    val () = List.app define_term
      [("invariant_starts", ["p"], agrees_up_to (next_truth vp code_bot) A.pa_zero),
       ("invariant_goes_up", ["p", "t"], A.forall F.z_ (oimp (agrees_up_to vt xi) (agrees_up_to (next_truth vp vt) (A.succ xi)))),
       ("invariant_is_kept", ["p", "t"], A.forall F.z_ (oimp (agrees_up_to vt xi) (agrees_up_to (next_truth vp vt) xi))),
       (* r is the quotation of falsity: z_ is no proof of falsity. [WHY] r is an argument, because MKTDSExtensionTruth.over opens each symbol without one *)
       ("invariant_ends", ["r", "t"], A.forall F.z_ (oimp (agrees_up_to vt xi) (sy "code_for_term" [oneg (MKTDSExtensionOpenFormulas.code_proof_of (Var (V "r"))), xi])))]
    val () = constructors := !constructors @ ["invariant_starts", "invariant_goes_up", "invariant_is_kept", "invariant_ends"]
    fun invariant_starts p = sy "invariant_starts" [p]
    fun invariant_goes_up p t = sy "invariant_goes_up" [p, t]
    fun invariant_is_kept p t = sy "invariant_is_kept" [p, t]
    fun invariant_ends r t = sy "invariant_ends" [r, t]
    val falsity_quoted = Pr.quotation code_bot
    (* names p for these statements. [WHY] first_name must not be bound in truth_from, because another name is put for it (mktds_letter_statements.ML) *)
    val (first_name, second_name) = (F.q_, F.v5)
    val letter_is_plain = R.over [] letter
    (* t a formula: so are the statements about it *)
    val statements_are_plain = List.map (fn c => R.over [assume (mem vt R.plain_codes)] c)
          [invariant_starts first_name, invariant_goes_up first_name vt, invariant_is_kept first_name vt, invariant_ends (A.element R.closed_variable) vt]
  end
end;
