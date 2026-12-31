(* program/mktds/mktds_proof_notions.ML: what the search for the least proof needs of a notion "t is a proof of a", and this notion for PA. Untrusted:
   every theorem is a value of MKTDSPedestal.thm. Choices: mktds_decision_programs.ML.dev.md, "Notions of proof". *)
use "mktds/mktds_open_provability.ML";
signature MKTDS_PROOF_NOTION =
sig
  type expr = MKTDSLanguage.expr
  type thm = MKTDSPedestal.thm
  (* ---- the formulas; t, a and r are terms of PA ---- *)
  val number_says : expr * expr -> expr            (* (t, a): the number of the judgement "t is a proof of a" *)
  val proof_of : expr -> expr                      (* r: "n_ is a proof of the formula with the number r" *)
  val provable_formula : expr -> expr              (* r: this formula is provable at the numeral of n_ *)
  val proof_at : expr * expr -> expr               (* (r, t): t is a proof of this formula at the numeral of n_ *)
  val least_proof : expr * expr -> expr            (* (r, t): t is the least one *)
  (* ---- inside a complete extension; t and a are points ---- *)
  val says : expr * expr -> expr                   (* (t, a): the point of number_says *)
  val with_provable : thm -> (thm * thm -> thm * thm -> thm) -> thm
     (* from |- provable at the numeral of n, the goal; the function gets |- q in points, |- q is the numeral of n, |- t in points, |- t is a proof of a at q *)
  val from_falsity_term : expr * expr -> expr      (* (t, a), terms of PA: a bound for a proof of a, for a proof t of falsity *)
  val from_falsity : thm list -> thm list -> expr -> expr * expr -> thm -> (thm * thm * thm -> thm) -> thm
     (* sets, judgements about trees, the goal, (t, a) and |- t is a proof of falsity; the function gets |- w in points, |- w is at most the bound, |- w is a proof of a *)
  (* ---- the proofs themselves, as trees ---- *)
  val programs : thm list                          (* |- p in trees, for the programs p that the notion depends on *)
  val closed_variables : thm list                  (* the closed terms that stand for their quotations *)
  val quotations : expr list                       (* the equations that say so *)
  val is_proof : expr * expr -> expr               (* (u, c): the tree u is a proof of c *)
  val real_proof : thm list -> expr * expr -> thm -> thm    (* |- the leaves of u and c are trees, and |- u is a proof of c: |- the point of u is a proof of the point of c *)
  val from_arithmetic : expr * expr -> expr        (* (u, c): the proof of c in this notion, for a proof u of c in PA *)
  val arithmetic_proof : thm list -> expr * expr -> thm -> thm   (* |- it is one, from |- u and c are trees and |- u proves c in PA *)
  val selector_names : string * string             (* the names for "t is the least proof at n" and for the class of the pairs (n, t) *)
end;
structure MKTDSProofNotions =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure F = MKTDSArithmeticFormulas
    structure R = MKTDSExtensionTruth
    open MKTDSExtensionArithmetic MKTDSExtensionRules MKTDSExtensionProofs MKTDSExtensionReflection MKTDSOpenProvability
    open MKTDSExtensionTuples.Words
    val [vr, vt] = List.map (Var o V) ["r", "t"]
  in
    (* the formulas "t is a proof of the formula with the number r at the numeral of n_", and "the least one", from the formula is_proof (t, c).
       [WHY] For "n_ is no proof of falsity" the second one is a computable function of n_, written as a formula: the value is the least t for which a
       decidable formula holds. *)
    fun define_proof_codes (name, least_name, more) is_proof =
      let val ms = List.map (Var o V) more
          val () = define_term (name, more @ ["r", "t"], R.exists F.u_ (sy "code_and" [sy "code_numeral_number" [F.pa_pair (v F.u_) xn], is_proof (vt, number "code_for_term" [vr, v F.u_])]))
          fun at_ t = sy name (ms @ [vr, t])
          val () = define_term (least_name, more @ ["r", "t"], sy "code_and" [at_ vt, A.forall F.z_ (oimp (code_less (v F.z_) vt) (oneg (at_ (v F.z_))))])
      in constructors := !constructors @ [name, least_name] end
  end
end;

(* the notion of a proof in PA *)
structure MKTDSArithmeticProofNotion =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps
    structure A = MKTDSArithmetic
    structure O = MKTDSExtensionOrder
    structure R = MKTDSExtensionTruth
    open MKTDSExtensionArithmetic MKTDSExtensionRules MKTDSExtensionProofs MKTDSExtensionProvability MKTDSExtensionReflection MKTDSExtensionOpenFormulas
         MKTDSExtensionSmaller MKTDSOpenProvability
    open MKTDSExtensionTuples.Words
    val () = MKTDSProofNotions.define_proof_codes ("code_proof_at_numeral", "code_least_proof", []) code_is_proof_of
    (* falsity --> not not a and not not a --> a are axioms *)
    fun by_falsity symbol (t, a) =
      symbol "by_mp" [symbol "by_axiom" [symbol "axiom_dn" [a]],
        symbol "by_mp" [symbol "by_axiom" [symbol "axiom_k" [symbol "code_bot" [], symbol "code_neg" [a]]], t]]
  in
    type expr = expr
    type thm = thm
    fun number_says (t, a) = number "says_proof" [t, a]
    val proof_of = code_proof_of
    val provable_formula = code_provable_at
    fun proof_at (r, t) = sy "code_proof_at_numeral" [r, t]
    fun least_proof (r, t) = sy "code_least_proof" [r, t]
    fun says (t, a) = symbol "says_proof" [t, a]
    fun with_provable h use = with_at h (fn (hq, kq, p) => with_proof p (fn found => use (hq, kq) found))
    val from_falsity_term = by_falsity number
    fun from_falsity hs facts _ (t, a) h use =
      let
        val facts = #1 (trees_of_proof (point hs t) (point hs p_bot) h) :: facts
        fun axiom_ name rule_name us =          (* the axiom and its proof *)
          let val u = symbol name us val ax = by_theorem (rule rule_name) [] hs facts (judgement ("says_axiom", [u])) val f = symbol "by_axiom" [u]
          in (f, move (fn w => proves_point (f, w)) (R.definition u) (use_rule "proof_axiom" hs (ax :: facts) (proves_point (f, u)))) end
        fun mp (f, h1) (g, h2) =
          let val u = symbol "by_mp" [f, g]
              val (c, b) = case concl h1 of Node (_, _, [_, Node (_, _, [_, _, Node (_, _, [_, c, b])])]) => (c, b) | _ => raise MKTDS "from_falsity"
          in (u, by_theorem detachment [(3, c)] hs (h1 :: h2 :: facts) (proves_point (u, b))) end
        val no = symbol "code_neg" [a]
        val first = mp (axiom_ "axiom_k" "axiom_first" [p_bot, no]) (t, h)
        val double = symbol "code_neg" [no]
        val (u, th) = mp (axiom_ "axiom_dn" "axiom_classical" [a]) (#1 first, move (fn w => proves_point (#1 first, w)) (sym (R.definition double)) (#2 first))
        val hu = point hs u
      in use (hu, at_points O.most_itself [hu], th) end
    val programs = [] : thm list
    val closed_variables = [] : thm list
    val quotations = [] : expr list
    fun is_proof (u, c) = proof u c A.pa
    fun real_proof ts (u, c) h = truth ts ("says_proof", [u, c]) [h]
    fun from_arithmetic (u, _ : expr) = u
    fun arithmetic_proof (_ : thm list) (_ : expr * expr) (h : thm) = h
    val selector_names = ("least_consistency_proof", "least_proof_selector")
  end
end;
