(* program/mktds/mktds_list_programs_rules.ML: the variables of the formula "a list gives a value to a name", and what longer lists do to this formula, as
   programs for proofs. Untrusted: every theorem is a value of MKTDSPedestal.thm. Choices: mktds_truth_program_statements.ML.dev.md. *)
use "mktds/mktds_list_programs_terms.ML";
use "mktds/mktds_quantifier_rules.ML";
structure MKTDSListRules =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSProgramSteps MKTDSProofContexts MKTDSListMembers
         MKTDSListRecursion MKTDSListTerms
    structure A = MKTDSArithmetic
    structure E = MKTDSArithmeticEquations
    structure F = MKTDSArithmeticFormulas
    structure M = MKTDSArithmeticNumbers
    structure QR = MKTDSQuantifierRules
    structure R = MKTDSExtensionTruth
    structure RP = MKTDSRulePrograms
    structure S = MKTDSTruthProgramStatements
    structure VL = MKTDSVariableLists
    structure TP = MKTDSTreeProofs
    val (element, set_of, trees, quotation, variable) = (A.element, A.member_set, M.trees, S.quotation, A.variable)
    fun wrong s = raise MKTDS ("list_rules: " ^ s)
    val h0 = M.tree [] zero
  in
    (* ---- names that are not free in a given formula ----
       |- z is not free in u, from the assumptions |- not z = y, for the names y that are free in u.
       [WHY] z may be the name of any variable of a formula, also one that is bound inside u. *)
    val z = V "z9" val vz = Var z
    val sz = assume (set vz)
    (* |- isSet u, for a name or a code. [WHY] not is_set alone: it has no lemma for a symbol with more than four arguments *)
    fun given_set u = if R.is_name_code u then is_set [] u else set_of (R.over [] u)
    val absences = ref [] : (expr * thm) list ref
    fun absent u = case List.find (fn (v, _) => v = u) (!absences) of
        SOME (_, th) => th
      | NONE => let val th = found_absent u in (absences := (u, th) :: !absences; th) end
    and found_absent u =
      let fun use th us hs = impEs (at_with (sz :: List.map given_set (tl us)) us th) hs
      in case u of
          Node ("code_app", _, [a, b]) => use TP.absent_application [vz, a, b] [absent a, absent b]
        | Node ("code_bind", _, [y, a]) => two_cases (eq vz y)
              (fn e => move (fn w => not_free vz (code_bind w a)) e (use TP.absent_own_binder [vz, a] []))
              (fn no => use TP.absent_binder [vz, y, a] [impE (impI (concl no) (absent a)) no])
        | Node ("code_const", _, [y]) => use MKTDSExtensionReflection.absent_constant [vz, y] []
        | Node ("code_var", _, [y]) => #not_free (MKTDSSideConditions.prover [assume (neg (eq vz y)), sz]) vz u
        | Node (f, _, us) => (case (SOME (#2 (F.lemma f)) handle MKTDS _ => NONE) of
              SOME th => use th (vz :: us) (List.map absent us)
            | NONE => let val e = R.definition u in move (not_free vz) (sym e) (absent (definiens e)) end)
        | _ => wrong "absent" end
    val entry_absence = absent (sy "code_has_entry" [])
    fun entry_absent hy = let val (_, no) = VL.listed_parts hy          (* |- y is not free in code_has_entry, for |- y in listed_names *)
      in impE (at_all (allSetI z (impI (neg (eq vz F.n_)) entry_absence)) [set_of hy]) no end
    val names_and_values =       (* y is not free in "s gives h the value h", if y is not free in s and y is not h *)
      let
        val [k, p, s, h] = List.map V ["k", "p", "s", "h"] val [vk, vp, vs, vh] = List.map Var [k, p, s, h]
        val hs = List.map assume [neg (eq vy vh), neg (eq vy F.n_), not_free vy vk, not_free vy vp, not_free vy vs]
        val sets = List.map set_ [vk, vp, vs, vh, vy]
        val names_ = ["code_and", "code_neg", "code_for_term", "pa_pair"] @ A.language
        val u = sy "code_for_term" [vk, F.pa_pair (F.pa_pair vp vs) (F.pa_pair A.pa_zero (variable vh))]
        val (q, _, _) = opened names_ (not_free vy u)
        val raw = case q of Node (_, _, [_, r]) => r | _ => wrong "names_and_values"
      in allSetIs [k, p, s, h, y] (impIs (List.map concl hs) (up_to names_ (not_free vy u) (#not_free (MKTDSSideConditions.prover (hs @ sets)) vy raw))) end
    fun value_absent (hy, hh) ss (differ, no_s) =       (* |- y is not free in value_formula (s, h) *)
      let val q = number_closed hh
          val th = impEs (at_all names_and_values [set_of entry_code, set_of q, ss, set_of hh, set_of hy])
                [differ, #2 (VL.listed_parts hy), entry_absent hy, closed_absent (set_of hy) q, no_s]
      in up_to ["code_value_is"] (not_free (element hy) (value_formula (set_name ss, element hh))) th end

    (* ---- one step of the comparison of two lists ----
       The formulas a, b say what the lists s and s' give to a name h, and g, f what they give to the names after h. n: "h is not y", as an equation of
       numbers. The proofs are for "g --> f", or for "g --> for all y, f". Both rules of a kind have the same inputs, but for the proofs *)
    datatype step = datatype RP.step
    val [va, vb, vf, vg, vn] = List.map (Var o V) ["a", "b", "f", "g", "n"]
    val h_name = assume (mem vy A.names)
    val formulas = List.map (assume o is_tree) [va, vb, vg, vf, vn]
    val rule_inputs = h_name :: formulas
    fun and_ (p, q) = sy "code_and" [p, q]
    val (before_, after_) = (and_ (va, vg), and_ (vb, vf))
    val truth = oimp code_bot code_bot
    val truth_proof = Lam (code_bot, Assumed code_bot)
    val (first, second) = (QR.and_first (va, vg) (Assumed before_), QR.and_second (va, vg) (Assumed before_))
    val by_other = oimp vn (oimp va vb)
    (* goal (y, g, f): what is proved. side (y, s): what it needs of the list s; side_facts: |- the side conditions of the rule for another name *)
    type kind = {goal : expr * expr * expr -> expr, start : thm, same : thm, other : thm, side : expr * expr -> expr list,
                 side_facts : thm * thm -> thm -> thm * thm list -> thm list}
    val plain_kind : kind =
      let val goal = oimp before_ after_
          fun rule premises b rest = RP.proof_rule rule_inputs [] (premises @ [oimp vg vf]) goal (Lam (before_, QR.and_intro (vb, vf) b (App (rest, second))))
      in {goal = fn (_ : expr, g, f) => oimp g f, start = RP.proof_rule [h_name] [] [] (oimp truth truth) (Lam (truth, Assumed truth)),
          same = rule [vb] (Premise 1) (Premise 2), other = rule [vn, by_other] (App (App (Premise 2, Premise 1), first)) (Premise 3),
          side = fn _ => [], side_facts = fn _ => fn _ => fn _ => []} end
    val ts = List.map RP.as_tree rule_inputs
    fun distribution (a, b) = Axiom (distribution_member h_name ts (a, b))
    val general_kind : kind =
      let
        fun every c = A.forall vy c
        val goal = oimp before_ (every after_)
        val joined = oimp vf after_
        (* all_b k: a derivation of "for all y, b" from the premise k that a rule makes first *)
        fun rule side premises make all_b = QR.composed [] rule_inputs side (premises @ [oimp vg (every vf)]) goal
              (fn {made, general, ...} => fn us => fn done =>
          make made us (fn p1 => general h_name p1 (fn p1 =>
          made [] (Lam (vb, Lam (vf, QR.and_intro (vb, vf) (Assumed vb) (Assumed vf)))) (oimp vb joined) (fn p2 => general h_name p2 (fn p2 =>
            let val n = length us
                val joined_ = App (App (distribution (vb, joined), Premise (n + 2)), all_b (Premise (n + 1)))
            in made (us @ [p1, p2]) (Lam (before_, App (App (distribution (vf, after_), joined_), App (Premise n, second)))) goal done end)))))
        val no = assume (not_free vy va)
        val vacuous = Axiom (E.given [set_of (List.nth (rule_inputs, 1))] (vacuous_member h_name (set_ va) no))
      in {goal = fn (y, g, f) => oimp g (A.forall y f),
          start = QR.composed [] [h_name] [] [] (oimp truth (every truth)) (fn {made, general, ...} => fn _ => fn done =>
            made [] truth_proof truth (fn p => general h_name p (fn p => made [p] (Lam (truth, Premise 1)) (oimp truth (every truth)) done))),
          same = rule [] [vb] (fn _ => fn us => fn use => use (hd us)) (fn s => s),
          other = rule [concl no] [vn, by_other] (fn made => fn us => fn use => made us (App (Premise 2, Premise 1)) (oimp va vb) use)
                    (fn s => App (App (distribution (va, vb), s), App (vacuous, first))),
          side = fn (y, s) => [not_free y s], side_facts = fn hs => fn ss => fn (differ, facts) => [value_absent hs ss (differ, hd facts)]} end
  end
end;
