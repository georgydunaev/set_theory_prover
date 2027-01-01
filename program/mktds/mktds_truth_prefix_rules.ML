(* program/mktds/mktds_truth_prefix_rules.ML: programs for rules of PA about quantifiers and equations that say what a variable is. Untrusted: every
   theorem is a
   value of MKTDSPedestal.thm. Choices: mktds_truth_prefix_facts.ML.dev.md.

   All formulas are inputs. n_ is the variable of the truth formulas, y the name of a move, v and k the parameters for the parts of a move. *)
use "mktds/mktds_quantifier_rules.ML";
use "mktds/mktds_program_instances.ML";
structure MKTDSTruthPrefixRules =
struct
  local
    open MKTDSLanguage MKTDSPedestal MKTDSDeduction MKTDSProver MKTDSProofCodes MKTDSSteps MKTDSProgramSteps
    structure A = MKTDSArithmetic
    structure F = MKTDSArithmeticFormulas
    structure K = MKTDSArithmeticBounds
    structure M = MKTDSArithmeticNumbers
    structure PC = MKTDSProofContexts
    structure PI = MKTDSProgramInstances
    structure Q = MKTDSQuantifierRules
    structure RP = MKTDSRulePrograms
    structure S = MKTDSTruthProgramStatements
    structure V' = MKTDSMetalemmaVerifier
    val (element, member_set, trees, forall) = (A.element, A.member_set, M.trees, A.forall)
    val exists = MKTDSExtensionTruth.exists
    fun and_ (c, d) = sy "code_and" [c, d]
    val iff_ = Q.iff_
    datatype step = datatype RP.step
    fun wrong s = raise MKTDS ("prefix rules: " ^ s)
  in
    (* ---- derivations with generalisation ----
       Given i: the premise i (from 1). Gen (|- y in names, d): "for all y" before the formula of d. By (c, s, ds): the formula c, by the derivation s, whose
       Premise i is the formula of the i-th of ds. *)
    datatype derivation = Given of int | Gen of thm * derivation | By of expr * step * derivation list
    (* [WHY] Each step has its own program, which the whole program knows only by a variable: written out, a program with all steps is so large that each
       rule about it is slow. *)
    datatype made = Known_ of int | General of thm * made | Made of thm list * thm list * (thm * thm) * made list
    fun occurs t u = t = u orelse (case u of Node (_, _, us) => List.exists (occurs t) us | _ => false)
    fun formulas_in s = case s of
        Lam (a, s) => a :: formulas_in s | App (s, t) => formulas_in s @ formulas_in t | Assumed a => [a] | Classical a => [a]
      | Axiom h => [element h] | _ => []
    fun rule hs side premises c d = members (Q.generalised, fn general_rule =>
      let
        fun formula_of d = case d of Given i => List.nth (premises, i - 1) | Gen (hy, d) => A.forall (element hy) (formula_of d) | By (c, _, _) => c
        fun with_programs d use = case d of
            Given i => use (Known_ i)
          | Gen (hy, d) => with_programs d (fn m => use (General (hy, m)))
          | By (c, s, ds) =>
              let val ps = List.map formula_of ds
                  fun is_used u = List.exists (occurs u) (c :: ps @ formulas_in s)          (* the program of a step gets only the inputs that it needs *)
                  val hs' = List.filter (is_used o element) hs
                  val side' = List.filter (fn p => List.all (fn h => not (occurs (element h) p) orelse is_used (element h)) hs) side
              in members (RP.proof_rule hs' side' ps c s, fn program_ => all_programs ds (fn ms => use (Made (hs', List.map assume side', program_, ms)))) end
        and all_programs [] use = use [] | all_programs (d :: ds) use = with_programs d (fn m => all_programs ds (fn ms => use (m :: ms)))
        val facts = RP.proof_facts_of premises
        val all_hs = hs @ RP.proof_inputs premises
        val ts = List.map RP.as_tree all_hs
      in with_programs d (fn m => RP.exists_program all_hs (side @ facts) (RP.input_of all_hs) (RP.gives_proof c) (fn (hi, rs) => fn done =>
           let
             val us = ListPair.zip (List.drop (rs, length hs), List.map assume facts)
             fun go m use = case m of
                 Known_ i => use (List.nth (us, i - 1))
               | General (hy, m) => go m (fn (r, th) =>
                   let val a = #2 (RP.proof_facts th)
                   in RP.use_rule hi general_rule [run_for hi rs [] (element hy), run_for hi rs [] a, r] [hy, M.tree ts a, #result r] [th] use end)
               | Made (hs, sides, program_, ms) => all_of ms (fn ps => RP.use_rule hi program_ (List.map (run_for hi rs [] o element) hs @ List.map #1 ps)
                   (hs @ List.map (#result o #1) ps) (sides @ List.map #2 ps) use)
             and all_of [] use = use [] | all_of (m :: ms) use = go m (fn p => all_of ms (fn ps => use (p :: ps)))
           in go m done end)) end)

    (* ---- the axioms, for formulas made of the inputs ----
       An axiom needs |- its formulas are codes, or trees; facts: |- u in codes and |- the name x is not free in u, for the variables u *)
    type known = {trees : thm list, codes : thm list, absent : thm list}
    fun absent_ ({trees, absent, ...} : known) x u =
      let val sets = List.map member_set trees val th = PI.absent_from (absent @ sets, []) x u
      in MKTDSArithmeticEquations.given (List.filter (fn s => List.exists (fn h => h = concl s) (hyps th)) sets) th end
    fun distribution ({trees, ...} : known) hy (a, b) = Axiom (PC.distribution_member hy trees (a, b))
    fun vacuous (k as {trees, ...} : known) hy c = Axiom (PC.vacuous_member hy (is_set (List.map member_set trees) c) (absent_ k (element hy) c))
    fun itself ({codes, trees, ...} : known) hy c =        (* (for all y, c) --> c *)
      let val y = element hy
          val same = allInE (at_with [member_set hy] [y] K.substitution_of_itself) (MKTDSArithmeticSearch.code codes c)
      in Axiom (A.instantiation_member hy (A.variable_term hy) same) end
    (* from d: g --> a, where y is not free in g: g --> for all y, a *)
    fun into_all k hy (g, a) d =
      let val y = element hy
      in By (oimp g (forall y a), Lam (g, App (App (distribution k hy (g, a), Premise 1), App (vacuous k hy g, Assumed g))), [Gen (hy, d)]) end
    (* from d: e --> p, and s: "for some y, e", written as "not for all y, not e", where y is not free in p: p *)
    fun out_of_some k hy (e, p) some d =
      let val y = element hy val (no_e, no_p) = (oneg e, oneg p)
          val turned = By (oimp no_p no_e, Lam (no_p, Lam (e, App (Assumed no_p, App (Premise 1, Assumed e)))), [d])
      in By (p, App (Classical p, Lam (no_p, App (Premise 1, App (Premise 2, Assumed no_p)))), [some, into_all k hy (no_p, no_e) turned]) end
    fun some_ y e = oneg (forall y (oneg e))

    (* ---- the inputs ---- *)
    fun codes_of names_ = List.map (fn s => assume (mem (Var (V s)) V'.codes)) names_
    val codes_are_trees = let val h = assume (mem vx V'.codes) in allInI x V'.codes (M.code_tree h) end
    val () = RP.add_class codes_are_trees
    val hy = assume (mem vy A.names)
    val y_ = element hy
    fun known_of hs side : known = {trees = List.map RP.as_tree hs, codes = List.filter (fn h => case concl h of Node (_, _, [_, t]) => t = V'.codes orelse
       t = A.names | _ => false) hs,
          absent = List.map assume side}

    (* ---- quantifiers on both sides of an implication ----
       (y, (h, (a, (b, u)))), u: h --> (a --> b), where y is not free in h: h --> ((for all y, a) --> for all y, b), and the same for "for some" *)
    val [h, a, b] = List.map (Var o V) ["h", "a", "b"]
    val step_inputs = hy :: codes_of ["h", "a", "b"]
    val step_side = [not_free y_ h]
    val step_known = known_of step_inputs step_side
    fun all_in_both (a, b) d =
      By (oimp h (oimp (forall y_ a) (forall y_ b)), Lam (h, App (distribution step_known hy (a, b), App (Premise 1, Assumed h))), [into_all step_known hy
         (h, oimp a b) d])
    val all_step = rule step_inputs step_side [oimp h (oimp a b)] (oimp h (oimp (forall y_ a) (forall y_ b))) (all_in_both (a, b) (Given 1))
    fun turned_ (a, b) h s = Lam (h, Lam (oneg b, Lam (a, App (Assumed (oneg b), App (App (s, Assumed h), Assumed a)))))      (* h --> (not b --> not a) *)
    val some_step =
      let val (p, q) = (forall y_ (oneg a), forall y_ (oneg b))
          val d = all_in_both (oneg b, oneg a) (By (oimp h (oimp (oneg b) (oneg a)), turned_ (a, b) h (Premise 1), [Given 1]))
      in rule step_inputs step_side [oimp h (oimp a b)] (oimp h (oimp (exists y_ a) (exists y_ b))) (By (oimp h (oimp (exists y_ a) (exists y_ b)),
           Lam (h, Lam (exists y_ a, Lam (q, App (Assumed (exists y_ a), App (App (Premise 1, Assumed h), Assumed q))))), [d])) end
  end
end;
