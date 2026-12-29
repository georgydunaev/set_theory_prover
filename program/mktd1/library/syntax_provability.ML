(* Derivable sequents and provability on codes, GitLab #8264 (plan 10, step 3).

   AxiomRule(D,R)           the class R of sequents contains (g,p) for each context g and each p that is an instance of a logical axiom or in D,
   DerivationRules(D,R)     R is closed under AxiomRule, the propositional and the quantifier rules,
   DerivableSequents(D)     the least such class,
   Provable(D,p)            the sequent with the empty context and the conclusion p is in it; Prov_T of the plan.
   [WHY] D holds the codes of the axioms of T without a letter and of its definitions. The definition of Provable is one of them, and it
   cannot contain its own code, so D is a parameter (plan 10, Q5). *)
use "mktd1/library/syntax_axioms.ML";
structure SyntaxProvabilityKit =
struct
local
  open GlobVar ThmWithPrf SeqKit SyntaxCodeKit LeastClassKit SyntaxRelationKit SyntaxDerivationKit SyntaxRuleKit SyntaxQuantifierKit SyntaxAxiomKit
in
  val (vD,vR) = (vari "D",vari "R")
  fun relation name (D,W) = EInject (HP (TpSymbol (name,false,[lo D,lo W])))
  val axiomRule = relation "AxiomRule"
  val derivationRules = relation "DerivationRules"
  val provable = relation "Provable"
  fun derivableSequents D = EInject (HC (CpSymbol ("DerivableSequents",false,[lo D])))
  fun axiomRuleAt D : rule =
    {letters = 2,
     premises = fn [g,p] => [Fact (In g contextCodes),Fact (In p formulaCodes),Fact (Or (axiomSymbol "LogicalAxiom" p) (In p D))] | _ => err "AxiomRule",
     result = fn [g,p] => pr (g,p) | _ => err "AxiomRule"}
end
end;

local
  open GlobVar ThmWithPrf SeqKit SyntaxCodeKit LeastClassKit SyntaxRelationKit SyntaxRuleKit SyntaxQuantifierKit SyntaxAxiomKit SyntaxProvabilityKit
in
  val def_axiom_rule_cert = PedestalDefinitions.new_pred_definition {
    name = "def_axiom_rule", params = [vD,vR], extra_bound = [vg,vp],
    lhs = fn [D,W] => axiomRule (D,W) | _ => err "AxiomRule arity",
    rhs = fn [D,W] => (fn vs => ruleFormula vs W (axiomRuleAt D)) | _ => err "AxiomRule arguments"
  }
  val def_derivation_rules_cert = PedestalDefinitions.new_pred_definition {
    name = "def_derivation_rules", params = [vD,vR], extra_bound = [],
    lhs = fn [D,W] => derivationRules (D,W) | _ => err "DerivationRules arity",
    rhs = fn [D,W] => (fn _ => conjAll [axiomRule (D,W),propositionalRules W,quantifierRules W]) | _ => err "DerivationRules arguments"
  }
  val def_derivable_sequents_cert = PedestalDefinitions.new_class_definition {
    name = "def_derivable_sequents", params = [vD], extra_bound = [vz,vR],
    lhs = fn [D] => derivableSequents D | _ => err "DerivableSequents arity",
    rhs = fn [D] => (fn [z,W] => CKappa (ClassBound z (Fa W (Impl (derivationRules (D,EVar W)) (In (EVar z) (EVar W)))))
                      | _ => err "DerivableSequents binders") | _ => err "DerivableSequents argument"
  }
  val def_provable_cert = PedestalDefinitions.new_pred_definition {
    name = "def_provable", params = [vD,vp], extra_bound = [],
    lhs = fn [D,p] => provable (D,p) | _ => err "Provable arity",
    rhs = fn [D,p] => (fn _ => In (pr (emp,p)) (derivableSequents D)) | _ => err "Provable arguments"
  }
end;

(* Proofs that a class is closed under the nine rules (rulesI), and uses of this; step 4.9 has one such proof more. *)
structure SyntaxRuleProofKit =
struct
local
  open GlobVar ThmWithPrf SeqKit DunaevPairRules CardinalKit SyntaxCodeKit LeastClassKit SyntaxRelationKit SyntaxDerivationKit SyntaxRuleKit SyntaxQuantifierKit
       SyntaxAxiomKit SyntaxProvabilityKit
in
  fun subject m = #1 (dest_in (concl m))
  fun byLaw th ts facts = use (allE th ts) (joinAnd facts)
  (* a rule with the definition of its symbol: its letters, the rule, and symbol(W) <-> the rule holds of W *)
  type named = {letters : Variable list, rule : rule, iff : Class.Expression -> Thm}
  fun plain cert (_,names,rule) : named = {letters = names, rule = rule, iff = fn W => unf cert [W]}
  fun axiomNamed D : named = {letters = [vg,vp], rule = axiomRuleAt D, iff = fn W => unf def_axiom_rule_cert [D,W]}
  val propositional = [plain def_assumption_rule_cert assumptionRule,plain def_inclusion_rule_cert inclusionRule,
                       plain def_detachment_rule_cert detachmentRule,plain def_discharge_rule_cert dischargeRule]
  val quantifier = [plain def_instance_rule_cert instanceRule,plain def_generalization_rule_cert generalizationRule,
                    plain def_witness_rule_cert witnessRule,plain def_choice_of_name_rule_cert choiceOfNameRule]
  (* h : DerivationRules(D,W) ==> the nine named rules at W, in the order axiom, propositional, quantifier *)
  fun rulesOf D W h =
    let val [a,p,q] = splitAnd 3 (fwd (unf def_derivation_rules_cert [D,W]) h) handle Bind => err "rulesOf"
    in a :: splitAnd 4 (fwd (unf def_propositional_rules_cert [W]) p) @ splitAnd 4 (fwd (unf def_quantifier_rules_cert [W]) q) end
  fun assemble D W (a :: rest) =
        let val (ps,qs) = (List.take (rest,4),List.drop (rest,4))
        in bwd (unf def_derivation_rules_cert [D,W])
             (joinAnd [a,bwd (unf def_propositional_rules_cert [W]) (joinAnd ps),bwd (unf def_quantifier_rules_cert [W]) (joinAnd qs)]) end
    | assemble _ _ [] = err "assemble"
  fun nine D = axiomNamed D :: propositional @ quantifier
  (* symbol(W), from: for all letters and premises, the result is in W *)
  fun ruleI gl W ({letters,rule = {premises,...},iff,...} : named) prove =
    let
      val ws = map (fn _ => DefGen.fresh_var ()) letters
      val ts = map EVar ws
      val ps = premises ts
      val body = suppose gl (conjAll (map (premiseAt W) ps)) (fn h => prove ts (splitAnd (length ps) h))
      val closed = List.foldr (fn (w,t) => allI w t) body ws
    in bwd (iff W) (List.foldr (fn (v,t) => allI v t) (allE closed (map EVar letters)) letters) end
  fun ruleE ({iff,...} : named) W th ts facts = let val h = joinAnd facts in use (at (allE (fwd (iff W) th) ts) h) h end
  (* DerivationRules(D,W), from a proof for each rule: prove i ts facts *)
  fun rulesI gl D W prove =
    assemble D W (map (fn (i,named) => ruleI gl W named (prove i)) (ListPair.zip (List.tabulate (9,fn i => i),nine D)))
  fun elemIff D = elem def_derivable_sequents_cert [D]
  fun leaveTo D W m c = leave (elemIff D) W m c
  (* a sequent <g,p> with sorted parts is a set *)
  fun implicationSet pF qF = in_set (byLaw thm_implication_code_is_formula [subject pF,subject qF] [pF,qF])
  (* x a name and p a formula code, from TermInstance(x,s,p,q); FreshInstance gives TermInstance *)
  fun instanceParts x s p q th = splitAnd 5 (fwd (unf def_term_instance_cert [x,s,p,q]) th)
  fun freshParts x y p q th =
    instanceParts x (variableCode y) p q (List.nth (splitAnd 3 (fwd (unf def_fresh_instance_cert [x,y,p,q]) th),1))
  (* the result of each rule is a set *)
  fun resultSet i ts facts =
    let
      fun f k = List.nth (facts,k)
      fun t k = List.nth (ts,k)
      fun s k = in_set (f k)
      fun quantified law parts = in_set (byLaw law [subject (List.nth (parts,0)),subject (List.nth (parts,2))] [List.nth (parts,0),List.nth (parts,2)])
    in case i of
         0 => pairIsSet (s 0) (s 1)                                                  (* axiom: g, p *)
       | 1 => pairIsSet (s 0) (s 1)                                                  (* assumption: g, p *)
       | 2 => pairIsSet (s 1) (s 2)                                                  (* inclusion: h, p *)
       | 3 => pairIsSet (s 0) (s 2)                                                  (* detachment: g, q *)
       | 4 => pairIsSet (s 0) (implicationSet (f 1) (f 2))                           (* discharge *)
       | 5 => pairIsSet (s 0) (in_set (List.nth (instanceParts (t 1) (t 2) (t 3) (t 4) (f 1),3)))
       | 6 => pairIsSet (s 0) (quantified thm_universal_code_is_formula (freshParts (t 1) (t 2) (t 3) (t 4) (f 1)))
       | 7 => pairIsSet (s 0) (quantified thm_existential_code_is_formula (instanceParts (t 1) (t 2) (t 3) (t 4) (f 1)))
       | _ => pairIsSet (s 0) (s 1)                                                  (* choice of a name: g, r *)
    end
end
end;

local
  open GlobVar ThmWithPrf SeqKit DunaevPairRules CardinalKit SyntaxCodeKit LeastClassKit SyntaxRelationKit SyntaxDerivationKit SyntaxRuleKit SyntaxQuantifierKit
       SyntaxAxiomKit SyntaxProvabilityKit SyntaxRuleProofKit
in
  val thm_derivable_sequents_closed = law1 "thm_derivable_sequents_closed" vD (fn D =>
    let val least = derivableSequents D in
      rulesI [] D least (fn i => fn ts => fn facts =>
        let
          val named as {rule = {premises,result,...},...} = List.nth (nine D,i)
          val gl = gl_of (hd facts)
          val w = DefGen.fresh_var ()
          val W = EVar w
          val inside = suppose gl (derivationRules (D,W)) (fn c =>
            ruleE named W (List.nth (rulesOf D W c,i)) ts
              (ListPair.map (fn (p,f) => carry W (fn m => leaveTo D W m c) p (at f c)) (premises ts,facts)))
        in bwd (elemIff D (result ts)) (andI (resultSet i ts facts) (allI vR (allE (allI w inside) [EVar vR]))) end) end)

  val thm_derivable_sequents_induction = law2 "thm_derivable_sequents_induction" (vD,vR) (fn D => fn W =>
    suppose [] (derivationRules (D,W)) (leastInduction (elemIff D) (derivableSequents D) W))

  (* more axioms and definitions derive more *)
  val thm_derivable_sequents_monotone = law2 "thm_derivable_sequents_monotone" (vD,vari "E") (fn D => fn E =>
    suppose [] (Sub D E) (fn sub =>
      let
        val W = derivableSequents E
        val c = at (allE thm_derivable_sequents_closed [E]) sub
        val closed = rulesI (gl_of sub) D W (fn i => fn ts => fn facts =>
          let
            val rule = at (List.nth (rulesOf E W c,i)) (hd facts)
            val facts = if i <> 0 then facts else
              let val last = List.nth (facts,2) val (a,b) = dest_or (concl last) val g = gl_of last val p = List.nth (ts,1)
              in [hd facts,List.nth (facts,1),
                  orE last (orI1 (In p E) (hyp (a :: g) a)) (orI2 a (into (at sub (hyp (b :: g) b)) (hyp (b :: g) b)))] end
          in ruleE (List.nth (nine E,i)) W rule ts facts end)
      in use (allE thm_derivable_sequents_induction [D,W]) closed end))

  fun provableIff (D,p) = unf def_provable_cert [D,p]
  val emptyContext = List.nth (splitAnd 2 (fwd (unf def_context_closed_cert [contextCodes]) thm_context_codes_closed),0)

  (* a logical axiom is provable, and so is a member of D *)
  val thm_provable_axiom = law2 "thm_provable_axiom" (vD,vp) (fn D => fn p =>
    suppose [] (And (In p formulaCodes) (Or (axiomSymbol "LogicalAxiom" p) (In p D))) (fn a =>
      let val rule = hd (rulesOf D (derivableSequents D) (allE thm_derivable_sequents_closed [D]))
      in bwd (provableIff (D,p)) (ruleE (axiomNamed D) (derivableSequents D) (at rule a) [emp,p] [at emptyContext a,andE1 a,andE2 a]) end))

  (* D2: from p --> q and p to q *)
  val thm_provable_detachment = law3 "thm_provable_detachment" (vD,vp,vq) (fn D => fn p => fn q =>
    suppose [] (conjAll [In p formulaCodes,In q formulaCodes,provable (D,implicationCode (p,q)),provable (D,p)]) (fn a =>
      case splitAnd 4 a of
        [pF,qF,first,second] =>
          let val rule = List.nth (rulesOf D (derivableSequents D) (allE thm_derivable_sequents_closed [D]),3)
          in bwd (provableIff (D,q))
               (ruleE (List.nth (nine D,3)) (derivableSequents D) (at rule a) [emp,p,q]
                  [at emptyContext a,pF,qF,fwd (provableIff (D,implicationCode (p,q))) first,fwd (provableIff (D,p)) second]) end
      | _ => err "thm_provable_detachment"))
end;

(* [WHY] As in syntax_codes.ML: Provable is a formula of T, so these facts must hold in T. *)
val _ = List.app (ignore o ThmWithPrf.InT)
  [thm_derivable_sequents_closed,thm_derivable_sequents_induction,thm_derivable_sequents_monotone,thm_provable_axiom,thm_provable_detachment];

fun axiom_rule_def_entry_fm () = PedestalDefinitions.def_formula def_axiom_rule_cert;
fun derivation_rules_def_entry_fm () = PedestalDefinitions.def_formula def_derivation_rules_cert;
fun derivable_sequents_def_entry_fm () = PedestalDefinitions.def_formula def_derivable_sequents_cert;
fun provable_def_entry_fm () = PedestalDefinitions.def_formula def_provable_cert;
