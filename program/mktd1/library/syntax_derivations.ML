(* Derivations on codes, GitLab #8264 (plan 10, step 3).

   ContextMemberPairs       the pairs <p,g> with the formula code p in the list g,
   ContextInclusion(g,h)    every formula code in the list g is in the list h.
   [WHY] Contexts are lists, and the structural rules of the pedestal may add, repeat and reorder their formulas. One rule of
   Prf_T by ContextInclusion covers them all, so no rule speaks of the place of a formula in its context. *)
structure SyntaxDerivationKit =
struct
local
  open GlobVar ThmWithPrf SeqKit SyntaxCodeKit LeastClassKit SyntaxRelationKit
in
  val contextMemberPairs = classConstant "ContextMemberPairs"
  fun contextMemberClosed W = EInject (HP (TpSymbol ("ContextMemberClosed",false,[lo W])))
  fun contextInclusion (g,h) = EInject (HP (TpSymbol ("ContextInclusion",false,[lo g,lo h])))
  fun inContext p g = In (pr (p,g)) contextMemberPairs
  val contextMemberRules : rule list =
    [{letters = 2,
      premises = fn ts => [Fact (In (hd ts) formulaCodes),Fact (In (List.nth (ts,1)) contextCodes)],
      result = fn ts => pr (hd ts,pr (hd ts,List.nth (ts,1)))},
     {letters = 3,
      premises = fn ts => [Fact (In (hd ts) formulaCodes),Fact (In (List.nth (ts,1)) formulaCodes),
                           Fact (In (List.nth (ts,2)) contextCodes),Member (pr (hd ts,List.nth (ts,2)))],
      result = fn ts => pr (hd ts,pr (List.nth (ts,1),List.nth (ts,2)))}]
end
end;

local
  open GlobVar ThmWithPrf SeqKit CardinalKit SyntaxCodeKit LeastClassKit SyntaxRelationKit SyntaxDerivationKit
  val vR = vari "R" and vz = vari "z" and vp = vari "p" and vg = vari "g" and vh = vari "h"
in
  val def_context_member_closed_cert = PedestalDefinitions.new_pred_definition {
    name = "def_context_member_closed", params = [vR], extra_bound = List.take (letterNames,3),
    lhs = fn [W] => contextMemberClosed W | _ => err "ContextMemberClosed arity",
    rhs = fn [W] => (fn names => closedFormula names contextMemberRules W) | _ => err "ContextMemberClosed argument"
  }
  val def_context_member_pairs_cert = PedestalDefinitions.new_class_definition {
    name = "def_context_member_pairs", params = [], extra_bound = [vz,vR],
    lhs = fn [] => contextMemberPairs | _ => err "ContextMemberPairs arity",
    rhs = fn [] => (fn [z,W] => CKappa (ClassBound z (Fa W (Impl (contextMemberClosed (EVar W)) (In (EVar z) (EVar W)))))
                     | _ => err "ContextMemberPairs binders") | _ => err "ContextMemberPairs argument"
  }
  val def_context_inclusion_cert = PedestalDefinitions.new_pred_definition {
    name = "def_context_inclusion", params = [vg,vh], extra_bound = [vp],
    lhs = fn [g,h] => contextInclusion (g,h) | _ => err "ContextInclusion arity",
    rhs = fn [g,h] => (fn [p] => Fa p (Impl (And (In (EVar p) formulaCodes) (inContext (EVar p) g)) (inContext (EVar p) h))
                        | _ => err "ContextInclusion binder") | _ => err "ContextInclusion arguments"
  }
end;

local
  open GlobVar ThmWithPrf SeqKit CardinalKit SyntaxCodeKit LeastClassKit SyntaxRelationKit SyntaxDerivationKit
  val vR = vari "R" and vg = vari "g" and vh = vari "h" and vk = vari "k" and vq = vari "q" and vp = vari "p"
  val pairSet = EqSubst.freshen thm_dunaev_pair_set
  fun pairOf sa sb = use (allE pairSet [valOf (setPart (concl sa)),valOf (setPart (concl sb))]) (both sa sb)
  val closure = conjunction contextMemberRules (fn W => unf def_context_member_closed_cert [W])
  val elemIff = elem def_context_member_pairs_cert []
  fun inclusion (g,h) = unf def_context_inclusion_cert [g,h]
  (* the inclusion from: for each p, from "p is a formula code in g", p is in h *)
  fun inclusionI gl (g,h) prove =
    let val v = DefGen.fresh_var () val p = EVar v
        val body = suppose gl (And (In p formulaCodes) (inContext p g)) prove
        val (x,_) = dest_fora (rhsOf (inclusion (g,h)))
    in bwd (inclusion (g,h)) (allI x (allE (allI v body) [EVar x])) end
  (* m : p a formula code in g ==> p in h *)
  fun included i m =
    let val p = #1 (dest_in (concl (andE1 m))) in use (allE (at i m) [p]) m end
in
  val thm_context_member_pairs_closed = DefGen.verify "thm_context_member_pairs_closed"
    (leastClosed (List.take (letterNames,3)) contextMemberRules (contextMemberClosed,closure,elemIff,contextMemberPairs,vR)
      (fn i => fn _ => fn facts =>
        let fun s k = in_set (List.nth (facts,k))
        in if i = 0 then pairOf (s 0) (pairOf (s 0) (s 1)) else pairOf (s 0) (pairOf (s 1) (s 2)) end))

  val thm_context_member_pairs_induction = law1 "thm_context_member_pairs_induction" vR (fn W =>
    suppose [] (contextMemberClosed W) (leastInduction elemIff contextMemberPairs W))

  val thm_context_inclusion_reflexive = law1 "thm_context_inclusion_reflexive" vg (fn g =>
    inclusionI [] (g,g) andE2)

  val thm_context_inclusion_transitive = law3 "thm_context_inclusion_transitive" (vg,vh,vk) (fn g => fn h => fn k =>
    suppose [] (And (contextInclusion (g,h)) (contextInclusion (h,k))) (fn a =>
      inclusionI (gl_of a) (g,k) (fn m =>
        included (fwd (inclusion (h,k)) (andE2 a)) (andI (andE1 m) (included (fwd (inclusion (g,h)) (andE1 a)) m)))))

  (* adding a formula in front *)
  val thm_context_inclusion_cons = law2 "thm_context_inclusion_cons" (vq,vg) (fn q => fn g =>
    suppose [] (And (In q formulaCodes) (In g contextCodes)) (fn a =>
      inclusionI (gl_of a) (g,pr (q,g)) (fn m =>
        apply closure thm_context_member_pairs_closed contextMemberPairs 1
          [#1 (dest_in (concl (andE1 m))),q,g] [andE1 m,at (andE1 a) m,at (andE2 a) m,andE2 m])))

  (* a member of the longer list q, g is q or a member of g; the empty list has no member.
     [WHY] Both by one induction: the pairs <p,g> with a list g that is not empty, and with p in one of its two places. *)
  local
    val injective = EqSubst.freshen thm_dunaev_opair_injective
    fun placed (z,p,q,g) = And (Eq z (pr (p,pr (q,g)))) (Or (Eq p q) (inContext p g))
    fun someList (z,p,q) = Ex vg (placed (z,p,q,EVar vg))
    fun someFirst (z,p) = Ex vq (someList (z,p,EVar vq))
    fun somePlace z = Ex vp (someFirst (z,EVar vp))
    val W = let val v = DefGen.fresh_var () in CKappa (ClassBound v (And (In (EVar v) contextMemberPairs) (somePlace (EVar v)))) end
    fun inside m = andE2 (fwd (kappa_iff W (#1 (dest_in (concl m)))) m)
    val closed = closedI (List.take (letterNames,3)) contextMemberRules closure [] W (fn i => fn ts => fn facts =>
      let
        val m = apply closure thm_context_member_pairs_closed contextMemberPairs i ts
          (if i = 0 then facts else List.take (facts,3) @ [andE1 (inside (List.nth (facts,3)))])
        val (z,gl,p) = (#1 (dest_in (concl m)),gl_of m,hd ts)
        val (q,g) = if i = 0 then (p,List.nth (ts,1)) else (List.nth (ts,1),List.nth (ts,2))
        val place = if i = 0 then orI1 (inContext p g) (eqRefl gl p) else orI2 (Eq p q) (andE1 (inside (List.nth (facts,3))))
        val some = exI (somePlace z) p (exI (someFirst (z,p)) q (exI (someList (z,p,q)) g (andI (eqRefl gl z) place)))
      in bwd (kappa_iff W z) (andI (in_set m) (andI m some)) end)
    val sub = use (freshAll thm_context_member_pairs_induction [W]) closed
    (* m : z in ContextMemberPairs;  k ts h, with h : z = <p,<q,g>> and (p = q or p in g), for ts = [p,q,g] *)
    fun byPlace m k =
      choose (andE2 (inside (into sub m))) (fn p => fn a => choose a (fn q => fn b => choose b (fn g => fn h => k [p,q,g] h)))
  in
    val lem_context_member_cases = law3 "lem_context_member_cases" (vp,vq,vg) (fn p => fn q => fn g =>
      suppose [] (inContext p (pr (q,g))) (fn m => byPlace m (fn ts => fn h =>
        let
          val [p',q',g'] = ts
          val outer = use (allE injective [p,pr (q,g),p',pr (q',g')]) (andE1 h)
          val inner = use (allE injective [q,g,q',g']) (andE2 outer)
          val (first,later) = dest_or (concl (andE2 h))
          fun under f k = k (hyp (f :: gl_of h) f)
        in orE (andE2 h)
             (under first (fn e => orI1 (inContext p g) (eqTrans (at (andE1 outer) e) (eqTrans e (eqSym (at (andE1 inner) e))))))
             (under later (fn n => orI2 (Eq p q)
               (rw (eqSym (at (andE2 inner) n)) (inContext p g) (rw (eqSym (at (andE1 outer) n)) (inContext p g') n)))) end)))
    val lem_empty_context_no_member = law1 "lem_empty_context_no_member" vp (fn p =>
      negI (byPlace (Ident Fau (inContext p emp)) (fn ts => fn h =>
        let
          val [p',q',g'] = ts
          val e = andE2 (use (allE injective [p,emp,p',pr (q',g')]) (andE1 h))
        in negE (at (freshAll lem_dunaev_pair_not_empty [q',g']) e) (eqSym e) end)))
  end
end;

(* [WHY] As in syntax_codes.ML: Prov_T is to be a formula of T, so these facts must hold in T. *)
val _ = List.app (ignore o ThmWithPrf.InT)
  [thm_context_member_pairs_closed,thm_context_member_pairs_induction,thm_context_inclusion_reflexive,
   thm_context_inclusion_transitive,thm_context_inclusion_cons];

(* ---- the rules for sequents ----
   ImplicationCode(p,q)     the code of the implication from p to q,
   AssumptionRule(R), InclusionRule(R), DetachmentRule(R), DischargeRule(R)
                            R, a class of codes <context, formula> of sequents, is closed under one rule,
   PropositionalRules(R)    under these four.
   [WHY] The pedestal has a rule for each connective. With the axioms A1 to A13 and IffFwd, IffBwd, IffIntro these four give the same sequents,
   and every rule less is one case less in each induction on derivable sequents (step 4).
   [WHY] One definition for each rule: one conjunction of all rules would exceed the limit of a statement (#8536). *)
structure SyntaxRuleKit =
struct
local
  open GlobVar ThmWithPrf SeqKit SyntaxCodeKit LeastClassKit SyntaxRelationKit SyntaxDerivationKit
  fun isFormula t = Fact (In t formulaCodes)
  fun isContext t = Fact (In t contextCodes)
  fun three f [g,p,q] = f (g,p,q) | three _ _ = err "a rule with three letters"
in
  fun implicationCode (p,q) = EInject (HC (CpSymbol ("ImplicationCode",false,[lo p,lo q])))
  val implicationShape = Pair (Tag (tagOf "impl"),Pair (Part 0,Part 1))
  fun ruleSymbol name W = EInject (HP (TpSymbol (name,false,[lo W])))
  val propositionalRules = ruleSymbol "PropositionalRules"
  val (vg,vh,vp,vq) = (vari "g",vari "h",vari "p",vari "q")
  (* the symbol of a rule, its letters and the rule *)
  val assumptionRule = ("AssumptionRule",[vg,vp],
    {letters = 2,
     premises = fn [g,p] => [isContext g,isFormula p,Fact (inContext p g)] | _ => err "AssumptionRule",
     result = fn [g,p] => pr (g,p) | _ => err "AssumptionRule"} : rule)
  val inclusionRule = ("InclusionRule",[vg,vh,vp],
    {letters = 3,
     premises = three (fn (g,h,p) => [isContext g,isContext h,isFormula p,Fact (contextInclusion (g,h)),Member (pr (g,p))]),
     result = three (fn (_,h,p) => pr (h,p))} : rule)
  val detachmentRule = ("DetachmentRule",[vg,vp,vq],
    {letters = 3,
     premises = three (fn (g,p,q) => [isContext g,isFormula p,isFormula q,Member (pr (g,implicationCode (p,q))),Member (pr (g,p))]),
     result = three (fn (g,_,q) => pr (g,q))} : rule)
  val dischargeRule = ("DischargeRule",[vg,vp,vq],
    {letters = 3,
     premises = three (fn (g,p,q) => [isContext g,isFormula p,isFormula q,Member (pr (pr (p,g),q))]),
     result = three (fn (g,p,q) => pr (g,implicationCode (p,q)))} : rule)
  fun defineRule name (symbol,names,rule) = PedestalDefinitions.new_pred_definition {
    name = name, params = [vari "R"], extra_bound = names,
    lhs = fn [W] => ruleSymbol symbol W | _ => err (symbol ^ " arity"),
    rhs = fn [W] => (fn vs => ruleFormula vs W rule) | _ => err (symbol ^ " argument")
  }
end
end;

local
  open GlobVar ThmWithPrf SeqKit SyntaxCodeKit LeastClassKit SyntaxRuleKit
in
  val def_implication_code_cert = PedestalDefinitions.new_class_definition {
    name = "def_implication_code", params = [vp,vq], extra_bound = [],
    lhs = fn [p,q] => implicationCode (p,q) | _ => err "ImplicationCode arity",
    rhs = fn [p,q] => (fn _ => fill [p,q] implicationShape) | _ => err "ImplicationCode arguments"
  }
  val def_assumption_rule_cert = defineRule "def_assumption_rule" assumptionRule
  val def_inclusion_rule_cert = defineRule "def_inclusion_rule" inclusionRule
  val def_detachment_rule_cert = defineRule "def_detachment_rule" detachmentRule
  val def_discharge_rule_cert = defineRule "def_discharge_rule" dischargeRule
  val def_propositional_rules_cert = PedestalDefinitions.new_pred_definition {
    name = "def_propositional_rules", params = [vari "R"], extra_bound = [],
    lhs = fn [W] => propositionalRules W | _ => err "PropositionalRules arity",
    rhs = fn [W] => (fn _ => conjAll (map (fn (symbol,_,_) => ruleSymbol symbol W) [assumptionRule,inclusionRule,detachmentRule,dischargeRule]))
      | _ => err "PropositionalRules argument"
  }
end;

local
  open GlobVar ThmWithPrf SeqKit CardinalKit SyntaxCodeKit LeastClassKit SyntaxRelationKit SyntaxDerivationKit SyntaxRuleKit
  val vR = vari "R"
  val ruleCerts = [def_assumption_rule_cert,def_inclusion_rule_cert,def_detachment_rule_cert,def_discharge_rule_cert]
  (* h : PropositionalRules(W), the facts are the premises of the rule k at ts ==> the result is in W *)
  fun step k h W ts facts =
    let val named = List.nth (splitAnd 4 (fwd (unf def_propositional_rules_cert [W]) h),k)
        val premises = joinAnd facts
    in use (at (allE (fwd (unf (List.nth (ruleCerts,k)) [W]) named) ts) premises) premises end
  val (assume,include',detach,discharge) = (step 0,step 1,step 2,step 3)
  (* p a formula code, g a context code *)
  fun longer pF gC =
    apply (conjunction contextRules (fn W => unf def_context_closed_cert [W])) thm_context_codes_closed contextCodes 1
      [#1 (dest_in (concl pF)),#1 (dest_in (concl gC))] [pF,gC]
  fun first pF gC =
    apply (conjunction contextMemberRules (fn W => unf def_context_member_closed_cert [W])) thm_context_member_pairs_closed contextMemberPairs 0
      [#1 (dest_in (concl pF)),#1 (dest_in (concl gC))] [pF,gC]
  (* the hypotheses "W is closed under the rules, g is a context code, p and q are formula codes" and one more *)
  fun assumed (W,g,p,q) last = And (propositionalRules W) (And (In g contextCodes) (And (In p formulaCodes) (And (In q formulaCodes) last)))
  fun assumptions a =
    case splitAnd 5 a of [h,gC,pF,qF,last] => (h,gC,pF,qF,last) | _ => err "assumptions"
  fun law4 name (v,w,x,y) prove = law name [v,w,x,y] (fn [a,b,c,d] => prove (a,b,c,d) | _ => err "law4")
in
  val thm_implication_code_is_formula = law2 "thm_implication_code_is_formula" (vp,vq) (fn p => fn q =>
    suppose [] (And (In p formulaCodes) (In q formulaCodes)) (fn a =>
      let
        fun at' (_,[]) = err "no formation step for the implication"
          | at' (i,(st : SyntaxCodeKit.step) :: rest) = if #shape st = implicationShape then i else at' (i + 1,rest)
        val th = List.nth (SyntaxClosureKit.syntaxStepsOf (termCodes,formulaCodes,argumentCodes) thm_syntax_codes_closed,at' (0,syntaxSteps))
      in rw (eqSym (unf def_implication_code_cert [p,q])) (In (implicationCode (p,q)) formulaCodes) (use (allE th [p,q]) a) end))

  (* Ident: p, g |- p *)
  val thm_derivable_identity = law3 "thm_derivable_identity" (vR,vg,vp) (fn W => fn g => fn p =>
    suppose [] (And (propositionalRules W) (And (In g contextCodes) (In p formulaCodes))) (fn a =>
      let val gC = andE1 (andE2 a) and pF = andE2 (andE2 a)
      in assume (andE1 a) W [pr (p,g),p] [longer pF gC,pF,first pF gC] end))

  (* Cut: from g |- p and p, g |- q to g |- q *)
  val thm_derivable_cut = law4 "thm_derivable_cut" (vR,vg,vp,vq) (fn (W,g,p,q) =>
    suppose [] (assumed (W,g,p,q) (And (In (pr (g,p)) W) (In (pr (pr (p,g),q)) W))) (fn a =>
      let val (h,gC,pF,qF,m) = assumptions a
      in detach h W [g,p,q] [gC,pF,qF,discharge h W [g,p,q] [gC,pF,qF,andE2 m],andE1 m] end))

  (* the converse of the discharge rule: from g |- p --> q to p, g |- q *)
  val thm_derivable_undischarge = law4 "thm_derivable_undischarge" (vR,vg,vp,vq) (fn (W,g,p,q) =>
    suppose [] (assumed (W,g,p,q) (In (pr (g,implicationCode (p,q))) W)) (fn a =>
      let
        val (h,gC,pF,qF,m) = assumptions a
        val g' = pr (p,g)
        val g'C = longer pF gC
        val inclusion = use (allE thm_context_inclusion_cons [p,g]) (both pF gC)
        val code = use (allE thm_implication_code_is_formula [p,q]) (both pF qF)
        val implication = include' h W [g,g',implicationCode (p,q)] [gC,g'C,code,inclusion,m]
        val identity = use (allE thm_derivable_identity [W,g,p]) (joinAnd [h,gC,pF])
      in detach h W [g',p,q] [g'C,pF,qF,implication,identity] end))
end;

val _ = List.app (ignore o ThmWithPrf.InT)
  [thm_implication_code_is_formula,thm_derivable_identity,thm_derivable_cut,thm_derivable_undischarge];

(* ---- the rules for the quantifiers ----
   UniversalCode(x,p), ExistentialCode(x,p)   the codes of the quantified formulas; x is the code of a name,
   NotFreeInContext(y,g)                      the name y is free in no formula of the context g,
   TermInstance(x,s,p,q)                      p and q are formulas, and q is p with the term s for the name x,
   FreshInstance(x,y,p,q)                     q is p with the variable y for x, and y is not free in the formula "for all x, p",
   InstanceRule(R), GeneralizationRule(R), WitnessRule(R), ChoiceOfNameRule(R)
                                              the pedestal rules for "for all" and "there is", with the quantified formula as a conclusion.
   [WHY] "For all x, p" and "there is x with p" have the same free names, so one FreshInstance serves both rules with a new name. *)
structure SyntaxQuantifierKit =
struct
local
  open GlobVar ThmWithPrf SeqKit SyntaxCodeKit LeastClassKit SyntaxRelationKit SyntaxDerivationKit SyntaxRuleKit
  fun isFormula t = Fact (In t formulaCodes)
  fun isContext t = Fact (In t contextCodes)
in
  fun quantified former = Pair (Tag (tagOf former),Pair (Pair (Tag (tagOf "variable"),Part 0),Part 1))
  fun universalCode (x,p) = EInject (HC (CpSymbol ("UniversalCode",false,[lo x,lo p])))
  fun existentialCode (x,p) = EInject (HC (CpSymbol ("ExistentialCode",false,[lo x,lo p])))
  fun notFreeInContext (y,g) = EInject (HP (TpSymbol ("NotFreeInContext",false,[lo y,lo g])))
  fun freshInstance (x,y,p,q) = EInject (HP (TpSymbol ("FreshInstance",false,[lo x,lo y,lo p,lo q])))
  fun termInstance (x,s,p,q) = EInject (HP (TpSymbol ("TermInstance",false,[lo x,lo s,lo p,lo q])))
  val quantifierRules = ruleSymbol "QuantifierRules"
  val (vx,vy,vs,vr) = (vari "x",vari "y",vari "s",vari "r")
  fun five f [g,x,s,p,q] = f (g,x,s,p,q) | five _ _ = err "a rule with five letters"
  fun six f [g,x,y,p,q,r] = f (g,x,y,p,q,r) | six _ _ = err "a rule with six letters"
  val instanceRule = ("InstanceRule",[vg,vx,vs,vp,vq],
    {letters = 5,
     premises = five (fn (g,x,s,p,q) => [isContext g,Fact (termInstance (x,s,p,q)),Member (pr (g,universalCode (x,p)))]),
     result = five (fn (g,_,_,_,q) => pr (g,q))} : rule)
  val generalizationRule = ("GeneralizationRule",[vg,vx,vy,vp,vq],
    {letters = 5,
     premises = five (fn (g,x,y,p,q) => [isContext g,Fact (freshInstance (x,y,p,q)),Fact (notFreeInContext (y,g)),Member (pr (g,q))]),
     result = five (fn (g,x,_,p,_) => pr (g,universalCode (x,p)))} : rule)
  val witnessRule = ("WitnessRule",[vg,vx,vs,vp,vq],
    {letters = 5,
     premises = five (fn (g,x,s,p,q) => [isContext g,Fact (termInstance (x,s,p,q)),Member (pr (g,q))]),
     result = five (fn (g,x,_,p,_) => pr (g,existentialCode (x,p)))} : rule)
  val choiceOfNameRule = ("ChoiceOfNameRule",[vg,vx,vy,vp,vq,vr],
    {letters = 6,
     premises = six (fn (g,x,y,p,q,r) => [isContext g,isFormula r,Fact (freshInstance (x,y,p,q)),
                                          Fact (notFreeInContext (y,g)),Fact (In r (notFreeCodes y)),
                                          Member (pr (g,existentialCode (x,p))),Member (pr (pr (q,g),r))]),
     result = six (fn (g,_,_,_,_,r) => pr (g,r))} : rule)
end
end;

local
  open GlobVar ThmWithPrf SeqKit SyntaxCodeKit LeastClassKit SyntaxRelationKit SyntaxDerivationKit SyntaxRuleKit SyntaxQuantifierKit
  fun quantifiedCode (name,symbol,former) = PedestalDefinitions.new_class_definition {
    name = name, params = [vx,vp], extra_bound = [],
    lhs = fn [x,p] => symbol (x,p) | _ => err (former ^ " arity"),
    rhs = fn [x,p] => (fn _ => fill [x,p] (quantified former)) | _ => err (former ^ " arguments")
  }
in
  val def_universal_code_cert = quantifiedCode ("def_universal_code",universalCode,"forall")
  val def_existential_code_cert = quantifiedCode ("def_existential_code",existentialCode,"exists")
  val def_not_free_in_context_cert = PedestalDefinitions.new_pred_definition {
    name = "def_not_free_in_context", params = [vy,vg], extra_bound = [vp],
    lhs = fn [y,g] => notFreeInContext (y,g) | _ => err "NotFreeInContext arity",
    rhs = fn [y,g] => (fn [p] => Fa p (Impl (inContext (EVar p) g) (In (EVar p) (notFreeCodes y)))
                        | _ => err "NotFreeInContext binder") | _ => err "NotFreeInContext arguments"
  }
  val def_term_instance_cert = PedestalDefinitions.new_pred_definition {
    name = "def_term_instance", params = [vx,vs,vp,vq], extra_bound = [],
    lhs = fn [x,s,p,q] => termInstance (x,s,p,q) | _ => err "TermInstance arity",
    rhs = fn [x,s,p,q] => (fn _ => conjAll [In x nameCodes,In s termCodes,In p formulaCodes,In q formulaCodes,
                                            In (pr (p,q)) (substitutionPairs (x,s))])
      | _ => err "TermInstance arguments"
  }
  val def_fresh_instance_cert = PedestalDefinitions.new_pred_definition {
    name = "def_fresh_instance", params = [vx,vy,vp,vq], extra_bound = [],
    lhs = fn [x,y,p,q] => freshInstance (x,y,p,q) | _ => err "FreshInstance arity",
    rhs = fn [x,y,p,q] => (fn _ => And (In y nameCodes) (And (termInstance (x,variableCode y,p,q)) (In (universalCode (x,p)) (notFreeCodes y))))
      | _ => err "FreshInstance arguments"
  }
  val def_instance_rule_cert = defineRule "def_instance_rule" instanceRule
  val def_generalization_rule_cert = defineRule "def_generalization_rule" generalizationRule
  val def_witness_rule_cert = defineRule "def_witness_rule" witnessRule
  val def_choice_of_name_rule_cert = defineRule "def_choice_of_name_rule" choiceOfNameRule
  val def_quantifier_rules_cert = PedestalDefinitions.new_pred_definition {
    name = "def_quantifier_rules", params = [vari "R"], extra_bound = [],
    lhs = fn [W] => quantifierRules W | _ => err "QuantifierRules arity",
    rhs = fn [W] => (fn _ => conjAll (map (fn symbol => ruleSymbol symbol W)
                       [#1 instanceRule,#1 generalizationRule,#1 witnessRule,#1 choiceOfNameRule]))
      | _ => err "QuantifierRules argument"
  }
end;

local
  open GlobVar ThmWithPrf SeqKit CardinalKit SyntaxCodeKit LeastClassKit SyntaxRelationKit SyntaxDerivationKit SyntaxRuleKit SyntaxQuantifierKit
  val vR = vari "R"
  (* the formation step of a quantifier, at the name x and the formula code p *)
  fun quantifiedIsFormula (name,former,cert,symbol) = law2 name (vx,vp) (fn x => fn p =>
    suppose [] (And (In x nameCodes) (In p formulaCodes)) (fn a =>
      let
        val shape' = Pair (Tag (tagOf former),Pair (Part 0,Part 1))
        fun place (_,[]) = err ("no formation step for " ^ former)
          | place (i,(st : SyntaxCodeKit.step) :: rest) = if #shape st = shape' then i else place (i + 1,rest)
        val th = List.nth (SyntaxClosureKit.syntaxStepsOf (termCodes,formulaCodes,argumentCodes) thm_syntax_codes_closed,place (0,syntaxSteps))
        val variable = use (freshAll lem_variable_code [x]) (andE1 a)
      in rw (eqSym (unf cert [x,p])) (In (symbol (x,p)) formulaCodes) (use (allE th [variableCode x,p]) (both variable (andE2 a))) end))
in
  val thm_universal_code_is_formula =
    quantifiedIsFormula ("thm_universal_code_is_formula","forall",def_universal_code_cert,universalCode)
  val thm_existential_code_is_formula =
    quantifiedIsFormula ("thm_existential_code_is_formula","exists",def_existential_code_cert,existentialCode)

  (* ForaL: from q, g |- r to (for all x, p), g |- r, where q is p with the term s for x *)
  val thm_derivable_instance_left = law "thm_derivable_instance_left" [vR,vg,vx,vs,vp,vq,vr]
    (fn [W,g,x,s,p,q,r] =>
      suppose [] (conjAll [propositionalRules W,quantifierRules W,In g contextCodes,In r formulaCodes,termInstance (x,s,p,q),
                           In (pr (pr (q,g),r)) W]) (fn a =>
        case splitAnd 6 a of
          [h,k,gC,rF,sub,m] =>
            let
              fun part i = List.nth (splitAnd 5 (fwd (unf def_term_instance_cert [x,s,p,q]) sub),i)
              val (xN,pF,qF) = (part 0,part 2,part 3)
              val u = universalCode (x,p)
              val uF = use (allE thm_universal_code_is_formula [x,p]) (both xN pF)
              val g' = pr (u,g)
              fun rule cert W th = fwd (unf cert [W]) th
              fun nth n i th = List.nth (splitAnd n th,i)
              val propositional = rule def_propositional_rules_cert W h
              val g'C = apply (conjunction contextRules (fn W => unf def_context_closed_cert [W])) thm_context_codes_closed contextCodes 1 [u,g] [uF,gC]
              fun by th ts facts = use (allE th ts) (joinAnd facts)
              val qr = implicationCode (q,r)
              val qrF = by thm_implication_code_is_formula [q,r] [qF,rF]
              val discharged = by (rule def_discharge_rule_cert W (nth 4 3 propositional)) [g,q,r] [gC,qF,rF,m]
              val longer = by (rule def_inclusion_rule_cert W (nth 4 1 propositional)) [g,g',qr]
                             [gC,g'C,qrF,by thm_context_inclusion_cons [u,g] [uF,gC],discharged]
              val general = by thm_derivable_identity [W,g,u] [h,gC,uF]
              val particular = by (rule def_instance_rule_cert W (nth 4 0 (rule def_quantifier_rules_cert W k))) [g',x,s,p,q]
                                 [g'C,sub,general]
            in by (rule def_detachment_rule_cert W (nth 4 2 propositional)) [g',q,r] [g'C,qF,rF,longer,particular] end
        | _ => err "thm_derivable_instance_left")
      | _ => err "thm_derivable_instance_left")
end;

val _ = List.app (ignore o ThmWithPrf.InT)
  [thm_universal_code_is_formula,thm_existential_code_is_formula,thm_derivable_instance_left];

(* ---- the axioms for the connectives ----
   NegationCode(p), ConjunctionCode(p,q), DisjunctionCode(p,q), BiconditionalCode(p,q), FalsityCode, TruthCode,
   EmptyConjunctionCode, EmptyDisjunctionCode
   ImplicationAxiom(z), ConjunctionAxiom(z), DisjunctionAxiom(z), NegationAxiom(z), BiconditionalAxiom(z)
                            z is the code of an instance of A1 or A2; A3 to A5; A6 to A8; A9 to A13; IffFwd, IffBwd or IffIntro,
   PropositionalAxiom(z)    of one of them.
   Here ConjunctionCode(p,q) is the code of the list with the first member p and the rest q, so the forms for conjunctions and
   disjunctions hold for lists of every length; the two forms for the empty lists are the rules ConjR and DisjL without premises.
   [WHY] In the pedestal these are closed formulas that begin with "for all formulas"; such a quantifier has no code, so here each is a schema. *)
structure SyntaxAxiomKit =
struct
local
  open GlobVar ThmWithPrf SeqKit SyntaxCodeKit SyntaxRuleKit SyntaxQuantifierKit
  fun symbol name ts = EInject (HC (CpSymbol (name,false,map lo ts)))
in
  val vz = vari "z"
  fun negationCode p = symbol "NegationCode" [p]
  fun conjunctionCode (p,q) = symbol "ConjunctionCode" [p,q]
  fun disjunctionCode (p,q) = symbol "DisjunctionCode" [p,q]
  fun biconditionalCode (p,q) = symbol "BiconditionalCode" [p,q]
  val falsityCode = symbol "FalsityCode" []
  val truthCode = symbol "TruthCode" []
  val emptyConjunctionCode = symbol "EmptyConjunctionCode" []
  val emptyDisjunctionCode = symbol "EmptyDisjunctionCode" []
  (* a formula built from letters; codeOf gives its code *)
  datatype form = Letter of int | Falsity | Truth' | NoConjunct | NoDisjunct | Not of form | Implies of form * form
                | Both' of form * form | Either' of form * form | Equivalent of form * form
  fun codeOf ts form =
    let fun two f (a,b) = f (codeOf ts a,codeOf ts b) in
      case form of
        Letter i => List.nth (ts,i) | Falsity => falsityCode | Truth' => truthCode | NoConjunct => emptyConjunctionCode
      | NoDisjunct => emptyDisjunctionCode | Not a => negationCode (codeOf ts a)
      | Implies ab => two implicationCode ab | Both' ab => two conjunctionCode ab
      | Either' ab => two disjunctionCode ab | Equivalent ab => two biconditionalCode ab end
  infixr 5 ==>
  val op ==> = Implies
  val (P,Q,R) = (Letter 0,Letter 1,Letter 2)
  val implicationAxiom = ("ImplicationAxiom",[P ==> Q ==> P,(P ==> Q ==> R) ==> (P ==> Q) ==> P ==> R])
  val conjunctionAxiom = ("ConjunctionAxiom",[Both' (P,Q) ==> P,Both' (P,Q) ==> Q,P ==> Q ==> Both' (P,Q),NoConjunct])
  val disjunctionAxiom = ("DisjunctionAxiom",
    [P ==> Either' (P,Q),Q ==> Either' (P,Q),(P ==> R) ==> (Q ==> R) ==> Either' (P,Q) ==> R,NoDisjunct ==> P])
  val negationAxiom = ("NegationAxiom",
    [Not P ==> P ==> Falsity,(P ==> Q) ==> (P ==> Not Q) ==> Not P,Falsity ==> P,Either' (P,Either' (Not P,NoDisjunct)),Truth'])
  val biconditionalAxiom = ("BiconditionalAxiom",
    [Equivalent (P,Q) ==> P ==> Q,Equivalent (P,Q) ==> Q ==> P,(P ==> Q) ==> (Q ==> P) ==> Equivalent (P,Q)])
  fun axiomSymbol name z = EInject (HP (TpSymbol (name,false,[lo z])))
  fun disjAll [] = err "empty disjunction" | disjAll [f] = f | disjAll (f :: fs) = Or f (disjAll fs)
  fun instanceOf forms z ts =
    And (conjAll (map (fn t => In t formulaCodes) ts)) (disjAll (map (fn form => Eq z (codeOf ts form)) forms))
  fun defineAxiom name (symbol,forms) = PedestalDefinitions.new_pred_definition {
    name = name, params = [vz], extra_bound = [vp,vq,vr],
    lhs = fn [z] => axiomSymbol symbol z | _ => err (symbol ^ " arity"),
    rhs = fn [z] => (fn vs => List.foldr (fn (v,f) => Ex v f) (instanceOf forms z (map EVar vs)) vs) | _ => err (symbol ^ " argument")
  }
end
end;

local
  open GlobVar ThmWithPrf SeqKit SyntaxCodeKit SyntaxRuleKit SyntaxQuantifierKit SyntaxAxiomKit
  fun code name params symbol shape = PedestalDefinitions.new_class_definition {
    name = name, params = params, extra_bound = [], lhs = symbol, rhs = fn ts => (fn _ => fill ts shape) }
  fun one f [p] = f p | one _ _ = err "a code with one letter"
  fun two f [p,q] = f (p,q) | two _ _ = err "a code with two letters"
  fun binary former = Pair (Tag (tagOf former),Pair (Part 0,Part 1))
in
  val def_negation_code_cert = code "def_negation_code" [vp] (one negationCode) (Pair (Tag (tagOf "neg"),Part 0))
  val def_conjunction_code_cert = code "def_conjunction_code" [vp,vq] (two conjunctionCode) (binary "and")
  val def_disjunction_code_cert = code "def_disjunction_code" [vp,vq] (two disjunctionCode) (binary "or")
  val def_biconditional_code_cert = code "def_biconditional_code" [vp,vq] (two biconditionalCode) (binary "iff")
  val def_falsity_code_cert = code "def_falsity_code" [] (fn _ => falsityCode) (Pair (Tag (tagOf "bot"),Empty))
  val def_truth_code_cert = code "def_truth_code" [] (fn _ => truthCode) (Pair (Tag (tagOf "top"),Empty))
  val def_empty_conjunction_code_cert = code "def_empty_conjunction_code" [] (fn _ => emptyConjunctionCode) (Pair (Tag (tagOf "and_empty"),Empty))
  val def_empty_disjunction_code_cert = code "def_empty_disjunction_code" [] (fn _ => emptyDisjunctionCode) (Pair (Tag (tagOf "or_empty"),Empty))
  val def_implication_axiom_cert = defineAxiom "def_implication_axiom" implicationAxiom
  val def_conjunction_axiom_cert = defineAxiom "def_conjunction_axiom" conjunctionAxiom
  val def_disjunction_axiom_cert = defineAxiom "def_disjunction_axiom" disjunctionAxiom
  val def_negation_axiom_cert = defineAxiom "def_negation_axiom" negationAxiom
  val def_biconditional_axiom_cert = defineAxiom "def_biconditional_axiom" biconditionalAxiom
  val def_propositional_axiom_cert = PedestalDefinitions.new_pred_definition {
    name = "def_propositional_axiom", params = [vz], extra_bound = [],
    lhs = fn [z] => axiomSymbol "PropositionalAxiom" z | _ => err "PropositionalAxiom arity",
    rhs = fn [z] => (fn _ => disjAll (map (fn (symbol,_) => axiomSymbol symbol z)
                       [implicationAxiom,conjunctionAxiom,disjunctionAxiom,negationAxiom,biconditionalAxiom]))
      | _ => err "PropositionalAxiom argument"
  }
end;

local
  open GlobVar ThmWithPrf SeqKit CardinalKit SyntaxCodeKit LeastClassKit SyntaxRuleKit SyntaxQuantifierKit SyntaxAxiomKit
  val formation = SyntaxClosureKit.syntaxStepsOf (termCodes,formulaCodes,argumentCodes) thm_syntax_codes_closed
  (* the code symbol(ts) = shape(ts) is the code of a formula, for formula codes ts with the facts m *)
  fun isFormula cert (domain,shape) ts m =
    let
      val th = case List.find (fn ((st : SyntaxCodeKit.step),_) => #shape st = shape andalso #domain st = domain) (ListPair.zip (syntaxSteps,formation)) of
                 SOME (_,th) => th | NONE => err "no formation step for a connective"
      val equal = unf cert ts
      val made = if null ts then th else use (allE th ts) (valOf m)
    in rw (eqSym equal) (In (#1 (dest_eq (concl equal))) formulaCodes) made end
  fun binary former = ([Formula,Formula],Pair (Tag (tagOf former),Pair (Part 0,Part 1)))
  fun binaryLaw name cert former = law2 name (vp,vq) (fn p => fn q =>
    suppose [] (And (In p formulaCodes) (In q formulaCodes)) (fn a => isFormula cert (binary former) [p,q] (SOME a)))
in
  val thm_negation_code_is_formula = law1 "thm_negation_code_is_formula" vp (fn p =>
    suppose [] (In p formulaCodes) (fn a => isFormula def_negation_code_cert ([Formula],Pair (Tag (tagOf "neg"),Part 0)) [p] (SOME a)))
  val thm_conjunction_code_is_formula = binaryLaw "thm_conjunction_code_is_formula" def_conjunction_code_cert "and"
  val thm_disjunction_code_is_formula = binaryLaw "thm_disjunction_code_is_formula" def_disjunction_code_cert "or"
  val thm_biconditional_code_is_formula = binaryLaw "thm_biconditional_code_is_formula" def_biconditional_code_cert "iff"
  val thm_falsity_code_is_formula = DefGen.verify "thm_falsity_code_is_formula"
    (isFormula def_falsity_code_cert ([],Pair (Tag (tagOf "bot"),Empty)) [] NONE)
  val thm_truth_code_is_formula = DefGen.verify "thm_truth_code_is_formula"
    (isFormula def_truth_code_cert ([],Pair (Tag (tagOf "top"),Empty)) [] NONE)
  val thm_empty_conjunction_code_is_formula = DefGen.verify "thm_empty_conjunction_code_is_formula"
    (isFormula def_empty_conjunction_code_cert ([],Pair (Tag (tagOf "and_empty"),Empty)) [] NONE)
  val thm_empty_disjunction_code_is_formula = DefGen.verify "thm_empty_disjunction_code_is_formula"
    (isFormula def_empty_disjunction_code_cert ([],Pair (Tag (tagOf "or_empty"),Empty)) [] NONE)

  (* every instance of an axiom for the connectives is the code of a formula *)
  val thm_propositional_axiom_is_formula = law1 "thm_propositional_axiom_is_formula" vz (fn z =>
    let
      fun member facts form =
        let fun two th (a,b) =
              let val (ma,mb) = (member facts a,member facts b)
              in use (allE th [#1 (dest_in (concl ma)),#1 (dest_in (concl mb))]) (both ma mb) end
        in case form of
             Letter i => List.nth (facts,i)
           | Falsity => lift (gl_of (hd facts)) thm_falsity_code_is_formula
           | Truth' => lift (gl_of (hd facts)) thm_truth_code_is_formula
           | NoConjunct => lift (gl_of (hd facts)) thm_empty_conjunction_code_is_formula
           | NoDisjunct => lift (gl_of (hd facts)) thm_empty_disjunction_code_is_formula
           | Not a => let val m = member facts a in use (allE thm_negation_code_is_formula [#1 (dest_in (concl m))]) m end
           | Implies ab => two thm_implication_code_is_formula ab | Both' ab => two thm_conjunction_code_is_formula ab
           | Either' ab => two thm_disjunction_code_is_formula ab | Equivalent ab => two thm_biconditional_code_is_formula ab end
      val goal = In z formulaCodes
      fun fromInstance forms fact =
        let val letters = splitAnd 3 (andE1 fact)
            fun prove (e,form) = rw (eqSym e) goal (member (map (fn m => at m e) letters) form)
            fun go [form] th = prove (th,form)
              | go (form :: rest) th =
                  let val (a,b) = dest_or (concl th) and g = gl_of th
                  in orE th (prove (hyp (a :: g) a,form)) (go rest (hyp (b :: g) b)) end
              | go [] _ = err "an axiom without a form"
        in go forms (andE2 fact) end
      fun group (cert,(_,forms)) h =
        choose (fwd (unf cert [z]) h) (fn _ => fn ex => choose ex (fn _ => fn ex => choose ex (fn _ => fromInstance forms)))
      val groups = [(def_implication_axiom_cert,implicationAxiom),(def_conjunction_axiom_cert,conjunctionAxiom),
                    (def_disjunction_axiom_cert,disjunctionAxiom),(def_negation_axiom_cert,negationAxiom),
                    (def_biconditional_axiom_cert,biconditionalAxiom)]
      fun over [g] th = group g th
        | over (g :: rest) th =
            let val (a,b) = dest_or (concl th) and c = gl_of th
            in orE th (group g (hyp (a :: c) a)) (over rest (hyp (b :: c) b)) end
        | over [] _ = err "no axioms"
    in suppose [] (axiomSymbol "PropositionalAxiom" z) (fn h => over groups (fwd (unf def_propositional_axiom_cert [z]) h)) end)
end;

val _ = List.app (ignore o ThmWithPrf.InT)
  [thm_negation_code_is_formula,thm_conjunction_code_is_formula,thm_disjunction_code_is_formula,thm_biconditional_code_is_formula,
   thm_falsity_code_is_formula,thm_truth_code_is_formula,thm_empty_conjunction_code_is_formula,
   thm_empty_disjunction_code_is_formula,thm_propositional_axiom_is_formula];

(* the premise NotFreeInContext(y,g) of the rules with a new name, along the list g *)
local
  open GlobVar ThmWithPrf SeqKit CardinalKit SyntaxCodeKit LeastClassKit SyntaxRelationKit SyntaxDerivationKit SyntaxRuleKit SyntaxQuantifierKit
  fun freeIff (y,g) = unf def_not_free_in_context_cert [y,g]
  fun notFreeI gl (y,g) prove =
    let val v = DefGen.fresh_var ()
        val body = suppose gl (inContext (EVar v) g) prove
        val (x,_) = dest_fora (rhsOf (freeIff (y,g)))
    in bwd (freeIff (y,g)) (allI x (allE (allI v body) [EVar x])) end
  fun member m = #1 (valOf (destCHOPair (case #1 (dest_in (concl m)) of EInject h => h | _ => err "a pair")))
in
  val thm_not_free_in_empty_context = law1 "thm_not_free_in_empty_context" vy (fn y =>
    notFreeI [] (y,emp) (fn m =>
      botE (negE (at (freshAll lem_empty_context_no_member [member m]) m) m) (In (member m) (notFreeCodes y))))
  val thm_not_free_in_longer_context = law3 "thm_not_free_in_longer_context" (vy,vq,vg) (fn y => fn q => fn g =>
    suppose [] (And (In q (notFreeCodes y)) (notFreeInContext (y,g))) (fn a =>
      notFreeI (gl_of a) (y,pr (q,g)) (fn m =>
        let
          val p = member m
          val cases = use (freshAll lem_context_member_cases [p,q,g]) m
          val (first,later) = dest_or (concl cases)
          fun under f k = k (hyp (f :: gl_of m) f)
        in orE cases
             (under first (fn e => rw (eqSym e) (In p (notFreeCodes y)) (at (andE1 a) e)))
             (under later (fn n => use (allE (at (fwd (freeIff (y,g)) (andE2 a)) n) [p]) n)) end)))
end;

val _ = List.app (ignore o ThmWithPrf.InT)
  [lem_context_member_cases,lem_empty_context_no_member,thm_not_free_in_empty_context,thm_not_free_in_longer_context];

fun context_member_closed_def_entry_fm () = PedestalDefinitions.def_formula def_context_member_closed_cert;
fun context_member_pairs_def_entry_fm () = PedestalDefinitions.def_formula def_context_member_pairs_cert;
fun context_inclusion_def_entry_fm () = PedestalDefinitions.def_formula def_context_inclusion_cert;
fun implication_code_def_entry_fm () = PedestalDefinitions.def_formula def_implication_code_cert;
fun assumption_rule_def_entry_fm () = PedestalDefinitions.def_formula def_assumption_rule_cert;
fun inclusion_rule_def_entry_fm () = PedestalDefinitions.def_formula def_inclusion_rule_cert;
fun detachment_rule_def_entry_fm () = PedestalDefinitions.def_formula def_detachment_rule_cert;
fun discharge_rule_def_entry_fm () = PedestalDefinitions.def_formula def_discharge_rule_cert;
fun propositional_rules_def_entry_fm () = PedestalDefinitions.def_formula def_propositional_rules_cert;
fun universal_code_def_entry_fm () = PedestalDefinitions.def_formula def_universal_code_cert;
fun existential_code_def_entry_fm () = PedestalDefinitions.def_formula def_existential_code_cert;
fun not_free_in_context_def_entry_fm () = PedestalDefinitions.def_formula def_not_free_in_context_cert;
fun term_instance_def_entry_fm () = PedestalDefinitions.def_formula def_term_instance_cert;
fun fresh_instance_def_entry_fm () = PedestalDefinitions.def_formula def_fresh_instance_cert;
fun instance_rule_def_entry_fm () = PedestalDefinitions.def_formula def_instance_rule_cert;
fun generalization_rule_def_entry_fm () = PedestalDefinitions.def_formula def_generalization_rule_cert;
fun witness_rule_def_entry_fm () = PedestalDefinitions.def_formula def_witness_rule_cert;
fun choice_of_name_rule_def_entry_fm () = PedestalDefinitions.def_formula def_choice_of_name_rule_cert;
fun quantifier_rules_def_entry_fm () = PedestalDefinitions.def_formula def_quantifier_rules_cert;
fun negation_code_def_entry_fm () = PedestalDefinitions.def_formula def_negation_code_cert;
fun conjunction_code_def_entry_fm () = PedestalDefinitions.def_formula def_conjunction_code_cert;
fun disjunction_code_def_entry_fm () = PedestalDefinitions.def_formula def_disjunction_code_cert;
fun biconditional_code_def_entry_fm () = PedestalDefinitions.def_formula def_biconditional_code_cert;
fun falsity_code_def_entry_fm () = PedestalDefinitions.def_formula def_falsity_code_cert;
fun truth_code_def_entry_fm () = PedestalDefinitions.def_formula def_truth_code_cert;
fun empty_conjunction_code_def_entry_fm () = PedestalDefinitions.def_formula def_empty_conjunction_code_cert;
fun empty_disjunction_code_def_entry_fm () = PedestalDefinitions.def_formula def_empty_disjunction_code_cert;
fun implication_axiom_def_entry_fm () = PedestalDefinitions.def_formula def_implication_axiom_cert;
fun conjunction_axiom_def_entry_fm () = PedestalDefinitions.def_formula def_conjunction_axiom_cert;
fun disjunction_axiom_def_entry_fm () = PedestalDefinitions.def_formula def_disjunction_axiom_cert;
fun negation_axiom_def_entry_fm () = PedestalDefinitions.def_formula def_negation_axiom_cert;
fun biconditional_axiom_def_entry_fm () = PedestalDefinitions.def_formula def_biconditional_axiom_cert;
fun propositional_axiom_def_entry_fm () = PedestalDefinitions.def_formula def_propositional_axiom_cert;
