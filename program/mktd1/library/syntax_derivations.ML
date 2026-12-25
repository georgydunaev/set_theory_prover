(* Derivations on codes, GitLab #8264 (plan 10, step 3).

   ContextMemberPairs       the pairs <p,g> with the formula code p in the list g,
   ContextInclusion(g,h)    every formula code in the list g is in the list h.
   [WHY] Contexts are lists, and the structural rules of the kernel may add, repeat and reorder their formulas. One rule of
   Prf_T by ContextInclusion covers them all, so no rule speaks of the place of a formula in its context. *)
structure SyntaxDerivationKit =
struct
local
  open GlobVar ThmWithPrf SeqKit SyntaxCodeKit LeastClassKit SyntaxRelationKit
in
  val contextMemberPairs = classConstant "ContextMemberPairs"
  fun contextMemberClosed W = EInject (HP (TpSymbol ("ContextMemberClosed",false,[lo W])))
  fun contextInclusion (g,h) = EInject (HP (TpSymbol ("ContextInclusion",false,[lo g,lo h])))
  fun inContext p g = In (kpair (p,g)) contextMemberPairs
  val contextMemberRules : rule list =
    [{letters = 2,
      premises = fn ts => [Fact (In (hd ts) formulaCodes),Fact (In (List.nth (ts,1)) contextCodes)],
      result = fn ts => kpair (hd ts,kpair (hd ts,List.nth (ts,1)))},
     {letters = 3,
      premises = fn ts => [Fact (In (hd ts) formulaCodes),Fact (In (List.nth (ts,1)) formulaCodes),
                           Fact (In (List.nth (ts,2)) contextCodes),Member (kpair (hd ts,List.nth (ts,2)))],
      result = fn ts => kpair (hd ts,kpair (List.nth (ts,1),List.nth (ts,2)))}]
end
end;

local
  open GlobVar ThmWithPrf SeqKit CardinalKit SyntaxCodeKit LeastClassKit SyntaxRelationKit SyntaxDerivationKit
  val vR = vari "R" and vz = vari "z" and vp = vari "p" and vg = vari "g" and vh = vari "h"
in
  val def_context_member_closed_cert = KernelDefinitions.new_pred_definition {
    name = "def_context_member_closed", params = [vR], extra_bound = List.take (letterNames,3),
    lhs = fn [W] => contextMemberClosed W | _ => err "ContextMemberClosed arity",
    rhs = fn [W] => (fn names => closedFormula names contextMemberRules W) | _ => err "ContextMemberClosed argument"
  }
  val def_context_member_pairs_cert = KernelDefinitions.new_class_definition {
    name = "def_context_member_pairs", params = [], extra_bound = [vz,vR],
    lhs = fn [] => contextMemberPairs | _ => err "ContextMemberPairs arity",
    rhs = fn [] => (fn [z,W] => CKappa (ClassBound z (Fa W (Impl (contextMemberClosed (EVar W)) (In (EVar z) (EVar W)))))
                     | _ => err "ContextMemberPairs binders") | _ => err "ContextMemberPairs argument"
  }
  val def_context_inclusion_cert = KernelDefinitions.new_pred_definition {
    name = "def_context_inclusion", params = [vg,vh], extra_bound = [vp],
    lhs = fn [g,h] => contextInclusion (g,h) | _ => err "ContextInclusion arity",
    rhs = fn [g,h] => (fn [p] => Fa p (Impl (And (In (EVar p) formulaCodes) (inContext (EVar p) g)) (inContext (EVar p) h))
                        | _ => err "ContextInclusion binder") | _ => err "ContextInclusion arguments"
  }
end;

local
  open GlobVar ThmWithPrf SeqKit CardinalKit SyntaxCodeKit LeastClassKit SyntaxRelationKit SyntaxDerivationKit
  val vR = vari "R" and vg = vari "g" and vh = vari "h" and vk = vari "k" and vq = vari "q"
  val pairSet = EqSubst.freshen lem_kuratowski_pair_set
  fun pairOf sa sb = use (allE pairSet [valOf (setPart (concl sa)),valOf (setPart (concl sb))]) (both sa sb)
  fun closedIff W = unf def_context_member_closed_cert [W]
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
    (leastClosed (List.take (letterNames,3)) contextMemberRules (contextMemberClosed,closedIff,elemIff,contextMemberPairs,vR)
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
      inclusionI (gl_of a) (g,kpair (q,g)) (fn m =>
        apply contextMemberRules closedIff thm_context_member_pairs_closed contextMemberPairs 1
          [#1 (dest_in (concl (andE1 m))),q,g] [andE1 m,at (andE1 a) m,at (andE2 a) m,andE2 m])))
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
   [WHY] The kernel has a rule for each connective. With the axioms A1 to A13 and IffFwd, IffBwd, IffIntro these four give the same sequents,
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
     result = fn [g,p] => kpair (g,p) | _ => err "AssumptionRule"} : rule)
  val inclusionRule = ("InclusionRule",[vg,vh,vp],
    {letters = 3,
     premises = three (fn (g,h,p) => [isContext g,isContext h,isFormula p,Fact (contextInclusion (g,h)),Member (kpair (g,p))]),
     result = three (fn (_,h,p) => kpair (h,p))} : rule)
  val detachmentRule = ("DetachmentRule",[vg,vp,vq],
    {letters = 3,
     premises = three (fn (g,p,q) => [isContext g,isFormula p,isFormula q,Member (kpair (g,implicationCode (p,q))),Member (kpair (g,p))]),
     result = three (fn (g,_,q) => kpair (g,q))} : rule)
  val dischargeRule = ("DischargeRule",[vg,vp,vq],
    {letters = 3,
     premises = three (fn (g,p,q) => [isContext g,isFormula p,isFormula q,Member (kpair (kpair (p,g),q))]),
     result = three (fn (g,p,q) => kpair (g,implicationCode (p,q)))} : rule)
  fun defineRule name (symbol,names,rule) = KernelDefinitions.new_pred_definition {
    name = name, params = [vari "R"], extra_bound = names,
    lhs = fn [W] => ruleSymbol symbol W | _ => err (symbol ^ " arity"),
    rhs = fn [W] => (fn vs => ruleFormula vs W rule) | _ => err (symbol ^ " argument")
  }
end
end;

local
  open GlobVar ThmWithPrf SeqKit SyntaxCodeKit LeastClassKit SyntaxRuleKit
in
  val def_implication_code_cert = KernelDefinitions.new_class_definition {
    name = "def_implication_code", params = [vp,vq], extra_bound = [],
    lhs = fn [p,q] => implicationCode (p,q) | _ => err "ImplicationCode arity",
    rhs = fn [p,q] => (fn _ => fill [p,q] implicationShape) | _ => err "ImplicationCode arguments"
  }
  val def_assumption_rule_cert = defineRule "def_assumption_rule" assumptionRule
  val def_inclusion_rule_cert = defineRule "def_inclusion_rule" inclusionRule
  val def_detachment_rule_cert = defineRule "def_detachment_rule" detachmentRule
  val def_discharge_rule_cert = defineRule "def_discharge_rule" dischargeRule
  val def_propositional_rules_cert = KernelDefinitions.new_pred_definition {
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
    apply contextRules (fn W => unf def_context_closed_cert [W]) thm_context_codes_closed contextCodes 1
      [#1 (dest_in (concl pF)),#1 (dest_in (concl gC))] [pF,gC]
  fun first pF gC =
    apply contextMemberRules (fn W => unf def_context_member_closed_cert [W]) thm_context_member_pairs_closed contextMemberPairs 0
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
        val th = List.nth (splitAnd (length syntaxSteps)
                   (fwd (unf def_syntax_closed_cert [termCodes,formulaCodes,argumentCodes]) thm_syntax_codes_closed),at' (0,syntaxSteps))
      in rw (eqSym (unf def_implication_code_cert [p,q])) (In (implicationCode (p,q)) formulaCodes) (use (allE th [p,q]) a) end))

  (* Ident: p, g |- p *)
  val thm_derivable_identity = law3 "thm_derivable_identity" (vR,vg,vp) (fn W => fn g => fn p =>
    suppose [] (And (propositionalRules W) (And (In g contextCodes) (In p formulaCodes))) (fn a =>
      let val gC = andE1 (andE2 a) and pF = andE2 (andE2 a)
      in assume (andE1 a) W [kpair (p,g),p] [longer pF gC,pF,first pF gC] end))

  (* Cut: from g |- p and p, g |- q to g |- q *)
  val thm_derivable_cut = law4 "thm_derivable_cut" (vR,vg,vp,vq) (fn (W,g,p,q) =>
    suppose [] (assumed (W,g,p,q) (And (In (kpair (g,p)) W) (In (kpair (kpair (p,g),q)) W))) (fn a =>
      let val (h,gC,pF,qF,m) = assumptions a
      in detach h W [g,p,q] [gC,pF,qF,discharge h W [g,p,q] [gC,pF,qF,andE2 m],andE1 m] end))

  (* the converse of the discharge rule: from g |- p --> q to p, g |- q *)
  val thm_derivable_undischarge = law4 "thm_derivable_undischarge" (vR,vg,vp,vq) (fn (W,g,p,q) =>
    suppose [] (assumed (W,g,p,q) (In (kpair (g,implicationCode (p,q))) W)) (fn a =>
      let
        val (h,gC,pF,qF,m) = assumptions a
        val g' = kpair (p,g)
        val g'C = longer pF gC
        val inclusion = use (allE thm_context_inclusion_cons [p,g]) (both pF gC)
        val code = use (allE thm_implication_code_is_formula [p,q]) (both pF qF)
        val implication = include' h W [g,g',implicationCode (p,q)] [gC,g'C,code,inclusion,m]
        val identity = use (allE thm_derivable_identity [W,g,p]) (joinAnd [h,gC,pF])
      in detach h W [g',p,q] [g'C,pF,qF,implication,identity] end))
end;

val _ = List.app (ignore o ThmWithPrf.InT)
  [thm_implication_code_is_formula,thm_derivable_identity,thm_derivable_cut,thm_derivable_undischarge];

fun context_member_closed_def_entry_fm () = KernelDefinitions.def_formula def_context_member_closed_cert;
fun context_member_pairs_def_entry_fm () = KernelDefinitions.def_formula def_context_member_pairs_cert;
fun context_inclusion_def_entry_fm () = KernelDefinitions.def_formula def_context_inclusion_cert;
fun implication_code_def_entry_fm () = KernelDefinitions.def_formula def_implication_code_cert;
fun assumption_rule_def_entry_fm () = KernelDefinitions.def_formula def_assumption_rule_cert;
fun inclusion_rule_def_entry_fm () = KernelDefinitions.def_formula def_inclusion_rule_cert;
fun detachment_rule_def_entry_fm () = KernelDefinitions.def_formula def_detachment_rule_cert;
fun discharge_rule_def_entry_fm () = KernelDefinitions.def_formula def_discharge_rule_cert;
fun propositional_rules_def_entry_fm () = KernelDefinitions.def_formula def_propositional_rules_cert;
