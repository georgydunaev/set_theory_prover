(* The calculus on codes, GitLab #8553 (plan 10, step 4.3).

   lem_derivable_by_detachment, ...   for every D, the class DerivableSequents(D) is closed under each rule, one lemma for each;
   SyntaxCalculusKit                  one SML function for each rule: from proofs that sequents are derivable, a proof that the
                                      result is.  The codes may be variables, so the functions serve every instance of step 4.
   [WHY] A derivation holds the facts "p is the code of a formula" for its context and its conclusion, because each rule has them as
   premises. All its theorems may stand under hypotheses; a rule takes the longest list of hypotheses of its premises. *)
use "mktd1/library/syntax_provability.ML";
structure SyntaxCalculusKit =
struct
local
  open GlobVar ThmWithPrf SeqKit CardinalKit SyntaxCodeKit LeastClassKit SyntaxRelationKit SyntaxDerivationKit SyntaxRuleKit SyntaxQuantifierKit
       SyntaxProvabilityKit
  fun subject m = #1 (dest_in (concl m))
  fun closedParts cert args n th = splitAnd n (fwd (unf cert args) th)
  val ruleCerts =
    [def_assumption_rule_cert,def_inclusion_rule_cert,def_detachment_rule_cert,def_discharge_rule_cert,
     def_instance_rule_cert,def_generalization_rule_cert,def_witness_rule_cert,def_choice_of_name_rule_cert]
  (* the rule number i holds of DerivableSequents(D): 0 for axioms, then the places of ruleCerts from 1 *)
  fun ruleLemma (i,name) = law1 name vD (fn D =>
    let
      val W = derivableSequents D
      val parts = closedParts def_derivation_rules_cert [D,W] 3 (allE thm_derivable_sequents_closed [D])
      val named = List.nth (parts,0) :: closedParts def_propositional_rules_cert [W] 4 (List.nth (parts,1))
                  @ closedParts def_quantifier_rules_cert [W] 4 (List.nth (parts,2))
    in fwd (if i = 0 then unf def_axiom_rule_cert [D,W] else unf (List.nth (ruleCerts,i - 1)) [W]) (List.nth (named,i)) end)
in
  val lem_derivable_by_axiom = ruleLemma (0,"lem_derivable_by_axiom")
  val lem_derivable_by_assumption = ruleLemma (1,"lem_derivable_by_assumption")
  val lem_derivable_by_inclusion = ruleLemma (2,"lem_derivable_by_inclusion")
  val lem_derivable_by_detachment = ruleLemma (3,"lem_derivable_by_detachment")
  val lem_derivable_by_discharge = ruleLemma (4,"lem_derivable_by_discharge")
  val lem_derivable_by_instance = ruleLemma (5,"lem_derivable_by_instance")
  val lem_derivable_by_generalization = ruleLemma (6,"lem_derivable_by_generalization")
  val lem_derivable_by_witness = ruleLemma (7,"lem_derivable_by_witness")
  val lem_derivable_by_choice_of_name = ruleLemma (8,"lem_derivable_by_choice_of_name")

  (* context: |- p in FormulaCodes for its members, the first one first;  formula: the same for the conclusion;
     sequent: |- (context, conclusion) in DerivableSequents(D) *)
  type derivation = {context : Thm list, formula : Thm, sequent : Thm}
  fun contextCode context = List.foldr (fn (f,g) => pr (subject f,g)) emp context
  local
    val contexts = conjunction contextRules (fn W => unf def_context_closed_cert [W])
    val members = conjunction contextMemberRules (fn W => unf def_context_member_closed_cert [W])
    fun rule lemma D ts facts = use (allE lemma (D :: ts)) (joinAnd facts)
    fun lawAt law ts facts = use (allE law ts) (joinAnd facts)
    (* |- the context is the code of a context *)
    fun contextFact [] = apply contexts thm_context_codes_closed contextCodes 0 [] []
      | contextFact (f :: rest) =
          let val g = contextFact rest in apply contexts thm_context_codes_closed contextCodes 1 [subject f,subject g] [f,g] end
    (* |- the member number i is in the context *)
    fun memberFact (_,[]) = err "no such formula in the context"
      | memberFact (0,f :: rest) =
          let val g = contextFact rest
          in apply members thm_context_member_pairs_closed contextMemberPairs 0 [subject f,subject g] [f,g] end
      | memberFact (i,f :: rest) =
          let val m = memberFact (i - 1,rest) val g = contextFact rest val p = List.nth (rest,i - 1)
          in apply members thm_context_member_pairs_closed contextMemberPairs 1 [subject p,subject f,subject g] [p,f,g,m] end
    fun same (a : derivation) (b : derivation) =
      if contextCode (#context a) = contextCode (#context b) then #context a else err "the two sequents have different contexts"
    fun rest (d : derivation) p = case #context d of
        f :: rest => if subject f = p then rest else err "the first formula of the context is another one"
      | [] => err "the context is empty"
    fun quantifiedFact law x p sub =
      let val parts = splitAnd 5 (fwd (unf def_term_instance_cert (case concl sub of
              EInject (HP (TpSymbol (_,_,vals))) => map (fn EInject (HLO (VClass t)) => t | _ => err "TermInstance") vals
            | _ => err "TermInstance")) sub)
      in lawAt law [x,p] [List.nth (parts,0),List.nth (parts,2)] end
  in
    (* pF : p a formula code,  ax : LogicalAxiom(p) \/ p in D *)
    fun axiom D context pF ax : derivation =
      let val g = contextFact context
      in {context = context,formula = pF,sequent = rule lem_derivable_by_axiom D [subject g,subject pF] [g,pF,ax]} end
    (* the member number i of the context, from 0 *)
    fun assumption D context i : derivation =
      let val g = contextFact context val pF = List.nth (context,i)
      in {context = context,formula = pF,
          sequent = rule lem_derivable_by_assumption D [subject g,subject pF] [g,pF,memberFact (i,context)]} end
    (* one more formula in front of the context *)
    fun weaken D qF ({context,formula,sequent} : derivation) : derivation =
      let val (g,h) = (contextFact context,contextFact (qF :: context))
          val inclusion = lawAt thm_context_inclusion_cons [subject qF,subject g] [qF,g]
      in {context = qF :: context,formula = formula,
          sequent = rule lem_derivable_by_inclusion D [subject g,subject h,subject formula] [g,h,formula,inclusion,sequent]} end
    (* modus ponens: from g |- p --> q and g |- p to g |- q;  qF : q a formula code *)
    fun detach D qF (d1 : derivation) (d2 : derivation) : derivation =
      let val context = same d1 d2 val g = contextFact context
      in {context = context,formula = qF,
          sequent = rule lem_derivable_by_detachment D [subject g,subject (#formula d2),subject qF]
                      [g,#formula d2,qF,#sequent d1,#sequent d2]} end
    (* from p, g |- q to g |- p --> q *)
    fun discharge D ({context = pF :: context,formula,sequent} : derivation) : derivation =
          let val g = contextFact context val ts = [subject pF,subject formula]
          in {context = context,formula = lawAt thm_implication_code_is_formula ts [pF,formula],
              sequent = rule lem_derivable_by_discharge D (subject g :: ts) [g,pF,formula,sequent]} end
      | discharge _ _ = err "discharge: the context is empty"
    (* from g |- p and p, g |- q to g |- q *)
    fun cut D (d1 : derivation) (d2 : derivation) : derivation = detach D (#formula d2) (discharge D d2) d1
    (* sub : TermInstance(x,s,p,q);  from g |- for all x, p to g |- q *)
    fun instance D (x,s,p,q) qF sub ({context,sequent,...} : derivation) : derivation =
      let val g = contextFact context
      in {context = context,formula = qF,sequent = rule lem_derivable_by_instance D [subject g,x,s,p,q] [g,sub,sequent]} end
    (* sub : TermInstance(x,s,p,q);  from g |- q to g |- there is x with p *)
    fun witness D (x,s,p,q) sub ({context,sequent,...} : derivation) : derivation =
      let val g = contextFact context
      in {context = context,formula = quantifiedFact thm_existential_code_is_formula x p sub,
          sequent = rule lem_derivable_by_witness D [subject g,x,s,p,q] [g,sub,sequent]} end
    (* the instance of p with the variable y for x, from FreshInstance(x,y,p,q) *)
    fun ofFresh (x,y,p,q) fresh = List.nth (splitAnd 3 (fwd (unf def_fresh_instance_cert [x,y,p,q]) fresh),1)
    (* |- NotFreeInContext(y,g), from  p in NotFreeCodes(y)  for the members p of g, the first one first *)
    fun freeOfContext y facts = #2 (List.foldr (fn (f,(g,free)) =>
        (pr (subject f,g),use (allE thm_not_free_in_longer_context [y,subject f,g]) (both f free)))
      (emp,allE thm_not_free_in_empty_context [y]) facts)
    (* fresh : FreshInstance(x,y,p,q),  free : NotFreeInContext(y,g);  from g |- q to g |- for all x, p *)
    fun generalize D (x,y,p,q) fresh free ({context,sequent,...} : derivation) : derivation =
      let val g = contextFact context
      in {context = context,formula = quantifiedFact thm_universal_code_is_formula x p (ofFresh (x,y,p,q) fresh),
          sequent = rule lem_derivable_by_generalization D [subject g,x,y,p,q] [g,fresh,free,sequent]} end
    (* from g |- there is x with p  and  q, g |- r  to  g |- r;  notFree : r in NotFreeCodes(y) *)
    fun chooseName D (x,y,p,q) fresh free notFree (d1 : derivation) (d2 : derivation) : derivation =
      let val g = contextFact (#context d1) val rF = #formula d2
          val _ = if contextCode (rest d2 q) = subject g then () else err "the two sequents have different contexts"
      in {context = #context d1,formula = rF,
          sequent = rule lem_derivable_by_choice_of_name D [subject g,x,y,p,q,subject rF]
                      [g,rF,fresh,free,notFree,#sequent d1,#sequent d2]} end
  end
end
end;

val _ = List.app (ignore o ThmWithPrf.InT)
  let open SyntaxCalculusKit
  in [lem_derivable_by_axiom,lem_derivable_by_assumption,lem_derivable_by_inclusion,lem_derivable_by_detachment,lem_derivable_by_discharge,
      lem_derivable_by_instance,lem_derivable_by_generalization,lem_derivable_by_witness,lem_derivable_by_choice_of_name] end;

(* [WHY] Every function is used here once, at letters, so that a wrong one does not load. *)
local
  open GlobVar ThmWithPrf SeqKit CardinalKit SyntaxCodeKit SyntaxRelationKit SyntaxRuleKit SyntaxQuantifierKit SyntaxAxiomKit SyntaxProvabilityKit
       SyntaxCalculusKit
  val [D,p,q,r,x,y,s] = List.tabulate (7,fn _ => EVar (DefGen.fresh_var ()))
  val [pF,qF,rF] = map (fn t => In t formulaCodes) [p,q,r]
  fun derived premises d p =
    let val th = #sequent (d : derivation)
    in if concl th = In (pr (contextCode (#context d),p)) (derivableSequents D) andalso concl (#formula d) = In p formulaCodes
          andalso gl_of (ThmWithPrf.InT th) = premises then () else err "SyntaxCalculusKit: a wrong sequent" end
  val gl = [pF,qF,rF]
  val [P,Q,R] = map (hyp gl) gl
  (* p --> q --> p *)
  val () = derived gl (discharge D (discharge D (assumption D [Q,P] 1))) (implicationCode (p,implicationCode (q,p)))
  (* from p --> q and p to q, with r in front, and a cut with q *)
  val pq = use (allE thm_implication_code_is_formula [p,q]) (andI P Q)
  val byDetachment = detach D Q (assumption D [pq,P] 0) (assumption D [pq,P] 1)
  val () = derived gl (weaken D R byDetachment) q
  val () = derived gl (cut D byDetachment (assumption D [Q,pq,P] 0)) q
  (* an axiom *)
  val ax = Or (axiomSymbol "LogicalAxiom" p) (In p D)
  val () = derived (ax :: gl) (axiom D [] (lift (ax :: gl) P) (hyp (ax :: gl) ax)) p
  (* from "for all x, p" by an instance to "there is x with p" *)
  val all = universalCode (x,p) and some = existentialCode (x,p)
  val sub = termInstance (x,s,p,q)
  val hs = [sub,In all formulaCodes,qF]
  val general = assumption D [hyp hs (In all formulaCodes)] 0
  val () = derived hs (witness D (x,s,p,q) (hyp hs sub) (instance D (x,s,p,q) (hyp hs qF) (hyp hs sub) general)) some
  (* from q, with a new name y, to "for all x, p"; from "there is x with p" and r to r *)
  val fresh = freshInstance (x,y,p,q)
  val context = [In some formulaCodes,rF]
  val free = notFreeInContext (y,contextCode (map (Ident Fau) context))
  val notFree = In r (notFreeCodes y)
  val hs = [fresh,free,notFree,qF] @ context
  val facts = map (hyp hs) context
  val overR = assumption D (hyp hs qF :: facts) 2
  val () = derived hs (chooseName D (x,y,p,q) (hyp hs fresh) (hyp hs free) (hyp hs notFree) (assumption D facts 0) overR) r
  val notFreeFacts = [In p (notFreeCodes y),In r (notFreeCodes y)]
  val inList = freeOfContext y (map (hyp notFreeFacts) notFreeFacts)
  val _ = if concl inList = notFreeInContext (y,pr (p,pr (r,emp))) andalso gl_of (ThmWithPrf.InT inList) = notFreeFacts then ()
          else err "SyntaxCalculusKit: freeOfContext"
  val free = notFreeInContext (y,contextCode [Ident Fau qF])
  val hs = [fresh,free,qF]
  val () = derived hs (generalize D (x,y,p,q) (hyp hs fresh) (hyp hs free) (assumption D [hyp hs qF] 0)) all
in end;
