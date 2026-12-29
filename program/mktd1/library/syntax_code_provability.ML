(* What is provable is provably provable, GitLab #8559 (plan 10, step 4.9): the third derivability condition, D3.

   DerivableSequentsCode(t), ProvableCode(s,t), TermInstanceCode(x,s,p,q), FreshInstanceCode(x,y,p,q)
                                the codes of the class term and the formulas with these symbols, for the codes of their arguments,
   LogicalAxiomStepCode, ...    the codes of thirteen closed formulas: each rule of a derivation holds of DerivableSequents(a), for every a;
                                TermInstance, FreshInstance and Provable follow from their parts,
   DerivesClosure(D)            these, and the formulas of DerivesContextSteps(D) and DerivesAxiomSteps(D), are provable from D.
   [WHY] The induction is on the derivable sequents, for the class of the sequents z such that T derives "z is derivable" at every code term
   of z. A letter that is not in the result of a rule (p in the detachment of q) gets a code term from the theorems of syntax_code_terms.ML.
   [WHY] The rule for axioms has a disjunction as a premise. It gives two closed formulas, because T derives one of the two cases. *)
use "mktd1/library/syntax_code_contexts.ML";
use "mktd1/library/syntax_code_axioms.ML";
structure SyntaxProvabilityCodeKit =
struct
local
  open GlobVar ThmWithPrf SeqKit DunaevPairRules CardinalKit SyntaxCodeKit SyntaxRelationKit SyntaxDerivationKit SyntaxRuleKit
       SyntaxQuantifierKit SyntaxAxiomKit SyntaxNameKit SyntaxSchemaKit SyntaxCodeTermKit SyntaxProvabilityKit SyntaxImageKit SyntaxSortKit
       SyntaxStepShapeKit SyntaxRelationCodeKit SyntaxContextCodeKit SyntaxAxiomStepKit
  val registered = ref ([] : (string * PedestalDefinitions.def_cert) list)
  fun define symbol vs body =
    let val cert = PedestalDefinitions.new_class_definition {
          name = "def" ^ snake symbol, params = vs, extra_bound = [], lhs = codeSymbol symbol, rhs = fn ts => fn _ => body ts }
    in registered := (symbol,cert) :: !registered; cert end
in
  fun sequentsCode t = codeSymbol "DerivableSequentsCode" [t]
  fun provableCode (s,t) = codeSymbol "ProvableCode" [s,t]
  fun termInstanceCode (x,s,p,q) = codeSymbol "TermInstanceCode" [x,s,p,q]
  fun freshInstanceCode (x,y,p,q) = codeSymbol "FreshInstanceCode" [x,y,p,q]
  val sequentsCodeDef = define "DerivableSequentsCode" [vari "t"] (operatorApplied (derivableSequents emp))
  val provableCodeDef = define "ProvableCode" (map vari ["s","t"]) (predicateApplied (provable (emp,emp)))
  val termInstanceCodeDef = define "TermInstanceCode" (map vari ["x","s","p","q"]) (predicateApplied (termInstance (emp,emp,emp,emp)))
  val freshInstanceCodeDef = define "FreshInstanceCode" (map vari ["x","y","p","q"]) (predicateApplied (freshInstance (emp,emp,emp,emp)))

  (* ---- the closed formulas, for codes and for the formulas themselves (as SyntaxStepShapeKit) ---- *)
  type ('c,'f) derivationWriting =
    {contexts : ('c,'f) contextWriting, terms : 'c, code : string * 'c list -> 'c, axiom : 'c -> 'f, sequents : 'c -> 'c,
     provable : 'c * 'c -> 'f, termInstance : 'c * 'c * 'c * 'c -> 'f, freshInstance : 'c * 'c * 'c * 'c -> 'f}
  local
    fun noName _ = err "a code of a derivation with a name"
    fun coded code : (Class.Expression,Class.Expression) derivationWriting =
      {contexts = codesOfContexts, terms = termClass, code = code, axiom = axiomCode, sequents = sequentsCode, provable = provableCode,
       termInstance = termInstanceCode, freshInstance = freshInstanceCode}
  in
    val codesOfDerivations = coded (codeTermAt noName)
    val termsOfDerivations = coded (#code (termsOfAxioms noName))                             (* the codes written with pairs *)
  end
  datatype derivationStep = LogicalAxiomStep | MemberAxiomStep | AssumptionStep | InclusionStep | DetachmentStep | DischargeStep | InstanceStep
                          | GeneralizationStep | WitnessStep | ChoiceOfNameStep | TermInstanceStep | FreshInstanceStep | ProvableStep
  (* The letters: a is the class of the axioms, u and v are contexts; then as in the rules. The v in ChoiceOfNameStep is the formula r. *)
  fun derivationLetters step = case step of
      LogicalAxiomStep => ["a","u","p"] | MemberAxiomStep => ["a","u","p"] | AssumptionStep => ["a","u","p"]
    | InclusionStep => ["a","u","v","p"] | DetachmentStep => ["a","u","p","q"] | DischargeStep => ["a","u","p","q"]
    | InstanceStep => ["a","u","x","s","p","q"] | GeneralizationStep => ["a","u","x","y","p","q"] | WitnessStep => ["a","u","x","s","p","q"]
    | ChoiceOfNameStep => ["a","u","x","y","p","q","v"] | TermInstanceStep => ["x","s","p","q"] | FreshInstanceStep => ["x","y","p","q"]
    | ProvableStep => ["a","p"]
  (* the premises have the order of the premises of the rule *)
  fun derivationRule (w : ('c,'f) writing) (k : ('c,'f) derivationWriting) step ts =
    let
      val isIn = #member w and pair = #pair w and lists = #contexts k
      fun derivable a (g,p) = isIn (pair (g,p),#sequents k a)
      fun context g = isIn (g,#contexts lists)
      fun formula p = isIn (p,#formulas lists)
      fun name x = isIn (x,#names w)
      fun two symbol (a,b) = #code k (symbol,[a,b])
      val implies = two "ImplicationCode" and all = two "UniversalCode" and some = two "ExistentialCode"
      val (premises,result) = case (step,ts) of
          (LogicalAxiomStep,[a,g,p]) => ([context g,formula p,#axiom k p],derivable a (g,p))
        | (MemberAxiomStep,[a,g,p]) => ([context g,formula p,isIn (p,a)],derivable a (g,p))
        | (AssumptionStep,[a,g,p]) => ([context g,formula p,isIn (pair (p,g),#pairs lists)],derivable a (g,p))
        | (InclusionStep,[a,g,h,p]) => ([context g,context h,formula p,#inclusion lists (g,h),derivable a (g,p)],derivable a (h,p))
        | (DetachmentStep,[a,g,p,q]) => ([context g,formula p,formula q,derivable a (g,implies (p,q)),derivable a (g,p)],derivable a (g,q))
        | (DischargeStep,[a,g,p,q]) => ([context g,formula p,formula q,derivable a (pair (p,g),q)],derivable a (g,implies (p,q)))
        | (InstanceStep,[a,g,x,s,p,q]) => ([context g,#termInstance k (x,s,p,q),derivable a (g,all (x,p))],derivable a (g,q))
        | (GeneralizationStep,[a,g,x,y,p,q]) =>
            ([context g,#freshInstance k (x,y,p,q),#notFreeIn lists (y,g),derivable a (g,q)],derivable a (g,all (x,p)))
        | (WitnessStep,[a,g,x,s,p,q]) => ([context g,#termInstance k (x,s,p,q),derivable a (g,q)],derivable a (g,some (x,p)))
        | (ChoiceOfNameStep,[a,g,x,y,p,q,r]) =>
            ([context g,formula r,#freshInstance k (x,y,p,q),#notFreeIn lists (y,g),isIn (r,#notFree w y),derivable a (g,some (x,p)),
              derivable a (pair (q,g),r)],derivable a (g,r))
        | (TermInstanceStep,[x,s,p,q]) =>
            ([name x,isIn (s,#terms k),formula p,formula q,isIn (pair (p,q),#substitution w (x,s))],#termInstance k (x,s,p,q))
        | (FreshInstanceStep,[x,y,p,q]) =>
            ([name y,#termInstance k (x,#bound w y,p,q),isIn (all (x,p),#notFree w y)],#freshInstance k (x,y,p,q))
        | (ProvableStep,[a,p]) => ([derivable a (#empty w,p)],#provable k (a,p))
        | _ => err "derivationRule"
    in {premises = map One premises,result = result} end
  val derivationSteps =
    map (fn (step,symbol) => (step,(codeSymbol symbol [],define symbol [] (fn _ =>
          closed codes (derivationLetters step) (derivationRule codes codesOfDerivations step (map letterCode (derivationLetters step)))))))
      [(LogicalAxiomStep,"LogicalAxiomStepCode"),(MemberAxiomStep,"MemberAxiomStepCode"),(AssumptionStep,"AssumptionStepCode"),
       (InclusionStep,"InclusionStepCode"),(DetachmentStep,"DetachmentStepCode"),(DischargeStep,"DischargeStepCode"),
       (InstanceStep,"InstanceStepCode"),(GeneralizationStep,"GeneralizationStepCode"),(WitnessStep,"WitnessStepCode"),
       (ChoiceOfNameStep,"ChoiceOfNameStepCode"),(TermInstanceStep,"TermInstanceStepCode"),(FreshInstanceStep,"FreshInstanceStepCode"),
       (ProvableStep,"ProvableStepCode")]
  val () = defineCodes (!registered)
  val () =
    let val T = SyntaxCodeKit.Term and F = SyntaxCodeKit.Formula
    in uniform [("DerivableSequentsCode",([T],T)),("ProvableCode",([T,T],F)),("TermInstanceCode",([T,T,T,T],F)),("FreshInstanceCode",([T,T,T,T],F))] end

  fun derivesClosure D = EInject (HP (TpSymbol ("DerivesClosure",false,[lo D])))
  val derivesClosureDef = premise "def_derives_closure" "DerivesClosure" (map (#1 o #2) derivationSteps) ["DerivesContextSteps","DerivesAxiomSteps"]

  (* |- t = the same code, where the three codes in the rules are written with pairs *)
  val withPairs = writtenBy (fn t => case t of
      EInject (HC (CpSymbol (symbol,_,vals))) =>
        if List.exists (fn s => s = symbol) ["ImplicationCode","UniversalCode","ExistentialCode"]
        then SOME (unf (certOf symbol) (map (fn EInject (HLO (VClass t)) => t | _ => err "a code") vals)) else NONE
    | _ => NONE)
  (* the shape of a code that is written with pairs, in the letters ts *)
  fun shapeIn ts t = case List.find (fn (_,u) => t = u) (indexed ts) of
      SOME (i,_) => Part i
    | NONE => (case List.find (fn k => t = num k) (List.tabulate (lastTag + 1,fn k => k)) of
                 SOME k => Tag k
               | NONE => let val (a,b) = pairParts t in Pair (shapeIn ts a,shapeIn ts b) end)
end
end;
val def_derives_closure_cert = SyntaxProvabilityCodeKit.derivesClosureDef;
val def_provable_code_cert = SyntaxProvabilityCodeKit.provableCodeDef;

local
  open GlobVar ThmWithPrf SeqKit DunaevPairRules CardinalKit SyntaxCodeKit LeastClassKit SyntaxRelationKit SyntaxDerivationKit SyntaxRuleKit
       SyntaxQuantifierKit SyntaxAxiomKit SyntaxNameKit SyntaxSchemaKit SyntaxCodeTermKit SyntaxProvabilityKit SyntaxImageKit SyntaxSortKit SyntaxInstanceKit SyntaxMemberKit
       SyntaxStepShapeKit SyntaxRelationCodeKit SyntaxRelationStepKit SyntaxRelationMemberKit SyntaxContextCodeKit SyntaxAxiomStepKit
       SyntaxRuleProofKit SyntaxProvabilityCodeKit
  val (va,vz,vl,vk,vp,vt) = (vari "a",vari "z",vari "l",vari "k",vari "p",vari "t")
  val splitAnd = ClosureKit.splitAnd and joinAnd = ClosureKit.joinAnd
  fun subject m = #1 (dest_in (concl m))
  val rules = map (fn (step,(code,_)) =>
    (step,stepRule (0,length (derivationLetters step)) (fn _ => code) (fn _ => derivationRule atTerms termsOfDerivations step))) derivationSteps
  fun ruleFor step = #2 (valOf (List.find (fn (s,_) => s = step) rules))
  (* steps : DerivesClosure(D) ==> DerivesContextSteps(D), DerivesAxiomSteps(D), and the thirteen formulas *)
  fun allSteps D steps = splitAnd (2 + length derivationSteps) (fwd (unf derivesClosureDef [D]) steps)
  fun step D steps kind = List.nth (allSteps D steps,2 + #1 (valOf (List.find (fn (_,(s,_)) => s = kind) (indexed derivationSteps))))
  val classClosed = law1 "lem_context_members_code_closed" vt (fn t =>
    suppose [] (closedTermCode t) (fn c => closedCode [closedValue c] (membersCode t)))
  (* k (for each of the facts "c is a name, a term, a formula or a context", a proof that some t is a code term of c) *)
  local
    val syntax = map (fn (name,th) => DefGen.verify name th)
      [("lem_term_codes_have_code_terms",andE1 (andE1 thm_syntax_codes_have_code_terms)),
       ("lem_formula_codes_have_code_terms",andE2 (andE1 thm_syntax_codes_have_code_terms))]
    val haveTerms = ListPair.zip ([nameCodes,contextCodes,termCodes,formulaCodes],thm_name_codes_have_code_terms :: thm_context_codes_have_code_terms :: syntax)
  in
    fun withTerms gl facts k =
      let
        fun go (gl,[],ms) = k (map (lift gl) (List.rev ms))
          | go (gl,f :: rest,ms) =
              let val (c,K) = dest_in (concl f)
                  val law = case List.find (fn (M,_) => K = M) haveTerms of SOME (_,th) => th | NONE => err "withTerms"
              in choose (andE2 (fwd (elem def_big_domain_cert [codeTermPairs] c) (subE (lift gl law) (lift gl f)))) (fn _ => fn m => go (gl_of m,rest,m :: ms)) end
      in go (gl,facts,[]) end
  end
  fun pairTerm first second =
    ruleAt pairPlace [setOfCodeTerm first,setOfCodeTerm second,codeTermOf first,codeTermOf second] [first,second]
  (* the code term of the code with this shape, from the code terms of its parts *)
  fun termOfShape gl term shape = case shape of
      Part i => term i | Tag n => lift gl (tagTerm n) | Empty => lift gl (ruleAt 0 [] [])
    | Pair (a,b) => pairTerm (termOfShape gl term a) (termOfShape gl term b)

  fun atTerms2 iff fact first second = use (allE (fwd iff fact) [codeTermOf first,codeTermOf second]) (both first second)
  (* What T derives under the hypotheses gl, for steps : DerivesClosure(D). In each function the proofs of facts come first, then the code terms. *)
  fun deriving gl D steps =
    let
      val steps = lift gl steps
      val (contextFacts,axiomFacts) = case allSteps D steps of a :: b :: _ => (a,b) | _ => err "DerivesClosure"
      val notFreeSteps = hd (splitAnd (3 + length contextSteps) (fwd (unf contextStepsDef [D]) contextFacts))
      val syntax = hd (splitAnd (2 + length notFreeGroupDefs) (fwd (unf notFreeStepsDef [D]) notFreeSteps))
      val substitutionSteps = hd (splitAnd 3 (fwd (unf axiomStepsDef [D]) axiomFacts))
      fun law th ts facts = List.foldl (fn (f,th) => use th f) (allE th ts) facts
      (* the instance of a step: others are the closed class terms before the code terms, with the proofs that they are closed *)
      fun instance kind (others,closed) ms facts =
        ruleFor kind (D,[],others @ map codeTermOf ms) (map (lift gl) closed @ map closedByTerm ms) (step D steps kind) facts
      fun sorted sort f m = memberAt (sortMember D syntax (sort,f)) m
      fun context f m = memberAt (law thm_derives_context_codes [D,subject f] [contextFacts,f]) m
      fun inList f pT gT = pairAt (law thm_derives_context_member_pairs [D,subject f] [contextFacts,f]) pT gT
      fun inclusion (gF,hF) f gT hT =
        let val ts = [D,subject gF,subject hF]
        in atTerms2 (unf derivesInclusionDef ts) (law thm_derives_context_inclusion ts [contextFacts,gF,f]) gT hT end
      fun notFreeIn (yF,gF) f yT gT =
        let val ts = [D,subject yF,subject gF]
        in atTerms2 (unf derivesNotFreeInContextDef ts) (law thm_derives_not_free_in_context ts [contextFacts,both yF gF,f]) yT gT end
      fun notFree yF f yT pT =
        memberAt (law thm_derives_not_free_codes [D,subject yF,codeTermOf yT,subject f] [notFreeSteps,both yF yT,f]) pT
      fun logical f pT =
        let val p = setOfCodeTerm pT
        in use (allE (fwd (unf derivesAxiomDef [D,p]) (law thm_derives_logical_axioms [D,p] [axiomFacts,f])) [codeTermOf pT]) pT end
      fun termInstance f (xT,sT,pT,qT) =
        let val (x,s) = (setOfCodeTerm xT,setOfCodeTerm sT) val args = [x,s,setOfCodeTerm pT,setOfCodeTerm qT]
        in case splitAnd 5 (fwd (unf def_term_instance_cert args) f) of
             [xF,sF,pF,qF,pair] =>
               instance TermInstanceStep ([],[]) [xT,sT,pT,qT]
                 [sorted Name xF xT,sorted SyntaxCodeKit.Term sF sT,sorted SyntaxCodeKit.Formula pF pT,sorted SyntaxCodeKit.Formula qF qT,
                  pairAt (law thm_derives_substitution_pairs [D,x,s,codeTermOf xT,codeTermOf sT,subject pair]
                            [substitutionSteps,joinAnd [xF,xT,sT],pair]) pT qT]
           | _ => err "TermInstance" end
      fun freshInstance f (xT,yT,pT,qT) =
        let
          val (x,y,p) = (setOfCodeTerm xT,setOfCodeTerm yT,setOfCodeTerm pT) val args = [x,y,p,setOfCodeTerm qT]
          fun bound m = pairTerm (lift gl (tagTerm (tagOf "variable"))) m
          val all = lift gl (withPairs (universalCode (x,p)))
        in case splitAnd 3 (fwd (unf def_fresh_instance_cert args) f) of
             [yF,sub,free] =>
               instance FreshInstanceStep ([],[]) [xT,yT,pT,qT]
                 [sorted Name yF yT,termInstance sub (xT,bound yT,pT,qT),
                  notFree yF (rw all (In (#2 (dest_eq (concl all))) (notFreeCodes y)) free) yT
                    (pairTerm (lift gl (tagTerm (tagOf "forall"))) (pairTerm (bound xT) pT))]
           | _ => err "FreshInstance" end
    in {context = context,sorted = sorted,inList = inList,inclusion = inclusion,notFreeIn = notFreeIn,notFree = notFree,logical = logical,
        termInstance = termInstance,freshInstance = freshInstance,instance = instance} end
in
  val lem_context_members_code_closed = classClosed
  (* for syntax_code_loeb.ML *)
  structure SyntaxDerivedFactKit = struct val deriving = deriving val termOfShape = termOfShape end

  (* If T derives p in a for each member p of E, then T derives z in DerivableSequents(a) for each derivable sequent z of E. *)
  val thm_derives_derivable_sequents = law "thm_derives_derivable_sequents" [vD,vari "E",va,vz] (fn [D,E,a,z] =>
      suppose [] (derivesClosure D) (fn steps =>
      suppose (gl_of steps) (And (closedTermCode a) (Fa vp (Impl (In (EVar vp) E) (derivesMember (D,EVar vp,a))))) (fn given =>
        let
          val r = sequentsCode a
          val classed = (D,r)
          val W = derivedClass classed
          val formula = SyntaxCodeKit.Formula
          val closed = rulesI (gl_of given) E W (fn i => fn ts => fn facts =>
            let
              fun f j = List.nth (facts,j)
              fun parts4 th = List.take (th,4)
              fun termParts j = parts4 (instanceParts (List.nth (ts,1)) (List.nth (ts,2)) (List.nth (ts,3)) (List.nth (ts,4)) (f j))
              fun nameParts j =
                let val args = List.take (tl ts,4)
                    val yF = hd (splitAnd 3 (fwd (unf def_fresh_instance_cert args) (f j)))
                in case (args,yF) of
                     ([x,y,p,q],_) => (case freshParts x y p q (f j) of xF :: _ :: pF :: qF :: _ => [xF,yF,pF,qF] | _ => err "FreshInstance")
                   | _ => err "FreshInstance" end
              (* "the letter is a context, a formula, a name, a term", for each letter of the rule *)
              val sorts = case i of
                  0 => [f 0,f 1] | 1 => [f 0,f 1] | 2 => [f 0,f 1,f 2] | 3 => [f 0,f 1,f 2] | 4 => [f 0,f 1,f 2]
                | 5 => f 0 :: termParts 1 | 6 => f 0 :: nameParts 1 | 7 => f 0 :: termParts 1 | _ => f 0 :: nameParts 2 @ [f 1]
              val c = #result (#rule (List.nth (nine E,i))) ts
              val whole = withPairs c
              val c' = #2 (dest_eq (concl whole))
              val shape = shapeIn ts c'
              val th = withTerms (gl_of (hd facts)) sorts (fn ms => memberI (gl_of (hd ms)) (D,c,r) (fn m =>
                parts (gl_of m) (indexed ms) (shape,rw (at whole m) (isCodeTerm (c',codeTermOf m)) m) (fn (gl,_,eq) =>
                  let
                    fun conclude gl kind premises =
                      let
                        val derived = deriving gl D steps
                        fun fact j = lift gl (f j) and sort j = lift gl (List.nth (sorts,j)) and term j = lift gl (List.nth (ms,j))
                        (* the premise number j of the rule, that a sequent is in W *)
                        fun sequent j =
                          let
                            val t = subject (f j) val same = withPairs t val t' = #2 (dest_eq (concl same))
                          in memberAt (rw (lift gl same) (derivesMember (D,t',r)) (outOfClass classed (fact j)))
                               (termOfShape gl term (shapeIn ts t')) end
                        val closedA = andE1 (lift gl given)
                      in #instance derived kind ([a],[closedA]) (List.tabulate (length ts,term))
                           (#context derived (sort 0) (term 0) :: premises (derived,fact,sort,term,sequent)) end
                    fun formulaAt (derived,sort,term) j = #sorted derived formula (sort j) (term j)
                    fun plain j (derived,_,sort,term,_) = formulaAt (derived,sort,term) j
                    val th = case i of
                        0 =>
                          let val either = lift gl (f 2) val (l,m) = dest_or (concl either) val g1 = l :: gl_of either and g2 = m :: gl_of either
                          in orE either
                               (conclude g1 LogicalAxiomStep (fn v as (derived,_,_,term,_) => [plain 1 v,#logical derived (hyp g1 l) (term 1)]))
                               (conclude g2 MemberAxiomStep (fn v as (_,_,sort,term,_) =>
                                  [plain 1 v,memberAt (use (allE (andE2 (lift g2 given)) [subject (sort 1)]) (hyp g2 m)) (term 1)])) end
                      | 1 => conclude gl AssumptionStep (fn v as (derived,fact,_,term,_) => [plain 1 v,#inList derived (fact 2) (term 1) (term 0)])
                      | 2 => conclude gl InclusionStep (fn v as (derived,fact,sort,term,sequent) =>
                               [#context derived (sort 1) (term 1),plain 2 v,#inclusion derived (sort 0,sort 1) (fact 3) (term 0) (term 1),sequent 4])
                      | 3 => conclude gl DetachmentStep (fn v as (_,_,_,_,sequent) => [plain 1 v,plain 2 v,sequent 3,sequent 4])
                      | 4 => conclude gl DischargeStep (fn v as (_,_,_,_,sequent) => [plain 1 v,plain 2 v,sequent 3])
                      | 6 => conclude gl GeneralizationStep (fn (derived,fact,sort,term,sequent) =>
                               [#freshInstance derived (fact 1) (term 1,term 2,term 3,term 4),
                                #notFreeIn derived (sort 2,sort 0) (fact 2) (term 2) (term 0),sequent 3])
                      | 8 => conclude gl ChoiceOfNameStep (fn v as (derived,fact,sort,term,sequent) =>
                               [plain 5 v,#freshInstance derived (fact 2) (term 1,term 2,term 3,term 4),
                                #notFreeIn derived (sort 2,sort 0) (fact 3) (term 2) (term 0),
                                #notFree derived (sort 2) (fact 4) (term 2) (term 5),sequent 5,sequent 6])
                      | _ => conclude gl (if i = 5 then InstanceStep else WitnessStep) (fn (derived,fact,_,term,sequent) =>
                               [#termInstance derived (fact 1) (term 1,term 2,term 3,term 4),sequent 2])
                  in provableAt classed eq th end)))
            in intoClass classed (resultSet i ts facts) th end)
        in suppose (gl_of given) (In z (derivableSequents E)) (fn m =>
             outOfClass classed (into (use (allE thm_derivable_sequents_induction [E,W]) closed) m)) end))
    | _ => err "thm_derives_derivable_sequents")

  (* k and t are the code terms of the list l and of the formula code p *)
  val thm_derives_provable = law "thm_derives_provable" [vD,vl,vk,vp,vt] (fn [D,l,k,p,t] =>
      suppose [] (derivesClosure D) (fn steps => suppose (gl_of steps) (And (isCodeTerm (l,k)) (isCodeTerm (p,t))) (fn terms =>
        suppose (gl_of terms) (provable (contextMembers l,p)) (fn h =>
          let
            val gl = gl_of h val steps = lift gl steps
            val (kT,pT) = (at (andE1 terms) h,at (andE2 terms) h)
            val a = membersCode k
            val closedA = use (allE lem_context_members_code_closed [k]) (closedByTerm kT)
            val members = generalize vp (fn q => suppose gl (In q (contextMembers l)) (fn m =>
              use (use (allE thm_derives_context_members [D,l,k,q]) (at (hd (allSteps D steps)) m)) (both (at kT m) m)))
            val fact = use (use (use (allE thm_derives_derivable_sequents [D,contextMembers l,a,pr (emp,p)]) steps) (both closedA members))
                         (fwd (provableIff (contextMembers l,p)) h)
          in #instance (deriving gl D steps) ProvableStep ([a],[closedA]) [pT] [pairAt fact (lift gl (ruleAt 0 [] [])) pT] end)))
    | _ => err "thm_derives_provable")

  (* D3. Its premise about l is the one that step 4.10 proves for the list of T. *)
  val thm_provable_is_provable = law "thm_provable_is_provable" [vl,vk,vp,vt] (fn [l,k,p,t] =>
      allE thm_derives_provable [contextMembers l,l,k,p,t]
    | _ => err "thm_provable_is_provable")
end;

val _ = List.app (ignore o ThmWithPrf.InT)
  [lem_context_members_code_closed,thm_derives_derivable_sequents,thm_derives_provable,thm_provable_is_provable];

(* [WHY] As in syntax_code_relations.ML: the closed formulas are proved in T, and their codes are the codes in the premise. *)
local
  open GlobVar ThmWithPrf SeqKit DunaevPairRules CardinalKit SyntaxCodeKit LeastClassKit SyntaxRelationKit SyntaxDerivationKit SyntaxRuleKit
       SyntaxQuantifierKit SyntaxAxiomKit SyntaxNameKit SyntaxSchemaKit SyntaxProvabilityKit SyntaxStepShapeKit SyntaxRelationCodeKit SyntaxPremiseKit SyntaxContextCodeKit
       SyntaxRuleProofKit SyntaxCalculusKit SyntaxProvabilityCodeKit
  val joinAnd = ClosureKit.joinAnd
  val formulas : (Class.Expression,Truth.Expression) derivationWriting =
    {contexts = formulasOfContexts, terms = termCodes, code = fn (symbol,ts) => #2 (dest_eq (concl (withPairs (codeSymbol symbol ts)))),
     axiom = axiomSymbol "LogicalAxiom", sequents = derivableSequents, provable = provable, termInstance = termInstance, freshInstance = freshInstance}
  (* the rule number i of SyntaxRuleProofKit.nine at the class a of the axioms, from premises in which the codes are written with pairs *)
  fun byRule i lemma (a,ts) facts =
    let
      val {premises,result,...} = #rule (List.nth (nine a,i))
      val S = derivableSequents a
      fun written (Member t,th) = rw (lift (gl_of th) (eqSym (withPairs t))) (In t S) th
        | written (_,th) = th
      val th = use (allE lemma (a :: ts)) (joinAnd (ListPair.map written (premises ts,facts)))
      val same = withPairs (result ts)
    in rw (lift (gl_of th) same) (In (#2 (dest_eq (concl same))) S) th end
  fun prove step ts facts = case (step,ts,facts) of
      (LogicalAxiomStep,[a,g,p],[gC,pF,h]) => byRule 0 lem_derivable_by_axiom (a,[g,p]) [gC,pF,orI1 (In p a) h]
    | (MemberAxiomStep,[a,g,p],[gC,pF,h]) => byRule 0 lem_derivable_by_axiom (a,[g,p]) [gC,pF,orI2 (axiomSymbol "LogicalAxiom" p) h]
    | (AssumptionStep,a :: ts,_) => byRule 1 lem_derivable_by_assumption (a,ts) facts
    | (InclusionStep,a :: ts,_) => byRule 2 lem_derivable_by_inclusion (a,ts) facts
    | (DetachmentStep,a :: ts,_) => byRule 3 lem_derivable_by_detachment (a,ts) facts
    | (DischargeStep,a :: ts,_) => byRule 4 lem_derivable_by_discharge (a,ts) facts
    | (InstanceStep,a :: ts,_) => byRule 5 lem_derivable_by_instance (a,ts) facts
    | (GeneralizationStep,a :: ts,_) => byRule 6 lem_derivable_by_generalization (a,ts) facts
    | (WitnessStep,a :: ts,_) => byRule 7 lem_derivable_by_witness (a,ts) facts
    | (ChoiceOfNameStep,a :: ts,_) => byRule 8 lem_derivable_by_choice_of_name (a,ts) facts
    | (TermInstanceStep,_,_) => bwd (unf def_term_instance_cert ts) (joinAnd facts)
    | (FreshInstanceStep,[x,y,p,_],[yF,sub,free]) =>
        bwd (unf def_fresh_instance_cert ts)
          (joinAnd [yF,sub,rw (lift (gl_of free) (eqSym (withPairs (universalCode (x,p))))) (In (universalCode (x,p)) (notFreeCodes y)) free])
    | (ProvableStep,[a,p],[m]) => bwd (provableIff (a,p)) m
    | _ => err "a step for derivations"
  fun stepTheorem step =
    let val letters = derivationLetters step
    in theorem letters (fn w => derivationRule w formulas step (map (#var w) letters)) (fn value => prove step (map value letters)) end
in
  val _ = List.app (fn (step,(code,_)) => check code (stepTheorem step)) derivationSteps
end;
