(* T derives the true facts about contexts, GitLab #8556 (plan 10, step 4.6).

   ContextMembers(g)            the class of the formula codes in the list g; D(l) of the plan,
   ContextCodesCode, ContextMemberPairsCode, ContextMembersCode(t), ContextInclusionCode(s,t), NotFreeInContextCode(s,t)
                                the codes of the class terms and formulas with these symbols, for the codes of their arguments,
   FirstMemberStepCode, ...     the codes of seven closed formulas about contexts,
   DerivesContextSteps(D)       these, the two for the formation of a context, and the formulas of DerivesNotFreeSteps are provable from D,
   DerivesInclusion(D,g,h), DerivesNotFreeInContext(D,y,g)
                                for all code terms s, t of the two sets the formula ContextInclusion(s,t), or NotFreeInContext(s,t), is provable from D.
   [WHY] ContextInclusion and NotFreeInContext have a universal quantifier, so T does not derive them by one rule for a member. The closed
   formulas say how they pass from a list to the list with one formula more, and the proofs are by induction on the list. *)
structure SyntaxContextCodeKit =
struct
local
  open GlobVar ThmWithPrf SeqKit DunaevPairRules CardinalKit SyntaxCodeKit SyntaxRelationKit SyntaxDerivationKit SyntaxRuleKit
       SyntaxQuantifierKit SyntaxAxiomKit SyntaxSchemaKit SyntaxCodeTermKit SyntaxProvabilityKit SyntaxSortKit SyntaxImageKit
       SyntaxStepShapeKit SyntaxRelationCodeKit
  val (vs,vt,vl) = (vari "s",vari "t",vari "l")
  val registered = ref ([] : (string * PedestalDefinitions.def_cert) list)
  fun define name symbol vs body =
    let val cert = PedestalDefinitions.new_class_definition {
          name = name, params = vs, extra_bound = [], lhs = codeSymbol symbol, rhs = fn ts => fn _ => body ts }
    in registered := (symbol,cert) :: !registered; cert end
  fun relation name args = EInject (HP (TpSymbol (name,false,map lo args)))
in
  fun contextMembers g = EInject (HC (CpSymbol ("ContextMembers",false,[lo g])))
  val contextMembersDef = PedestalDefinitions.new_class_definition {
    name = "def_context_members", params = [vl], extra_bound = [vari "p"],
    lhs = fn [g] => contextMembers g | _ => err "ContextMembers arity",
    rhs = fn [g] => (fn [p] => CKappa (ClassBound p (inContext (EVar p) g)) | _ => err "ContextMembers binder") | _ => err "ContextMembers argument" }

  val contextClass = codeSymbol "ContextCodesCode" [] and pairClass = codeSymbol "ContextMemberPairsCode" []
  fun membersCode t = codeSymbol "ContextMembersCode" [t]
  fun inclusionOf (s,t) = codeSymbol "ContextInclusionCode" [s,t]
  fun notFreeOf (s,t) = codeSymbol "NotFreeInContextCode" [s,t]
  val contextClassDef = define "def_context_codes_code" "ContextCodesCode" [] (operatorApplied contextCodes)
  val pairClassDef = define "def_context_member_pairs_code" "ContextMemberPairsCode" [] (operatorApplied contextMemberPairs)
  val membersCodeDef = define "def_context_members_code" "ContextMembersCode" [vt] (operatorApplied (contextMembers emp))
  val inclusionOfDef = define "def_context_inclusion_code" "ContextInclusionCode" [vs,vt] (predicateApplied (contextInclusion (emp,emp)))
  val notFreeOfDef = define "def_not_free_in_context_code" "NotFreeInContextCode" [vs,vt] (predicateApplied (notFreeInContext (emp,emp)))

  (* ---- the closed formulas, for codes and for the formulas themselves (as SyntaxStepShapeKit) ---- *)
  type ('c,'f) contextWriting = {formulas : 'c, contexts : 'c, pairs : 'c, members : 'c -> 'c, inclusion : 'c * 'c -> 'f, notFreeIn : 'c * 'c -> 'f}
  val codesOfContexts : (Class.Expression,Class.Expression) contextWriting =
    {formulas = formulaClass, contexts = contextClass, pairs = pairClass, members = membersCode, inclusion = inclusionOf, notFreeIn = notFreeOf}
  val formulasOfContexts : (Class.Expression,Truth.Expression) contextWriting =
    {formulas = formulaCodes, contexts = contextCodes, pairs = contextMemberPairs, members = contextMembers, inclusion = contextInclusion,
     notFreeIn = notFreeInContext}
  datatype contextStep = FirstMember | LaterMember | EmptyInclusion | LongerInclusion | EmptyNotFree | LongerNotFree | MemberOf
  fun contextLetters FirstMember = ["p","q"] | contextLetters LaterMember = ["p","q","u"] | contextLetters EmptyInclusion = ["q"]
    | contextLetters LongerInclusion = ["p","q","u"] | contextLetters EmptyNotFree = ["x"] | contextLetters LongerNotFree = ["x","p","q"]
    | contextLetters MemberOf = ["p","q"]
  fun contextRule (w : ('c,'f) writing) (k : ('c,'f) contextWriting) step ts =
    let
      val isIn = #member w and pair = #pair w
      fun inList (p,g) = isIn (pair (p,g),#pairs k)
      val (premises,result) = case (step,ts) of
          (FirstMember,[p,g]) => ([isIn (p,#formulas k),isIn (g,#contexts k)],inList (p,pair (p,g)))
        | (LaterMember,[p,q,g]) => ([isIn (p,#formulas k),isIn (q,#formulas k),isIn (g,#contexts k),inList (p,g)],inList (p,pair (q,g)))
        | (EmptyInclusion,[h]) => ([],#inclusion k (#empty w,h))
        | (LongerInclusion,[p,g,h]) => ([inList (p,h),#inclusion k (g,h)],#inclusion k (pair (p,g),h))
        | (EmptyNotFree,[x]) => ([],#notFreeIn k (x,#empty w))
        | (LongerNotFree,[x,p,g]) => ([isIn (p,#notFree w x),#notFreeIn k (x,g)],#notFreeIn k (x,pair (p,g)))
        | (MemberOf,[p,g]) => ([inList (p,g)],isIn (p,#members k g))
        | _ => err "contextRule"
    in {premises = map One premises,result = result} end
  val contextSteps =
    let fun step kind name symbol =
          (kind,(codeSymbol symbol [],define name symbol [] (fn _ =>
             closed codes (contextLetters kind) (contextRule codes codesOfContexts kind (map letterCode (contextLetters kind))))))
    in [step FirstMember "def_first_member_step_code" "FirstMemberStepCode",
        step LaterMember "def_later_member_step_code" "LaterMemberStepCode",
        step EmptyInclusion "def_empty_inclusion_step_code" "EmptyInclusionStepCode",
        step LongerInclusion "def_longer_inclusion_step_code" "LongerInclusionStepCode",
        step EmptyNotFree "def_empty_not_free_step_code" "EmptyNotFreeStepCode",
        step LongerNotFree "def_longer_not_free_step_code" "LongerNotFreeStepCode",
        step MemberOf "def_member_of_step_code" "MemberOfStepCode"] end
  fun contextStepCode kind = #1 (#2 (valOf (List.find (fn (k,_) => k = kind) contextSteps)))
  val () = defineCodes (!registered)
  val () = uniform [("ContextMembersCode",([SyntaxCodeKit.Term],SyntaxCodeKit.Term)),
                    ("ContextInclusionCode",([SyntaxCodeKit.Term,SyntaxCodeKit.Term],SyntaxCodeKit.Formula)),
                    ("NotFreeInContextCode",([SyntaxCodeKit.Term,SyntaxCodeKit.Term],SyntaxCodeKit.Formula))]

  fun derivesContextSteps D = relation "DerivesContextSteps" [D]
  val contextStepsDef = premise "def_derives_context_steps" "DerivesContextSteps"
    ([memberCode (emptySetCode,contextClass),pairStepCode (formulaClass,contextClass,contextClass)] @ map (#1 o #2) contextSteps) ["DerivesNotFreeSteps"]
  fun forTerms name symbol params code = PedestalDefinitions.new_pred_definition {
    name = name, params = map vari ("D" :: params), extra_bound = [vs,vt], lhs = relation symbol,
    rhs = fn [D,a,b] => (fn [s,t] => Fa s (Fa t (Impl (And (In (pr (a,EVar s)) codeTermPairs) (In (pr (b,EVar t)) codeTermPairs))
                                                  (provable (D,code (EVar s,EVar t))))) | _ => err symbol) | _ => err symbol }
  fun derivesInclusion (D,g,h) = relation "DerivesInclusion" [D,g,h]
  val derivesInclusionDef = forTerms "def_derives_inclusion" "DerivesInclusion" ["g","h"] inclusionOf
  fun derivesNotFreeInContext (D,y,g) = relation "DerivesNotFreeInContext" [D,y,g]
  val derivesNotFreeInContextDef = forTerms "def_derives_not_free_in_context" "DerivesNotFreeInContext" ["y","g"] notFreeOf
end
end;

val def_context_members_cert = SyntaxContextCodeKit.contextMembersDef;

(* ---- contexts and their members ---- *)
local
  open GlobVar ThmWithPrf SeqKit DunaevPairRules CardinalKit SyntaxCodeKit LeastClassKit SyntaxRelationKit SyntaxDerivationKit
       SyntaxMemberKit SyntaxContextCodeKit
  val (vp,vg,vh) = (vari "p",vari "g",vari "h")
  val memberClosure = conjunction contextMemberRules (fn W => unf def_context_member_closed_cert [W])
  val contextClosure = conjunction contextRules (fn W => unf def_context_closed_cert [W])
  fun subject m = #1 (dest_in (concl m))
  fun inclusionIff (g,h) = unf def_context_inclusion_cert [g,h]
  (* the inclusion, from: for each formula code p in g, p is in h *)
  fun inclusionI gl (g,h) prove =
    let val iff = inclusionIff (g,h) val (x,_) = dest_fora (rhsOf iff)
    in bwd iff (generalize x (fn p => suppose gl (And (In p formulaCodes) (inContext p g)) (prove p))) end
in
  fun longerContext pF gC = apply contextClosure thm_context_codes_closed contextCodes 1 [subject pF,subject gC] [pF,gC]
  fun firstInContext pF gC = apply memberClosure thm_context_member_pairs_closed contextMemberPairs 0 [subject pF,subject gC] [pF,gC]
  fun laterInContext pF qF gC m = apply memberClosure thm_context_member_pairs_closed contextMemberPairs 1
    [subject pF,subject qF,subject gC] [pF,qF,gC,m]
  val lem_context_member_parts = law2 "lem_context_member_parts" (vp,vg) (fn p => fn g =>
    suppose [] (inContext p g) (fn m =>
      let
        val (v,a,b) = (DefGen.fresh_var (),DefGen.fresh_var (),DefGen.fresh_var ())
        fun sorted (p,g) = And (In p formulaCodes) (In g contextCodes)
        val W = CKappa (ClassBound v (Fa a (Fa b (Impl (Eq (EVar v) (pr (EVar a,EVar b))) (sorted (EVar a,EVar b))))))
        (* the pair of p and g, two sets of these sorts *)
        fun inside pF gC =
          let val (p,g) = (subject pF,subject gC)
          in bwd (kappa_iff W (pr (p,g))) (andI (pairIsSet (in_set pF) (in_set gC))
               (allI a (allI b (suppose (gl_of pF) (Eq (pr (p,g)) (pr (EVar a,EVar b))) (fn e =>
                 let val parts = equalParts e
                 in andI (rw (andE1 parts) (In (EVar a) formulaCodes) (at pF e)) (rw (andE2 parts) (In (EVar b) contextCodes) (at gC e)) end))))) end
        val closed = closedI (List.take (letterNames,3)) contextMemberRules memberClosure [] W (fn i => fn _ => fn facts =>
          case (i,facts) of
            (0,[pF,gC]) => inside pF (longerContext pF gC)
          | (_,pF :: qF :: gC :: _) => inside pF (longerContext qF gC)
          | _ => err "lem_context_member_parts")
        val all = andE2 (fwd (kappa_iff W (pr (p,g))) (into (use (freshAll thm_context_member_pairs_induction [W]) closed) m))
      in use (allE all [p,g]) (eqRefl (gl_of m) (pr (p,g))) end))
  val thm_empty_context_inclusion = law1 "thm_empty_context_inclusion" vh (fn h =>
    inclusionI [] (emp,h) (fn p => fn m => botE (negE (at (freshAll lem_empty_context_no_member [p]) m) (andE2 m)) (inContext p h)))
  val thm_longer_context_inclusion = law3 "thm_longer_context_inclusion" (vp,vg,vh) (fn p => fn g => fn h =>
    suppose [] (And (inContext p h) (contextInclusion (g,h))) (fn a =>
      inclusionI (gl_of a) (pr (p,g),h) (fn q => fn m =>
        let
          val cases = use (freshAll lem_context_member_cases [q,p,g]) (andE2 m)
          val (first,later) = dest_or (concl cases)
          val e = hyp (first :: gl_of m) first and n = hyp (later :: gl_of m) later
        in orE cases (rw (eqSym e) (inContext q h) (at (andE1 a) e))
             (use (allE (at (fwd (inclusionIff (g,h)) (andE2 a)) n) [q]) (andI (at (andE1 m) n) n)) end)))
end;

(* ---- T derives the true facts about contexts ---- *)
local
  open GlobVar ThmWithPrf SeqKit DunaevPairRules CardinalKit SyntaxCodeKit LeastClassKit SyntaxRelationKit SyntaxDerivationKit
       SyntaxQuantifierKit SyntaxCodeTermKit SyntaxProvabilityKit SyntaxSortKit SyntaxImageKit SyntaxInstanceKit SyntaxMemberKit
       SyntaxStepShapeKit SyntaxRelationCodeKit SyntaxRelationStepKit SyntaxRelationMemberKit SyntaxContextCodeKit
  val (vc,vg,vh,vl,vp,vt,vs,vy) = (vari "c",vari "g",vari "h",vari "l",vari "p",vari "t",vari "s",vari "y")
  val rules = map (fn (kind,(code,_)) =>
    (kind,stepRule (0,length (contextLetters kind)) (fn _ => code) (fn _ => contextRule atTerms codesOfContexts kind))) contextSteps
  fun ruleFor kind = #2 (valOf (List.find (fn (k,_) => k = kind) rules))
  val contextClassClosed = DefGen.verify "lem_context_codes_code_closed" (closedCode [] contextClass)
  val contextClosure = conjunction contextRules (fn W => unf def_context_closed_cert [W])
  val memberClosure = conjunction contextMemberRules (fn W => unf def_context_member_closed_cert [W])
  (* steps : DerivesContextSteps(D) ==> DerivesNotFreeSteps(D), and the formula number i *)
  fun allSteps D steps = splitAnd (3 + length contextSteps) (fwd (unf contextStepsDef [D]) steps)
  fun step D steps kind = List.nth (allSteps D steps,3 + #1 (valOf (List.find (fn (_,(k,_)) => k = kind) (indexed contextSteps))))
  fun syntaxFact D steps = hd (splitAnd (2 + length notFreeGroupDefs) (fwd (unf notFreeStepsDef [D]) (hd (allSteps D steps))))
  (* the instance of a step at code terms, given as members of CodeTermPairs, from the premises *)
  fun instance D steps kind ms facts =
    ruleFor kind (D,[],map codeTermOf ms) (map closedByTerm ms) (step D steps kind) facts
  (* DerivesInclusion and DerivesNotFreeInContext are "for all code terms s of a and t of b, the formula code(s,t) is provable" *)
  fun forTermsI gl iff (a,b) prove =
    bwd iff (generalize vs (fn s => generalize vt (fn t =>
      suppose gl (And (isCodeTerm (a,s)) (isCodeTerm (b,t))) (fn h => prove (andE1 h) (andE2 h)))))
  fun atTermsOf iff fact first second =
    use (allE (at (fwd iff fact) first) [codeTermOf first,codeTermOf second]) (both first second)
  val emptyTerm = ruleAt 0 [] []
in
  val thm_derives_context_codes = law2 "thm_derives_context_codes" (vD,vg) (fn D => fn g =>
    suppose [] (derivesContextSteps D) (fn steps => suppose (gl_of steps) (In g contextCodes) (fn m =>
      let
        val classed = (D,contextClass)
        val W = derivedClass classed
        val closed = closedI (List.take (letterNames,2)) contextRules contextClosure (gl_of steps) W (fn i => fn _ => fn facts =>
          case facts of
            [pF,gW] =>
              let
                val steps = at steps pF
                val fact = use (freshAll thm_derives_pair [D,formulaClass,contextClass,contextClass,subject pF,subject gW])
                  (ClosureKit.joinAnd (map (fn th => at th pF) [lem_formula_codes_code_closed,contextClassClosed,contextClassClosed] @
                     [List.nth (allSteps D steps,2),sortMember D (syntaxFact D steps) (SyntaxCodeKit.Formula,pF),outOfClass classed gW]))
              in intoClass classed (pairIsSet (in_set pF) (in_set gW)) fact end
          | _ => intoClass classed emptySet
                   (byTerm (D,emp,emptySetCode,contextClass) (lift (gl_of steps) emptyTerm) (List.nth (allSteps D steps,1))))
      in outOfClass classed (into (use (freshAll thm_context_codes_induction [W]) closed) m) end)))

  val thm_derives_context_member_pairs = law2 "thm_derives_context_member_pairs" (vD,vc) (fn D => fn c =>
    suppose [] (derivesContextSteps D) (fn steps => suppose (gl_of steps) (In c contextMemberPairs) (fn m =>
      let
        val classed = (D,pairClass)
        val W = derivedClass classed
        val closed = closedI (List.take (letterNames,3)) contextMemberRules memberClosure (gl_of steps) W (fn i => fn ts => fn facts =>
          let
            val steps = at steps (hd facts) val gl = gl_of steps
            val syntax = syntaxFact D steps
            fun formula j = let val f = sortMember D syntax (SyntaxCodeKit.Formula,List.nth (facts,j)) in fn term => memberAt (at f (term j)) (term j) end
            fun context j = let val f = use (use (freshAll thm_derives_context_codes [D,List.nth (ts,j)]) steps) (List.nth (facts,j))
                            in fn term => memberAt (at f (term j)) (term j) end
            val sets = map in_set (if i = 0 then facts else List.take (facts,3))
            val (kind,shape,premises) =
              if i = 0 then (FirstMember,Pair (Part 0,Pair (Part 0,Part 1)),[formula 0,context 1])
              else (LaterMember,Pair (Part 0,Pair (Part 1,Part 2)),
                    [formula 0,formula 1,context 2,
                     fn term => pairAt (at (outOfClass classed (List.nth (facts,3))) (term 0)) (term 0) (term 2)])
            fun setAt (Part j) = List.nth (sets,j) | setAt (Pair (a,b)) = pairIsSet (setAt a) (setAt b) | setAt _ = err "a shape"
          in intoClass classed (setAt shape)
               (memberByStep gl (D,fill ts shape,pairClass) shape [] (ruleFor kind) ([],[]) (map #1 (indexed ts)) (step D steps kind) premises) end)
      in outOfClass classed (into (use (freshAll thm_context_member_pairs_induction [W]) closed) m) end)))

  (* the members of the list with the code term t *)
  val thm_derives_context_members = law "thm_derives_context_members" [vD,vl,vt,vp] (fn [D,l,t,p] =>
      suppose [] (derivesContextSteps D) (fn steps => suppose (gl_of steps) (And (isCodeTerm (l,t)) (In p (contextMembers l))) (fn h =>
        let
          val m = andE2 (fwd (elem def_context_members_cert [l] p) (andE2 h))
          val fact = use (use (freshAll thm_derives_context_member_pairs [D,pr (p,l)]) (at steps h)) m
        in memberI (gl_of h) (D,p,membersCode t) (fn pT =>
             let val lT = at (andE1 h) pT
             in instance D (at steps pT) MemberOf [pT,lT] [pairAt (at fact pT) pT lT] end) end))
    | _ => err "thm_derives_context_members")

  (* DerivesInclusion(D,g,h) and DerivesNotFreeInContext(D,y,g), by induction on the list g.
     premise g --> conclusion g for a context g, where conclusion g is "for all code terms of both, Provable(D,...)";
     empty sub, the conclusion for the empty list, and  longer (sub,pF,gC) ih, for the list <p,g>, from  ih : premise g --> conclusion g,
     for a proof sub of the premise. *)
  fun byList gl (premise,conclusion) g gC empty longer =
    let
      val v = DefGen.fresh_var ()
      fun P g = Impl (premise g) (conclusion g)
      val W = CKappa (ClassBound v (And (In (EVar v) contextCodes) (P (EVar v))))
      fun inside gC prove = let val g = subject gC
        in bwd (kappa_iff W g) (andI (in_set gC) (andI gC (suppose (gl_of gC) (premise g) prove))) end
      val emptyC = apply contextClosure thm_context_codes_closed contextCodes 0 [] []
      val closed = closedI (List.take (letterNames,2)) contextRules contextClosure gl W (fn _ => fn _ => fn facts =>
        case facts of
          [pF,gW] => let val both = andE2 (fwd (kappa_iff W (subject gW)) gW) val gC = andE1 both
                     in inside (longerContext pF gC) (fn sub => longer (sub,at pF sub,at gC sub) (at (andE2 both) sub)) end
        | _ => inside (lift gl emptyC) empty)
    in andE2 (andE2 (fwd (kappa_iff W g) (into (use (freshAll thm_context_codes_induction [W]) closed) gC))) end

  val thm_derives_context_inclusion = law3 "thm_derives_context_inclusion" (vD,vg,vh) (fn D => fn g => fn h =>
    suppose [] (derivesContextSteps D) (fn steps => suppose (gl_of steps) (In g contextCodes) (fn gC =>
      let
        fun iff g = unf derivesInclusionDef [D,g,h]
        fun goal (s,t) = provable (D,inclusionOf (s,t))
        fun included g sub m = use (allE (at (fwd (unf def_context_inclusion_cert [g,h]) sub) m) [subject (andE1 m)]) m
        fun empty sub = forTermsI (gl_of sub) (iff emp) (emp,h) (fn first => fn second =>
          let val same = sameTerm first (at emptyTerm first)
          in rw (eqSym same) (goal (codeTermOf first,codeTermOf second)) (instance D (at steps first) EmptyInclusion [second] []) end)
        fun longer (sub,pF,gC) ih =
          let
            val (p,g) = (subject pF,subject gC) val list = pr (p,g)
            val pIn = included list sub (andI pF (firstInContext pF gC))
            val shorter = use (freshAll thm_context_inclusion_cons [p,g]) (both pF gC)
            val rest = use ih (use (freshAll thm_context_inclusion_transitive [g,list,h]) (both shorter sub))
            val pFact = use (use (freshAll thm_derives_context_member_pairs [D,pr (p,h)]) (at steps sub)) pIn
          in forTermsI (gl_of sub) (iff list) (list,h) (fn first => fn second => takeApart first (fn (pT,gT,eq) =>
               let val hT = at second eq
               in rw (eqSym eq) (goal (codeTermOf first,codeTermOf second))
                    (instance D (at steps eq) LongerInclusion [pT,gT,hT] [pairAt (at pFact eq) pT hT,atTermsOf (iff g) rest gT hT]) end)) end
      in byList (gl_of gC) (fn g => contextInclusion (g,h),fn g => derivesInclusion (D,g,h)) g gC empty longer end)))

  val thm_derives_not_free_in_context = law3 "thm_derives_not_free_in_context" (vD,vy,vg) (fn D => fn y => fn g =>
    suppose [] (derivesContextSteps D) (fn steps => suppose (gl_of steps) (And (In y nameCodes) (In g contextCodes)) (fn given =>
      let
        val yName = andE1 given
        fun iff g = unf derivesNotFreeInContextDef [D,y,g]
        fun goal (s,t) = provable (D,notFreeOf (s,t))
        fun empty sub = forTermsI (gl_of sub) (iff emp) (y,emp) (fn first => fn second =>
          let val same = sameTerm second (at emptyTerm second)
          in rw (eqSym same) (goal (codeTermOf first,codeTermOf second)) (instance D (at steps first) EmptyNotFree [first] []) end)
        fun longer (sub,pF,gC) ih =
          let
            val (p,g) = (subject pF,subject gC) val list = pr (p,g)
            fun freeOf m = use (allE (at (fwd (unf def_not_free_in_context_cert [y,list]) sub) m) [setOfCodeTerm m]) m
            val pFree = freeOf (firstInContext pF gC)
            val shorter =
              let val iff = unf def_not_free_in_context_cert [y,g] val (x,_) = dest_fora (rhsOf iff)
              in bwd iff (generalize x (fn q => suppose (gl_of sub) (inContext q g) (fn m =>
                   freeOf (laterInContext (andE1 (use (freshAll lem_context_member_parts [q,g]) m)) (at pF m) (at gC m) m)))) end
            val rest = use ih shorter
          in forTermsI (gl_of sub) (iff list) (y,list) (fn yT => fn second => takeApart second (fn (pT,gT,eq) =>
               let
                 val yT = at yT eq
                 val free = use (use (use (freshAll thm_derives_not_free_codes [D,y,codeTermOf yT,p]) (hd (allSteps D (at steps eq))))
                                     (both (at yName eq) yT)) (at pFree eq)
               in rw (eqSym eq) (goal (codeTermOf yT,codeTermOf second))
                    (instance D (at steps eq) LongerNotFree [yT,pT,gT] [memberAt free pT,atTermsOf (iff g) rest yT gT]) end)) end
      in byList (gl_of given) (fn g => notFreeInContext (y,g),fn g => derivesNotFreeInContext (D,y,g)) g (andE2 given) empty longer end)))
end;

val _ = List.app (ignore o ThmWithPrf.InT)
  [lem_context_member_parts,thm_empty_context_inclusion,thm_longer_context_inclusion,thm_derives_context_codes,thm_derives_context_member_pairs,
   thm_derives_context_members,thm_derives_context_inclusion,thm_derives_not_free_in_context];

(* [WHY] As in syntax_code_relations.ML: the formulas of DerivesContextSteps(D) are proved in T, and their codes are the codes in the premise. *)
local
  open GlobVar ThmWithPrf SeqKit DunaevPairRules CardinalKit SyntaxCodeKit SyntaxRelationKit SyntaxDerivationKit SyntaxCodeTermKit
       SyntaxSortKit SyntaxImageKit SyntaxInstanceKit SyntaxStepShapeKit SyntaxPremiseKit SyntaxContextCodeKit
  fun byLaw law ts [] = freshAll law ts
    | byLaw law ts facts = use (freshAll law ts) (ClosureKit.joinAnd facts)
  fun prove kind ts facts = case (kind,ts,facts) of
      (FirstMember,_,[p,g]) => firstInContext p g
    | (LaterMember,_,[p,q,g,m]) => laterInContext p q g m
    | (EmptyInclusion,_,_) => byLaw thm_empty_context_inclusion ts facts
    | (LongerInclusion,_,_) => byLaw thm_longer_context_inclusion ts facts
    | (EmptyNotFree,_,_) => byLaw thm_not_free_in_empty_context ts facts
    | (LongerNotFree,[x,p,g],_) => byLaw thm_not_free_in_longer_context [x,p,g] facts
    | (MemberOf,[p,g],[m]) =>
        let val set = in_set (andE1 (use (freshAll lem_context_member_parts [p,g]) m)) in bwd (elem def_context_members_cert [g] p) (andI set m) end
    | _ => err "a step for contexts"
  fun stepTheorem kind =
    let val letters = contextLetters kind
    in theorem letters (fn w => contextRule w formulasOfContexts kind (map (#var w) letters)) (fn value => prove kind (map value letters)) end
  val longer = theorem ["p","q"]
    (fn w => {premises = [One (#member w (#var w "p",formulaCodes)),One (#member w (#var w "q",contextCodes))],
              result = #member w (#pair w (#var w "p",#var w "q"),contextCodes)})
    (fn _ => fn [p,g] => longerContext p g | _ => err "a step for contexts")
in
  val _ = check (memberCode (emptySetCode,contextClass)) (List.nth (ClosureKit.splitAnd 2 (fwd (unf def_context_closed_cert [contextCodes]) thm_context_codes_closed),0))
  val _ = check (pairStepCode (formulaClass,contextClass,contextClass)) longer
  val _ = List.app (fn (kind,(code,_)) => check code (stepTheorem kind)) contextSteps
end;
