(* T derives the true facts of SubstitutionPairs(x,s), GitLab #8557 (plan 10, step 4.7): thm_derives_substitution_pairs.
   [WHY] In T: see derives_not_free_codes.ML. *)
use "mktd1/library/derives_not_free_codes.ML";
local
  open GlobVar ThmWithPrf SeqKit DunaevPairRules CardinalKit SyntaxCodeKit LeastClassKit SyntaxRelationKit SyntaxRelationClosureKit SyntaxCodeTermKit SyntaxProvabilityKit
       SyntaxSortKit SyntaxStepKit SyntaxImageKit SyntaxInstanceKit SyntaxMemberKit SyntaxInequalityKit SyntaxStepShapeKit SyntaxRelationCodeKit SyntaxRelationMemberKit
  val (vs,vt,vu,vz) = (vari "s",vari "t",vari "u",vari "z")
  val (X,S) = (~1,~2)                                                                 (* the letters for x and s in a shape *)
  (* the formation step of each rule, with its number and the place of the rule: 0 for the variable x itself, 1 for others *)
  val ruleSteps = List.concat (map (fn (i,st) => if SyntaxRelationKit.isVariable st then [(i,st,0),(i,st,1)] else [(i,st,2)]) (indexed syntaxSteps))
  fun number tree sts = List.find (fn (_,(j,_)) => j = tree) (indexed sts)
in
  val thm_derives_substitution_pairs = law "thm_derives_substitution_pairs" [vD,vx,vs,vt,vu,vz] (fn [D,x,s,t,u,z] =>
      suppose [] (derivesSubstitutionSteps D) (fn steps =>
      suppose (gl_of steps) (conjAll [In x nameCodes,isCodeTerm (x,t),isCodeTerm (s,u)]) (fn given =>
        let
          val gl = gl_of given
          val steps = lift gl steps
          val [xName,xTerm,sTerm] = ClosureKit.splitAnd 3 given
          val conjuncts = ClosureKit.splitAnd (1 + length substitutionGroupDefs) (fwd (unf substitutionStepsDef [D]) steps)
          val notFreeSteps = hd conjuncts
          val [syntax,pairs] = List.take (ClosureKit.splitAnd (2 + length notFreeGroupDefs) (fwd (unf notFreeStepsDef [D]) notFreeSteps),2)
          val scopeFacts = ClosureKit.splitAnd (length scopeFormulas) (fwd (unf (List.last substitutionGroupDefs) [D]) (List.last conjuncts))
          fun scopeFact which = List.nth (scopeFacts,#1 (valOf (List.find (fn (_,c) => c = which) (indexed scopeCases))))
          fun ownVariableFact i = List.nth (scopeFacts,length scopeCases + #1 (valOf (number i ownVariables)))
          val r = substitutionPairsCode (t,u)
          val W = derivedClass (D,r)
          fun stepAt i = groupStep D substitutionStepsDef 1 substitutionGroupDefs (substitutionGroups @ [(scopeGroup,[])]) steps i
          fun names m = sortMember D (at syntax m) (Name,m)
          fun unequal yIn different = use (use (allE thm_derives_names_unequal [D,subject yIn,x]) (at pairs different))
            (ClosureKit.joinAnd [at yIn different,at xName different,different])
          (* Provable(D,<ScopeSubstitution(...)>) at the code terms yT, pT, qT of y, p, q, from either: the premise of the rule *)
          fun scopeAt sort yIn pIn qIn either (yT,pT,qT) =
            let
              val gl = gl_of yT val a = classCode sort val (tY,tP,tQ) = (codeTermOf yT,codeTermOf pT,codeTermOf qT)
              val goal = provable (D,scopeCode [t,u,tY,a,tP,tQ,r])
              val [xT,sT] = map (lift gl) [xTerm,sTerm]
              fun byRule which terms closedTerms fact facts =
                scopeRuleFor which (D,[],terms) closedTerms (at (scopeFact which) fact) facts
              fun closedAll fact ms = map closedByTerm (map (fn m => at m fact) ms)
              val (l,m) = dest_or (concl either)
              val h = hyp (l :: gl) l and h' = hyp (m :: gl) m
              fun inClass fact mem = sortMember D (at syntax fact) (sort,at mem fact)
              val bound =
                let
                  val (e1,e2) = (andE1 h,andE2 h)                                                  (* y = x, q = p *)
                  val [xT,sT,yT,pT,qT] = map (fn m => at m h) [xT,sT,yT,pT,qT]
                  val sameY = sameTerm (rw e1 (isCodeTerm (x,tY)) yT) xT                           (* tY = t *)
                  val sameQ = sameTerm (rw e2 (isCodeTerm (setOfCodeTerm pT,tQ)) qT) pT            (* tQ = tP *)
                  val [cX,cS,cP] = closedAll h [xT,sT,pT]
                  val th = byRule Bound [t,u,a,tP] [cX,cS,at (closedSort sort) h,cP] h
                             [memberAt (names (at xName h)) xT,memberAt (inClass h pIn) pT]
                in rw (eqSym sameQ) goal (rw (eqSym sameY) (provable (D,scopeCode [t,u,tY,a,tP,tP,r])) th) end
              val free =
                let
                  val different = andE1 h' val related = andE1 (andE2 h') and reason = andE2 (andE2 h')
                  val (pFree,sFree) = dest_or (concl reason)
                  fun conclude which fact lastFact =
                    let
                      val [xT,sT,yT,pT,qT] = map (fn m => at m fact) [xT,sT,yT,pT,qT]
                      val [cX,cS,cY,cP,cQ] = closedAll fact [xT,sT,yT,pT,qT]
                    in byRule which [t,u,tY,a,tP,tQ] [cX,cS,cY,at (closedSort sort) fact,cP,cQ] fact
                         [memberAt (names (at yIn fact)) yT,memberAt (inClass fact pIn) pT,memberAt (inClass fact qIn) qT,
                          pairAt (at (outOfClass (D,r) related) fact) pT qT,unequalAt (unequal (at yIn fact) (at different fact)) yT xT,lastFact] end
                  (* fact : c in NotFreeCodes(n), n a name with the code term nT *)
                  fun freeAt nIn nT cT fact =
                    let val c = subject fact
                    in memberAt (use (use (use (allE thm_derives_not_free_codes [D,setOfCodeTerm nT,codeTermOf nT,c]) (at notFreeSteps fact))
                         (andI (at nIn fact) (at nT fact))) fact) (at cT fact) end
                  val f = hyp (pFree :: gl_of h') pFree and g = hyp (sFree :: gl_of h') sFree
                in orE reason (conclude NotFreeInPart f (freeAt xName xT pT f)) (conclude NotFreeInValue g (freeAt yIn yT sT g)) end
            in orE either bound free end
          val closed = closedI letterNames (substitutionRules (x,s)) (substitutionClosure (x,s)) gl W (fn place => fn ts => fn facts =>
            let
              val (i,st as {domain,shape,result},kind) = List.nth (ruleSteps,place)
              val n = length domain
              val gl = if null facts then gl else gl_of (hd facts)
              val c = #result (List.nth (substitutionRules (x,s),place)) ts
              val found = [(X,xTerm),(S,sTerm)]
              fun by rule params order whole shape premises = memberByStep gl (D,c,r) shape found rule params order (lift gl whole) premises
            in case kind of
                 0 =>
                   let
                     val ownShape = Pair (Pair (Tag (valOf (tagIn st)),Part X),Part S)
                     val (sIn,params) = (List.nth (facts,1),([tagCode (valOf (tagIn st)),classCode result],map (lift gl) [closedTag (valOf (tagIn st)),closedSort result]))
                     val premises = [fn term => memberAt (at (names (hd facts)) (term X)) (term X),
                                     fn term => memberAt (at (sortMember D (lift gl syntax) (result,sIn)) (term S)) (term S)]
                     val set = pairIsSet (pairIsSet (lift gl (numeralSet (valOf (tagIn st)))) (in_set (hd facts))) (in_set sIn)
                   in intoClass (D,r) set (by ownVariableRuleAt params [X,S] (ownVariableFact i) ownShape premises) end
               | 1 =>
                   let
                     val y = hd facts val set = setOf [y] shape
                     val premises = [fn term => memberAt (at (names y) (term X)) (term 0),
                                     fn term => unequalAt (at (unequal y (List.nth (facts,1))) (term X)) (term 0) (term X)]
                   in intoClass (D,r) (pairIsSet set set)
                        (by (substitutionRuleFor st) (parameters gl st) [X,S,0] (stepAt i) (Pair (shape,shape)) premises) end
               | _ =>
                   let
                     val treeList = trees domain
                     fun imageLetter j = case List.find (fn (_,(k,_)) => j = k) (indexed treeList) of SOME (rank,_) => n + rank | NONE => j
                     fun image (Part j) = Part (imageLetter j) | image (Pair (a,b)) = Pair (image a,image b) | image s = s
                     val left = byName st val right = image left
                     fun relation j = List.nth (facts,length treeList + imageLetter j)
                     fun fact j = List.nth (facts,j)
                     fun part (j,sort) =
                       if not (isTree sort) then
                         (if sort = Var then [] else [fn term => memberAt (at (names (fact j)) (term X)) (term j)])
                       else if binds (partsOf st) j then
                         let val y = valOf (boundLetter domain) val q = imageLetter j
                         in [fn term => let val here = term X fun h k = at (fact k) here
                                        in scopeAt sort (h y) (h j) (h q) (at (relation j) here) (term y,term j,term q) end] end
                       else
                         let val q = imageLetter j
                             fun one k = fn term => memberAt (at (sortMember D (lift gl syntax) (sort,fact k)) (term X)) (term k)
                         in [one j,one q,fn term => pairAt (at (outOfClass (D,r) (relation j)) (term X)) (term j) (term q)] end
                     val order = X :: S :: List.concat (map (fn (j,sort) => if isTree sort then [j,imageLetter j] else [j]) (indexed domain))
                     val sorts = List.take (facts,n + length treeList)
                   in intoClass (D,r) (if null facts then lift gl (setOf [] (Pair (left,right))) else setOf sorts (Pair (left,right)))
                        (by (substitutionRuleFor st) (parameters gl st) order (stepAt i) (Pair (left,right)) (List.concat (map part (indexed domain)))) end
            end)
        in suppose gl (In z (substitutionPairs (x,s))) (fn m =>
             outOfClass (D,r) (into (use (allE thm_substitution_pairs_induction [x,s,W]) closed) m)) end))
    | _ => err "thm_derives_substitution_pairs")
end;

val _ = ThmWithPrf.InT thm_derives_substitution_pairs;
