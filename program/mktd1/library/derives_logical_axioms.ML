(* T derives the true facts of LogicalAxiom(z), GitLab #8558 (plan 10, step 4.8): thm_derives_logical_axioms, from a lemma for each axiom.
   The closed formulas are in syntax_axiom_steps.ML. *)
use "mktd1/library/syntax_axiom_steps.ML";
use "mktd1/library/derives_substitution_pairs.ML";
local
  open GlobVar ThmWithPrf SeqKit DunaevPairRules CardinalKit SyntaxCodeKit SyntaxRelationKit SyntaxDerivationKit SyntaxRuleKit
       SyntaxQuantifierKit SyntaxAxiomKit SyntaxNameKit SyntaxSchemaKit SyntaxCodeTermKit SyntaxProvabilityKit SyntaxImageKit SyntaxSortKit
       SyntaxInstanceKit SyntaxMemberKit SyntaxStepShapeKit SyntaxRelationCodeKit SyntaxRelationStepKit SyntaxRelationMemberKit SyntaxAxiomStepKit
  val vz = vari "z"
  val substitutionPremises = 1 + length substitutionGroupDefs and notFreePremises = 2 + length notFreeGroupDefs
  (* the five names have code terms.  [WHY] Named (#29): the proof for each axiom cites them. *)
  val nameFacts = map (fn (name,isName) => DefGen.verify name
      (andE2 (fwd (elem def_big_domain_cert [codeTermPairs] (subject isName)) (subE thm_name_codes_have_code_terms isName))))
    [("lem_sethood_name_has_code_term",lem_sethood_name_is_name),("lem_equality_name_has_code_term",lem_equality_name_is_name),
     ("lem_at_most_one_name_has_code_term",lem_at_most_one_name_is_name),
     ("lem_exists_unique_name_has_code_term",lem_exists_unique_name_is_name),
     ("lem_description_name_has_code_term",lem_description_name_is_name)]
  fun withNameTerms gl k =
    let fun go (gl,[],ms) = k (map (lift gl) (List.rev ms))
          | go (gl,f :: fs,ms) = choose (lift gl f) (fn _ => fn m => go (gl_of m,fs,m :: ms))
    in go (gl,nameFacts,[]) end
  fun pairTerm first second =
    ruleAt pairPlace [setOfCodeTerm first,setOfCodeTerm second,codeTermOf first,codeTermOf second] [first,second]
  fun cases [k] th = k th
    | cases (k :: rest) th = let val (a,b) = dest_or (concl th) and g = gl_of th in orE th (k (hyp (a :: g) a)) (cases rest (hyp (b :: g) b)) end
    | cases [] _ = err "no case"
  fun chooseAll 0 k th = k th
    | chooseAll n k th = choose th (fn _ => chooseAll (n - 1) k)
  val rules = map (fn st as {names,used,...} : axiomStep =>
      (#symbol st,stepRule (length names,length used) (axiomStepCode st) (fn ns => fn ts =>
         let val {premises,result,...} = axiomRule atTerms (termsOfAxioms (byPlace names ns)) st (byPlace used ts)
         in {premises = premises,result = result} end))) (connectiveSteps @ schemaSteps)
  fun ruleFor symbol = #2 (valOf (List.find (fn (s,_) => s = symbol) rules))
  (* the facts "letter i in its sort" and the conditions of the axiom, from its instance *)
  fun factsOf (axiom as {letters,fresh,...} : axiom) sorted conditions =
    let
      val plain = plainLetters axiom
      val facts = ClosureKit.splitAnd (length plain + (if isSome fresh then 1 else 0)) sorted
      val ofFresh = case fresh of NONE => []
        | SOME (y,s,t) =>
            let val last = List.last facts
                val args = case concl last of EInject (HP (TpSymbol (_,_,vals))) => map (fn EInject (HLO (VClass t)) => t | _ => err "FreshForTerms") vals
                                            | _ => err "FreshForTerms"
            in ListPair.zip ([(SOME y,NONE),(SOME s,NONE),(SOME t,NONE),(NONE,SOME (NotFreeIn (s,y))),(NONE,SOME (NotFreeIn (t,y)))],
                             ClosureKit.splitAnd 5 (fwd (unf def_fresh_for_terms_cert args) last)) end
      val sorts = ListPair.zip (plain,facts) @ List.mapPartial (fn ((SOME i,_),f) => SOME (i,f) | _ => NONE) ofFresh
      val stated = conditionsOf axiom
      val all = ClosureKit.splitAnd (length stated + 1) conditions
      val conditionFacts = ListPair.zip (stated,all) @ List.mapPartial (fn ((_,SOME c),f) => SOME (c,f) | _ => NONE) ofFresh
    in (List.tabulate (length letters,fn i => #2 (valOf (List.find (fn (j,_) => i = j) sorts))),conditionFacts,List.last all) end
  (* DerivesAxiom(D,z) from  e : z = the form of this step,  sorts, conditions: the facts about its letters,
     steps : DerivesSubstitutionSteps(D),  whole : Provable(D,the closed formula of the step),  names : the code terms of the five names *)
  fun byAxiomStep (D,z) (st as {axiom,form,used,names,symbol,...} : axiomStep) (sorts,conditions) steps names5 whole e =
    let
      val ts = map subject sorts
      val same = eqTrans e (lift (gl_of e) (writtenForm false ts form))
      val iff = unf def_derives_axiom_cert [D,z]
    in bwd iff (generalize (vari "t") (fn t => suppose (gl_of e) (isCodeTerm (z,t)) (fn m =>
      parts (gl_of m) (map (fn (i,m) => (firstName + i,m)) (indexed names5))
        (shapeOfForm form,rw (at same m) (isCodeTerm (#2 (dest_eq (concl same)),t)) m) (fn (gl,found,eq) =>
        let
          fun term i = case List.find (fn (j,_) => i = j) found of SOME (_,m) => lift gl m | NONE => err "a letter that is not in the form"
          val steps = lift gl steps
          fun sort i = lift gl (List.nth (sorts,i))
          val notFreeSteps = hd (ClosureKit.splitAnd substitutionPremises (fwd (unf substitutionStepsDef [D]) steps))
          val (syntax,pairs) = case List.take (ClosureKit.splitAnd notFreePremises (fwd (unf notFreeStepsDef [D]) notFreeSteps),2) of
              [a,b] => (a,b) | _ => err "DerivesNotFreeSteps"
          fun sorted i = memberAt (sortMember D syntax (#2 (List.nth (#letters axiom,i)),sort i)) (term i)
          fun notFree y m cT = memberAt (use (use (use (allE thm_derives_not_free_codes [D,subject (sort y),codeTermOf (term y),subject m])
                                                   notFreeSteps) (both (sort y) (term y))) m) cT
          fun substituted x sT m pT qT =
            pairAt (use (use (use (allE thm_derives_substitution_pairs
                                     [D,subject (sort x),setOfCodeTerm sT,codeTermOf (term x),codeTermOf sT,subject m]) steps)
                             (ClosureKit.joinAnd [sort x,term x,sT])) m) pT qT
          fun condition (c,f) =
            let val f = lift gl f in case c of
              NotFreeIn (i,y) => [notFree y f (term i)]
            | Unequal (x,y) =>
                [unequalAt (use (use (allE thm_derives_names_unequal [D,subject (sort x),subject (sort y)]) pairs)
                              (ClosureKit.joinAnd [sort x,sort y,f])) (term x) (term y)]
            | Substituted (x,s,p,q) => [substituted x (term s) f (term p) (term q)]
            | FreshAt (x,y,p,q) =>
                let
                  val args = map (subject o sort) [x,y,p,q]
                  val [_,instance,free] = ClosureKit.splitAnd 3 (fwd (unf def_fresh_instance_cert args) f)
                  val [x',y',p',q'] = args
                  val pair = List.last (ClosureKit.splitAnd 5 (fwd (unf def_term_instance_cert [x',variableCode y',p',q']) instance))
                  fun bound i = pairTerm (lift gl (tagTerm (tagOf "variable"))) (term i)
                  val all = unf def_universal_code_cert [x',p']
                in [substituted x (bound y) pair (term p) (term q),
                    notFree y (rw (lift gl all) (In (#2 (dest_eq (concl all))) (notFreeCodes y')) free)
                      (pairTerm (lift gl (tagTerm (tagOf "forall"))) (pairTerm (bound x) (term p)))] end end
          val facts = map sorted used @ List.concat (map condition conditions)
          val ns = map (fn i => term (firstName + i)) names and ls = map term used
          val th = ruleFor symbol (D,map codeTermOf ns,map codeTermOf ls) (map closedByTerm (ns @ ls)) (lift gl whole) facts
        in rw (eqSym eq) (provable (D,axiomCode t)) th end)))) end
  (* the lemma for one axiom of a table *)
  fun derivesSchema (axiom as {symbol,letters,...} : axiom) =
    law2 ("lem_derives" ^ snake symbol) (vD,vz) (fn D => fn z =>
      suppose [] (derivesAxiomSteps D) (fn steps => suppose (gl_of steps) (axiomSymbol symbol z) (fn h =>
        withNameTerms (gl_of h) (fn names5 =>
          let
            val gl = gl_of (hd names5)
            val all = ClosureKit.splitAnd 4 (fwd (unf axiomStepsDef [D]) (lift gl steps))
            val (substitution,schemas) = (hd all,List.last all)
            val ns = map codeTermOf names5
            (* the steps of a group, each with "its formula is provable from D" *)
            fun members (sts : axiomStep list,th) = ListPair.zipEq (sts,ClosureKit.splitAnd (length sts) th)
            val group = if List.exists (fn a => #symbol a = symbol) axiomTable
              then ListPair.map (fn ((sts,_,places,cert),th) => members (sts,fwd (unf cert (D :: atPlaces places ns)) th))
                     (schemaGroups,ClosureKit.splitAnd 2 (use (allE schemas ns) (ClosureKit.joinAnd names5)))
              else ListPair.map (fn ((sts,_,cert),th) => members (sts,fwd (unf cert [D]) th)) (connectiveGroups,List.take (tl all,2))
            val mine = List.filter (fn (st : axiomStep,_) => #symbol (#axiom st) = symbol) (List.concat group)
          in chooseAll (length letters) (fn fact =>
               let val (sorts,conditions,forms) = factsOf axiom (andE1 fact) (andE2 fact)
               in cases (map (fn (st,whole) => fn e => byAxiomStep (D,z) st (map (fn f => at f e) sorts,map (fn (c,f) => (c,at f e)) conditions)
                                (at substitution e) (map (fn m => at m e) names5) (at whole e) e) mine) forms end)
               (fwd (unf (certOf symbol) [z]) (lift gl h)) end))))
in
  val connectiveLemmas = map derivesSchema connectiveAxioms
  val schemaLemmas = map derivesSchema axiomTable
  val thm_derives_logical_axioms = law2 "thm_derives_logical_axioms" (vD,vz) (fn D => fn z =>
    suppose [] (derivesAxiomSteps D) (fn steps => suppose (gl_of steps) (axiomSymbol "LogicalAxiom" z) (fn h =>
      let fun by lemma h = use (use (allE lemma [D,z]) (at steps h)) h
      in cases ((fn h => cases (map by connectiveLemmas) (fwd (unf def_propositional_axiom_cert [z]) h)) :: map by schemaLemmas)
           (fwd (unf def_logical_axiom_cert [z]) h) end)))
end;

val _ = ThmWithPrf.InT thm_derives_logical_axioms;
