(* The premise DerivesAxiomSteps(D) speaks about theorems of T: each of its closed formulas is proved in T, and its code is the code in the
   premise, where the parameters are the code terms of the names. See syntax_premise_proofs.ML. *)
use "mktd1/library/syntax_axiom_steps.ML";
use "mktd1/library/syntax_premise_proofs.ML";
local
  open GlobVar ThmWithPrf SeqKit DunaevPairRules CardinalKit SyntaxCodeKit SyntaxRelationKit SyntaxDerivationKit SyntaxRuleKit
       SyntaxQuantifierKit SyntaxAxiomKit SyntaxNameKit SyntaxSchemaKit SyntaxCodeTermKit SyntaxImageKit SyntaxSortKit SyntaxStepShapeKit
       SyntaxRelationCodeKit SyntaxPremiseKit SyntaxAxiomStepKit
  fun subject m = #1 (dest_in (concl m))
  val nameSets = map (fn name => #2 (dest_eq (concl (writtenForm true [name] (L 0))))) symbolNames
  (* the code term of a name that is written with pairs *)
  fun termOfSet t = if t = emp then emptySetCode else if t = num 1 then tagCode 1 else let val (a,b) = pairParts t in pairCode (termOfSet a,termOfSet b) end
  val nameTerms = map termOfSet nameSets
  val formulas : (Class.Expression,Truth.Expression) axiomWriting =
    {classes = fn Name => nameCodes | sort => sortClass leastClasses sort, axiom = axiomSymbol "LogicalAxiom",
     code = fn (symbol,ts) =>
       let fun go shape = case shape of Part i => if i >= firstName then List.nth (nameSets,i - firstName) else List.nth (ts,i)
                 | Tag k => if k = 0 then emp else num k | Empty => emp | Pair (a,b) => pr (go a,go b)
       in go (shapeOf (symbol,length ts)) end}
  (* the disjunction of fs, from a proof of the member number i *)
  fun inject fs i th =
    let fun go ([_],_) = th
          | go (f :: rest,0) = orI1 (disjAll rest) th
          | go (f :: rest,i) = orI2 f (go (rest,i - 1))
          | go _ = err "inject"
    in go (fs,i) end
  fun variableTerm yName =
    let val y = #1 (dest_in (concl yName))
    in rw (unf def_variable_code_cert [y]) (In (variableCode y) termCodes) (use (allE thm_variable_code_is_term [y]) yName) end
  fun numberOf symbol table = valOf (Option.map #1 (List.find (fn (_,a : axiom) => #symbol a = symbol) (indexed table)))
  fun stepTheorem (st as {axiom,form,used,place,...} : axiomStep) =
    let val {symbol,letters,fresh,forms,conditions} = axiom
        val conditionList = allConditions axiom
    in theorem (map (letterOf axiom) used) (fn w =>
         let val {premises,result,...} = axiomRule w formulas st (#var w o letterOf axiom) in {premises = premises,result = result} end)
       (fn value => fn facts =>
         let
           val anyFormula = case facts of [] => thm_truth_code_is_formula | f :: _ => f
           val gl = gl_of anyFormula
           val sorts = ListPair.zip (used,facts)
           (* a letter that is not in the form: any formula will do *)
           fun sort i = case List.find (fn (j,_) => i = j) sorts of SOME (_,f) => f | NONE => anyFormula
           val ts = map (subject o sort) (List.tabulate (length letters,fn i => i))
           fun t i = List.nth (ts,i)
           fun go ([],[]) = []
             | go (FreshAt (x,y,p,q) :: cs,pair :: free :: rest) =
                 let val all = unf def_universal_code_cert [t x,t p]
                     val instance = bwd (unf def_term_instance_cert [t x,variableCode (t y),t p,t q])
                       (ClosureKit.joinAnd [sort x,variableTerm (sort y),sort p,sort q,pair])
                     val free = rw (lift gl (eqSym all)) (In (universalCode (t x,t p)) (notFreeCodes (t y))) free
                 in (FreshAt (x,y,p,q),bwd (unf def_fresh_instance_cert [t x,t y,t p,t q]) (ClosureKit.joinAnd [sort y,instance,free])) :: go (cs,rest) end
             | go (c :: cs,f :: rest) = (c,f) :: go (cs,rest)
             | go _ = err "the premises of an axiom"
           val conditionFacts = go (conditionList,List.drop (facts,length used))
           fun fact c = #2 (valOf (List.find (fn (d,_) => c = d) conditionFacts))
           val sorted = map sort (plainLetters axiom) @
             (case fresh of NONE => []
              | SOME (y,s,u) => [bwd (unf def_fresh_for_terms_cert [t y,t s,t u])
                                   (ClosureKit.joinAnd [sort y,sort s,sort u,fact (NotFreeIn (s,y)),fact (NotFreeIn (u,y))])])
           val same = lift gl (writtenForm true ts form)                                             (* the form = the same, with pairs *)
           val (code,z) = dest_eq (concl same)
           val body = andI (ClosureKit.joinAnd sorted)
             (ClosureKit.joinAnd (map fact (conditionsOf axiom) @ [inject (map (fn f => Eq z (exprCode ts f)) forms) place (eqSym same)]))
           fun exists i th = if i < 0 then th else
             let val vs = map #1 (List.drop (letters,i))
                 val f = List.foldr (fn (v,f) => Ex v f) (conditionsAt axiom z (List.take (ts,i) @ map EVar vs)) vs
             in exists (i - 1) (exI f (t i) th) end
           val schema = bwd (unf (certOf symbol) [z]) (exists (length letters - 1) body)
           val groups = "PropositionalAxiom" :: map #symbol axiomTable
           val logical = map (fn s => axiomSymbol s z) groups
         in bwd (unf def_logical_axiom_cert [z])
              (if List.exists (fn a => #symbol a = symbol) axiomTable then inject logical (1 + numberOf symbol axiomTable) schema
               else inject logical 0 (bwd (unf def_propositional_axiom_cert [z])
                      (inject (map (fn a => axiomSymbol (#symbol a) z) connectiveAxioms) (numberOf symbol connectiveAxioms) schema))) end) end
in
  val _ = List.app (fn st as {names,...} : axiomStep =>
    check (axiomStepCode st (map (fn i => List.nth (nameTerms,i)) names)) (stepTheorem st)) (connectiveSteps @ schemaSteps)
end;
