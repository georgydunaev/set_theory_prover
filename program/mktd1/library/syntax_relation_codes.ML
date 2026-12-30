(* The codes of the closed formulas about NotFreeCodes(x) and SubstitutionPairs(x,s), GitLab #8557 (plan 10, step 4.7).

   NotFreeCodesCode(t), SubstitutionPairsCode(t,u)   the codes of the class terms NotFreeCodes(x), SubstitutionPairs(x,s), for the
                                codes t, u of the class terms x, s,
   NotFreeUnaryStepCode(k,a), ..., SubstitutionUnaryStepCode(k,a), ...
                                the codes of the closed formulas that say how the members of the two classes are formed: one for each
                                rule of NotFreeClosed and SubstitutionClosed, by the kinds of its parts,
   LetterXCode, ..., ForAllVariableCode(v,p), IfRelatedCode(a,p,q,u), IfNotFreeCode(a,p,u)   short names for parts of these codes,
   ScopeCode(...)               the code of the formula ScopeSubstitution(x,s,y,A,p,q,SubstitutionPairs(x,s)),
   DerivesNotFreeSteps(D), DerivesSubstitutionSteps(D)   these closed formulas are provable from D.
   The formulas themselves are in syntax_step_shapes.ML. *)
use "mktd1/library/syntax_step_shapes.ML";
structure SyntaxRelationCodeKit =
struct
local
  open GlobVar ThmWithPrf SeqKit DunaevPairRules CardinalKit SyntaxCodeKit SyntaxRelationKit SyntaxRelationClosureKit SyntaxRuleKit SyntaxQuantifierKit SyntaxAxiomKit
       SyntaxNameKit SyntaxSchemaKit SyntaxCodeTermKit SyntaxProvabilityKit SyntaxSortKit SyntaxImageKit SyntaxStepKit SyntaxStepShapeKit
  val (vk,vt,vu) = (vari "k",vari "t",vari "u")
  val classSymbol = CodeDefinitions.symbolString
  fun formulaSymbol f = case f of EInject (HP (TpSymbol (s,_,_))) => s | _ => err "the symbol of a formula"
  val {defineAs = define, defined, ...} = CodeDefinitions.table ()
in
  (* the code of the class term, or of the formula, with the symbol of K, or of f, for the codes ts of its arguments *)
  fun operatorApplied K ts = pr (num (tagOf "operator"),pr (nameTerm (classSymbol K),listOf ts))
  fun predicateApplied f ts = pr (num (tagOf "predicate"),pr (nameTerm (formulaSymbol f),listOf ts))
  fun notFreeCodesCode t = codeSymbol "NotFreeCodesCode" [t]
  fun substitutionPairsCode (t,u) = codeSymbol "SubstitutionPairsCode" [t,u]
  val notFreeCodesDef = define "def_not_free_codes_code" "NotFreeCodesCode" [vt] (operatorApplied (notFreeCodes emp))
  val substitutionPairsDef = define "def_substitution_pairs_code" "SubstitutionPairsCode" [vt,vu] (operatorApplied (substitutionPairs (emp,emp)))
  (* the letters of the closed formulas. [WHY] A constant for each: written out, a letter has 10 symbols, and a formula with 8 letters would
     exceed the limit of a statement, 160 symbols *)
  val letterCodes = map (fn (s,symbol) => (s,(codeSymbol symbol [],define ("def_letter_" ^ s ^ "_code") symbol [] (fn _ => variableNamed s))))
    [("x","LetterXCode"),("y","LetterYCode"),("s","LetterSCode"),("p","LetterPCode"),("q","LetterQCode"),("u","LetterUCode"),
     ("v","LetterVCode"),("a","LetterACode"),("b","LetterBCode")]
  fun letterCode s = case List.find (fn (l,_) => l = s) letterCodes of SOME (_,(c,_)) => c | NONE => err ("no constant for the letter " ^ s)
  (* for all v, f, where v is the code of the variable; UniversalCode takes its name *)
  fun forAllCode (v,f) = codeSymbol "ForAllVariableCode" [v,f]
  val forAllDef = define "def_for_all_variable_code" "ForAllVariableCode" [vari "v",vari "p"]
    (fn [v,f] => pr (num (tagOf "forall"),pr (v,f)) | _ => err "ForAllVariableCode")
  fun boundCode t = codeSymbol "BoundVariableCode" [t]
  val boundDef = define "def_bound_variable_code" "BoundVariableCode" [vt] (fn [t] => pairCode (tagCode (tagOf "variable"),t) | _ => err "BoundVariableCode")
  val scopeName = codeSymbol "ScopeName" []
  val scopeNameDef = define "def_scope_name" "ScopeName" [] (fn _ => nameTerm (formulaSymbol (#at scopeSubstitution (List.tabulate (7,fn _ => emp)))))
  (* [WHY] The class of pairs is no argument: it is always the one of x and s, and with seven arguments the law that equal arguments give
     equal codes would exceed the limit of a statement, 160 symbols. *)
  fun scopeCode [x,s,y,a,p,q,r] = if r = substitutionPairsCode (x,s) then codeSymbol "ScopeCode" [x,s,y,a,p,q] else err "ScopeCode: another class"
    | scopeCode _ = err "ScopeCode"
  val scopeDef = define "def_scope_code" "ScopeCode" (map vari ["x","s","y","a","p","q"])
    (fn ts => pr (num (tagOf "predicate"),pr (scopeName,listOf (ts @ [substitutionPairsCode (hd ts,hd (tl ts))]))))
  (* [WHY] The classes in the next two are fixed by the letters x and s: every closed formula below is about these. *)
  val letterClasses = {notFree = notFreeCodesCode (letterCode "x"),substitution = substitutionPairsCode (letterCode "x",letterCode "s")}
  val relatedDef = define "def_if_related_code" "IfRelatedCode" (map vari ["a","p","q","u"])
    (fn [a,p,q,f] => implicationCode (memberCode (p,a),implicationCode (memberCode (q,a),
                       implicationCode (memberCode (pairCode (p,q),#substitution letterClasses),f)))
      | _ => err "IfRelatedCode")
  val freeDef = define "def_if_not_free_code" "IfNotFreeCode" (map vari ["a","p","u"])
    (fn [a,p,f] => implicationCode (memberCode (p,a),implicationCode (memberCode (p,#notFree letterClasses),f)) | _ => err "IfNotFreeCode")
  fun unequalCode (s,t) = negationCode (codeSymbol "EqualityCode" [s,t])
  val codes : (Class.Expression,Class.Expression) writing =
    {var = letterCode, member = memberCode, unequal = unequalCode, pair = pairCode, tag = tagCode, empty = emptySetCode, names = nameClass,
     notFree = notFreeCodesCode, substitution = substitutionPairsCode, scope = scopeCode, implies = implicationCode,
     bound = boundCode, all = fn (s,f) => forAllCode (letterCode s,f),
     related = fn (r,a,p,q,f) => if r = #substitution letterClasses then codeSymbol "IfRelatedCode" [a,p,q,f] else err "related: another class",
     isFree = fn (r,a,p,f) => if r = #notFree letterClasses then codeSymbol "IfNotFreeCode" [a,p,f] else err "isFree: another class"}

  (* the same for given code terms, where a code is written with pairs only, as the code terms are *)
  val atTerms : (Class.Expression,Class.Expression) writing =
    let val {var,member,unequal,pair,tag,empty,names,notFree,substitution,scope,bound = _,implies,all,related,isFree} = codes
    in {var = var, member = member, unequal = unequal, pair = pair, tag = tag, empty = empty, names = names, notFree = notFree,
        substitution = substitution, scope = scope, bound = fn t => pairCode (tagCode (tagOf "variable"),t), implies = implies, all = all,
        related = related, isFree = isFree} end

  (* ---- the kinds of formulas: symbol(tag, classes of the trees) ---- *)
  local
    val T = TreePart
    val classLetters = map vari ["a","b","c"]
    fun shaped prefix symbolPrefix suffix formula (kind,symbol,parts,tagged) =
      let val n = length (List.filter (fn p => p = T) parts)
          val name = symbolPrefix ^ symbol ^ suffix
          val cert = define ("def_" ^ prefix ^ kind) name ((if tagged then [vk] else []) @ List.take (classLetters,n))
            (fn ts => if tagged then formula (SOME (hd ts)) parts (tl ts) else formula NONE parts ts)
      in ((parts,tagged),(name,cert)) end
    val nullary = ("nullary_step_code","Nullary",[],true) and unary = ("unary_step_code","Unary",[T],true)
    val binary = ("binary_step_code","Binary",[T,T],true) and ternary = ("ternary_step_code","Ternary",[T,T,T],true)
    val symbol = ("symbol_step_code","Symbol",[NamePart,T],true) and variable = ("variable_step_code","Variable",[NamePart],true)
    val list = ("list_step_code","List",[T,T],false)
    val binders = [("binder_step_code","Binder",[VarPart,T],true),("named_binder_step_code","NamedBinder",[NamePart,VarPart,T],true),
                   ("binding_step_code","Binding",[VarPart,T,T],true)]
    val kinds = [nullary,unary,binary,ternary,symbol,variable,list] @ binders
    fun find kinds (parts,tag,trees) = case List.find (fn (key,_) => key = (parts,isSome tag)) kinds of
        SOME (_,(name,_)) => codeSymbol name ((case tag of SOME k => [k] | NONE => []) @ trees)
      | NONE => err "syntax_relation_codes.ML: no kind of step has these parts"
  in
    val notFreeKinds = map (shaped "not_free_" "NotFree" "StepCode" (notFreeFormula codes Other)) kinds
    val ownKinds = map (shaped "own_" "Own" "StepCode" (notFreeFormula codes Own)) binders
    val substitutionKinds = map (shaped "substitution_" "Substitution" "StepCode" (substitutionFormula codes)) kinds
    fun notFreeStepCode Own = find ownKinds | notFreeStepCode Other = find notFreeKinds
    val substitutionStepCode = find substitutionKinds
  end
  fun ownVariableCode (k,a) = codeSymbol "OwnVariableStepCode" [k,a]
  val ownVariableDef = define "def_own_variable_step_code" "OwnVariableStepCode" [vk,vari "a"]
    (fn [k,a] => ownVariableFormula codes k a | _ => err "OwnVariableStepCode")
  local
    fun scope name symbol which = (which,(codeSymbol symbol [],define name symbol [] (fn _ => scopeFormula codes which)))
  in
    val scopes = [scope "def_bound_scope_code" "BoundScopeCode" Bound,scope "def_part_scope_code" "PartScopeCode" NotFreeInPart,
                  scope "def_value_scope_code" "ValueScopeCode" NotFreeInValue]
    fun scopeStep which = #1 (#2 (valOf (List.find (fn (c,_) => c = which) scopes)))
  end
  val () = defineCodes (defined ())
  val () = defineCodeBy "ForAllVariableCode" (universalForm forAllDef)
  val () = uniform [("NotFreeCodesCode",([Term],Term)),("SubstitutionPairsCode",([Term,Term],Term)),
                    ("ScopeCode",([Term,Term,Term,Term,Term,Term],Formula))]

  (* ---- the formulas for the formation steps ---- *)
  fun partsOf ({domain,...} : step) = map partOf domain
  fun tagIn ({shape = Pair (Tag k,_),...} : step) = SOME k | tagIn _ = NONE
  fun treeSorts ({domain,...} : step) = List.filter isTree domain
  fun hasBinder st = List.exists (fn p => p = VarPart) (partsOf st)
  fun arguments (st : step) = (partsOf st,Option.map tagCode (tagIn st),map classCode (treeSorts st))
  (* [WHY] The empty list has no tag and no parts: its two formulas are written out. *)
  fun isEmptyList ({shape,...} : step) = shape = Empty
  fun notFreeStep which st = if isEmptyList st then notFreeFormula codes Other NONE [] [] else notFreeStepCode which (arguments st)
  fun substitutionStep st = if isEmptyList st then substitutionFormula codes NONE [] [] else substitutionStepCode (arguments st)
  fun ownVariableStep (st : step) = ownVariableCode (tagCode (valOf (tagIn st)),classCode (#result st))

  (* The premises "the formulas of the group are provable from D".
     [WHY] In groups: one conjunction of all would exceed the limit of a statement, 160 symbols. *)
  local
    val steps = indexed syntaxSteps
    fun split (_,[]) = [] | split (sts,(_,symbol,n) :: rest) = (symbol,List.take (sts,n)) :: split (List.drop (sts,n),rest)
    (* the groups of the formation steps (SyntaxStepKit.groups), with the word in their names *)
    fun word symbol = String.substring (symbol,size "Derives",size symbol - size "DerivesSteps")
    fun grouped prefix step groups = map (fn (w,sts) =>
      (("def_derives" ^ snake (prefix ^ w) ^ "_steps","Derives" ^ prefix ^ w ^ "Steps"),map (fn (i,st) => (i,step st)) sts)) groups
    val all = map (fn (symbol,sts) => (word symbol,sts)) (split (steps,SyntaxStepKit.groups))
    val binders = List.filter (not o null o #2) (map (fn (w,sts) => (w,List.filter (hasBinder o #2) sts)) all)
  in
    val notFreeGroups = grouped "NotFree" (notFreeStep Other) all
    val ownGroups = grouped "Own" (notFreeStep Own) binders
    val substitutionGroups = grouped "Substitution" substitutionStep all
    val scopeGroup = ("def_derives_scope_steps","DerivesScopeSteps")
    val ownVariables = List.filter (SyntaxRelationKit.isVariable o #2) steps
  end
  val scopeCases = [Bound,NotFreeInPart,NotFreeInValue]
  val scopeFormulas = map scopeStep scopeCases @ map (ownVariableStep o #2) ownVariables
  fun relation symbol D = EInject (HP (TpSymbol (symbol,false,[lo D])))
  fun defineGroup ((name,symbol),steps) = premise name symbol (map #2 steps) []
  val notFreeGroupDefs = map defineGroup (notFreeGroups @ ownGroups)
  val substitutionGroupDefs = map defineGroup substitutionGroups @ [premise (#1 scopeGroup) (#2 scopeGroup) scopeFormulas []]
  val derivesNotFreeSteps = relation "DerivesNotFreeSteps" and derivesSubstitutionSteps = relation "DerivesSubstitutionSteps"
  val notFreeStepsDef = premise "def_derives_not_free_steps" "DerivesNotFreeSteps" []
    (["DerivesSyntaxSteps","DerivesPairFacts"] @ map (#2 o #1) (notFreeGroups @ ownGroups))
  val substitutionStepsDef = premise "def_derives_substitution_steps" "DerivesSubstitutionSteps" []
    ("DerivesNotFreeSteps" :: map (#2 o #1) substitutionGroups @ [#2 scopeGroup])
end
end;
