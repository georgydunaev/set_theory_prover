(* T derives the true facts of NotFreeCodes(x) and SubstitutionPairs(x,s), GitLab #8557 (plan 10, step 4.7).

   NotFreeCodesCode(t), SubstitutionPairsCode(t,u)   the codes of the class terms NotFreeCodes(x), SubstitutionPairs(x,s), for the
                                codes t, u of the class terms x, s,
   NotFreeUnaryStepCode(k,a), ..., SubstitutionUnaryStepCode(k,a), ...
                                the codes of the closed formulas that say how the members of the two classes are formed: one for each
                                rule of NotFreeClosed and SubstitutionClosed, by the kinds of its parts,
   LetterXCode, ..., ForAllVariableCode(v,p), IfRelatedCode(a,p,q,u), IfNotFreeCode(a,p,u)   short names for parts of these codes,
   ScopeCode(...)               the code of the formula ScopeSubstitution(x,s,y,A,p,q,SubstitutionPairs(x,s)),
   DerivesNotFreeSteps(D), DerivesSubstitutionSteps(D)   these closed formulas are provable from D.
   [WHY] A rule with "y = x or ..." gives one closed formula for each case: T derives one of the cases, and which one depends on the code.
   [WHY] For the substitution under a binder the cases are three formulas about ScopeSubstitution, not three formulas for each binder.
   [WHY] The formulas are written once (SyntaxStepShapeKit), for codes and for the formulas themselves: the proofs at the end of this
   file, that the codes in the premises are the codes of theorems of T, use the second reading. *)
structure SyntaxStepShapeKit =
struct
local
  open SyntaxCodeKit
in
  (* the kinds of the parts of a code; a tree is a term, a formula or a list of terms *)
  datatype part = NamePart | VarPart | TreePart
  fun partOf Name = NamePart | partOf Var = VarPart | partOf _ = TreePart
  (* how the formulas are written: 'c for class terms, 'f for formulas *)
  type ('c,'f) writing =
    {var : string -> 'c, member : 'c * 'c -> 'f, unequal : 'c * 'c -> 'f, pair : 'c * 'c -> 'c, tag : int -> 'c, empty : 'c, names : 'c,
     notFree : 'c -> 'c, substitution : 'c * 'c -> 'c, scope : 'c list -> 'f,
     bound : 'c -> 'c,                                            (* the variable with this name, as a part of a code *)
     implies : 'f * 'f -> 'f, all : string * 'f -> 'f,
     related : 'c * 'c * 'c * 'c * 'f -> 'f,                      (* related (r,a,p,q,f): if p in a, q in a and (p,q) in r, then f *)
     isFree : 'c * 'c * 'c * 'f -> 'f}                            (* isFree (r,a,p,f): if p in a and p in r, then f *)
  datatype ('c,'f) premise = One of 'f | Related of 'c * 'c * 'c * 'c | Free of 'c * 'c * 'c
  type ('c,'f) rule = {letters : string list, premises : ('c,'f) premise list, result : 'f}
  (* own: the bound variable is x itself *)
  datatype case_ = Own | Other
  fun binds parts j = List.exists (fn p => p = VarPart) parts andalso j = length parts - 1
  fun codeOf (w : ('c,'f) writing) tag parts ts =
    let
      val args = ListPair.map (fn (VarPart,t) => #bound w t | (_,t) => t) (parts,ts)
      fun list [] = #empty w | list [t] = t | list (t :: ts) = #pair w (t,list ts)
    in case tag of SOME k => #pair w (k,list args) | NONE => list args end
  (* the class of each part, for the classes of the trees *)
  fun classesOf (w : ('c,'f) writing) parts trees =
    let fun go (TreePart :: ps,c :: cs) = c :: go (ps,cs)
          | go (_ :: ps,cs) = #names w :: go (ps,cs)
          | go ([],_) = []
    in go (parts,trees) end
  fun indexed xs = ListPair.zip (List.tabulate (length xs,fn i => i),xs)
  val isVariable = fn parts => parts = [NamePart]

  (* x is not free in the code with these parts *)
  fun notFreeRule (w : ('c,'f) writing) which tag parts trees (x,ts) =
    let
      fun part (j,(kind,(t,c))) =
        if kind = TreePart andalso not (which = Own andalso binds parts j) then Free (#notFree w x,c,t) else One (#member w (t,c))
    in {premises = map part (indexed (ListPair.zip (parts,ListPair.zip (ts,classesOf w parts trees))))
                   @ (if isVariable parts then [One (#unequal w (hd ts,x))] else []),
        result = #member w (codeOf w tag parts ts,#notFree w x)} end
  (* putting s for x takes the code with the parts ts to the code with the parts us *)
  fun substitutionRule (w : ('c,'f) writing) tag parts trees (x,s,ts,us) =
    let
      val r = #substitution w (x,s)
      val y = ListPair.foldl (fn (VarPart,t,_) => SOME t | (_,_,found) => found) NONE (parts,ts)
      fun part (j,(kind,((t,u),c))) = case kind of
          NamePart => [One (#member w (t,c))]
        | VarPart => []
        | TreePart => if binds parts j then [One (#scope w [x,s,valOf y,c,t,u,r])] else [Related (r,c,t,u)]
    in {premises = List.concat (map part (indexed (ListPair.zip (parts,ListPair.zip (ListPair.zip (ts,us),classesOf w parts trees)))))
                   @ (if isVariable parts then [One (#unequal w (hd ts,x))] else []),
        result = #member w (#pair w (codeOf w tag parts ts,codeOf w tag parts us),r)} end
  (* the variable x itself becomes s *)
  fun ownVariableRule (w : ('c,'f) writing) tag class (x,s) =
    {premises = [One (#member w (x,#names w)),One (#member w (s,class))],
     result = #member w (#pair w (#pair w (tag,x),s),#substitution w (x,s))}
  (* what makes ScopeSubstitution(x,s,y,A,p,q,SubstitutionPairs(x,s)) true: y = x and q = p, or x is not free in p, or y is not free in s *)
  datatype scopeCase = Bound | NotFreeInPart | NotFreeInValue
  fun scopeRule (w : ('c,'f) writing) which (x,s,y,a,p,q) =
    let val r = #substitution w (x,s)
    in case which of
         Bound => {premises = [One (#member w (x,#names w)),One (#member w (p,a))],result = #scope w [x,s,x,a,p,p,r]}
       | _ => {premises = [One (#member w (y,#names w)),Related (r,a,p,q),One (#unequal w (y,x)),
                           One (if which = NotFreeInPart then #member w (p,#notFree w x) else #member w (s,#notFree w y))],
               result = #scope w [x,s,y,a,p,q,r]} end

  (* ---- the closed formulas ---- *)
  fun closed (w : ('c,'f) writing) letters {premises,result} =
    List.foldr (fn (v,f) => #all w (v,f))
      (List.foldr (fn (One p,f) => #implies w (p,f) | (Related (r,a,p,q),f) => #related w (r,a,p,q,f)
                    | (Free (r,a,p),f) => #isFree w (r,a,p,f)) result premises) letters
  (* the letters of the parts, and of their images. [WHY] A code with a name as a part has one tree, so u is free for the name; each letter has
     a constant of its own below, so the letters are few. *)
  val treeLetters = [("p","q"),("u","v"),("a","b")]
  fun partLetters parts =
    let fun go (NamePart :: ps,ls) = ("u","u") :: go (ps,ls)
          | go (VarPart :: ps,ls) = ("y","y") :: go (ps,ls)
          | go (TreePart :: ps,l :: ls) = l :: go (ps,ls)
          | go _ = []
    in go (parts,treeLetters) end
  fun notFreeLetters which parts =
    "x" :: List.mapPartial (fn (VarPart,(l,_)) => if which = Own then NONE else SOME l | (_,(l,_)) => SOME l) (ListPair.zip (parts,partLetters parts))
  fun substitutionLetters parts = "x" :: "s" :: List.concat (map (fn (l,l') => if l = l' then [l] else [l,l']) (partLetters parts))
  fun notFreeFormula w which tag parts trees =
    let val ts = ListPair.map (fn (VarPart,(l,_)) => #var w (if which = Own then "x" else l) | (_,(l,_)) => #var w l) (parts,partLetters parts)
    in closed w (notFreeLetters which parts) (notFreeRule w which tag parts trees (#var w "x",ts)) end
  fun substitutionFormula w tag parts trees =
    let val ls = partLetters parts
    in closed w (substitutionLetters parts)
         (substitutionRule w tag parts trees (#var w "x",#var w "s",map (#var w o #1) ls,map (#var w o #2) ls)) end
  fun ownVariableFormula w tag class = closed w ["x","s"] (ownVariableRule w tag class (#var w "x",#var w "s"))
  fun scopeLetters Bound = ["x","s","a","p"] | scopeLetters _ = ["x","s","y","a","p","q"]
  fun scopeFormula w which =
    let val v = #var w in closed w (scopeLetters which) (scopeRule w which (v "x",v "s",v "y",v "a",v "p",v "q")) end
end
end;

structure SyntaxRelationCodeKit =
struct
local
  open GlobVar ThmWithPrf SeqKit CardinalKit SyntaxCodeKit SyntaxRelationKit SyntaxRelationClosureKit SyntaxRuleKit SyntaxQuantifierKit SyntaxAxiomKit
       SyntaxNameKit SyntaxSchemaKit SyntaxCodeTermKit SyntaxProvabilityKit SyntaxSortKit SyntaxImageKit SyntaxStepKit SyntaxStepShapeKit
  val (vk,vt,vu) = (vari "k",vari "t",vari "u")
  fun classSymbol t = case t of EInject (HC (CpSymbol (s,_,_))) => s | _ => err "the symbol of a class"
  fun formulaSymbol f = case f of EInject (HP (TpSymbol (s,_,_))) => s | _ => err "the symbol of a formula"
  val registered = ref ([] : (string * PedestalDefinitions.def_cert) list)
  fun define name symbol vs body =
    let val cert = PedestalDefinitions.new_class_definition {
          name = name, params = vs, extra_bound = [], lhs = codeSymbol symbol, rhs = fn ts => fn _ => body ts }
    in registered := (symbol,cert) :: !registered; cert end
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
      | NONE => err "syntax_code_relations.ML: no kind of step has these parts"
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
  val () = defineCodes (!registered)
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
  (* DerivesSteps -> _derives_steps *)
  fun snake w = String.translate (fn c => if Char.isUpper c then "_" ^ str (Char.toLower c) else str c) w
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
(* ---- the instances of the closed formulas, one rule for each kind ---- *)
structure SyntaxRelationStepKit =
struct
local
  open GlobVar ThmWithPrf SeqKit CardinalKit SyntaxCodeKit ClosureKit SyntaxCodeTermKit SyntaxProvabilityKit SyntaxSortKit SyntaxImageKit SyntaxInstanceKit
       SyntaxStepShapeKit SyntaxRelationCodeKit
  val instance = SeqKitBase.alias_rule "closed_formula_instance"
    ("D |- (the closed formula: for all x1..xn, if p1 then ... if pm then q),  D |- p1[t1..tn],  ...,  D |- pm[t1..tn],  " ^
     "where t1..tn are codes of closed class terms  ==>  D |- q[t1..tn];  D |- p is the formula Provable(D, code of p)")
in
  (* The rule at (D,parameters,terms), from closed, that the parameters and the terms are closed, from whole, the step, and from the premises. *)
  type stepRule = Class.Expression * Class.Expression list * Class.Expression list -> Thm list -> Thm -> Thm list -> Thm
  fun flat premises = List.concat (map (fn One f => [f] | Related (r,a,p,q) => [memberCode (p,a),memberCode (q,a),memberCode (pairCode (p,q),r)]
                                               | Free (r,a,p) => [memberCode (p,a),memberCode (p,r)]) premises)
  (* step params is the code of the closed formula, body params terms its body at the terms.
     [WHY] The proof is made once, at variables. It is the body of a proof alias and no named lemma: as one formula, with its quantifiers and
     a premise for each term, it would have up to 389 symbols, and the limit of a statement is 160. *)
  fun stepRule (params,terms) step (body : Class.Expression list -> Class.Expression list ->
                                      {premises : (Class.Expression,Class.Expression) premise list,result : Class.Expression}) : stepRule =
    let
      val vs = List.tabulate (1 + params + terms,fn _ => DefGen.fresh_var ())
      val (D,xs) = (EVar (hd vs),map EVar (tl vs))
      val (ps,ts) = (List.take (xs,params),List.drop (xs,params))
      val {premises,result} = body ps ts
      val given = map closedTermCode xs @ map (fn f => provable (D,f)) (step ps :: flat premises)
      val th = suppose [] (conjAll given) (fn h =>
        let val facts = splitAnd (length given) h
            val (closed,rest) = (map closedValue (List.take (facts,params + terms)),List.drop (facts,params + terms))
        in derive (gl_of h) D (List.take (closed,params)) (List.drop (closed,params)) (hd rest) (tl rest) result end)
      val th = List.foldr (fn (v,th) => allI v th) th vs
    in fn (D,ps,ts) => fn closed => fn whole => fn facts =>
         instance (fn given => use (freshAll th (D :: ps @ ts)) (joinAnd given)) (closed @ whole :: facts) end
end
end;

(* The proofs that a pair or a code with given parts is in one of the two classes, for the code terms of the parts. *)
structure SyntaxRelationMemberKit =
struct
local
  open GlobVar ThmWithPrf SeqKit CardinalKit SyntaxCodeKit ClosureKit SyntaxRelationKit SyntaxCodeTermKit SyntaxProvabilityKit SyntaxSortKit
       SyntaxStepKit SyntaxImageKit SyntaxInstanceKit SyntaxMemberKit SyntaxInequalityKit SyntaxStepShapeKit SyntaxRelationCodeKit SyntaxRelationStepKit
  fun relationParts f = case f of EInject (HP (TpSymbol (_,_,vals))) => map (fn EInject (HLO (VClass t)) => t | _ => err "relationParts") vals
    | _ => err "relationParts"
in
  fun subject m = #1 (dest_in (concl m))
  (* m : (c,t) in CodeTermPairs *)
  fun codeTermOf m = case subject m of EInject h => (case destCHOPair h of SOME (_,t) => t | NONE => err "a pair") | _ => err "a pair"
  fun setOfCodeTerm m = case subject m of EInject h => (case destCHOPair h of SOME (c,_) => c | NONE => err "a pair") | _ => err "a pair"
  (* fact : DerivesMember(D,(p,q),r) ==> Provable(D,<PairCode(t,u) is a member of r>), for the code terms t of p and u of q *)
  fun pairAt fact first second =
    memberAt fact (ruleAt pairPlace [setOfCodeTerm first,setOfCodeTerm second,codeTermOf first,codeTermOf second] [first,second])
  fun closedByTerm m = use (freshAll thm_code_term_closed [setOfCodeTerm m,codeTermOf m]) m
  fun closedTag k = closedByTerm (tagTerm k)
  fun closedSort Name = lem_name_codes_code_closed
    | closedSort Var = lem_name_codes_code_closed
    | closedSort SyntaxCodeKit.Term = lem_term_codes_code_closed
    | closedSort SyntaxCodeKit.Formula = lem_formula_codes_code_closed
    | closedSort Arguments = lem_argument_codes_code_closed
  (* fact : DerivesUnequal(D,c,d) ==> Provable(D,<t is not equal to u>), for the code terms t of c and u of d *)
  fun unequalAt fact first second =
    use (allE (at (fwd (unf def_derives_unequal_cert (relationParts (concl fact))) fact) first) [codeTermOf first,codeTermOf second])
        (both first second)
  (* steps : DerivesSyntaxSteps(D),  m : c in the class of a sort ==> DerivesMember(D,c,the code of this class); Var stands for the name *)
  fun sortMember D steps (sort,m) =
    let
      val steps = at steps m
      fun nameSteps () = List.nth (splitAnd 2 (fwd (unf def_derives_variable_steps_cert [D]) (variableFact D steps)),0)
      fun by law premise = use (use (freshAll law [D,subject m]) premise) m
    in case sort of
         Name => by thm_derives_name_codes (nameSteps ())
       | Var => by thm_derives_name_codes (nameSteps ())
       | SyntaxCodeKit.Term => by thm_derives_term_codes steps
       | SyntaxCodeKit.Formula => by thm_derives_formula_codes steps
       | Arguments => by thm_derives_argument_codes steps end
  (* The parts of a code: shape m : (c,t) in CodeTermPairs, where c has this shape. k gets the longest list of hypotheses, for each letter i of
     the shape a proof that some t_i is a code term of the part i, and t = the code term made of the t_i.
     found has the letters that are known before. *)
  fun parts gl found (shape,m) k =
    case shape of
      Part i =>
        (case List.find (fn (j,_) => i = j) found of
           SOME (_,known) => k (gl,found,sameTerm (lift gl m) (lift gl known))
         | NONE => k (gl,(i,m) :: found,eqRefl gl (codeTermOf m)))
    | Tag n => k (gl,found,sameTerm (lift gl m) (lift gl (tagTerm n)))
    | Empty => k (gl,found,sameTerm (lift gl m) (lift gl (ruleAt 0 [] [])))
    | Pair (a,b) => takeApart (lift gl m) (fn (first,second,eq) => parts (gl_of eq) found (a,first) (fn (gl,found,e1) =>
        parts gl found (b,second) (fn (gl,found,e2) =>
          let val (t,_) = dest_eq (concl eq) and (_,t1) = dest_eq (concl e1) and (_,t2) = dest_eq (concl e2)
              val half = rw (lift gl e1) (Eq t (pairCode (t1,codeTermOf second))) (lift gl eq)
          in k (gl,found,rw (lift gl e2) (Eq t (pairCode (t1,t2))) half) end)))
  (* DerivesMember(D,c,r), for a code c of this shape, from the rule for the kind of its step: closed, the parameters are closed; order, the
     letters whose code terms are the terms of the rule; whole, the step; facts, the premises, from the code terms of the letters. *)
  fun memberByStep gl (D,c,r) shape found (rule : stepRule) (params,closed) order whole facts =
    memberI gl (D,c,r) (fn m => parts (gl_of m) found (shape,m) (fn (gl,found,eq) =>
      let
        fun term i = case List.find (fn (j,_) => i = j) found of SOME (_,m) => lift gl m | NONE => err "memberByStep: no such letter"
        val terms = map term order
        val th = rule (D,params,map codeTermOf terms) (map (lift gl) closed @ map closedByTerm terms) (lift gl whole)
                   (map (fn fact => fact term) facts)
      in provableAt (D,r) eq th end))
  (* |- Provable(D,p) for the step number i of a group, from steps : the premise that is the conjunction of others and the groups *)
  fun groupStep D cert others groupDefs groups steps i =
    let
      val all = List.drop (splitAnd (others + length groupDefs) (fwd (unf cert [D]) steps),others)
      fun find (cert :: certs,(_,members) :: groups,th :: ths) =
            (case List.find (fn (_,(j,_)) => i = j) (indexed members) of
               SOME (place,_) => List.nth (splitAnd (length members) (fwd (unf cert [D]) th),place)
             | NONE => find (certs,groups,ths))
        | find _ = err "groupStep: no such step"
    in find (groupDefs,groups,all) end
  fun setOf facts =
    let fun go (Part i) = in_set (List.nth (facts,i)) | go (Tag k) = lift (gl ()) (numeralSet k) | go Empty = lift (gl ()) emptySet
          | go (Pair (a,b)) = pairIsSet (go a) (go b)
        and gl () = case facts of [] => [] | f :: _ => gl_of f
    in go end

  (* ---- the rules for the formation steps ---- *)
  local
    fun split tagged ps = if tagged then (SOME (hd ps),tl ps) else (NONE,ps)
    fun count parts tagged = (if tagged then 1 else 0) + length (List.filter (fn p => p = TreePart) parts)
    fun ownTerms x (VarPart :: ps,ts) = x :: ownTerms x (ps,ts) | ownTerms x (_ :: ps,t :: ts) = t :: ownTerms x (ps,ts) | ownTerms _ _ = []
    fun notFreeStepRule which (parts,tagged) =
      let val own = which = Own
          val terms = 1 + length parts - (if own then 1 else 0)
      in ((parts,tagged),stepRule (count parts tagged,terms)
           (fn ps => let val (tag,trees) = split tagged ps
                     in if null parts andalso not tagged then notFreeFormula codes Other NONE [] [] else notFreeStepCode which (parts,tag,trees) end)
           (fn ps => fn ts => let val (tag,trees) = split tagged ps
                              in notFreeRule atTerms which tag parts trees (hd ts,if own then ownTerms (hd ts) (parts,tl ts) else tl ts) end)) end
    (* the terms of the parts and of their images, from the terms in the order of substitutionLetters *)
    fun images (TreePart :: ps,p :: q :: ts) = (p,q) :: images (ps,ts) | images (_ :: ps,t :: ts) = (t,t) :: images (ps,ts) | images _ = []
    fun substitutionStepRule (parts,tagged) =
      ((parts,tagged),stepRule (count parts tagged,length (substitutionLetters parts))
        (fn ps => let val (tag,trees) = split tagged ps
                  in if null parts andalso not tagged then substitutionFormula codes NONE [] [] else substitutionStepCode (parts,tag,trees) end)
        (fn ps => fn (x :: s :: ts) =>
             let val (tag,trees) = split tagged ps val both = images (parts,ts)
             in substitutionRule atTerms tag parts trees (x,s,map #1 both,map #2 both) end | _ => err "substitutionStepRule"))
    fun find rules st = #2 (valOf (List.find (fn (key,_) => key = (partsOf st,isSome (tagIn st))) rules))
    val emptyList = ([],false)
    val notFree = map (notFreeStepRule Other) (emptyList :: map #1 notFreeKinds)
    val own = map (notFreeStepRule Own o #1) ownKinds
    val substitution = map substitutionStepRule (emptyList :: map #1 substitutionKinds)
    fun scopeTerms Bound [x,s,a,p] = (x,s,x,a,p,p) | scopeTerms _ [x,s,y,a,p,q] = (x,s,y,a,p,q) | scopeTerms _ _ = err "scopeTerms"
    val scope = map (fn which => (which,stepRule (0,length (scopeLetters which))
        (fn _ => scopeStep which) (fn _ => fn ts => scopeRule atTerms which (scopeTerms which ts)))) scopeCases
  in
    fun notFreeRuleFor Own = find own | notFreeRuleFor Other = find notFree
    val substitutionRuleFor = find substitution
    fun scopeRuleFor which = #2 (valOf (List.find (fn (c,_) => c = which) scope))
    val ownVariableRuleAt = stepRule (2,2)
      (fn [k,a] => ownVariableCode (k,a) | _ => err "ownVariableRuleAt")
      (fn [k,a] => (fn [x,s] => ownVariableRule atTerms k a (x,s) | _ => err "ownVariableRuleAt") | _ => err "ownVariableRuleAt")
  end
  (* the parameters of the rule for a formation step, and that they are closed *)
  fun parameters gl (st : step) =
    let val (_,tag,trees) = arguments st
    in ((case tag of SOME k => [k] | NONE => []) @ trees,
        map (lift gl) ((case tagIn st of SOME k => [closedTag k] | NONE => []) @ map closedSort (treeSorts st))) end
end
end;

(* ---- T derives the true facts of NotFreeCodes(x) ---- *)
local
  open GlobVar ThmWithPrf SeqKit CardinalKit SyntaxCodeKit LeastClassKit SyntaxRelationKit SyntaxRelationClosureKit SyntaxCodeTermKit SyntaxProvabilityKit
       SyntaxSortKit SyntaxStepKit SyntaxMemberKit SyntaxInequalityKit SyntaxStepShapeKit SyntaxRelationCodeKit SyntaxRelationMemberKit
  val (vc,vt) = (vari "c",vari "t")
  val letters = List.take (letterNames,3)
  val X = ~1                                                                          (* the letter for x in a shape *)
  (* the shape with x for the bound variable *)
  fun ownShape y (Part i) = if i = y then Part X else Part i
    | ownShape y (Pair (a,b)) = Pair (ownShape y a,ownShape y b)
    | ownShape _ s = s
in
  val thm_derives_not_free_codes = law "thm_derives_not_free_codes" [vD,vx,vt,vc] (fn [D,x,t,c] =>
      suppose [] (derivesNotFreeSteps D) (fn steps => suppose (gl_of steps) (And (In x nameCodes) (isCodeTerm (x,t))) (fn given =>
        let
          val gl = gl_of given
          val steps = lift gl steps and xName = andE1 given and xTerm = andE2 given
          val all = SyntaxCodeKit.syntaxSteps
          val conjuncts = ClosureKit.splitAnd (2 + length notFreeGroupDefs) (fwd (unf notFreeStepsDef [D]) steps)
          val (syntax,pairs) = (hd conjuncts,hd (tl conjuncts))
          val r = notFreeCodesCode t
          val W = derivedClass (D,r)
          fun stepAt groupsBefore i =
            groupStep D notFreeStepsDef 2 notFreeGroupDefs
              (if groupsBefore then notFreeGroups @ map (fn (n,_) => (n,[])) ownGroups else map (fn (n,_) => (n,[])) notFreeGroups @ ownGroups) steps i
          val closed = closedI letters (notFreeRules x) (notFreeClosure x) gl W (fn i => fn ts => fn facts =>
            let
              val st as {domain,...} = List.nth (all,i)
              val n = length domain
              val gl = if null facts then gl else gl_of (hd facts)
              val shape = byName st
              val sorts = List.take (facts,n)
              val relations = ListPair.zip (map #1 (trees domain),List.drop (facts,n))
              val c = fill ts shape
              (* gl : more hypotheses;  free j : DerivesMember(D,the part j,r), for the parts whose case is not own *)
              fun prove gl which free =
                let
                  val own = which = Own
                  val bound = boundLetter domain
                  val shape = if own then ownShape (valOf bound) shape else shape
                  val c = fill (if own then ListPair.map (fn (i,t) => if SOME i = bound then x else t) (List.tabulate (n,fn i => i),ts) else ts) (byName st)
                  val order = X :: List.filter (fn i => not (own andalso SOME i = bound)) (List.tabulate (n,fn i => i))
                  fun part (j,(sort,m)) =
                    let val here = own andalso SOME j = bound
                        val fact = sortMember D (lift gl syntax) (sort,if here then lift gl xName else lift gl m)
                    in (fn term => memberAt (at fact (term X)) (term (if here then X else j)))
                       :: (if isTree sort andalso not (own andalso binds (partsOf st) j)
                           then [fn term => memberAt (at (free j) (term X)) (term j)] else []) end
                  val premises = List.concat (map part (indexed (ListPair.zip (domain,sorts))))
                    @ (if SyntaxRelationKit.isVariable st then
                         let val y = hd ts
                             val unequal = use (use (freshAll thm_derives_names_unequal [D,y,x]) (lift gl pairs))
                                             (ClosureKit.joinAnd [lift gl (hd sorts),lift gl xName,lift gl (List.nth (facts,1))])
                         in [fn term => unequalAt (at unequal (term X)) (term 0) (term X)] end
                       else [])
                in memberByStep gl (D,c,r) shape [(X,xTerm)] (notFreeRuleFor which st) (parameters gl st) order (lift gl (stepAt (not own) i)) premises end
              fun member gl f = lift gl (outOfClass (D,r) f)
              val th =
                if not (hasBinder st) then prove gl Other (fn j => member gl (#2 (valOf (List.find (fn (k,_) => k = j) relations))))
                else
                  let
                    val last = n - 1 val either = #2 (List.last relations)
                    val (l,m) = dest_or (concl either)
                    val goal = derivesMember (D,c,r)
                    fun free gl f j = member gl (if j = last then f else #2 (valOf (List.find (fn (k,_) => k = j) relations)))
                    val e = hyp (l :: gl) l and f = hyp (m :: gl) m
                  in orE either (rw (eqSym e) goal (prove (gl_of e) Own (free (gl_of e) either))) (prove (gl_of f) Other (free (gl_of f) f)) end
            in intoClass (D,r) (setOf sorts shape) th end)
        in suppose gl (In c (notFreeCodes x)) (fn m =>
             outOfClass (D,r) (into (use (freshAll thm_not_free_codes_induction [x,W]) closed) m)) end))
    | _ => err "thm_derives_not_free_codes")
end;

(* ---- T derives the true facts of SubstitutionPairs(x,s) ---- *)
local
  open GlobVar ThmWithPrf SeqKit CardinalKit SyntaxCodeKit LeastClassKit SyntaxRelationKit SyntaxRelationClosureKit SyntaxCodeTermKit SyntaxProvabilityKit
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
          fun unequal yIn different = use (use (freshAll thm_derives_names_unequal [D,subject yIn,x]) (at pairs different))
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
                    in memberAt (use (use (use (freshAll thm_derives_not_free_codes [D,setOfCodeTerm nT,codeTermOf nT,c]) (at notFreeSteps fact))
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
             outOfClass (D,r) (into (use (freshAll thm_substitution_pairs_induction [x,s,W]) closed) m)) end))
    | _ => err "thm_derives_substitution_pairs")
end;

(* [WHY] As in syntax_code_inequality.ML: step 4 is about facts that T proves, so these facts must hold in T. *)
val _ = List.app (ignore o ThmWithPrf.InT) [thm_derives_not_free_codes,thm_derives_substitution_pairs];

(* [WHY] The premises DerivesNotFreeSteps(D) and DerivesSubstitutionSteps(D) speak about codes that are defined by their shape. This proves
   the closed formula of each of them in T, and checks that the code in the premise is the code of this formula by the rule EncAx. *)
structure SyntaxPremiseKit =
struct
local
  open GlobVar ThmWithPrf SeqKit CardinalKit SyntaxCodeKit LeastClassKit SyntaxRelationKit SyntaxRelationClosureKit SyntaxEncodingKit
       SyntaxSortKit SyntaxStepKit SyntaxImageKit SyntaxInstanceKit SyntaxMemberKit SyntaxStepShapeKit SyntaxRelationCodeKit
  fun scopeFormulaAt ts = #at scopeSubstitution ts
  fun flat premises = List.concat (map (fn One f => [f] | Related (r,a,p,q) => [In p a,In q a,In (pr (p,q)) r] | Free (r,a,p) => [In p a,In p r]) premises)
in
  (* tagCode 0 is the code term of the empty set, so the tag 0 is written as the empty set *)
  fun writing name : (Class.Expression,Truth.Expression) writing =
    {var = name, member = fn (t,K) => In t K, unequal = fn (a,b) => Neg (Eq a b), pair = pr, tag = fn 0 => emp | k => num k, empty = emp,
     names = nameCodes, notFree = notFreeCodes, substitution = substitutionPairs, scope = scopeFormulaAt,
     implies = fn (a,b) => Impl a b, all = fn (s,f) => Fa (vari s) f,
     bound = variableCode, related = fn (r,a,p,q,f) => Impl (In p a) (Impl (In q a) (Impl (In (pr (p,q)) r) f)),
     isFree = fn (r,a,p,f) => Impl (In p a) (Impl (In p r) f)}
  (* |- the closed formula with these letters: rule w is its body for the writing w, prove value facts proves the result from the premises
     at fresh variables. [WHY] The letters may be spelled like binders of the definitions that the proof unfolds. *)
  fun theorem letters rule prove =
    let
      val fresh = map (fn s => (s,EVar (DefGen.fresh_var ()))) letters
      fun value s = case List.find (fn (l,_) => l = s) fresh of SOME (_,t) => t | NONE => EVar (vari s)
      val {premises,result} = rule (writing value)
      val fs = flat premises
      fun go gl [] = let val th = prove value (map (hyp gl) fs) in if concl th = result then th else rw zero result th end
        | go gl (f :: rest) = impI (go (f :: gl) rest)
      fun variable (EVar v) = v | variable _ = err "theorem"
      val th = List.foldr (fn ((_,t),th) => allI (variable t) th) (go [] fs) fresh
    in List.foldr (fn (s,th) => allI (vari s) th) (allE th (map (EVar o vari) letters)) letters end
  fun check code th =
    let val _ = ThmWithPrf.InT th
        val coded = #2 (dest_eq (concl (evaluate (encFormula (concl th)))))
    in if null (gl_of th) andalso coded = #2 (dest_eq (concl (written code))) then ()
       else err "a premise is not the code of its formula" end
end
end;

local
  open GlobVar ThmWithPrf SeqKit CardinalKit SyntaxCodeKit LeastClassKit SyntaxRelationKit SyntaxRelationClosureKit SyntaxEncodingKit
       SyntaxSortKit SyntaxStepKit SyntaxImageKit SyntaxInstanceKit SyntaxMemberKit SyntaxStepShapeKit SyntaxRelationCodeKit SyntaxPremiseKit
  fun classes st = map (sortClass leastClasses) (treeSorts st)
  fun tagWritten st (w : (Class.Expression,Truth.Expression) writing) = Option.map (#tag w) (tagIn st)
  fun terms (w : (Class.Expression,Truth.Expression) writing) which parts =
    ListPair.map (fn (VarPart,(l,_)) => #var w (if which = Own then "x" else l) | (_,(l,_)) => #var w l) (parts,partLetters parts)
  fun notFreeTheorem which (i,st as {domain,...} : step) =
    let val parts = partsOf st
    in theorem (notFreeLetters which parts)
         (fn w => notFreeRule w which (tagWritten st w) parts (classes st) (#var w "x",terms w which parts))
         (fn value => fn facts =>
           let
             val x = value "x" and ts = terms (writing value) which parts
             (* the facts in the order of the rule: the sorts of the parts, then the premises about the trees *)
             fun go (_,[],rest,sorts,others) = List.rev sorts @ List.rev others @ rest
               | go (j,kind :: kinds,f :: rest,sorts,others) =
                   if kind <> TreePart then go (j + 1,kinds,rest,f :: sorts,others)
                   else if which = Own andalso binds parts j then
                     go (j + 1,kinds,rest,f :: sorts,orI1 (In (List.nth (ts,j)) (notFreeCodes x)) (eqRefl (gl_of f) x) :: others)
                   else
                     let val m = hd rest
                         val m = if binds parts j then orI2 (Eq (List.nth (ts,valOf (boundLetter domain))) x) m else m
                     in go (j + 1,kinds,tl rest,f :: sorts,m :: others) end
               | go _ = err "notFreeTheorem"
           in apply (notFreeClosure x) (freshAll thm_not_free_codes_closed [x]) (notFreeCodes x) i ts (go (0,parts,facts,[],[])) end) end
  val substitutionPlaces = List.concat (map (fn (i,st) => if SyntaxRelationKit.isVariable st then [(i,0),(i,1)] else [(i,2)]) (indexed syntaxSteps))
  fun placeOf key = #1 (valOf (List.find (fn (_,k) => k = key) (indexed substitutionPlaces)))
  fun bySubstitution (x,s) place ts facts =
    apply (substitutionClosure (x,s)) (freshAll thm_substitution_pairs_closed [x,s]) (substitutionPairs (x,s)) place ts facts
  fun openScope f = case concl f of
      EInject (HP (TpSymbol (_,_,vals))) => fwd (unf (#cert scopeSubstitution) (map (fn EInject (HLO (VClass t)) => t | _ => err "openScope") vals)) f
    | _ => err "openScope"
  fun substitutionTheorem (i,st : step) =
    let val parts = partsOf st val ls = partLetters parts
        val variable = SyntaxRelationKit.isVariable st
    in theorem (substitutionLetters parts)
         (fn w => substitutionRule w (tagWritten st w) parts (classes st) (#var w "x",#var w "s",map (#var w o #1) ls,map (#var w o #2) ls))
         (fn value => fn facts =>
           let
             val ts = map (value o #1) ls
             val us = List.mapPartial (fn (TreePart,(_,l)) => SOME (value l) | _ => NONE) (ListPair.zip (parts,ls))
             (* sorts of the parts, sorts of the images, the premises about the trees; for a binder all come from ScopeSubstitution *)
             fun go (_,[],_,a,b,c) = List.rev a @ List.rev b @ List.rev c
               | go (j,NamePart :: ks,f :: rest,a,b,c) = go (j + 1,ks,rest,f :: a,b,c)
               | go (j,VarPart :: ks,facts,a,b,c) = go (j + 1,ks,facts,hd (ClosureKit.splitAnd 4 (openScope (List.last facts))) :: a,b,c)
               | go (j,TreePart :: ks,facts,a,b,c) =
                   (if binds parts j then
                      case ClosureKit.splitAnd 4 (openScope (hd facts)) of
                        [_,p,q,either] => go (j + 1,ks,tl facts,p :: a,q :: b,either :: c)
                      | _ => err "substitutionTheorem"
                    else case facts of
                        p :: q :: m :: rest => go (j + 1,ks,rest,p :: a,q :: b,m :: c)
                      | _ => err "substitutionTheorem")
               | go _ = err "substitutionTheorem"
           in if variable then bySubstitution (value "x",value "s") (placeOf (i,1)) ts facts
              else bySubstitution (value "x",value "s") (placeOf (i,2)) (ts @ us) (go (0,parts,facts,[],[],[])) end) end
  fun ownVariableTheorem (i,st : step) =
    theorem ["x","s"] (fn w => ownVariableRule w (valOf (tagWritten st w)) (sortClass leastClasses (#result st)) (#var w "x",#var w "s"))
      (fn value => fn facts => bySubstitution (value "x",value "s") (placeOf (i,0)) [] facts)
  fun scopeTheorem which = theorem (scopeLetters which)
    (fn w => let val v = #var w in scopeRule w which (v "x",v "s",v "y",v "a",v "p",v "q") end)
    (fn value => fn facts =>
      let
        val [x,s,y,N,p,q] = map value ["x","s","y","a","p","q"]
        val r = substitutionPairs (x,s)
        fun scope (y,q) parts = bwd (unf (#cert scopeSubstitution) [x,s,y,N,p,q,r]) (ClosureKit.joinAnd parts)
        fun right (y,q) = And (Neg (Eq y x)) (And (In (pr (p,q)) r) (Or (In p (notFreeCodes x)) (In s (notFreeCodes y))))
      in case (which,facts) of
           (Bound,[xIn,pIn]) =>
             scope (x,p) [xIn,pIn,pIn,orI1 (right (x,p)) (andI (eqRefl (gl_of xIn) x) (eqRefl (gl_of xIn) p))]
         | (_,[yIn,pIn,qIn,related,different,free]) =>
             let val reason = if which = NotFreeInPart then orI1 (In s (notFreeCodes y)) free else orI2 (In p (notFreeCodes x)) free
             in scope (y,q) [yIn,pIn,qIn,orI2 (And (Eq y x) (Eq q p)) (ClosureKit.joinAnd [different,related,reason])] end
         | _ => err "scopeTheorem" end)
  val steps = indexed syntaxSteps
in
  val _ = List.app (fn (i,st) => check (notFreeStep Other st) (notFreeTheorem Other (i,st))) steps
  val _ = List.app (fn (i,st) => check (notFreeStep Own st) (notFreeTheorem Own (i,st))) (List.filter (hasBinder o #2) steps)
  val _ = List.app (fn (i,st) => check (substitutionStep st) (substitutionTheorem (i,st))) steps
  val _ = List.app (fn (i,st) => check (ownVariableStep st) (ownVariableTheorem (i,st))) ownVariables
  val _ = List.app (fn which => check (scopeStep which) (scopeTheorem which)) scopeCases
end;
