(* The codes of the closed formulas about LogicalAxiom(z), GitLab #8558 (plan 10, step 4.8).

   ImplicationCodeTerm(a,b), ...   the code of the class term (tag,(s,t)), for the codes a, b of s, t: ImplicationCode(s,t) written with
                                pairs, as the code terms are; one for each symbol of a code in the axioms. When the code has the name of a symbol
                                as a part (SethoodCodeTerm(k,a)), the first argument k is the code of a class term for this name,
   LogicalAxiomCode(t)          the code of the formula LogicalAxiom(z), for the code t of the class term z,
   ImplicationAxiomStep1Code, ...   the code of the closed formula "for all letters of the right sorts, with the conditions of the axiom,
                                the form is a logical axiom": one for each form of each axiom,
   DerivesConnectiveAxiomSteps(D), DerivesNegationAxiomSteps(D), DerivesSchemaSteps(D,a,b), DerivesUniquenessSteps(D,b,c,d,e),
   DerivesAxiomSteps(D)         these closed formulas are provable from D; a, ..., e are the code terms of the five names,
   DerivesAxiom(D,z)            for each code term t of z, the formula LogicalAxiom(t) is provable from D.
   [WHY] The formulas and their proofs come from the tables of the axioms (syntax_derivations.ML, syntax_axioms.ML), by one program: a form
   added to a table needs no proof by hand.
   [WHY] The names of the five symbols are parameters: written out, a name with 14 letters is a term of 112 pairs. *)
use "mktd1/library/syntax_relation_codes.ML";
structure SyntaxAxiomStepKit =
struct
local
  open GlobVar ThmWithPrf SeqKit DunaevPairRules CardinalKit SyntaxCodeKit SyntaxRelationKit SyntaxDerivationKit SyntaxRuleKit
       SyntaxQuantifierKit SyntaxAxiomKit SyntaxNameKit SyntaxSchemaKit SyntaxCodeTermKit SyntaxProvabilityKit SyntaxImageKit SyntaxSortKit
       SyntaxStepShapeKit SyntaxRelationCodeKit
  val {define, defined, ...} = CodeDefinitions.table ()
  val relation = CodeDefinitions.relation
  fun distinct [] = [] | distinct (x :: xs) = x :: distinct (List.filter (fn y => y <> x) xs)
  fun placeIn xs x = let fun go (_,[]) = NONE | go (i,y :: ys) = if x = y then SOME i else go (i + 1,ys) in go (0,xs) end
in
  (* ---- the axioms of both tables, in one form ---- *)
  fun exprOf form =
    let fun two symbol (a,b) = C (symbol,[exprOf a,exprOf b])
    in case form of
         Letter i => L i | Falsity => C ("FalsityCode",[]) | Truth' => C ("TruthCode",[]) | NoConjunct => C ("EmptyConjunctionCode",[])
       | NoDisjunct => C ("EmptyDisjunctionCode",[]) | Not a => C ("NegationCode",[exprOf a]) | Implies ab => two "ImplicationCode" ab
       | Both' ab => two "ConjunctionCode" ab | Either' ab => two "DisjunctionCode" ab | Equivalent ab => two "BiconditionalCode" ab end
  val connectiveAxioms : axiom list = map (fn (symbol,forms) =>
      {symbol = symbol, letters = [(vari "p",Formula),(vari "q",Formula),(vari "r",Formula)], fresh = NONE, conditions = fn _ => [],
       forms = map exprOf forms})
    [implicationAxiom,conjunctionAxiom,disjunctionAxiom,negationAxiom,biconditionalAxiom]
  fun certOf symbol = PedestalDefinitions.lookup_cert ("def" ^ snake symbol)

  (* ---- the shapes of codes; the part 100 + i is the name number i ---- *)
  val symbolNames = [sethoodName,equalityName,atMostOneName,existsUniqueName,descriptionName]
  val symbolStrings = [sethoodString,equalityString] @ map PedestalDefinitions.binder_symbol ["def_at_most_one_binder","def_exists_unique_binder","def_description_binder"]
  val firstName = 100
  val lastTag = SyntaxCodeTermKit.lastTag
  val shapeOf = SyntaxCodeSubstitutionKit.remembered (fn (symbol,n) =>
    let
      val ts = List.tabulate (n,fn _ => EVar (DefGen.fresh_var ()))
      fun read t = if t = emp then Empty else
        case (placeIn ts t,placeIn symbolNames t,List.find (fn k => t = num k) (List.tabulate (lastTag + 1,fn k => k))) of
          (SOME i,_,_) => Part i
        | (_,SOME i,_) => Part (firstName + i)
        | (_,_,SOME k) => Tag k
        | _ => let val (a,b) = pairParts t in Pair (read a,read b) end
    in read (#2 (dest_eq (concl (unf (certOf symbol) ts)))) end) : string * int -> shape
  fun namesIn (Part i) = if i >= firstName then [i - firstName] else [] | namesIn (Pair (a,b)) = namesIn a @ namesIn b | namesIn _ = []
  (* the shape of a form in its letters *)
  fun shapeOfForm (L i) = Part i
    | shapeOfForm (C (symbol,parts)) =
        let fun put (Part i) = if i >= firstName then Part i else shapeOfForm (List.nth (parts,i))
              | put (Pair (a,b)) = Pair (put a,put b)
              | put s = s
        in put (shapeOf (symbol,length parts)) end
  fun lettersIn (L i) = [i] | lettersIn (C (_,parts)) = List.concat (map lettersIn parts)
  fun symbolsIn (L _) = [] | symbolsIn (C (symbol,parts)) = (symbol,length parts) :: List.concat (map symbolsIn parts)
  (* the code term with this shape *)
  fun termAt value shape = case shape of
      Part i => value i | Tag k => tagCode k | Empty => emptySetCode | Pair (a,b) => pairCode (termAt value a,termAt value b)

  (* ---- the conditions of an axiom, for its letters by their places ---- *)
  datatype condition = NotFreeIn of int * int                    (* the letter y is not free in t:  NotFreeIn (t,y) *)
                     | Unequal of int * int
                     | Substituted of int * int * int * int      (* q is p with s for x:  Substituted (x,s,p,q) *)
                     | FreshAt of int * int * int * int          (* FreshInstance(x,y,p,q) *)
  fun stated ts condition =
    let fun t i = List.nth (ts,i)
    in case condition of
         NotFreeIn (i,y) => In (t i) (notFreeCodes (t y))
       | Unequal (x,y) => Neg (Eq (t x) (t y))
       | Substituted (x,s,p,q) => In (pr (t p,t q)) (substitutionPairs (t x,t s))
       | FreshAt (x,y,p,q) => freshInstance (t x,t y,t p,t q) end
  (* [WHY] The table gives a condition as a formula of its letters. Its parts are found by comparison with every possible condition: so a
     condition that this program does not know stops the loading. *)
  fun conditionsOf ({letters,conditions,...} : axiom) =
    let
      val n = length letters
      val ts = map (EVar o #1) letters
      val places = List.tabulate (n,fn i => i)
      val pairs = List.concat (map (fn i => map (fn j => (i,j)) places) places)
      val fours = if n < 4 then [] else [Substituted (0,1,2,3),FreshAt (0,1,2,3)]
      val all = map NotFreeIn pairs @ map Unequal pairs @ fours
    in map (fn f => case List.find (fn c => stated ts c = f) all of
              SOME c => c | NONE => err "syntax_axiom_steps.ML: a condition that is not known") (conditions ts) end
  (* the conditions, with those in FreshForTerms(y,s,t) *)
  fun allConditions (axiom as {fresh,...} : axiom) =
    conditionsOf axiom @ (case fresh of NONE => [] | SOME (y,s,t) => [NotFreeIn (s,y),NotFreeIn (t,y)])

  (* ---- the steps: one for each form ---- *)
  type axiomStep = {axiom : axiom, place : int, form : expr, used : int list, names : int list, symbol : string}
  fun stepsOf (axiom as {symbol,forms,letters,...} : axiom) : axiomStep list =
    map (fn (i,form) =>
      let val found = lettersIn form
          val step = if length forms = 1 then "StepCode" else "Step" ^ Int.toString (i + 1) ^ "Code"
      in {axiom = axiom, place = i, form = form, used = List.filter (fn i => isSome (placeIn found i)) (List.tabulate (length letters,fn i => i)),
          names = distinct (namesIn (shapeOfForm form)), symbol = symbol ^ step} end) (indexed forms)
  val connectiveSteps = List.concat (map stepsOf connectiveAxioms)
  val schemaSteps = List.concat (map stepsOf axiomTable)
  (* the letter of the closed formula for a letter of the axiom *)
  fun letterOf ({letters,...} : axiom) i = case toString (#1 (List.nth (letters,i))) of "t" => "v" | "r" => "u" | s => s
  and toString v = case List.find (fn s => vari s = v) ["x","y","s","t","u","p","q","r"] of SOME s => s | NONE => err "a letter of an axiom"

  (* how the forms are written: the class of a sort, the code with a symbol, LogicalAxiom *)
  type ('c,'f) axiomWriting = {classes : sort -> 'c, code : string * 'c list -> 'c, axiom : 'c -> 'f}
  fun formAt (k : ('c,'f) axiomWriting) value form =
    let fun go (L i) = value i | go (C (symbol,parts)) = #code k (symbol,map go parts) in go form end
  (* the premises and the result of the closed formula, for the letters value i *)
  fun axiomRule (w : ('c,'f) writing) (k : ('c,'f) axiomWriting) ({axiom,form,used,...} : axiomStep) value : ('c,'f) rule =
    let
      val {letters,...} = axiom
      fun sorted i = [#member w (value i,#classes k (#2 (List.nth (letters,i))))]
      fun condition c = case c of
          NotFreeIn (i,y) => [#member w (value i,#notFree w (value y))]
        | Unequal (x,y) => [#unequal w (value x,value y)]
        | Substituted (x,s,p,q) => [#member w (#pair w (value p,value q),#substitution w (value x,value s))]
        | FreshAt (x,y,p,q) => [#member w (#pair w (value p,value q),#substitution w (value x,#bound w (value y))),
                                #member w (#code k ("UniversalCode",[value x,value p]),#notFree w (value y))]
    in {letters = map (letterOf axiom) used, premises = map One (List.concat (map sorted used @ map condition (allConditions axiom))),
        result = #axiom k (formAt k value form)} end

  (* ---- the codes ---- *)
  val nameParams = map vari ["k","m","n"] and partParams = map vari ["a","b","c"]
  val codeSymbols =
    distinct (("UniversalCode",2) :: List.concat (map (symbolsIn o #form) (connectiveSteps @ schemaSteps)))
  fun codeTermAt names (symbol,ts) = codeSymbol (symbol ^ "Term") (map names (namesIn (shapeOf (symbol,length ts))) @ ts)
  val codeTermDefs = map (fn (symbol,n) =>
      let val shape = shapeOf (symbol,n) val m = length (namesIn shape)
      in define (symbol ^ "Term") (List.take (nameParams,m) @ List.take (partParams,n))
           (fn ts => termAt (fn i => if i >= firstName then hd ts else List.nth (ts,m + i)) shape) end) codeSymbols
  fun axiomCode t = codeSymbol "LogicalAxiomCode" [t]
  val axiomCodeDef = define "LogicalAxiomCode" [vari "t"] (predicateApplied (axiomSymbol "LogicalAxiom" emp))
  fun classOfSort Name = nameClass | classOfSort sort = SyntaxStepKit.classCode sort
  (* names i : the code of a class term for the name number i *)
  fun codesOfAxioms names : (Class.Expression,Class.Expression) axiomWriting =
    {classes = classOfSort, code = codeTermAt names, axiom = axiomCode}
  fun termsOfAxioms names : (Class.Expression,Class.Expression) axiomWriting =
    {classes = classOfSort, axiom = axiomCode,
     code = fn (symbol,ts) => termAt (fn i => if i >= firstName then names (i - firstName) else List.nth (ts,i)) (shapeOf (symbol,length ts))}
  fun byPlace names ts i = List.nth (ts,valOf (placeIn names i))
  fun axiomStepCode ({symbol,...} : axiomStep) ts = codeSymbol symbol ts
  (* The forms with a symbol of their own, at the letters. [WHY] Written out, the closed formulas of these four would have more than 160 symbols. *)
  val longForms = ["TermLetAxiom","ConditionalAxiom","AtMostOneAxiom","DescriptionAxiom"]
  val stepDefs = map (fn step as {symbol,names,axiom,form,...} : axiomStep =>
      let
        val params = List.take (nameParams,length names)
        val letter = letterCode o letterOf axiom
        fun result ts = axiomCode (formAt (codesOfAxioms (byPlace names ts)) letter form)
        val result =
          if List.exists (fn a => a = #symbol axiom) longForms then
            let val short = #symbol axiom ^ "FormCode"
                val _ = define short params (fn ts => formAt (codesOfAxioms (byPlace names ts)) letter form)
            in fn ts => axiomCode (codeSymbol short ts) end
          else result
      in define symbol params (fn ts =>
           let val {letters,premises,...} = axiomRule codes (codesOfAxioms (byPlace names ts)) step letter
           in closed codes letters {premises = premises,result = result ts} end) end) (connectiveSteps @ schemaSteps)
  val () = defineCodes (defined ())
  val () = uniform (("LogicalAxiomCode",([SyntaxCodeKit.Term],SyntaxCodeKit.Formula))
      :: map (fn (symbol,n) => (symbol ^ "Term",(List.tabulate (n + length (namesIn (shapeOf (symbol,n))),fn _ => SyntaxCodeKit.Term),
                                                 SyntaxCodeKit.Term))) (List.filter (fn (_,n) => n > 0) codeSymbols))

  (* ---- the premises ---- *)
  val nameLetters = map vari ["a","b","c","d","e"]
  (* [WHY] In two groups each: one conjunction of all would exceed the limit of a statement, 160 symbols. *)
  fun isLater symbols (st : axiomStep) = List.exists (fn s => s = #symbol (#axiom st)) symbols
  fun split symbols steps = (List.filter (not o isLater symbols) steps,List.filter (isLater symbols) steps)
  val connectiveGroups =
    let val (first,later) = split ["NegationAxiom","BiconditionalAxiom"] connectiveSteps
        fun group name symbol steps = (steps,symbol,premise name symbol (map (fn st => axiomStepCode st []) steps) [])
    in [group "def_derives_connective_axiom_steps" "DerivesConnectiveAxiomSteps" first,
        group "def_derives_negation_axiom_steps" "DerivesNegationAxiomSteps" later] end
  (* the names in the steps of a group are parameters: their places in symbolNames *)
  val schemaGroups =
    let
      val (first,later) = split ["AtMostOneAxiom","ExistsUniqueAxiom","DescriptionAxiom"] schemaSteps
      fun group name symbol (steps : axiomStep list) =
        let val found = List.concat (map #names steps)
            val places = List.filter (fn i => isSome (placeIn found i)) (List.tabulate (length symbolNames,fn i => i))
            val cert = PedestalDefinitions.new_pred_definition {
              name = name, params = vari "D" :: map (fn i => List.nth (nameLetters,i)) places, extra_bound = [], lhs = relation symbol,
              rhs = fn D :: ns => (fn _ => conjAll (map (fn st as {names,...} : axiomStep =>
                                             provable (D,axiomStepCode st (map (byPlace places ns) names))) steps))
                     | _ => err symbol }
        in (steps,symbol,places,cert) end
    in [group "def_derives_schema_steps" "DerivesSchemaSteps" first,group "def_derives_uniqueness_steps" "DerivesUniquenessSteps" later] end
  fun atPlaces places ns = map (fn i => List.nth (ns,i)) places
  fun derivesAxiomSteps D = relation "DerivesAxiomSteps" [D]
  fun areNameTerms ns = conjAll (ListPair.map (fn (name,n) => In (pr (name,n)) codeTermPairs) (symbolNames,ns))
  val axiomStepsDef = PedestalDefinitions.new_pred_definition {
    name = "def_derives_axiom_steps", params = [vari "D"], extra_bound = nameLetters, lhs = relation "DerivesAxiomSteps",
    rhs = fn [D] => (fn vs => conjAll (derivesSubstitutionSteps D :: map (fn (_,symbol,_) => relation symbol [D]) connectiveGroups @
                                [List.foldr (fn (v,f) => Fa v f) (Impl (areNameTerms (map EVar vs))
                                   (conjAll (map (fn (_,symbol,places,_) => relation symbol (D :: atPlaces places (map EVar vs))) schemaGroups))) vs]))
           | _ => err "DerivesAxiomSteps" }
  fun derivesAxiom (D,z) = relation "DerivesAxiom" [D,z]
  val derivesAxiomDef = PedestalDefinitions.new_pred_definition {
    name = "def_derives_axiom", params = [vari "D",vari "z"], extra_bound = [vari "t"], lhs = relation "DerivesAxiom",
    rhs = fn [D,z] => (fn [t] => Fa t (Impl (In (pr (z,EVar t)) codeTermPairs) (provable (D,axiomCode (EVar t)))) | _ => err "DerivesAxiom")
           | _ => err "DerivesAxiom" }

  (* |- the code of the form at the letters ts = the same code, written with pairs. The names of the five symbols stay, or are written out too,
     and then set0 is the empty set, as in SyntaxPremiseKit.writing *)
  fun writtenForm withNames ts form =
    let
      fun definition t = case t of
          EInject (HC (CpSymbol (symbol,_,vals))) =>
            let val args = map (fn EInject (HLO (VClass t)) => t | _ => err "a code") vals
            in if t = num 0 then (if withNames then SOME (Thm.PedestalDef (hd numeral_certs) []) else NONE)
               else if isSome (placeIn symbolNames t) then (if withNames then SOME (unf (certOf symbol) []) else NONE)
               else if List.exists (fn (s,_) => s = symbol) codeSymbols then SOME (unf (certOf symbol) args)
               else case (withNames,args) of
                 (true,[n]) => Option.map (fn k => bitsEqual k n) (List.find (fn k => bits_in_front k n = t) (List.tabulate (16,fn k => k)))
               | _ => NONE end
        | _ => NONE
    in writtenBy definition (exprCode ts form) end
end
end;
val def_logical_axiom_code_cert = SyntaxAxiomStepKit.axiomCodeDef;
val def_derives_axiom_cert = SyntaxAxiomStepKit.derivesAxiomDef;
