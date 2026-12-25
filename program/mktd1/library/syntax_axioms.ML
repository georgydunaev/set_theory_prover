(* The axioms of T with a letter for a formula or a term, on codes, GitLab #8264 (plan 10, step 3).

   The axioms for the connectives are in syntax_derivations.ML. Here:
   VariableCode(x), MembershipCode(s,t), ...   the codes of the formers and symbols that the axioms use (codeTable),
   Bits0000(n), ..., Bits1111(n)               the list n with these four bits in front, so that the code of a name is a short term,
   SethoodName, EqualityName, AtMostOneName, ...   the codes of the names of the symbols and binders,
   FreshForTerms(y,s,t)                        y is a name that is not free in the terms s and t,
   ComprehensionAxiom(z), ..., DescriptionAxiom(z)   z is the code of an instance of one kernel axiom (axiomTable),
   LogicalAxiom(z)                             of one of these or of an axiom for the connectives.
   [WHY] An axiom of T without such a letter is one closed formula, and so is a definition: their codes are members of the parameter D of
   Prov_T. ReflDec is a statement about quoted syntax, which is not in Fm_0, so it has no code. *)

(* the code of a given name is in NameCodes *)
structure SyntaxNameKit =
struct
local
  open GlobVar ThmWithPrf SeqKit SyntaxCodeKit LeastClassKit
  fun bits c = map (fn d => (ord c div d) mod 2) [128,64,32,16,8,4,2,1]
  val zeroInTwo = memberOfNumeral 0 2
  val oneInTwo = memberOfNumeral 1 2
in
  fun fourBits k = map (fn d => (k div d) mod 2) [8,4,2,1]
  fun bitsSymbol k n = EInject (HC (CpSymbol ("Bits" ^ String.concat (map Int.toString (fourBits k)),false,[lo n])))
  fun withBits k n = List.foldr (fn (b,r) => kpair (num b,r)) n (fourBits k)
  (* the code of the name s, written with Bits0000, ..., Bits1111 *)
  fun nameTerm s = List.foldr (fn (c,n) => bitsSymbol (ord c div 16) (bitsSymbol (ord c mod 16) n)) emp (String.explode s)
  local fun member shorten s =
    let
      val closed = fwd (unf def_name_closed_cert [nameCodes]) thm_name_codes_closed
      fun add (c,rest) =
        let val inner = use (allE (EqSubst.freshen (andE2 closed)) [#1 (dest_in (concl rest))]) rest
            val facts = map (fn b => if b = 1 then oneInTwo else zeroInTwo) (bits c)
        in shorten (c,#1 (dest_in (concl rest))) (use (allE (EqSubst.freshen inner) (map (fn b => #1 (dest_in (concl b))) facts)) (joinAnd facts)) end
    in List.foldr add (andE1 closed) (String.explode s) end
  in
    (* |- the list of the bits of s in NameCodes *)
    val nameMember = member (fn _ => fn th => th)
    (* |- nameTerm s in NameCodes, by the definitions of Bits0000, ..., Bits1111 *)
    fun nameTermMember certs = member (fn (c,n) => fn th =>
      let val (high,low) = (ord c div 16,ord c mod 16)
          val lowTerm = bitsSymbol low n
          fun by k n = eqSym (unf (List.nth (certs,k)) [n])
      in rw (by high lowTerm) (In (bitsSymbol high lowTerm) nameCodes) (rw (by low n) (In (withBits high lowTerm) nameCodes) th) end)
  end
end
end;

structure SyntaxSchemaKit =
struct
local
  open GlobVar ThmWithPrf SeqKit SyntaxCodeKit LeastClassKit SyntaxRelationKit SyntaxRuleKit SyntaxQuantifierKit SyntaxAxiomKit SyntaxNameKit
  fun symbolName definition arguments = #1 (KernelDefinitions.def_symbol_at (KernelDefinitions.lookup_cert definition) arguments)
  val variable = Pair (Tag (tagOf "variable"),Part 0)
  fun node former parts = Pair (Tag (tagOf former),List.foldr Pair (List.last parts) (List.take (parts,length parts - 1)))
in
  val (vt,vu) = (vari "t",vari "u")
  fun codeSymbol name ts = EInject (HC (CpSymbol (name,false,map lo ts)))
  val sethoodName = codeSymbol "SethoodName" []
  val equalityName = codeSymbol "EqualityName" []
  val sethoodString = symbolName "def_is_set" [emp]
  val equalityString = symbolName "def_class_eq" [emp,emp]
  (* the binders with a defining axiom: the name of the definition, the symbol for the code of its name *)
  val atMostOneName = codeSymbol "AtMostOneName" []
  val existsUniqueName = codeSymbol "ExistsUniqueName" []
  val descriptionName = codeSymbol "DescriptionName" []
  val binderNames = [("def_at_most_one",atMostOneName),("def_exists_unique",existsUniqueName),("def_description",descriptionName)]
  (* [WHY] BinderDef is a schema for each registered binder; a binder without a schema below would be missing in Provable. *)
  val _ = if KernelDefinitions.list_binder_names () = map #1 binderNames then ()
          else err "syntax_axioms.ML: a registered binder has no axiom schema on codes"
  (* A code: its symbol, its letters with their sorts, the part of codes after the letters are put in, the sort of the code.
     [WHY] A bound variable is given by its name, as in UniversalCode. *)
  datatype body = Shape of shape | Predicate of Class.Expression * int | Binder of Class.Expression * string
  type code = {symbol : string, letters : (Variable * sort) list, body : body, result : sort}
  val codeTable : code list =
    let
      fun binder symbol former = {symbol = symbol, letters = [(vx,Name),(vp,Formula)], body = Shape (node former [variable,Part 1]), result = Term}
      fun named symbol name former sort = {symbol = symbol, letters = [(vx,Name),(vp,Formula)], body = Binder (name,former), result = sort}
      fun bindingOf symbol former letter sort =
        {symbol = symbol, letters = [(vx,Name),(vs,Term),(letter,sort)], body = Shape (node former [variable,Part 1,Part 2]), result = sort}
    in
      [{symbol = "VariableCode", letters = [(vx,Name)], body = Shape variable, result = Term},
       {symbol = "MembershipCode", letters = [(vs,Term),(vt,Term)], body = Shape (node "in" [Part 0,Part 1]), result = Formula},
       {symbol = "SethoodCode", letters = [(vs,Term)], body = Predicate (sethoodName,1), result = Formula},
       {symbol = "EqualityCode", letters = [(vs,Term),(vt,Term)], body = Predicate (equalityName,2), result = Formula},
       binder "ComprehensionCode" "comprehension", binder "EpsilonCode" "set_epsilon", binder "ClassEpsilonCode" "class_epsilon",
       bindingOf "FormulaSubstitutionCode" "formula_substitution" vp Formula, bindingOf "TermSubstitutionCode" "class_substitution" vt Term,
       bindingOf "FormulaLetCode" "formula_let" vp Formula, bindingOf "TermLetCode" "class_let" vt Term,
       {symbol = "ConditionalCode", letters = [(vp,Formula),(vs,Term),(vt,Term)],
        body = Shape (node "class_conditional" [Part 0,Part 1,Part 2]), result = Term},
       named "AtMostOneCode" atMostOneName "formula_binder" Formula, named "ExistsUniqueCode" existsUniqueName "formula_binder" Formula,
       named "DescriptionCode" descriptionName "class_binder" Term]
    end
  fun listOf ts = List.foldr kpair emp ts
  fun bodyAt (Shape shape) ts = fill ts shape
    | bodyAt (Predicate (name,_)) ts = kpair (num (tagOf "predicate"),kpair (name,listOf ts))
    | bodyAt (Binder (name,former)) ts = fill (name :: ts) (node former [Part 0,Pair (Tag (tagOf "variable"),Part 1),Part 2])
  fun sorted' (t,sort) = In t (if sort = Name then nameCodes else sortClass leastClasses sort)

  (* a code built from letters by the symbols of this file and of syntax_derivations.ML *)
  datatype expr = L of int | C of string * expr list
  fun exprCode ts (L i) = List.nth (ts,i)
    | exprCode ts (C (symbol,parts)) = codeSymbol symbol (map (exprCode ts) parts)
  fun freshForTerms (y,s,t) = EInject (HP (TpSymbol ("FreshForTerms",false,[lo y,lo s,lo t])))
  (* fresh: the places of the letters y, s, t with FreshForTerms(y,s,t), which also gives their sorts *)
  type axiom = {symbol : string, letters : (Variable * sort) list, fresh : (int * int * int) option,
                conditions : Class.Expression list -> Truth.Expression list, forms : expr list}
  val axiomTable : axiom list =
    let
      fun implies (a,b) = C ("ImplicationCode",[a,b]) and both (a,b) = C ("ConjunctionCode",[a,b])
      fun either (a,b) = C ("DisjunctionCode",[a,b]) and iff' (a,b) = C ("BiconditionalCode",[a,b]) and no a = C ("NegationCode",[a])
      fun all (x,a) = C ("UniversalCode",[x,a]) and some (x,a) = C ("ExistentialCode",[x,a])
      fun var x = C ("VariableCode",[x]) and isSet a = C ("SethoodCode",[a])
      fun mem (a,b) = C ("MembershipCode",[a,b]) and equal (a,b) = C ("EqualityCode",[a,b])
      fun compr (x,a) = C ("ComprehensionCode",[x,a])
      fun none _ = []
      fun notFree (t,y) = In t (notFreeCodes y)
      val (A,B,D,E) = (L 0,L 1,L 2,L 3)
      fun four f [a,b,c,d] = f (a,b,c,d) | four _ _ = err "an axiom with four letters"
    in
      (* ComprElimAx, ComprIntroAx *)
      [{symbol = "ComprehensionAxiom", letters = [(vx,Name),(vp,Formula)], fresh = NONE, conditions = none,
        forms = [all (A,implies (mem (var A,compr (A,B)),B)),
                 all (A,implies (isSet (var A),implies (B,mem (var A,compr (A,B)))))]},
      (* EpsChoiceAx, EpsClassAx *)
       {symbol = "ChoiceAxiom", letters = [(vx,Name),(vp,Formula)], fresh = NONE, conditions = none,
        forms = [implies (some (A,both (isSet (var A),B)),mem (C ("EpsilonCode",[A,B]),compr (A,B))),
                 implies (some (A,B),C ("FormulaSubstitutionCode",[A,C ("ClassEpsilonCode",[A,B]),B]))]},
      (* SigmaAx *)
       {symbol = "FormulaSubstitutionAxiom", letters = [(vx,Name),(vs,Term),(vp,Formula),(vq,Formula)],
        fresh = NONE, conditions = four (fn (x,s,p,q) => [In (kpair (p,q)) (substitutionPairs (x,s))]),
        forms = [iff' (C ("FormulaSubstitutionCode",[A,B,D]),E)]},
      (* SigmaClassAx *)
       {symbol = "TermSubstitutionAxiom", letters = [(vx,Name),(vs,Term),(vt,Term),(vu,Term)],
        fresh = NONE, conditions = four (fn (x,s,t,u) => [In (kpair (t,u)) (substitutionPairs (x,s))]),
        forms = [equal (C ("TermSubstitutionCode",[A,B,D]),E)]},
      (* ZetaAx *)
       {symbol = "FormulaLetAxiom", letters = [(vx,Name),(vy,Name),(vp,Formula)],
        fresh = NONE, conditions = fn [x,y,_] => [Neg (Eq x y)] | _ => err "FormulaLetAxiom",
        forms = [all (B,iff' (C ("FormulaLetCode",[A,var B,D]),some (A,both (equal (var A,var B),D))))]},
      (* ZetaClassAx *)
       {symbol = "TermLetAxiom", letters = [(vx,Name),(vy,Name),(vs,Term),(vt,Term)],
        fresh = SOME (1,2,3), conditions = four (fn (x,y,s,_) => [Neg (Eq x y),notFree (s,x)]),
        forms = [equal (C ("TermLetCode",[A,D,E]),compr (B,some (A,both (equal (var A,D),mem (var B,E)))))]},
      (* IfDef *)
       {symbol = "ConditionalAxiom", letters = [(vy,Name),(vp,Formula),(vs,Term),(vt,Term)],
        fresh = SOME (0,2,3), conditions = four (fn (y,p,_,_) => [notFree (p,y)]),
        forms = [equal (C ("ConditionalCode",[B,D,E]),
                        compr (A,either (both (B,mem (var A,D)),both (no B,mem (var A,E)))))]},
      (* BinderDef for each of binderNames; q is p with y for x. [WHY] FreshInstance(x,y,p,q) allows y = x *)
       {symbol = "AtMostOneAxiom", letters = [(vx,Name),(vy,Name),(vp,Formula),(vq,Formula)],
        fresh = NONE, conditions = four (fn (x,y,p,q) => [Neg (Eq x y),freshInstance (x,y,p,q)]),
        forms = [iff' (C ("AtMostOneCode",[A,D]),all (A,all (B,implies (both (D,E),equal (var A,var B)))))]},
       {symbol = "ExistsUniqueAxiom", letters = [(vx,Name),(vp,Formula)], fresh = NONE, conditions = none,
        forms = [iff' (C ("ExistsUniqueCode",[A,B]),both (some (A,B),C ("AtMostOneCode",[A,B])))]},
       {symbol = "DescriptionAxiom", letters = [(vx,Name),(vy,Name),(vp,Formula)],
        fresh = NONE, conditions = fn [x,y,p] => [Neg (Eq x y),notFree (p,y)] | _ => err "DescriptionAxiom",
        forms = [equal (C ("DescriptionCode",[A,D]),
                        compr (B,both (C ("ExistsUniqueCode",[A,D]),some (A,both (D,mem (var B,var A))))))]}]
    end
  fun isFresh NONE _ = false | isFresh (SOME (i,j,k)) l = l = i orelse l = j orelse l = k
  (* the places of the letters whose sorts are stated one by one *)
  fun plainLetters ({letters,fresh,...} : axiom) = List.filter (not o isFresh fresh) (List.tabulate (length letters,fn i => i))
  fun conditionsAt (axiom as {letters,fresh,conditions,forms,...} : axiom) z ts =
    And (conjAll (map (fn i => sorted' (List.nth (ts,i),#2 (List.nth (letters,i)))) (plainLetters axiom)
                  @ (case fresh of NONE => [] | SOME (i,j,k) => [freshForTerms (List.nth (ts,i),List.nth (ts,j),List.nth (ts,k))])))
        (conjAll (conditions ts @ [disjAll (map (fn form => Eq z (exprCode ts form)) forms)]))
end
end;

local
  open GlobVar ThmWithPrf SeqKit SyntaxCodeKit SyntaxRelationKit SyntaxQuantifierKit SyntaxAxiomKit SyntaxNameKit SyntaxSchemaKit
  fun constant name symbol string = KernelDefinitions.new_class_definition {
    name = name, params = [], extra_bound = [], lhs = fn _ => symbol, rhs = fn _ => fn _ => nameTerm string }
  fun binderConstant name symbol binder = constant name symbol (KernelDefinitions.binder_symbol binder)
  fun defineBits k = KernelDefinitions.new_class_definition {
    name = "def_bits_" ^ String.concat (map Int.toString (fourBits k)), params = [vari "n"], extra_bound = [],
    lhs = fn [n] => bitsSymbol k n | _ => err "Bits arity", rhs = fn [n] => (fn _ => withBits k n) | _ => err "Bits argument" }
  fun defineCode symbol definition =
    let val {letters,body,...} = case List.find (fn c => #symbol c = symbol) codeTable of SOME c => c | NONE => err ("no code " ^ symbol)
    in KernelDefinitions.new_class_definition {
         name = definition, params = map #1 letters, extra_bound = [], lhs = codeSymbol symbol, rhs = fn ts => fn _ => bodyAt body ts } end
  fun defineSchema symbol definition =
    let val axiom = case List.find (fn a => #symbol a = symbol) axiomTable of SOME a => a | NONE => err ("no axiom " ^ symbol)
    in KernelDefinitions.new_pred_definition {
         name = definition, params = [vz], extra_bound = map #1 (#letters axiom),
         lhs = fn [z] => axiomSymbol symbol z | _ => err (symbol ^ " arity"),
         rhs = fn [z] => (fn vs => List.foldr (fn (v,f) => Ex v f) (conditionsAt axiom z (map EVar vs)) vs) | _ => err (symbol ^ " argument") } end
in
  val def_bits_0000_cert = defineBits 0
  val def_bits_0001_cert = defineBits 1
  val def_bits_0010_cert = defineBits 2
  val def_bits_0011_cert = defineBits 3
  val def_bits_0100_cert = defineBits 4
  val def_bits_0101_cert = defineBits 5
  val def_bits_0110_cert = defineBits 6
  val def_bits_0111_cert = defineBits 7
  val def_bits_1000_cert = defineBits 8
  val def_bits_1001_cert = defineBits 9
  val def_bits_1010_cert = defineBits 10
  val def_bits_1011_cert = defineBits 11
  val def_bits_1100_cert = defineBits 12
  val def_bits_1101_cert = defineBits 13
  val def_bits_1110_cert = defineBits 14
  val def_bits_1111_cert = defineBits 15
  val def_sethood_name_cert = constant "def_sethood_name" sethoodName sethoodString
  val def_equality_name_cert = constant "def_equality_name" equalityName equalityString
  val def_at_most_one_name_cert = binderConstant "def_at_most_one_name" atMostOneName "def_at_most_one"
  val def_exists_unique_name_cert = binderConstant "def_exists_unique_name" existsUniqueName "def_exists_unique"
  val def_description_name_cert = binderConstant "def_description_name" descriptionName "def_description"
  val def_variable_code_cert = defineCode "VariableCode" "def_variable_code"
  val def_membership_code_cert = defineCode "MembershipCode" "def_membership_code"
  val def_sethood_code_cert = defineCode "SethoodCode" "def_sethood_code"
  val def_equality_code_cert = defineCode "EqualityCode" "def_equality_code"
  val def_comprehension_code_cert = defineCode "ComprehensionCode" "def_comprehension_code"
  val def_epsilon_code_cert = defineCode "EpsilonCode" "def_epsilon_code"
  val def_class_epsilon_code_cert = defineCode "ClassEpsilonCode" "def_class_epsilon_code"
  val def_formula_substitution_code_cert = defineCode "FormulaSubstitutionCode" "def_formula_substitution_code"
  val def_term_substitution_code_cert = defineCode "TermSubstitutionCode" "def_term_substitution_code"
  val def_formula_let_code_cert = defineCode "FormulaLetCode" "def_formula_let_code"
  val def_term_let_code_cert = defineCode "TermLetCode" "def_term_let_code"
  val def_conditional_code_cert = defineCode "ConditionalCode" "def_conditional_code"
  val def_at_most_one_code_cert = defineCode "AtMostOneCode" "def_at_most_one_code"
  val def_exists_unique_code_cert = defineCode "ExistsUniqueCode" "def_exists_unique_code"
  val def_description_code_cert = defineCode "DescriptionCode" "def_description_code"
  val def_fresh_for_terms_cert = KernelDefinitions.new_pred_definition {
    name = "def_fresh_for_terms", params = [vy,vs,vt], extra_bound = [],
    lhs = fn [y,s,t] => freshForTerms (y,s,t) | _ => err "FreshForTerms arity",
    rhs = fn [y,s,t] => (fn _ => conjAll [In y nameCodes,In s termCodes,In t termCodes,In s (notFreeCodes y),In t (notFreeCodes y)])
      | _ => err "FreshForTerms arguments"
  }
  val def_comprehension_axiom_cert = defineSchema "ComprehensionAxiom" "def_comprehension_axiom"
  val def_choice_axiom_cert = defineSchema "ChoiceAxiom" "def_choice_axiom"
  val def_formula_substitution_axiom_cert = defineSchema "FormulaSubstitutionAxiom" "def_formula_substitution_axiom"
  val def_term_substitution_axiom_cert = defineSchema "TermSubstitutionAxiom" "def_term_substitution_axiom"
  val def_formula_let_axiom_cert = defineSchema "FormulaLetAxiom" "def_formula_let_axiom"
  val def_term_let_axiom_cert = defineSchema "TermLetAxiom" "def_term_let_axiom"
  val def_conditional_axiom_cert = defineSchema "ConditionalAxiom" "def_conditional_axiom"
  val def_at_most_one_axiom_cert = defineSchema "AtMostOneAxiom" "def_at_most_one_axiom"
  val def_exists_unique_axiom_cert = defineSchema "ExistsUniqueAxiom" "def_exists_unique_axiom"
  val def_description_axiom_cert = defineSchema "DescriptionAxiom" "def_description_axiom"
  val def_logical_axiom_cert = KernelDefinitions.new_pred_definition {
    name = "def_logical_axiom", params = [vz], extra_bound = [],
    lhs = fn [z] => axiomSymbol "LogicalAxiom" z | _ => err "LogicalAxiom arity",
    rhs = fn [z] => (fn _ => disjAll (map (fn symbol => axiomSymbol symbol z) ("PropositionalAxiom" :: map #symbol axiomTable)))
      | _ => err "LogicalAxiom argument"
  }
end;

local
  open GlobVar ThmWithPrf SeqKit CardinalKit SyntaxCodeKit LeastClassKit SyntaxRelationKit SyntaxRuleKit SyntaxQuantifierKit SyntaxAxiomKit
       SyntaxNameKit SyntaxSchemaKit
  val formation = ListPair.zip (syntaxSteps,
    splitAnd (length syntaxSteps) (fwd (unf def_syntax_closed_cert [termCodes,formulaCodes,argumentCodes]) thm_syntax_codes_closed))
  fun subject m = #1 (dest_in (concl m))
  fun apply' th [] = th
    | apply' th facts = use (allE (EqSubst.freshen th) (map subject facts)) (joinAnd facts)
  (* the formation step with this shape and these sorts, at the facts; a bound variable is given by its name *)
  fun formed (shape,sorts,result) facts =
    let
      fun byNames ({domain,...} : step) = map (fn Var => Name | s => s) domain
      fun fits (st : step,_) = #result st = result andalso byName st = shape andalso byNames st = sorts
      val (st,th) = case List.find fits formation of SOME found => found | NONE => err "no formation step for a code"
      val codes = ListPair.map (fn (Var,f) => use (freshAll lem_variable_code [subject f]) f | (_,f) => f) (#domain st,facts)
    in apply' th codes end
  val bitsCerts = [def_bits_0000_cert,def_bits_0001_cert,def_bits_0010_cert,def_bits_0011_cert,
    def_bits_0100_cert,def_bits_0101_cert,def_bits_0110_cert,def_bits_0111_cert,
    def_bits_1000_cert,def_bits_1001_cert,def_bits_1010_cert,def_bits_1011_cert,
    def_bits_1100_cert,def_bits_1101_cert,def_bits_1110_cert,def_bits_1111_cert]
  fun constantName name cert symbol string = DefGen.verify name
    (rw (eqSym (unf cert [])) (In symbol nameCodes) (nameTermMember bitsCerts string))
  val thm_sethood_name = constantName "lem_sethood_name_is_name" def_sethood_name_cert sethoodName sethoodString
  val thm_equality_name = constantName "lem_equality_name_is_name" def_equality_name_cert equalityName equalityString
  fun binderName name cert symbol binder = constantName name cert symbol (KernelDefinitions.binder_symbol binder)
  val thm_at_most_one_name = binderName "lem_at_most_one_name_is_name" def_at_most_one_name_cert atMostOneName "def_at_most_one"
  val thm_exists_unique_name = binderName "lem_exists_unique_name_is_name" def_exists_unique_name_cert existsUniqueName "def_exists_unique"
  val thm_description_name = binderName "lem_description_name_is_name" def_description_name_cert descriptionName "def_description"
  (* |- name in NameCodes *)
  fun nameFact name = valOf (List.find (fn th => #1 (dest_in (concl th)) = name)
    [thm_sethood_name,thm_equality_name,thm_at_most_one_name,thm_exists_unique_name,thm_description_name])
  (* the statement: for letters of the right sorts, the code has its sort *)
  fun codeLaw name cert symbol =
    let val {letters,body,result,...} = valOf (List.find (fn c => #symbol c = symbol) codeTable)
    in law name (map #1 letters) (fn ts =>
         suppose [] (conjAll (map sorted' (ListPair.zip (ts,map #2 letters)))) (fn a =>
           let
             val facts = splitAnd (length ts) a
             val made = case body of
                 Shape shape => formed (shape,map #2 letters,result) facts
               | Predicate (name,_) =>
                   let
                     val arguments = List.foldr (fn (t,rest) => formed (Pair (Part 0,Part 1),[Term,Arguments],Arguments) [t,rest])
                                       (at (formed (Empty,[],Arguments) []) a) facts
                     val named = at (nameFact name) a
                   in formed (Pair (Tag (tagOf "predicate"),Pair (Part 0,Part 1)),[Name,Arguments],Formula) [named,arguments] end
               | Binder (name,former) =>
                   formed (Pair (Tag (tagOf former),Pair (Part 0,Pair (Pair (Tag (tagOf "variable"),Part 1),Part 2))),[Name,Name,Formula],result)
                     (at (nameFact name) a :: facts)
           in rw (eqSym (unf cert ts)) (sorted' (codeSymbol symbol ts,result)) made end)) end
in
  val lem_sethood_name_is_name = thm_sethood_name
  val lem_equality_name_is_name = thm_equality_name
  val lem_at_most_one_name_is_name = thm_at_most_one_name
  val lem_exists_unique_name_is_name = thm_exists_unique_name
  val lem_description_name_is_name = thm_description_name
  val thm_variable_code_is_term = codeLaw "thm_variable_code_is_term" def_variable_code_cert "VariableCode"
  val thm_membership_code_is_formula = codeLaw "thm_membership_code_is_formula" def_membership_code_cert "MembershipCode"
  val thm_sethood_code_is_formula = codeLaw "thm_sethood_code_is_formula" def_sethood_code_cert "SethoodCode"
  val thm_equality_code_is_formula = codeLaw "thm_equality_code_is_formula" def_equality_code_cert "EqualityCode"
  val thm_comprehension_code_is_term = codeLaw "thm_comprehension_code_is_term" def_comprehension_code_cert "ComprehensionCode"
  val thm_epsilon_code_is_term = codeLaw "thm_epsilon_code_is_term" def_epsilon_code_cert "EpsilonCode"
  val thm_class_epsilon_code_is_term = codeLaw "thm_class_epsilon_code_is_term" def_class_epsilon_code_cert "ClassEpsilonCode"
  val thm_formula_substitution_code_is_formula =
    codeLaw "thm_formula_substitution_code_is_formula" def_formula_substitution_code_cert "FormulaSubstitutionCode"
  val thm_term_substitution_code_is_term = codeLaw "thm_term_substitution_code_is_term" def_term_substitution_code_cert "TermSubstitutionCode"
  val thm_formula_let_code_is_formula = codeLaw "thm_formula_let_code_is_formula" def_formula_let_code_cert "FormulaLetCode"
  val thm_term_let_code_is_term = codeLaw "thm_term_let_code_is_term" def_term_let_code_cert "TermLetCode"
  val thm_conditional_code_is_term = codeLaw "thm_conditional_code_is_term" def_conditional_code_cert "ConditionalCode"

  val thm_at_most_one_code_is_formula = codeLaw "thm_at_most_one_code_is_formula" def_at_most_one_code_cert "AtMostOneCode"
  val thm_exists_unique_code_is_formula = codeLaw "thm_exists_unique_code_is_formula" def_exists_unique_code_cert "ExistsUniqueCode"
  val thm_description_code_is_term = codeLaw "thm_description_code_is_term" def_description_code_cert "DescriptionCode"

  (* every instance of these axioms is the code of a formula *)
  val thm_logical_axiom_is_formula = law1 "thm_logical_axiom_is_formula" vz (fn z =>
    let
      val laws =
        [("ImplicationCode",thm_implication_code_is_formula),("ConjunctionCode",thm_conjunction_code_is_formula),
         ("DisjunctionCode",thm_disjunction_code_is_formula),("BiconditionalCode",thm_biconditional_code_is_formula),
         ("NegationCode",thm_negation_code_is_formula),("UniversalCode",thm_universal_code_is_formula),
         ("ExistentialCode",thm_existential_code_is_formula),("VariableCode",thm_variable_code_is_term),
         ("MembershipCode",thm_membership_code_is_formula),("SethoodCode",thm_sethood_code_is_formula),
         ("EqualityCode",thm_equality_code_is_formula),("ComprehensionCode",thm_comprehension_code_is_term),
         ("EpsilonCode",thm_epsilon_code_is_term),("ClassEpsilonCode",thm_class_epsilon_code_is_term),
         ("FormulaSubstitutionCode",thm_formula_substitution_code_is_formula),("TermSubstitutionCode",thm_term_substitution_code_is_term),
         ("FormulaLetCode",thm_formula_let_code_is_formula),("TermLetCode",thm_term_let_code_is_term),
         ("ConditionalCode",thm_conditional_code_is_term),("AtMostOneCode",thm_at_most_one_code_is_formula),
         ("ExistsUniqueCode",thm_exists_unique_code_is_formula),("DescriptionCode",thm_description_code_is_term)]
      fun member facts (L i) = List.nth (facts,i)
        | member facts (C (symbol,parts)) =
            (case List.find (fn (s,_) => s = symbol) laws of
               SOME (_,th) => apply' th (map (member facts) parts) | NONE => err ("no law for " ^ symbol))
      (* k at each of the cases of a disjunction *)
      fun cases [k] th = k th
        | cases (k :: rest) th =
            let val (a,b) = dest_or (concl th) and g = gl_of th in orE th (k (hyp (a :: g) a)) (cases rest (hyp (b :: g) b)) end
        | cases [] _ = err "no case"
      fun chooseAll 0 k th = k th
        | chooseAll n k th = choose th (fn _ => chooseAll (n - 1) k)
      fun freshArguments (EInject (HP (TpSymbol (_,_,arguments)))) = map (fn EInject (HLO (VClass t)) => t | _ => err "FreshForTerms") arguments
        | freshArguments _ = err "FreshForTerms"
      (* the facts "letter in its sort", in the order of the letters *)
      fun sortFacts (axiom as {letters,fresh,...} : axiom) th =
        let
          val plain = plainLetters axiom
          val stated = splitAnd (length plain + (if isSome fresh then 1 else 0)) th
          val named = case fresh of NONE => []
            | SOME (i,j,k) =>
                let val last = List.last stated
                in ListPair.zip ([i,j,k],List.take (splitAnd 5 (fwd (unf def_fresh_for_terms_cert (freshArguments (concl last))) last),3)) end
          val all = ListPair.zip (plain,stated) @ named
        in List.tabulate (length letters,fn i => #2 (valOf (List.find (fn (j,_) => i = j) all))) end
      fun schema (cert,axiom as {letters,conditions,forms,...} : axiom) h =
        let val n = length letters in
          chooseAll n (fn fact =>
            let val sorts = sortFacts axiom (andE1 fact)
                val m = length (conditions (map subject sorts)) + 1
            in cases (map (fn form => fn e => rw (eqSym e) (In z formulaCodes) (member (map (fn s => at s e) sorts) form)) forms)
                     (List.last (splitAnd m (andE2 fact))) end) (fwd (unf cert [z]) h) end
      val certs = [def_comprehension_axiom_cert,def_choice_axiom_cert,def_formula_substitution_axiom_cert,def_term_substitution_axiom_cert,
                   def_formula_let_axiom_cert,def_term_let_axiom_cert,def_conditional_axiom_cert,
                   def_at_most_one_axiom_cert,def_exists_unique_axiom_cert,def_description_axiom_cert]
    in suppose [] (axiomSymbol "LogicalAxiom" z) (fn h =>
         cases (use (allE thm_propositional_axiom_is_formula [z]) :: map schema (ListPair.zipEq (certs,axiomTable)))
               (fwd (unf def_logical_axiom_cert [z]) h)) end)
end;

(* [WHY] As in syntax_codes.ML: Prov_T is to be a formula of T, so these facts must hold in T. *)
val _ = List.app (ignore o ThmWithPrf.InT)
  [lem_sethood_name_is_name,lem_equality_name_is_name,thm_variable_code_is_term,thm_membership_code_is_formula,
   thm_sethood_code_is_formula,thm_equality_code_is_formula,thm_comprehension_code_is_term,thm_epsilon_code_is_term,
   thm_class_epsilon_code_is_term,thm_formula_substitution_code_is_formula,thm_term_substitution_code_is_term,
   thm_formula_let_code_is_formula,thm_term_let_code_is_term,thm_conditional_code_is_term,
   lem_at_most_one_name_is_name,lem_exists_unique_name_is_name,lem_description_name_is_name,thm_at_most_one_code_is_formula,
   thm_exists_unique_code_is_formula,thm_description_code_is_term,thm_logical_axiom_is_formula];

fun sethood_name_def_entry_fm () = KernelDefinitions.def_formula def_sethood_name_cert;
fun equality_name_def_entry_fm () = KernelDefinitions.def_formula def_equality_name_cert;
fun variable_code_def_entry_fm () = KernelDefinitions.def_formula def_variable_code_cert;
fun membership_code_def_entry_fm () = KernelDefinitions.def_formula def_membership_code_cert;
fun sethood_code_def_entry_fm () = KernelDefinitions.def_formula def_sethood_code_cert;
fun equality_code_def_entry_fm () = KernelDefinitions.def_formula def_equality_code_cert;
fun comprehension_code_def_entry_fm () = KernelDefinitions.def_formula def_comprehension_code_cert;
fun epsilon_code_def_entry_fm () = KernelDefinitions.def_formula def_epsilon_code_cert;
fun class_epsilon_code_def_entry_fm () = KernelDefinitions.def_formula def_class_epsilon_code_cert;
fun formula_substitution_code_def_entry_fm () = KernelDefinitions.def_formula def_formula_substitution_code_cert;
fun term_substitution_code_def_entry_fm () = KernelDefinitions.def_formula def_term_substitution_code_cert;
fun formula_let_code_def_entry_fm () = KernelDefinitions.def_formula def_formula_let_code_cert;
fun term_let_code_def_entry_fm () = KernelDefinitions.def_formula def_term_let_code_cert;
fun conditional_code_def_entry_fm () = KernelDefinitions.def_formula def_conditional_code_cert;
fun fresh_for_terms_def_entry_fm () = KernelDefinitions.def_formula def_fresh_for_terms_cert;
fun comprehension_axiom_def_entry_fm () = KernelDefinitions.def_formula def_comprehension_axiom_cert;
fun choice_axiom_def_entry_fm () = KernelDefinitions.def_formula def_choice_axiom_cert;
fun formula_substitution_axiom_def_entry_fm () = KernelDefinitions.def_formula def_formula_substitution_axiom_cert;
fun term_substitution_axiom_def_entry_fm () = KernelDefinitions.def_formula def_term_substitution_axiom_cert;
fun formula_let_axiom_def_entry_fm () = KernelDefinitions.def_formula def_formula_let_axiom_cert;
fun term_let_axiom_def_entry_fm () = KernelDefinitions.def_formula def_term_let_axiom_cert;
fun conditional_axiom_def_entry_fm () = KernelDefinitions.def_formula def_conditional_axiom_cert;
fun logical_axiom_def_entry_fm () = KernelDefinitions.def_formula def_logical_axiom_cert;
fun bits_0000_def_entry_fm () = KernelDefinitions.def_formula def_bits_0000_cert;
fun bits_0001_def_entry_fm () = KernelDefinitions.def_formula def_bits_0001_cert;
fun bits_0010_def_entry_fm () = KernelDefinitions.def_formula def_bits_0010_cert;
fun bits_0011_def_entry_fm () = KernelDefinitions.def_formula def_bits_0011_cert;
fun bits_0100_def_entry_fm () = KernelDefinitions.def_formula def_bits_0100_cert;
fun bits_0101_def_entry_fm () = KernelDefinitions.def_formula def_bits_0101_cert;
fun bits_0110_def_entry_fm () = KernelDefinitions.def_formula def_bits_0110_cert;
fun bits_0111_def_entry_fm () = KernelDefinitions.def_formula def_bits_0111_cert;
fun bits_1000_def_entry_fm () = KernelDefinitions.def_formula def_bits_1000_cert;
fun bits_1001_def_entry_fm () = KernelDefinitions.def_formula def_bits_1001_cert;
fun bits_1010_def_entry_fm () = KernelDefinitions.def_formula def_bits_1010_cert;
fun bits_1011_def_entry_fm () = KernelDefinitions.def_formula def_bits_1011_cert;
fun bits_1100_def_entry_fm () = KernelDefinitions.def_formula def_bits_1100_cert;
fun bits_1101_def_entry_fm () = KernelDefinitions.def_formula def_bits_1101_cert;
fun bits_1110_def_entry_fm () = KernelDefinitions.def_formula def_bits_1110_cert;
fun bits_1111_def_entry_fm () = KernelDefinitions.def_formula def_bits_1111_cert;
fun at_most_one_name_def_entry_fm () = KernelDefinitions.def_formula def_at_most_one_name_cert;
fun exists_unique_name_def_entry_fm () = KernelDefinitions.def_formula def_exists_unique_name_cert;
fun description_name_def_entry_fm () = KernelDefinitions.def_formula def_description_name_cert;
fun at_most_one_code_def_entry_fm () = KernelDefinitions.def_formula def_at_most_one_code_cert;
fun exists_unique_code_def_entry_fm () = KernelDefinitions.def_formula def_exists_unique_code_cert;
fun description_code_def_entry_fm () = KernelDefinitions.def_formula def_description_code_cert;
fun at_most_one_axiom_def_entry_fm () = KernelDefinitions.def_formula def_at_most_one_axiom_cert;
fun exists_unique_axiom_def_entry_fm () = KernelDefinitions.def_formula def_exists_unique_axiom_cert;
fun description_axiom_def_entry_fm () = KernelDefinitions.def_formula def_description_axiom_cert;
