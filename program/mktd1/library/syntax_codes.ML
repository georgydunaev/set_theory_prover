(* Codes of syntax in V_omega, GitLab #8263 (plan 10, step 2).

   The codes are those of the Enc equations (rule EncAx, mktd1/pedestal/06_definitions.ML): a code is the
   Dunaev pair (tag, arguments), the tag is a numeral set0, set1, ..., a list is a nested pair ending in the empty set, and a
   name is the list of its bits, 8 for each character.
   A conjunction of a list of formulas is coded as its first member and the conjunction of the rest: (and,(p,q)), down to
   (and_empty,0); a disjunction likewise. [WHY] So formulas need no class of the lists of formulas beside them. A pair
   (and,(p,q)) in which q is no code of a conjunction is a member of FormulaCodes too: it is read as "p and q".

   V_omega contains the empty set and every numeral and is closed under successor and pairs.
   VariableCodes, TermCodes and FormulaCodes: the last two are defined together with the class
   ArgumentCodes of the lists of terms, as the least classes closed under the formation steps
   (SyntaxClosed).  [WHY] Least classes, not a recursion on omega: the induction principle is then the
   definition itself, and closure needs no bound on the depth of a code.
   [WHY] A symbol step takes any name and any list of terms.  Which symbols have a definition, with which number of
   arguments, belongs to the axioms of T and so to Prf_T (step 3).
   Unique reading is thm_dunaev_opair_injective with lem_dunaev_pair_not_empty and, for two tags,
   lem_member_not_equal at memberOfNumeral.  [WHY] No theorem says at once that all tags differ: it would be one
   conjunction over all pairs of tags (#8536). *)
use "mktd1/library/stage_member_steps.ML";
use "mktd1/library/ordinal_arithmetic_steps.ML";
structure SyntaxCodeKit =
struct
local
  open GlobVar ThmWithPrf SeqKit VonNeumannStageKit
in
  (* V_omega, the class of hereditarily finite sets. It is no class-universe (thm_hf_not_class_universe). *)
  val hf = EInject (CHValOf (eVStageGraph, om))
  fun num k = set_numeral (IntInf.fromInt k)                                             (* k is a place in numeral_certs *)
  val omegaClosed = fwd (allE (Thm.PedestalDef def_inductive_class_cert [vX,va]) [om]) (Mktd1Reader.theorem "thm_omega_inductive")
  val successorDef = Thm.PedestalDef def_successor_cert [va]
  fun toSuccessor a goal th = rw (eqSym (allE successorDef [a])) goal th             (* a u {a} becomes Succ(a) in goal *)
  val lem_member_of_successor = DefGen.verify "lem_member_of_successor"
    (allI va (impI (toSuccessor (EVar va) (In (EVar va) (ord_succ_of (EVar va))) (selfInSucc (Ident Fau (Set (EVar va)))))))
  val lem_member_in_successor = DefGen.verify "lem_member_in_successor"
    (allI vb (allI va (impI (toSuccessor (EVar va) (In (EVar vb) (ord_succ_of (EVar va)))
      (oldInSucc (Ident Fau (In (EVar vb) (EVar va))))))))
  fun selfInSuccessor s = use (allE lem_member_of_successor [valOf (setPart (concl s))]) s         (* a set ==> a in Succ(a) *)
  fun oldInSuccessor m = let val (x,a) = dest_in (concl m) in use (allE lem_member_in_successor [x,a]) m end
  fun succIn m = use (allE (andE2 omegaClosed) [#1 (dest_in (concl m))]) m               (* n in omega ==> succ n in omega *)
  (* th says goal with the right side of the definition of setk instead of setk *)
  fun toNumeral k goal th = rw (eqSym (Thm.PedestalDef (List.nth (numeral_certs,k)) [])) goal th
  (* [WHY] One object for each k: a proof that needs many numerals contains the way up to the largest one once (#8555). *)
  local
    val known = ref ([] : (int * Thm) list)
  in
    fun numeralInOmega k = case List.find (fn (i,_) => i = k) (!known) of
        SOME (_,th) => th
      | NONE => let val th = toNumeral k (In (num k) om) (if k = 0 then andE1 omegaClosed else succIn (numeralInOmega (k - 1)))
                val th = DefGen.verify ("lem_numeral_" ^ Int.toString k ^ "_in_omega") th
                in known := (k,th) :: !known; th end
  end
  (* the empty set and the numerals are sets, as members of omega: the way over V_omega cites many more theorems (#8552) *)
  val emptySet = in_set (andE1 omegaClosed)
  (* [WHY] Named (#29): the pages of the proofs about codes showed the way up to every tag they mention. *)
  val numeralSets = List.tabulate (length numeral_certs,fn k =>
    DefGen.verify ("lem_numeral_" ^ Int.toString k ^ "_is_set") (in_set (numeralInOmega k)))
  fun numeralSet k = List.nth (numeralSets,k)
  (* |- A1 /\ ... /\ An  ==>  |- Ai, counted from 0 *)
  fun conjunct 1 _ th = th
    | conjunct _ 0 th = andE1 th
    | conjunct n i th = conjunct (n - 1) (i - 1) (andE2 th)
  (* |- set0 in setk /\ ... /\ set(k-1) in setk, for k > 0
     [WHY] Named: a proof that two tags differ showed the way from the smaller one up to the larger one each time. *)
  val numeralMembers =
    let
      fun lemmas k previous =
        if k = length numeral_certs then []
        else
          let
            fun member i = toNumeral k (In (num i) (num k))
              (if i = k - 1 then selfInSuccessor (numeralSet i) else oldInSuccessor (conjunct (k - 1) i (valOf previous)))
            fun all i = if i = k - 1 then member i else andI (member i) (all (i + 1))
            val th = DefGen.verify ("lem_numeral_" ^ Int.toString k ^ "_members") (all 0)
          in th :: lemmas (k + 1) (SOME th) end
    in lemmas 1 NONE end
  (* |- seti in setk, for i < k *)
  fun memberOfNumeral i k = conjunct k i (List.nth (numeralMembers,k - 1))
  val emptyIsZero = Thm.PedestalDef (hd numeral_certs) []                                (* set0 = the empty set *)
  val lem_containing_empty_is_no_pair = SeqKit.lawUnder "lem_containing_empty_is_no_pair" [vn,va,vb]
    (fn [n,_,_] => [In emp n] | _ => err "lem_containing_empty_is_no_pair")
    (fn [n,a,b] => (fn [m] =>
        let val g = Eq n (pr (a,b)) :: gl_of m
        in negI (negE (lift g (allE lem_dunaev_pair_no_empty_member [a,b]))
                   (rw (hyp g (Eq n (pr (a,b)))) (In emp (pr (a,b))) (lift g m))) end
      | _ => err "lem_containing_empty_is_no_pair") | _ => err "lem_containing_empty_is_no_pair")
  (* e : setk = (a,b) ==> Bot *)
  fun numeralIsNoPair k e =
    let val (a,b) = DunaevPairRules.pairParts (#2 (dest_eq (concl e)))
    in if k = 0 then DunaevPairRules.emptyIsNoPair (eqTrans (lift (gl_of e) (eqSym emptyIsZero)) e)
       else negE (lift (gl_of e) (SeqKit.citeLaw lem_containing_empty_is_no_pair [num k,a,b] [rw emptyIsZero (In emp (num k)) (memberOfNumeral 0 k)])) e end
  fun classConstant name = EInject (HC (CpSymbol (name,false,[])))
  val nameCodes = classConstant "NameCodes"
  val variableCodes = classConstant "VariableCodes"
  val termCodes = classConstant "TermCodes"
  val formulaCodes = classConstant "FormulaCodes"
  val argumentCodes = classConstant "ArgumentCodes"
  (* the codes (b,n) with a bit b and n in N *)
  fun oneBitLonger n = EInject (HC (CpSymbol ("OneBitLonger",false,[lo n])))
  fun nameClosed n = EInject (HP (TpSymbol ("isNameClosed",false,[lo n])))
  fun syntaxClosed (t,f,l) = EInject (HP (TpSymbol ("SyntaxClosed",false,[lo t,lo f,lo l])))

  (* A formation step: for all codes of the sorts in domain, the shape filled with them has the sort result. *)
  datatype sort = Term | Formula | Arguments | Name | Var
  datatype shape = Part of int | Tag of int | Empty | Pair of shape * shape
  type step = {domain: sort list, shape: shape, result: sort}
  fun fill parts (Part i) = List.nth (parts,i)
    | fill _ (Tag k) = num k
    | fill _ Empty = emp
    | fill parts (Pair (a,b)) = pr (fill parts a,fill parts b)
  fun conjAll [] = err "empty conjunction"
    | conjAll [p] = p
    | conjAll (p :: ps) = And p (conjAll ps)
  fun stepFormula classOf names {domain,shape,result} =
    let
      val vs = List.take (names,length domain)
      val conclusion = In (fill (map EVar vs) shape) (classOf result)
      val body = if null vs then conclusion
        else Impl (conjAll (ListPair.map (fn (v,s) => In (EVar v) (classOf s)) (vs,domain))) conclusion
    in List.foldr (fn (v,f) => Fa v f) body vs end

  (* the tag of a former is its place in enc_formers, as in EncAx *)
  fun tagOf former =
    let fun at (_,[]) = err ("no former " ^ former) | at (k,f :: fs) = if f = former then k else at (k + 1,fs)
    in at (0,enc_formers) end
  local
    fun parts n = List.foldr Pair (Part (n - 1)) (List.tabulate (n - 1,Part))
    fun step result (former,domain) =
      {domain = domain, shape = Pair (Tag (tagOf former),if null domain then Empty else parts (length domain)), result = result}
    (* let and explicit substitution take a term or a formula as value *)
    fun binding former body = [(former,[Var,Term,body]),(former,[Var,Formula,body])]
  in
    val formulaSteps = map (step Formula)
      ([("bot",[]),("top",[]),("and_empty",[]),("or_empty",[]),("neg",[Formula])]
       @ map (fn former => (former,[Formula,Formula])) ["impl","and","or","iff"]
       @ [("in",[Term,Term]),("formula_variable",[Name]),("forall",[Var,Formula]),("exists",[Var,Formula]),
          ("predicate",[Name,Arguments]),("formula_binder",[Name,Var,Formula]),("formula_conditional",[Formula,Formula,Formula])]
       @ binding "formula_substitution" Formula @ binding "formula_let" Formula)
    val termSteps = map (step Term)
      ([("variable",[Name]),("comprehension",[Var,Formula]),("set_epsilon",[Var,Formula]),("class_epsilon",[Var,Formula]),
        ("operator",[Name,Arguments]),("class_binder",[Name,Var,Formula]),("class_conditional",[Formula,Term,Term])]
       @ binding "class_substitution" Term @ binding "class_let" Term)
    val argumentSteps =
      [{domain = [], shape = Empty, result = Arguments},
       {domain = [Term,Arguments], shape = Pair (Part 0,Part 1), result = Arguments}]
    val syntaxSteps : step list = formulaSteps @ termSteps @ argumentSteps
    val _ = List.app (fn former =>
      if List.exists (fn {shape = Pair (Tag k,_),...} => k = tagOf former | _ => false) syntaxSteps then ()
      else err ("the former " ^ former ^ " of EncAx has no formation step")) enc_formers
    val variableShape = Pair (Tag (tagOf "variable"),Part 0)
    fun variableCode n = fill [n] variableShape
  end
  fun sortClass (t,_,_) Term = t
    | sortClass (_,f,_) Formula = f
    | sortClass (_,_,l) Arguments = l
    | sortClass _ Name = nameCodes
    | sortClass _ Var = variableCodes
  val leastClasses = (termCodes,formulaCodes,argumentCodes)
end
end;

(* Closure conditions with one rule for each formation step, stated by named parts (#8536).

   A clause is a rule, a named rule, or a named conjunction of clauses; the number of a rule is its place in the list of rules.
   [WHY] The proofs work with the rules, one formula "for all letters: premises --> result" each. ruleOf and closed go
   between them and the named statement, and prove each step by the definitions, so a wrong clause does not load. *)
structure ClosureKit =
struct
local
  open GlobVar ThmWithPrf SeqKit CardinalKit SyntaxCodeKit
in
  type predicate = {cert: PedestalDefinitions.def_cert, at: Class.Expression list -> Truth.Expression}
  datatype clause = Rule of Truth.Expression * int | Named of predicate * Class.Expression list * int
                  | Group of predicate * Class.Expression list * clause list
  fun predicate {name,symbol,params,bound,body} : predicate =
    let fun at args = EInject (HP (TpSymbol (symbol,false,map lo args)))
    in {cert = PedestalDefinitions.new_pred_definition {name = name,params = params,extra_bound = bound,lhs = at,rhs = body},at = at} end
  fun clauseFormula (Rule (f,_)) = f
    | clauseFormula (Named (p,args,_)) = #at p args
    | clauseFormula (Group (p,args,_)) = #at p args
  fun clausesFormula clauses = conjAll (map clauseFormula clauses)
  fun splitAnd n th = if n <= 1 then [th] else andE1 th :: splitAnd (n - 1) (andE2 th)
  fun joinAnd [] = err "joinAnd" | joinAnd [t] = t | joinAnd (t :: ts) = both t (joinAnd ts)
  fun splitFormula n f = if n <= 1 then [f] else let val (a,b) = dest_and f in a :: splitFormula (n - 1) b end
  fun lettersOf f = case f of EInject (HP (TpFora _)) => let val (v,g) = dest_fora f in v :: lettersOf g end | _ => []

  (* the goal from the facts, by conjunctions, intersections and the definitions that iffOf knows *)
  fun entail iffOf fact goal =
    let
      fun unfolding f =
        case f of
          EInject (HP (TpIn (t,EInject h))) =>
            (case destCHBinInter h of SOME (A,B) => SOME (elem def_bininter_cert [A,B] t) | NONE => iffOf f)
        | _ => iffOf f
      fun expand th = th ::
        (case concl th of
           EInject (HP (TpConj [_,_])) => expand (andE1 th) @ expand (andE2 th)
         | f => case unfolding f of SOME iff => expand (fwd iff th) | NONE => [])
      val facts = expand fact
      fun prove g =
        case List.find (fn th => concl th = g) facts of
          SOME th => th
        | NONE =>
            case (g,setPart g) of
              (_,SOME t) =>
                (case List.find (fn th => case concl th of EInject (HP (TpIn (u,_))) => u = t | _ => false) facts of
                   SOME m => in_set m | NONE => err "entail: a set")
            | (EInject (HP (TpConj [a,b])),_) => andI (prove a) (prove b)
            | _ => (case unfolding g of SOME iff => bwd iff (prove (rhsOf iff)) | NONE => err "entail")
    in prove goal end
  (* the goal, a rule, from a rule with the same letters: its premises follow from those of the goal, and the result of the
     goal follows from its result *)
  fun convertAt fresh iffOf goal th =
    if concl th = goal then th else
    let
      val ts = map EVar fresh
      val goalAt = concl (allE (Ident Fau goal) ts)
      val thAt = allE th ts
      fun ruleAt () =
        let val (premise,result) = dest_impl goalAt
        in suppose (gl_of thAt) premise (fn h =>
             entail iffOf (use thAt (entail iffOf h (#1 (dest_impl (concl thAt))))) result) end
      val body = if concl thAt = goalAt then thAt else ruleAt ()
    in List.foldr (fn (w,t) => allI w t) body fresh end
  fun freshFor goal = map (fn _ => DefGen.fresh_var ()) (lettersOf goal)
  (* [WHY] The letters of the result are fresh: their names may be free in the context of th. *)
  fun convertFresh iffOf goal th = convertAt (freshFor goal) iffOf goal th
  fun convert iffOf goal th =
    let val vs = lettersOf goal val result = convertFresh iffOf goal th
    in if concl result = goal then result else List.foldr (fn (v,t) => allI v t) (allE result (map EVar vs)) vs end

  fun holds i (Rule (_,j)) = i = j
    | holds i (Named (_,_,j)) = i = j
    | holds i (Group (_,_,clauses)) = List.exists (holds i) clauses
  (* th : the clause.  The rule number i, in the form of the formula goal, up to the names of its letters. *)
  fun ruleOf iffOf goal i clause th =
    let
      fun go (Rule _) th = th
        | go (Named (p,args,_)) th = fwd (unf (#cert p) args) th
        | go (Group (p,args,clauses)) th =
            let fun find ([],_) = err "ruleOf: no such rule"
                  | find (_,[]) = err "ruleOf: parts"
                  | find (c :: cs,t :: ts) = if holds i c then go c t else find (cs,ts)
            in find (clauses,splitAnd (length clauses) (fwd (unf (#cert p) args) th)) end
    in convertFresh iffOf goal (go clause th) end
  (* the clause, from prove i : the rule number i *)
  fun closed iffOf clause prove =
    let
      fun go goal (Rule (_,i)) = convert iffOf goal (prove i)
        | go _ (Named (p,args,i)) = let val iff = unf (#cert p) args in bwd iff (convert iffOf (rhsOf iff) (prove i)) end
        | go _ (Group (p,args,clauses)) =
            let val iff = unf (#cert p) args
                val goals = splitFormula (length clauses) (rhsOf iff)
            in bwd iff (joinAnd (ListPair.map (fn (g,c) => go g c) (goals,clauses))) end
    in go (clauseFormula clause) clause end
end
end;

local
  open GlobVar ThmWithPrf SeqKit SyntaxCodeKit
  fun longer 0 N = N | longer k N = oneBitLonger (longer (k - 1) N)
in
  val def_one_bit_longer_cert = PedestalDefinitions.new_class_definition {
    name = "def_one_bit_longer", params = [vN], extra_bound = [vz,vb,vn],
    lhs = fn [N] => oneBitLonger N | _ => err "OneBitLonger arity",
    rhs = fn [N] => (fn [z,b,n] => CKappa (ClassBound z (Ex b (Ex n
        (And (And (In (EVar b) (num 2)) (In (EVar n) N)) (Eq (EVar z) (pr (EVar b,EVar n)))))))
      | _ => err "OneBitLonger binders") | _ => err "OneBitLonger argument"
  }
  (* a character has 8 bits *)
  val def_name_closed_cert = PedestalDefinitions.new_pred_definition {
    name = "def_name_closed", params = [vN], extra_bound = [],
    lhs = fn [N] => nameClosed N | _ => err "isNameClosed arity",
    rhs = fn [N] => (fn _ => And (In emp N) (Sub (longer 8 N) N)) | _ => err "isNameClosed argument"
  }
  val def_name_codes_cert = PedestalDefinitions.new_class_definition {
    name = "def_name_codes", params = [], extra_bound = [vn,vN],
    lhs = fn [] => nameCodes | _ => err "NameCodes arity",
    rhs = fn [] => (fn [n,N] => CKappa (ClassBound n (Fa N (Impl (nameClosed (EVar N)) (In (EVar n) (EVar N)))))
      | _ => err "NameCodes binders") | _ => err "NameCodes argument"
  }
  val def_variable_codes_cert = PedestalDefinitions.new_class_definition {
    name = "def_variable_codes", params = [], extra_bound = [vx,vn],
    lhs = fn [] => variableCodes | _ => err "VariableCodes arity",
    rhs = fn [] => (fn [x,n] => CKappa (ClassBound x
        (Ex n (And (In (EVar n) nameCodes) (Eq (EVar x) (variableCode (EVar n))))))
      | _ => err "VariableCodes binders") | _ => err "VariableCodes argument"
  }
end;

(* The formation steps: SyntaxClosed(T,F,L), by the kinds of steps. *)
structure SyntaxClosureKit =
struct
local
  open GlobVar ThmWithPrf SeqKit SyntaxCodeKit ClosureKit
  val (vk,vA,vB,vC,vR) = (vari "k",vA,vB,vC,vari "R")
  val letters3 = map vari ["p","q","r"]
  fun rule names pairs code R =
    let val vs = List.take (names,length pairs) val ts = map EVar vs
    in List.foldr (fn (v,f) => Fa v f) (Impl (conjAll (ListPair.map (fn (t,A) => In t A) (ts,pairs))) (In (code ts) R)) vs end
  fun pairs [] = err "pairs" | pairs [t] = t | pairs (t :: ts) = pr (t,pairs ts)
  (* for all parts in the given classes, the code with the tag k and these parts is in R *)
  fun kind name symbol params n = predicate {name = name,symbol = symbol,params = vk :: params @ [vR],bound = List.take (letters3,n),
    body = fn k :: args => (fn names => rule names (List.take (args,n)) (fn ts => pr (k,pairs ts)) (List.last args)) | _ => err symbol}
in
  val unaryClosed = kind "def_unary_closed" "UnaryClosed" [vA] 1
  val binaryClosed = kind "def_binary_closed" "BinaryClosed" [vA,vB] 2
  val ternaryClosed = kind "def_ternary_closed" "TernaryClosed" [vA,vB,vC] 3
  (* the place of the formation step of a former with these sorts *)
  fun stepNumber former sorts =
    let fun at (_,[]) = err ("no formation step for " ^ former)
          | at (i,({domain,shape = Pair (Tag k,_),...} : step) :: rest) = if k = tagOf former andalso domain = sorts then i else at (i + 1,rest)
          | at (i,_ :: rest) = at (i + 1,rest)
    in at (0,syntaxSteps) end
  fun argumentStepNumber n = length syntaxSteps - 2 + n
  (* the clause for one former: sorts of the parts, their classes, the class of the result *)
  fun formerClause former sorts classes R =
    let val i = stepNumber former sorts val k = num (tagOf former)
    in case classes of
         [] => Rule (In (pr (k,emp)) R,i)
       | [A] => Named (unaryClosed,[k,A,R],i)
       | [A,B] => Named (binaryClosed,[k,A,B,R],i)
       | _ => Named (ternaryClosed,k :: classes @ [R],i) end
  (* [WHY] R is a parameter beside the classes of the parts: for "x is not free" the parts are in F and in R (syntax_relations.ML). *)
  fun connectives F R =
    map (fn former => formerClause former [] [] R) ["bot","top","and_empty","or_empty"] @ [formerClause "neg" [Formula] [F] R]
    @ map (fn former => formerClause former [Formula,Formula] [F,F] R) ["impl","and","or","iff"]
    @ [formerClause "formula_conditional" [Formula,Formula,Formula] [F,F,F] R]
  fun atoms T L R = [formerClause "in" [Term,Term] [T,T] R,formerClause "predicate" [Name,Arguments] [nameCodes,L] R]
  fun lists names T L R =
    [Rule (In emp R,argumentStepNumber 0),Rule (rule names [T,L] pairs R,argumentStepNumber 1)]
  fun binding former body classOf R =
    map (fn value => formerClause former [Var,value,body] [variableCodes,classOf value,classOf body] R) [Term,Formula]
  fun scopes former F R = formerClause former [Var,Formula] [variableCodes,F] R
  fun pick (T,_) Term = T | pick (_,F) _ = F
  fun formulaBinders T F = [scopes "forall" F F,scopes "exists" F F,
      formerClause "formula_binder" [Name,Var,Formula] [nameCodes,variableCodes,F] F]
    @ binding "formula_substitution" Formula (pick (T,F)) F @ binding "formula_let" Formula (pick (T,F)) F
  fun termBinders T F = [scopes "comprehension" F T,scopes "set_epsilon" F T,scopes "class_epsilon" F T,
      formerClause "class_binder" [Name,Var,Formula] [nameCodes,variableCodes,F] T]
    @ binding "class_substitution" Term (pick (T,F)) T @ binding "class_let" Term (pick (T,F)) T

  val connectiveClosed = predicate {name = "def_connective_closed",symbol = "ConnectiveClosed",params = [vF,vR],bound = [],
    body = fn [F,R] => (fn _ => clausesFormula (connectives F R)) | _ => err "ConnectiveClosed"}
  val atomClosed = predicate {name = "def_atom_closed",symbol = "AtomClosed",params = [vT,vL,vR],bound = [],
    body = fn [T,L,R] => (fn _ => clausesFormula (atoms T L R)) | _ => err "AtomClosed"}
  val listClosed = predicate {name = "def_list_closed",symbol = "ListClosed",params = [vT,vL,vR],bound = List.take (letters3,2),
    body = fn [T,L,R] => (fn names => clausesFormula (lists names T L R)) | _ => err "ListClosed"}
  val formulaBinderClosed = predicate {name = "def_formula_binder_closed",symbol = "FormulaBinderClosed",params = [vT,vF],bound = [],
    body = fn [T,F] => (fn _ => clausesFormula (formulaBinders T F)) | _ => err "FormulaBinderClosed"}
  val termBinderClosed = predicate {name = "def_term_binder_closed",symbol = "TermBinderClosed",params = [vT,vF],bound = [],
    body = fn [T,F] => (fn _ => clausesFormula (termBinders T F)) | _ => err "TermBinderClosed"}
  fun connectiveClause F R = Group (connectiveClosed,[F,R],connectives F R)
  fun atomClause T L R = Group (atomClosed,[T,L,R],atoms T L R)
  fun listClause T L R = Group (listClosed,[T,L,R],lists letters3 T L R)
  fun symbolClause L R = formerClause "operator" [Name,Arguments] [nameCodes,L] R
  fun conditionalClause F T R = formerClause "class_conditional" [Formula,Term,Term] [F,T,T] R
  fun syntaxClauses (T,F,L) =
    [formerClause "variable" [Name] [nameCodes] T,formerClause "formula_variable" [Name] [nameCodes] F,
     connectiveClause F F,atomClause T L F,symbolClause L T,conditionalClause F T T,
     Group (formulaBinderClosed,[T,F],formulaBinders T F),Group (termBinderClosed,[T,F],termBinders T F),listClause T L L]
  val syntaxClosedDef = predicate {name = "def_syntax_closed",symbol = "SyntaxClosed",params = [vT,vF,vL],bound = [],
    body = fn [T,F,L] => (fn _ => clausesFormula (syntaxClauses (T,F,L))) | _ => err "SyntaxClosed"}
  fun syntaxClause (T,F,L) = Group (syntaxClosedDef,[T,F,L],syntaxClauses (T,F,L))
  fun stepRule classes i = stepFormula (sortClass classes) [va,vb,vd] (List.nth (syntaxSteps,i))
  (* c : SyntaxClosed(T,F,L).  The formation step number i for these classes. *)
  fun syntaxStep classes c i = ruleOf (fn _ => NONE) (stepRule classes i) i (syntaxClause classes) c
  fun syntaxStepsOf classes c = List.tabulate (length syntaxSteps,syntaxStep classes c)
  (* SyntaxClosed(T,F,L) from the formation steps, in their order *)
  fun syntaxClosedI classes steps = closed (fn _ => NONE) (syntaxClause classes) (fn i => List.nth (steps,i))
end
end;
val def_unary_closed_cert = #cert SyntaxClosureKit.unaryClosed;
val def_binary_closed_cert = #cert SyntaxClosureKit.binaryClosed;
val def_ternary_closed_cert = #cert SyntaxClosureKit.ternaryClosed;
val def_connective_closed_cert = #cert SyntaxClosureKit.connectiveClosed;
val def_atom_closed_cert = #cert SyntaxClosureKit.atomClosed;
val def_list_closed_cert = #cert SyntaxClosureKit.listClosed;
val def_formula_binder_closed_cert = #cert SyntaxClosureKit.formulaBinderClosed;
val def_term_binder_closed_cert = #cert SyntaxClosureKit.termBinderClosed;
val def_syntax_closed_cert = #cert SyntaxClosureKit.syntaxClosedDef;

local
  open GlobVar ThmWithPrf SeqKit SyntaxCodeKit
  fun leastSyntaxClass (name,symbol,sort) = PedestalDefinitions.new_class_definition {
    name = name, params = [], extra_bound = [vx,vT,vF,vL],
    lhs = fn [] => symbol | _ => err (name ^ ": arity"),
    rhs = fn [] => (fn [x,T,F,L] =>
        let val classes = (EVar T,EVar F,EVar L)
        in CKappa (ClassBound x (Fa T (Fa F (Fa L (Impl (syntaxClosed classes) (In (EVar x) (sortClass classes sort))))))) end
      | _ => err (name ^ ": binders")) | _ => err (name ^ ": argument")
  }
in
  val def_term_codes_cert = leastSyntaxClass ("def_term_codes",termCodes,Term)
  val def_formula_codes_cert = leastSyntaxClass ("def_formula_codes",formulaCodes,Formula)
  val def_argument_codes_cert = leastSyntaxClass ("def_argument_codes",argumentCodes,Arguments)
end;

(* ---- V_omega ---- *)
local
  open GlobVar ThmWithPrf SeqKit DunaevPairRules CardinalKit VonNeumannStageKit OrdinalIterationKit StageMemberKit SyntaxCodeKit
  val subject = OrdinalArithmeticKit.subject
  val omOn = OrdinalArithmeticKit.omOn
  fun onOf nIn = inOn nIn (at omOn nIn)
  (* m : x in V_omega ==> k (n in omega) (x c= V(n)) *)
  fun bounded m k = leave omOn m (fn _ => k)
  (* n in omega, x c= V(n), x set ==> x in V(succ n) *)
  fun nextStage nIn sub setX = enter (onOf (succIn nIn)) (selfInSuccessor (in_set nIn)) sub setX
  fun intoHf nIn sub setX = enter omOn nIn sub setX
  (* one stage for two members *)
  fun common ma mb k =
    bounded ma (fn nIn => fn subA =>
      bounded (at mb subA) (fn mIn => fn subB =>
        let val nIn = at nIn subB and subA = at subA subB
            val onN = onOf nIn and onM = onOf mIn
        in byCases (trichotomy onN onM)
             (fn lt => k (at mIn lt) (subTrans (at subA lt) (monotone (at onN lt) (at onM lt) (inside lt (at onM lt)))) (at subB lt))
             (fn e => k (at mIn e) (subTrans (at subA e) (monotone (at onN e) (at onM e) (eq_sub1 e))) (at subB e))
             (fn gt => k (at nIn gt) (at subA gt) (subTrans (at subB gt) (monotone (at onM gt) (at onN gt) (inside gt (at onN gt)))))
        end))
  val lem_power_class_in_next_stage = law2 "lem_power_class_in_next_stage" (vX,vn) (fn S => fn n =>
    suppose [] (In n om) (fn nIn => suppose (gl_of nIn) (Sub S (stage n)) (fn sub =>
      let val v = DefGen.fresh_var ()
          val g = In (EVar v) (pow S) :: gl_of sub
          val m = hyp g (In (EVar v) (pow S))
      in subI (pow S) (stage (ord_succ_of n)) v (nextStage (lift g nIn) (subTrans (powSub m) (lift g sub)) (in_set m)) end)))
  (* nIn : n in omega,  sub : S c= V(n)  ==>  succ n in omega, P(S) c= V(succ n) *)
  fun climb (nIn,sub) =
    (succIn nIn,use (use (allE lem_power_class_in_next_stage [#1 (dest_sub (concl sub)),subject nIn]) nIn) sub)
in
  val thm_omega_sub_hf = DefGen.verify "thm_omega_sub_hf" (use (allE (Mktd1Reader.theorem "lem_ordinal_sub_stage") [om]) omOn)

  val thm_hf_empty_member = DefGen.verify "thm_hf_empty_member" (into thm_omega_sub_hf (andE1 omegaClosed))

  val thm_hf_succ_closed = law1 "thm_hf_succ_closed" va (fn a => suppose [] (In a hf) (fn ma =>
    bounded ma (fn nIn => fn sub =>
      let val onS = onOf (succIn nIn)
          val nIn = at nIn sub and sa = at (in_set ma) sub
          val old = monotone (at (onOf nIn) sub) (at onS sub) (at (inside (selfInSuccessor (in_set nIn)) (at onS nIn)) sub)
          val self = nextStage nIn sub sa
          val v = DefGen.fresh_var ()
          val m = hyp (In (EVar v) (succ a) :: gl_of sub) (In (EVar v) (succ a))
          val S = stage (ord_succ_of (subject nIn))
          val whole = subI (succ a) S v (succCases a m (fn l => into old (into sub l))
                        (fn e => rw (eqSym e) (In (EVar v) S) (at self e)))
      in toSuccessor a (In (ord_succ_of a) hf) (intoHf (succIn nIn) whole (hereditary whole (stageSet (at onS sub)))) end)))

  val thm_hf_pair_closed = law2 "thm_hf_pair_closed" (va,vb) (fn a => fn b =>
    suppose [] (And (In a hf) (In b hf)) (fn h =>
      common (andE1 h) (andE2 h) (fn nIn => fn subA => fn subB =>
        let val nIn = at nIn subB
            val (_,S) = dest_sub (concl subB)
            val setPair = pairIsSet (at (in_set (andE1 h)) subB) (at (in_set (andE2 h)) subB)
            val low = use (allE DunaevPair.in_powers [a,b,S]) (both (at subA subB) subB)
            val (nIn,high) = climb (climb (climb (climb (nIn,subRefl (gl_of subB) S))))
        in intoHf nIn (subTrans low high) setPair end)))

  (* a member differs from the set that contains it, so smaller numerals differ from larger ones *)
  val lem_member_not_equal = law2 "lem_member_not_equal" (va,vb) (fn a => fn b =>
    suppose [] (In a b) (fn m =>
      let val h = Eq a b val g = h :: gl_of m
      in negI (absurdSelf (rw (hyp g h) (In b b) (lift g m))) end))
end;

(* ---- isNameClosed(N): a name n in N with 8 more bits is in N ---- *)
structure NameClosureKit =
struct
local
  open GlobVar ThmWithPrf SeqKit DunaevPairRules CardinalKit VonNeumannStageKit SyntaxCodeKit
  fun subjectOf m = #1 (dest_in (concl m))
  fun argument closed = case concl closed of
      EInject (HP (TpSymbol (_,_,[EInject (HLO (VClass N))]))) => N | _ => err "isNameClosed"
in
  (* forall N b n. b in 2 /\ n in N --> (b,n) in OneBitLonger(N) *)
  val lem_one_bit_longer_member = law3 "lem_one_bit_longer_member" (vN,vb,vn) (fn N => fn b => fn n =>
    suppose [] (And (In b (num 2)) (In n N)) (fn h =>
      let
        val z = pr (b,n)
        val rule = elem def_one_bit_longer_cert [N] z
        val body = #2 (dest_and (rhsOf rule))
        val (v,inner) = dest_ex body
        val atB = case Truth_Expression_subst (lo b) Nat.zero v inner of SOME f => f | NONE => err "lem_one_bit_longer_member"
        val setZ = pairIsSet (in_set (andE1 h)) (in_set (andE2 h))
      in bwd rule (andI setZ (exI body b (exI atB n (andI h (eqRefl (gl_of h) z))))) end))
  (* b in 2, n in M ==> (b,n) in OneBitLonger(M)
     [WHY] By the lemma, because its proof uses the fact on n more than once: written out here, the proof for a name
     doubles with every bit, and its number of nodes passes the 63-bit int (Overflow in the page generator). *)
  fun longerI (b,n) =
    use (allE lem_one_bit_longer_member [#2 (dest_in (concl n)),subjectOf b,subjectOf n]) (both b n)
  (* isNameClosed(N) from  empty in N  and  k [n in N,b1 in 2,...,b8 in 2] : the longer name in N *)
  fun nameClosedI gl N zero k =
    let
      val rule = unf def_name_closed_cert [N]
      val (L,_) = dest_sub (#2 (dest_and (rhsOf rule)))
      val v = DefGen.fresh_var ()
      (* m : t in OneBitLonger^i(N), the facts for the bits before it ==> t with these bits in front is in N *)
      fun peel 0 m bits = k (at' m m :: rev (map (at' m) bits))
        | peel i m bits =
            let val M = case #2 (dest_in (concl m)) of
                    EInject (HC (CpSymbol (_,_,[EInject (HLO (VClass M))]))) => M | _ => err "nameClosedI"
                fun front t = List.foldl (fn (b,r) => pr (subjectOf b,r)) t bits
            in choose (andE2 (fwd (elem def_one_bit_longer_cert [M] (subjectOf m)) m)) (fn _ => fn ex =>
                 choose ex (fn _ => fn fact =>
                   rw (eqSym (andE2 fact)) (In (front (subjectOf m)) N)
                      (peel (i - 1) (andE2 (andE1 fact)) (andE1 (andE1 fact) :: bits)))) end
      and at' m th = lift (gl_of m) th
    in bwd rule (andI (lift gl zero) (subI L N v (peel 8 (hyp (In (EVar v) L :: gl) (In (EVar v) L)) []))) end
  (* closed : isNameClosed(N) gives  empty in N  and  [n in N,b1 in 2,...,b8 in 2] ==> the longer name in N *)
  fun nameClosedE closed =
    let val th = fwd (unf def_name_closed_cert [argument closed]) closed
    in (andE1 th, fn n :: bits => into (andE2 th) (List.foldr longerI n bits) | [] => err "nameClosedE") end
end
end;

(* ---- the classes of codes ---- *)
local
  open GlobVar ThmWithPrf SeqKit CardinalKit VonNeumannStageKit SyntaxCodeKit NameClosureKit ClosureKit SyntaxClosureKit
  fun parts th = case concl th of EInject (HP (TpConj [_,_])) => andE1 th :: parts (andE2 th) | _ => [th]
  fun allAnd [] = err "allAnd" | allAnd [t] = t | allAnd (t :: ts) = both t (allAnd ts)
  fun numeralInHf k = into thm_omega_sub_hf (numeralInOmega k)
  (* the shape at the given parts is in V_omega, or is a set, when the parts are *)
  fun build pairLaw (tag,empty) facts shape =
    let fun go (Part i) = List.nth (facts,i)
          | go (Tag k) = tag k
          | go Empty = empty
          | go (Pair (p,q)) =
              let val a = go p and b = go q
              in use (allE pairLaw [shapeOf p,shapeOf q]) (both a b) end
        and shapeOf s = fill (map (fn f => #1 (part (concl f))) facts) s
        and part f = case f of EInject (HP (TpIn ab)) => ab | _ => (valOf (setPart f),emp)
    in go shape end
  val inHf = build thm_hf_pair_closed (numeralInHf,thm_hf_empty_member)
  val isSet = build DunaevPair.pair_set (numeralSet,emptySet)
  (* prove a formation step at the classes classOf, from the facts x_i in classOf(domain i) *)
  fun proveStep gl names classOf ({domain,...} : step) k =
    let
      val vs = List.take (names,length domain)
      fun close th = List.foldr (fn (v,t) => allI v t) th vs
    in
      if null vs then k []
      else close (suppose gl (conjAll (ListPair.map (fn (v,s) => In (EVar v) (classOf s)) (vs,domain))) (fn h => k (parts h)))
    end
  fun stepAt th facts =
    if null facts then th
    else use (allE (at th (hd facts)) (map (fn f => #1 (dest_in (concl f))) facts)) (allAnd facts)

  val nameShape = List.foldr (fn (i,r) => Pair (Part i,r)) (Part 0) (List.tabulate (8,fn i => i + 1))
  (* n in NameCodes, isNameClosed(N) ==> n in N *)
  fun leaveNames m closed =
    let val (n,_) = dest_in (concl m) and N = (case concl closed of
                EInject (HP (TpSymbol (_,_,[EInject (HLO (VClass N))]))) => N | _ => err "isNameClosed")
    in use (allE (andE2 (fwd (elem def_name_codes_cert [] n) m)) [N]) (at closed m) end
  fun setsOf facts = map in_set facts
  val names3 = [va,vb,vd]
  (* the bits 0 and 1 are members of 2, a member of omega *)
  val bitSub = inside (numeralInOmega 2) OrdinalArithmeticKit.omOn
  val numeralSub = thm_omega_sub_hf
in
  val thm_name_codes_closed = DefGen.verify "thm_name_codes_closed"
    (let
       fun least gl setX k = (* the element is in every closed N *)
         let val w = DefGen.fresh_var ()
             val x = valOf (setPart (concl setX))
             val all = allI vN (allE (allI w (suppose gl (nameClosed (EVar w)) k)) [EVar vN])
         in bwd (elem def_name_codes_cert [] x) (andI (lift gl setX) all) end
     in nameClosedI [] nameCodes
          (least [] emptySet (fn c => #1 (nameClosedE c)))
          (fn facts => least (gl_of (hd facts)) (isSet (setsOf facts) nameShape)
             (fn c => #2 (nameClosedE c) (leaveNames (at (hd facts) c) c :: map (fn f => at f c) (tl facts)))) end)

  val thm_name_codes_induction = law1 "thm_name_codes_induction" vN (fn N =>
    suppose [] (nameClosed N) (fn c =>
      let val v = DefGen.fresh_var ()
      in subI nameCodes N v (leaveNames (hyp (In (EVar v) nameCodes :: gl_of c) (In (EVar v) nameCodes)) c) end))

  val lem_name_codes_in_hf = DefGen.verify "lem_name_codes_in_hf"
    (use (allE thm_name_codes_induction [hf])
       (nameClosedI [] hf thm_hf_empty_member (fn facts =>
          inHf (hd facts :: map (fn b => into numeralSub (into bitSub b)) (tl facts)) nameShape)))

  (* n in NameCodes ==> the code of the variable named n is in VariableCodes *)
  val lem_variable_code = law1 "lem_variable_code" vn (fn n =>
    suppose [] (In n nameCodes) (fn m =>
      let val c = variableCode n
          val rule = elem def_variable_codes_cert [] c
          val ex = #2 (dest_and (rhsOf rule))
      in bwd rule (andI (isSet [in_set m] variableShape) (exI ex n (andI m (eqRefl (gl_of m) c)))) end))

  val lem_variable_codes_in_hf = DefGen.verify "lem_variable_codes_in_hf"
    (let val v = DefGen.fresh_var ()
         val m = Ident Fau (In (EVar v) variableCodes)
     in subI variableCodes hf v
          (choose (andE2 (fwd (elem def_variable_codes_cert [] (EVar v)) m)) (fn _ => fn fact =>
             rw (eqSym (andE2 fact)) (In (EVar v) hf)
                (inHf [into lem_name_codes_in_hf (andE1 fact)] variableShape))) end)

  (* induction on codes: classes closed under the formation steps contain the codes *)
  val thm_syntax_code_induction = law3 "thm_syntax_code_induction" (vT,vF,vL) (fn T => fn F => fn L =>
    suppose [] (syntaxClosed (T,F,L)) (fn c =>
      let fun sub (cert,least,target) =
            let val v = DefGen.fresh_var ()
                val m = hyp (In (EVar v) least :: gl_of c) (In (EVar v) least)
            in subI least target v (use (allE (andE2 (fwd (elem cert [] (EVar v)) m)) [T,F,L]) (at c m)) end
      in andI (andI (sub (def_term_codes_cert,termCodes,T)) (sub (def_formula_codes_cert,formulaCodes,F)))
              (sub (def_argument_codes_cert,argumentCodes,L)) end))

  (* The three least classes are closed under the formation steps.
     [WHY] One lemma for each number of parts and class of the result, and the clauses of SyntaxClosed(T,F,L) taken apart once. A written proof
     for each of the 36 steps had 69818 nodes, and the size counts: plan 10 proves in T that this proof is a proof (GitLab #8555). *)
  local
    val (vk,vR) = (vari "k",vari "R")
    val letters = map vari ["p","q","r"]
    fun certOf Term = def_term_codes_cert | certOf Formula = def_formula_codes_cert
      | certOf Arguments = def_argument_codes_cert | certOf _ = err "least class"
    val variables = (EVar vT,EVar vF,EVar vL)
    fun everyClosed f = Fa vT (Fa vF (Fa vL (Impl (syntaxClosed variables) f)))
    fun forAll vs th = List.foldr (fn (v,t) => allI v t) th vs
    val everyClosedI = forAll [vT,vF,vL]
    val shapes = [Pair (Part 0,Part 1),Pair (Part 0,Pair (Part 1,Part 2)),Pair (Part 0,Pair (Part 1,Pair (Part 2,Part 3)))]
    val kinds = [(unaryClosed,"unary"),(binaryClosed,"binary"),(ternaryClosed,"ternary")]
    fun closedFor n args = #at (#1 (List.nth (kinds,n - 1))) args
    (* KindClosed(k,As,R) from  k [p in A1,...] : <k,<p,...>> in R *)
    fun kindClosedI gl n args prove =
      let val vs = List.take (letters,n)
          val premise = conjAll (ListPair.map (fn (v,A) => In (EVar v) A) (vs,tl args))
      in bwd (unf (#cert (#1 (List.nth (kinds,n - 1)))) args) (forAll vs (suppose gl premise (fn h => prove (splitAnd n h)))) end
    fun kindClosedE n args th facts =
      let val rule = fwd (unf (#cert (#1 (List.nth (kinds,n - 1)))) args) th
      in use (allE (at rule (hd facts)) (map (#1 o dest_in o concl) facts)) (joinAnd facts) end
    (* smaller classes of parts *)
    fun monotone n = law ("lem_" ^ #2 (List.nth (kinds,n - 1)) ^ "_closed_for_smaller_classes")
        (vk :: vR :: List.take ([vA,vB,vC],n) @ List.take (map vari ["X","Y","Z"],n)) (fn k :: R :: classes =>
      let val (As,Xs) = (List.take (classes,n),List.drop (classes,n))
      in suppose [] (conjAll (closedFor n (k :: As @ [R]) :: ListPair.map (fn (X,A) => Sub X A) (Xs,As))) (fn h =>
           let val rule :: subs = splitAnd (n + 1) h
           in kindClosedI (gl_of h) n (k :: Xs @ [R]) (fn facts =>
                kindClosedE n (k :: As @ [R]) rule (ListPair.map (fn (sub,m) => into sub m) (subs,facts))) end) end
      | _ => err "monotone")
    (* x is in the least class when it is a set and in the class of every closed triple *)
    fun inLeast sort = law1 ("lem_" ^ symbolOf sort ^ "_code_from_all_closed_classes") vx (fn x =>
      suppose [] (And (Set x) (everyClosed (In x (sortClass variables sort)))) (fn h => bwd (elem (certOf sort) [] x) h))
    and symbolOf Term = "term" | symbolOf Formula = "formula" | symbolOf _ = "argument"
    val leastMember = map (fn sort => (sort,inLeast sort)) [Term,Formula,Arguments]
    fun memberFor sort = #2 (valOf (List.find (fn (s,_) => s = sort) leastMember))
    fun everyClosedE all c = use (allE (at all c) [EVar vT,EVar vF,EVar vL]) c
    fun least (n,sort) = law ("lem_" ^ #2 (List.nth (kinds,n - 1)) ^ "_closed_for_" ^ symbolOf sort ^ "_codes") (vk :: List.take ([vA,vB,vC],n))
        (fn args as (k :: _) =>
      let val R = sortClass variables sort
      in suppose [] (And (Set k) (everyClosed (closedFor n (args @ [R])))) (fn h =>
           kindClosedI (gl_of h) n (args @ [sortClass leastClasses sort]) (fn facts =>
             let val setX = isSet (at (andE1 h) (hd facts) :: setsOf facts) (List.nth (shapes,n - 1)) val x = valOf (setPart (concl setX))
             in use (allE (memberFor sort) [x]) (andI setX (everyClosedI (suppose (gl_of setX) (syntaxClosed variables) (fn c =>
                  kindClosedE n (args @ [R]) (everyClosedE (andE2 h) c) (map (fn m => at m c) facts))))) end)) end
      | _ => err "least")
    val monotoneLaws = map monotone [1,2,3]
    val leastLaws = map (fn key => (key,least key)) [(1,Term),(1,Formula),(2,Term),(2,Formula),(3,Term),(3,Formula)]
    (* the clauses for every closed triple (T,F,L), with their numbers; every part of SyntaxClosed(T,F,L) is taken apart once *)
    val closedTriple = Ident Fau (syntaxClosed variables)
    fun leaves th clause = case clause of
        Group (p,args,clauses) =>
          List.concat (ListPair.map (fn (t,c) => leaves t c) (splitAnd (length clauses) (fwd (unf (#cert p) args) th),clauses))
      | Named (_,_,i) => [(i,th)]
      | Rule (_,i) => [(i,th)]
    val clauses = leaves closedTriple (syntaxClause variables)
    val inclusions = splitAnd 3 (let val th = use (allE thm_syntax_code_induction [EVar vT,EVar vF,EVar vL]) closedTriple
                                 in both (andE1 (andE1 th)) (both (andE2 (andE1 th)) (andE2 th)) end)
    fun inclusion sort = case sort of
        Term => hd inclusions | Formula => List.nth (inclusions,1) | Arguments => List.nth (inclusions,2)
      | _ => subRefl (gl_of closedTriple) (sortClass leastClasses sort)
    val smaller = map (fn s => (s,inclusion s)) [Term,Formula,Arguments,Name,Var]
    fun smallerFor s = #2 (valOf (List.find (fn (t,_) => t = s) smaller))
    (* th, a fact for a closed triple, where c is this hypothesis among others *)
    fun under c th = use (at (impI th) c) c
    fun stepOf i = List.nth (syntaxSteps,i)
    fun clauseAt i = #2 (valOf (List.find (fn (j,_) => i = j) clauses))
    (* |- the clause number i for the least classes *)
    fun leastClause (Named (_,k :: _,i)) =
          let val {domain,result,...} = stepOf i val n = length domain
              val old = map (sortClass variables) domain and new = map (sortClass leastClasses) domain
              val th = use (allE (List.nth (monotoneLaws,n - 1)) (k :: sortClass variables result :: old @ new))
                           (joinAnd (clauseAt i :: map smallerFor domain))
          in use (allE (#2 (valOf (List.find (fn (key,_) => key = (n,result)) leastLaws))) (k :: new))
               (andI (case #shape (stepOf i) of Pair (Tag k,_) => numeralSet k | _ => err "leastClause") (everyClosedI (impI th))) end
      | leastClause (Rule (f,i)) =
          let val {domain,shape,result} = stepOf i val vs = List.take (lettersOf f,length domain)
              fun member facts =
                let val setX = isSet (setsOf facts) shape val x = valOf (setPart (concl setX))
                in use (allE (memberFor result) [x]) (andI setX (everyClosedI (suppose (gl_of setX) (syntaxClosed variables) (fn c =>
                     let val smallerFacts = ListPair.map (fn (s,m) => into (under c (smallerFor s)) (at m c)) (domain,facts)
                     in stepAt (under c (clauseAt i)) smallerFacts end)))) end
          in if null vs then member [] else
             forAll vs (suppose [] (conjAll (ListPair.map (fn (v,s) => In (EVar v) (sortClass leastClasses s)) (vs,domain)))
               (fn h => member (splitAnd (length vs) h))) end
      | leastClause (Group (p,args,clauses)) = bwd (unf (#cert p) args) (joinAnd (map leastClause clauses))
      | leastClause _ = err "leastClause"
  in
    val thm_syntax_codes_closed = DefGen.verify "thm_syntax_codes_closed" (leastClause (syntaxClause leastClasses))
  end

  val thm_syntax_codes_in_hf = DefGen.verify "thm_syntax_codes_in_hf"
    (let
       val classes = (hf,hf,hf)
       fun raise_ Name m = into lem_name_codes_in_hf m
         | raise_ Var m = into lem_variable_codes_in_hf m
         | raise_ _ m = m
       fun prove (st as {domain,shape,...} : step) =
         proveStep [] names3 (sortClass classes) st (fn facts => inHf (ListPair.map (fn (s,m) => raise_ s m) (domain,facts)) shape)
     in use (allE thm_syntax_code_induction [hf,hf,hf])
          (syntaxClosedI classes (map prove syntaxSteps)) end)
end;

(* [WHY] Prov_T is to be a formula of T, so the facts about codes must hold in T: InT refuses a proof that uses
   Omnis, Credo or an axiom of F only. *)
val _ = List.app (ignore o ThmWithPrf.InT)
  [thm_omega_sub_hf,thm_hf_empty_member,thm_hf_succ_closed,thm_hf_pair_closed,
   DunaevPair.not_empty,DunaevPair.injective,
   NameClosureKit.lem_one_bit_longer_member,thm_name_codes_closed,thm_name_codes_induction,
   lem_variable_code,lem_variable_codes_in_hf,
   thm_syntax_codes_closed,thm_syntax_code_induction,thm_syntax_codes_in_hf];

fun one_bit_longer_def_entry_fm () = PedestalDefinitions.def_formula def_one_bit_longer_cert;
fun name_closed_def_entry_fm () = PedestalDefinitions.def_formula def_name_closed_cert;
fun name_codes_def_entry_fm () = PedestalDefinitions.def_formula def_name_codes_cert;
fun variable_codes_def_entry_fm () = PedestalDefinitions.def_formula def_variable_codes_cert;
fun unary_closed_def_entry_fm () = PedestalDefinitions.def_formula def_unary_closed_cert;
fun binary_closed_def_entry_fm () = PedestalDefinitions.def_formula def_binary_closed_cert;
fun ternary_closed_def_entry_fm () = PedestalDefinitions.def_formula def_ternary_closed_cert;
fun connective_closed_def_entry_fm () = PedestalDefinitions.def_formula def_connective_closed_cert;
fun atom_closed_def_entry_fm () = PedestalDefinitions.def_formula def_atom_closed_cert;
fun list_closed_def_entry_fm () = PedestalDefinitions.def_formula def_list_closed_cert;
fun formula_binder_closed_def_entry_fm () = PedestalDefinitions.def_formula def_formula_binder_closed_cert;
fun term_binder_closed_def_entry_fm () = PedestalDefinitions.def_formula def_term_binder_closed_cert;
fun syntax_closed_def_entry_fm () = PedestalDefinitions.def_formula def_syntax_closed_cert;
fun term_codes_def_entry_fm () = PedestalDefinitions.def_formula def_term_codes_cert;
fun formula_codes_def_entry_fm () = PedestalDefinitions.def_formula def_formula_codes_cert;
fun argument_codes_def_entry_fm () = PedestalDefinitions.def_formula def_argument_codes_cert;
