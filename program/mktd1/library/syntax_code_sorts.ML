(* T derives that a code is in its class, GitLab #8554 (plan 10, step 4.4).

   NameCodesCode, ..., ArgumentCodesCode   the codes of the class terms for the classes of codes,
   OneBitLongerCode(t)          the code of the class term OneBitLonger(N), for the code t of the class term N,
   isClosedTermCode(t)          t is the code of a class term in which no variable is free,
   InclusionCode(a,b), PairStepCode(a,b,r), UnaryStepCode(k,a,r), ..., BitStepCode
                                the codes of the closed formulas that say how the members of a class are formed,
   DerivesMember(D,c,r)         for each code term t of c, the formula "t is a member of r" is provable from D,
   DerivesNameSteps(D), ...     the closed formulas for the formation steps are provable from D.
   [WHY] The formation steps are premises: they are theorems of T, but that T proves them is the work of D1 (steps 4.5 and 4.10).
   [WHY] The parts of a step are put in one after the other: "if p in a, then if q in b, then ..." needs no rule for conjunctions.
   [WHY] A name is made longer by one bit eight times, as in isNameClosed: one formula for eight bits would have nine quantifiers. *)
structure SyntaxSortKit =
struct
local
  open GlobVar ThmWithPrf SeqKit CardinalKit SyntaxCodeKit ClosureKit SyntaxRelationKit SyntaxRuleKit SyntaxQuantifierKit SyntaxAxiomKit SyntaxNameKit SyntaxSchemaKit
       SyntaxCodeTermKit SyntaxProvabilityKit
  val (va,vb,vc,vk,vr,vt) = (vari "a",vari "b",vari "c",vari "k",vari "r",vari "t")
  fun symbolString t = case t of EInject (HC (CpSymbol (s,_,_))) => s | _ => err "the symbol of a class"
  fun operatorCode name ts = pr (num (tagOf "operator"),pr (name,listOf ts))
  fun define name symbol vs body = PedestalDefinitions.new_class_definition {
    name = name, params = vs, extra_bound = [], lhs = codeSymbol symbol, rhs = fn ts => fn _ => body ts }
  fun constant name symbol K = define name symbol [] (fn _ => operatorCode (nameTerm (symbolString K)) [])
  fun relation name args = EInject (HP (TpSymbol (name,false,map lo args)))
  fun condition name symbol params bound body = PedestalDefinitions.new_pred_definition {
    name = name, params = params, extra_bound = bound, lhs = relation symbol, rhs = body }
in
  val nameClass = codeSymbol "NameCodesCode" []
  val variableClass = codeSymbol "VariableCodesCode" []
  val termClass = codeSymbol "TermCodesCode" []
  val formulaClass = codeSymbol "FormulaCodesCode" []
  val argumentClass = codeSymbol "ArgumentCodesCode" []
  val nameClassDef = constant "def_name_codes_code" "NameCodesCode" nameCodes
  val variableClassDef = constant "def_variable_codes_code" "VariableCodesCode" variableCodes
  val termClassDef = constant "def_term_codes_code" "TermCodesCode" termCodes
  val formulaClassDef = constant "def_formula_codes_code" "FormulaCodesCode" formulaCodes
  val argumentClassDef = constant "def_argument_codes_code" "ArgumentCodesCode" argumentCodes
  fun oneBitLongerCode t = codeSymbol "OneBitLongerCode" [t]
  val oneBitLongerDef = define "def_one_bit_longer_code" "OneBitLongerCode" [vt]
    (operatorCode (nameTerm (symbolString (oneBitLonger emp))))
  fun longerClass 0 = nameClass | longerClass k = oneBitLongerCode (longerClass (k - 1))
  (* the code term of the tag k *)
  fun tagCode 0 = emptySetCode | tagCode k = numeralCode (digits k)

  fun closedTermCode t = relation "isClosedTermCode" [t]
  val closedTermDef = condition "def_closed_term_code" "isClosedTermCode" [vt] [vx]
    (fn [t] => (fn [x] => And (In t termCodes) (Fa x (In t (notFreeCodes (EVar x)))) | _ => err "isClosedTermCode")
      | _ => err "isClosedTermCode")

  (* ---- the closed formulas ---- *)
  fun variableNamed s = codeSymbol "VariableCode" [nameTerm s]
  fun memberCode (s,t) = codeSymbol "MembershipCode" [s,t]
  local
    val [p,q,u,n] = map variableNamed ["p","q","u","N"]
    fun all s f = universalCode (nameTerm s,f)
    fun if_ (s,a) f = implicationCode (memberCode (s,a),f)
  in
    fun inclusionCode (a,b) = codeSymbol "InclusionCode" [a,b]
    fun pairStepCode (a,b,r) = codeSymbol "PairStepCode" [a,b,r]
    fun unaryStepCode (k,a,r) = codeSymbol "UnaryStepCode" [k,a,r]
    fun binaryStepCode (k,a,b,r) = codeSymbol "BinaryStepCode" [k,a,b,r]
    fun ternaryStepCode (k,a,b,c,r) = codeSymbol "TernaryStepCode" [k,a,b,c,r]
    val bitStepCode = codeSymbol "BitStepCode" []
    val inclusionDef = define "def_inclusion_code" "InclusionCode" [va,vb]
      (fn [a,b] => all "p" (if_ (p,a) (memberCode (p,b))) | _ => err "InclusionCode")
    val pairStepDef = define "def_pair_step_code" "PairStepCode" [va,vb,vr]
      (fn [a,b,r] => all "p" (all "q" (if_ (p,a) (if_ (q,b) (memberCode (pairCode (p,q),r))))) | _ => err "PairStepCode")
    val unaryStepDef = define "def_unary_step_code" "UnaryStepCode" [vk,va,vr]
      (fn [k,a,r] => all "p" (if_ (p,a) (memberCode (pairCode (k,p),r))) | _ => err "UnaryStepCode")
    val binaryStepDef = define "def_binary_step_code" "BinaryStepCode" [vk,va,vb,vr]
      (fn [k,a,b,r] => all "p" (all "q" (if_ (p,a) (if_ (q,b) (memberCode (pairCode (k,pairCode (p,q)),r))))) | _ => err "BinaryStepCode")
    (* the formula after the three quantifiers of the next one, for the terms s, t, u in place of the variables *)
    val ternaryStepAtDef = define "def_ternary_step_at_code" "TernaryStepAtCode" [vk,va,vb,vc,vr,vari "s",vt,vari "u"]
      (fn [k,a,b,c,r,s,t,u] => if_ (s,a) (if_ (t,b) (if_ (u,c) (memberCode (pairCode (k,pairCode (s,pairCode (t,u))),r))))
        | _ => err "TernaryStepAtCode")
    val ternaryStepDef = define "def_ternary_step_code" "TernaryStepCode" [vk,va,vb,vc,vr]
      (fn [k,a,b,c,r] => all "p" (all "q" (all "u" (codeSymbol "TernaryStepAtCode" [k,a,b,c,r,p,q,u]))) | _ => err "TernaryStepCode")
    (* for all N, OneBitLonger(N) contains the pairs of a member of 2 and a member of N *)
    val bitStepDef = define "def_bit_step_code" "BitStepCode" [] (fn _ => all "N" (pairStepCode (tagCode 2,n,oneBitLongerCode n)))
  end

  (* ---- the premises ---- *)
  fun derivesMember (D,c,r) = relation "DerivesMember" [D,c,r]
  val derivesMemberDef = condition "def_derives_member" "DerivesMember" [vD,vc,vr] [vt]
    (fn [D,c,r] => (fn [t] => Fa t (Impl (In (pr (c,EVar t)) codeTermPairs) (provable (D,memberCode (EVar t,r)))) | _ => err "DerivesMember")
      | _ => err "DerivesMember")
  (* [WHY] A premise with a name of its own: thm_derives_ternary with its parts would have more than 160 symbols. *)
  fun derivesTernaryStep args = relation "DerivesTernaryStep" args
  val derivesTernaryStepDef = condition "def_derives_ternary_step" "DerivesTernaryStep" [vD,vk,va,vb,vc,vr] []
    (fn [D,k,a,b,c,r] => (fn _ => conjAll (map closedTermCode [a,b,c,r] @ [provable (D,ternaryStepCode (k,a,b,c,r))]))
      | _ => err "DerivesTernaryStep")
  fun premise name symbol codes others = condition name symbol [vD] []
    (fn [D] => (fn _ => conjAll (map (fn s => relation s [D]) others @ map (fn p => provable (D,p)) codes)) | _ => err symbol)
  val nameSteps = [memberCode (emptySetCode,nameClass),memberCode (tagCode 0,tagCode 2),memberCode (tagCode 1,tagCode 2),bitStepCode,
                   inclusionCode (longerClass 8,nameClass)]
  fun derivesNameSteps D = relation "DerivesNameSteps" [D]
  val nameStepsDef = premise "def_derives_name_steps" "DerivesNameSteps" nameSteps []
  val variableStep = unaryStepCode (tagCode (tagOf "variable"),nameClass,variableClass)
  fun derivesVariableSteps D = relation "DerivesVariableSteps" [D]
  val variableStepsDef = premise "def_derives_variable_steps" "DerivesVariableSteps" [variableStep] ["DerivesNameSteps"]

  fun provableParts f = case f of
      EInject (HP (TpSymbol ("Provable",_,[EInject (HLO (VClass D)),EInject (HLO (VClass p))]))) => (D,p) | _ => err "Provable"
  (* ---- for proofs: the definitions of the codes, by their symbols ---- *)
  val codeDefinitions =
    [("VariableCode",def_variable_code_cert),("MembershipCode",def_membership_code_cert),("EqualityCode",def_equality_code_cert),
     ("EqualityName",def_equality_name_cert),("ImplicationCode",def_implication_code_cert),("NegationCode",def_negation_code_cert),
     ("UniversalCode",def_universal_code_cert),("EmptySetCode",def_empty_set_code_cert),("NumeralCode",def_numeral_code_cert),
     ("PairCode",def_pair_code_cert),("NameCodesCode",nameClassDef),("VariableCodesCode",variableClassDef),("TermCodesCode",termClassDef),
     ("FormulaCodesCode",formulaClassDef),("ArgumentCodesCode",argumentClassDef),("OneBitLongerCode",oneBitLongerDef),
     ("InclusionCode",inclusionDef),("PairStepCode",pairStepDef),("UnaryStepCode",unaryStepDef),("BinaryStepCode",binaryStepDef),
     ("TernaryStepCode",ternaryStepDef),("TernaryStepAtCode",ternaryStepAtDef),("BitStepCode",bitStepDef)]
end
end;
val def_name_codes_code_cert = SyntaxSortKit.nameClassDef;
val def_variable_codes_code_cert = SyntaxSortKit.variableClassDef;
val def_term_codes_code_cert = SyntaxSortKit.termClassDef;
val def_formula_codes_code_cert = SyntaxSortKit.formulaClassDef;
val def_argument_codes_code_cert = SyntaxSortKit.argumentClassDef;
val def_one_bit_longer_code_cert = SyntaxSortKit.oneBitLongerDef;
val def_closed_term_code_cert = SyntaxSortKit.closedTermDef;
val def_inclusion_code_cert = SyntaxSortKit.inclusionDef;
val def_pair_step_code_cert = SyntaxSortKit.pairStepDef;
val def_unary_step_code_cert = SyntaxSortKit.unaryStepDef;
val def_binary_step_code_cert = SyntaxSortKit.binaryStepDef;
val def_ternary_step_code_cert = SyntaxSortKit.ternaryStepDef;
val def_ternary_step_at_code_cert = SyntaxSortKit.ternaryStepAtDef;
val def_bit_step_code_cert = SyntaxSortKit.bitStepDef;
val def_derives_member_cert = SyntaxSortKit.derivesMemberDef;
val def_derives_ternary_step_cert = SyntaxSortKit.derivesTernaryStepDef;
val def_derives_name_steps_cert = SyntaxSortKit.nameStepsDef;
val def_derives_variable_steps_cert = SyntaxSortKit.variableStepsDef;

(* The instances of a closed formula at closed class terms, whose codes may be variables. *)
structure SyntaxInstanceKit =
struct
local
  open GlobVar ThmWithPrf SeqKit CardinalKit SyntaxCodeKit ClosureKit SyntaxRelationKit SyntaxRuleKit SyntaxQuantifierKit SyntaxAxiomKit SyntaxNameKit
       SyntaxCodeTermKit SyntaxProvabilityKit SyntaxCodeSubstitutionKit SyntaxSortKit
  fun subject m = #1 (dest_in (concl m))
  fun arguments vals = map (fn EInject (HLO (VClass t)) => t | _ => err "a code with an argument that is no class term") vals
  fun parts t = case t of EInject h => (case destCHOPair h of SOME ab => ab | NONE => err "a pair") | _ => err "a pair"
  fun sequent D p = In (pr (emp,p)) (derivableSequents D)
in
  (* |- t = t', where the symbols of codeDefinitions are replaced by their definitions in t', down to names and variables *)
  fun written t =
    let
      fun go context t th =
        case t of
          EInject h =>
            (case destCHOPair h of
               SOME (a,b) =>
                 let val (a,th) = go (fn u => context (pr (u,b))) a th
                     val (b,th) = go (fn u => context (pr (a,u))) b th
                 in (pr (a,b),th) end
             | NONE =>
                 (case h of
                    HC (CpSymbol (s,_,vals)) =>
                      (case List.find (fn (symbol,_) => symbol = s) codeDefinitions of
                         SOME (_,cert) =>
                           let val def = unf cert (arguments vals) val (_,u) = dest_eq (concl def)
                           in go context u (rw def (context u) th) end
                       | NONE => (t,th))
                  | _ => (t,th)))
        | _ => (t,th)
    in #2 (go (Eq t) t (eqRefl [] t)) end
  (* c : isClosedTermCode(t) *)
  fun closedValue c : value =
    let val t = case concl c of EInject (HP (TpSymbol (_,_,[EInject (HLO (VClass t))]))) => t | _ => err "isClosedTermCode"
        val both = fwd (unf def_closed_term_code_cert [t]) c
    in {isTerm = andE1 both,notFree = fn y => SOME (allE (andE2 both) [y])} end
  (* |- isClosedTermCode(t), for t written with the codes of known *)
  fun closedCode known t =
    let
      val eq = written t val (_,u) = dest_eq (concl eq)
      val v = DefGen.fresh_var ()
      val (isTerm,notFree) = notFreeWith known (EVar v) SyntaxCodeKit.Term u
      val gl = gl_of notFree
      val all = allI vx (allE (allI v (rw (lift gl (eqSym eq)) (In t (notFreeCodes (EVar v))) notFree)) [EVar vx])
    in bwd (unf def_closed_term_code_cert [t]) (andI (lift gl (rw (eqSym eq) (In t termCodes) isTerm)) all) end
  (* From  whole : Provable(D,<code of a closed formula "for all x, ...: if p1, then if p2, ... then q">),  values : the class terms for
     x, ...,  facts : Provable(D,p1), Provable(D,p2), ... at these terms:  Provable(D,goal), for goal, the code of q at these terms. *)
  fun derive gl D known values whole facts goal =
    let
      fun inside th = let val (_,p) = SyntaxSortKit.provableParts (concl th) val eq = written p
                      in rw eq (sequent D (#2 (dest_eq (concl eq)))) (lift gl (fwd (provableIff (D,p)) th)) end
      fun conclusionOf th = #2 (parts (subject th))
      val known = known @ values
      fun one (value,d) =
        let
          val (_,rest) = parts (conclusionOf (#sequent d)) val (y,p) = parts rest val x = #2 (parts y)
          val s = subject (#isTerm value)
          val th = rw (eqSym (unf def_universal_code_cert [x,p])) (sequent D (universalCode (x,p))) (#sequent d)
          val {instance,formula} = closedInstance known value x p
        in SyntaxCalculusKit.instance D (x,s,p,subject formula) formula instance {context = [],formula = formula,sequent = th} end
      fun formulaFact p = codeFactWith known (SyntaxCodeKit.Formula,p)
      fun detached (fact,d) =
        let
          val (_,rest) = parts (conclusionOf (#sequent d)) val (p,q) = parts rest
          val first = {context = [],formula = #formula d,
                       sequent = rw (eqSym (unf def_implication_code_cert [p,q])) (sequent D (implicationCode (p,q))) (#sequent d)}
        in SyntaxCalculusKit.detach D (formulaFact q) first {context = [],formula = formulaFact p,sequent = inside fact} end
      val start = {context = [],formula = whole,sequent = inside whole}
      val th = #sequent (List.foldl detached (List.foldl one start values) facts)
    in bwd (provableIff (D,goal)) (rw (eqSym (written goal)) (sequent D goal) th) end
end
end;

(* ---- closed class terms ---- *)
local
  open GlobVar ThmWithPrf SeqKit CardinalKit SyntaxCodeKit ClosureKit SyntaxRelationKit SyntaxCodeTermKit SyntaxSortKit SyntaxInstanceKit
  val (vc,vt) = (vari "c",vari "t")
in
  val thm_code_term_closed = law2 "thm_code_term_closed" (vc,vt) (fn c => fn t =>
    suppose [] (In (pr (c,t)) codeTermPairs) (fn m =>
      bwd (unf def_closed_term_code_cert [t]) (andI (use (freshAll thm_code_term_is_term [c,t]) m)
        (generalize vx (fn x => use (freshAll thm_code_term_not_free [x,c,t]) m)))))
  fun closed name t = DefGen.verify name (closedCode [] t)
  val lem_name_codes_code_closed = closed "lem_name_codes_code_closed" nameClass
  val lem_variable_codes_code_closed = closed "lem_variable_codes_code_closed" variableClass
  val lem_term_codes_code_closed = closed "lem_term_codes_code_closed" termClass
  val lem_formula_codes_code_closed = closed "lem_formula_codes_code_closed" formulaClass
  val lem_argument_codes_code_closed = closed "lem_argument_codes_code_closed" argumentClass
  val lem_one_bit_longer_code_closed = law1 "lem_one_bit_longer_code_closed" vt (fn t =>
    suppose [] (closedTermCode t) (fn c => closedCode [closedValue c] (oneBitLongerCode t)))
end;

(* ---- the instances of the steps, for one member of each class ---- *)
structure SyntaxMemberKit =
struct
local
  open GlobVar ThmWithPrf SeqKit CardinalKit SyntaxCodeKit ClosureKit LeastClassKit SyntaxRelationKit SyntaxRelationClosureKit SyntaxCodeTermKit
       SyntaxProvabilityKit SyntaxSortKit SyntaxInstanceKit
  val (va,vb,vc,vk,vr,vt,vh,vm) = (vari "a",vari "b",vari "c",vari "k",vari "r",vari "t",vari "h",vari "m")
  fun isCodeTerm ct = In (pr ct) codeTermPairs
  (* m : (c,t) in CodeTermPairs *)
  fun read m = case #1 (dest_in (concl m)) of EInject h => valOf (destCHOPair h) | _ => err "a pair"
  fun closedTerm m = closedValue (use (let val (c,t) = read m in freshAll thm_code_term_closed [c,t] end) m)
  (* t from  m : t is a code term of the pair (a,b):  k (first, second, t = PairCode(...)) *)
  fun takeApart m k =
    let val (c,t) = read m val (a,b) = case c of EInject h => valOf (destCHOPair h) | _ => err "a pair"
    in choose (use (freshAll thm_code_term_of_pair [a,b,t]) m) (fn _ => fn ex => choose ex (fn _ => fn fact =>
         case splitAnd 3 fact of [eq,first,second] => k (first,second,eq) | _ => err "takeApart")) end
  (* first, second : t and u are code terms of c ==> t = u *)
  fun sameTerm first second =
    let val rule = fwd (unf TypeFormerModels.def_single_valued_cert [codeTermPairs]) thm_code_term_unique
        val (c,t) = read first val (_,u) = read second
    in use (allE (EqSubst.freshen rule) [c,t,u]) (both first second) end
  (* fact : DerivesMember(D,c,r),  m : (c,t) in CodeTermPairs ==> Provable(D,<t is a member of r>) *)
  fun memberAt fact m =
    let val args = case concl fact of EInject (HP (TpSymbol (_,_,vals))) => map (fn EInject (HLO (VClass t)) => t | _ => err "memberAt") vals
          | _ => err "memberAt"
        val [D,c,r] = args
    in use (allE (at (fwd (unf def_derives_member_cert args) fact) m) [#2 (read m)]) m end
  (* DerivesMember(D,c,r), from  prove m : Provable(D,<t is a member of r>)  for m : (c,t) in CodeTermPairs *)
  fun memberI gl (D,c,r) prove =
    bwd (unf def_derives_member_cert [D,c,r]) (generalize vt (fn t => suppose gl (isCodeTerm (c,t)) prove))
  fun provableAt (D,r) eq th =
    let val (t,u) = dest_eq (concl eq) in rw (eqSym eq) (provable (D,memberCode (t,r))) th end
in
  val (isCodeTerm,takeApart,sameTerm,memberAt,memberI,provableAt,closedTerm) = (isCodeTerm,takeApart,sameTerm,memberAt,memberI,provableAt,closedTerm)

  (* one code term is enough, because a set has only one *)
  val thm_derives_member_by_term = law "thm_derives_member_by_term" [vD,vc,vt,vr] (fn [D,c,t,r] =>
      suppose [] (And (isCodeTerm (c,t)) (provable (D,memberCode (t,r)))) (fn h =>
        memberI (gl_of h) (D,c,r) (fn m => provableAt (D,r) (sameTerm m (at (andE1 h) m)) (at (andE2 h) m)))
    | _ => err "thm_derives_member_by_term")
  val thm_derives_included = law "thm_derives_included" [vD,va,vb,vc] (fn [D,a,b,c] =>
      suppose [] (conjAll [closedTermCode a,closedTermCode b,provable (D,inclusionCode (a,b)),derivesMember (D,c,a)]) (fn h =>
        memberI (gl_of h) (D,c,b) (fn m =>
          case splitAnd 4 (at h m) of
            [ca,cb,step,fact] => derive (gl_of m) D [closedValue ca,closedValue cb] [closedTerm m] step [memberAt fact m] (memberCode (#2 (read m),b))
          | _ => err "thm_derives_included"))
    | _ => err "thm_derives_included")
  val thm_derives_pair = law "thm_derives_pair" [vD,va,vb,vr,vc,vh] (fn [D,a,b,r,c,d] =>
      suppose [] (conjAll (map closedTermCode [a,b,r] @ [provable (D,pairStepCode (a,b,r)),derivesMember (D,c,a),derivesMember (D,d,b)])) (fn h =>
        memberI (gl_of h) (D,pr (c,d),r) (fn m => takeApart m (fn (first,second,eq) =>
          case splitAnd 6 (at h eq) of
            [ca,cb,cr,step,f,g] => provableAt (D,r) eq
              (derive (gl_of eq) D (map closedValue [ca,cb,cr]) [closedTerm first,closedTerm second] step [memberAt f first,memberAt g second]
                 (memberCode (pairCode (#2 (read first),#2 (read second)),r)))
          | _ => err "thm_derives_pair")))
    | _ => err "thm_derives_pair")

  (* The code with the tag k and one, two or three parts.
     [WHY] The tag has the letter t for its code term: so one theorem serves all formation steps with this number of parts.
     stepPremises gives the premises about the classes and the step, partsOf the closed class terms and the provable step from them. *)
  local
    fun plain step = (fn (D,t,cs,r) => map closedTermCode (cs @ [r]) @ [provable (D,step (t,cs,r))],fn _ => fn facts => facts)
    fun tagged name classes members (stepPremises,partsOf) = law name ([vD,vk,vt] @ classes @ [vr] @ members) (fn D :: k :: t :: rest =>
        let
          val n = length classes
          val (cs,r,xs) = (List.take (rest,n),List.nth (rest,n),List.drop (rest,n + 1))
          fun codes [x] = x | codes (x :: xs) = pr (x,codes xs) | codes [] = err name
          fun terms [m] = #2 (read m) | terms (m :: ms) = pairCode (#2 (read m),terms ms) | terms [] = err name
          val premises = isCodeTerm (k,t) :: stepPremises (D,t,cs,r)
                         @ ListPair.map (fn (x,c) => derivesMember (D,x,c)) (xs,cs)
        in suppose [] (conjAll premises) (fn h =>
          memberI (gl_of h) (D,pr (k,codes xs),r) (fn m => takeApart m (fn (tag,args,eq) =>
            let
              (* all : t = the code term with the parts found so far in front of the rest *)
              fun go found rest all wrap 1 = finish (found @ [rest]) all
                | go found rest all wrap i = takeApart rest (fn (first,second,part) =>
                    let val u = pairCode (#2 (read first),#2 (read second))
                        val (whole,_) = dest_eq (concl all)
                    in go (found @ [first]) second (rw part (Eq whole (wrap u)) (at all part))
                         (fn v => wrap (pairCode (#2 (read first),v))) (i - 1) end)
              and finish ms all =
                case splitAnd (length premises) (at h all) of
                  tagFact :: given =>
                    let
                      val k = length given - n
                      val facts = partsOf (D,t,cs,r) (List.take (given,k)) @ List.drop (given,k)
                      val gl = gl_of all
                      val known = map closedValue (List.take (facts,n + 1))
                      val whole = List.nth (facts,n + 1) val members = List.drop (facts,n + 2)
                      val same = sameTerm (lift gl tag) tagFact
                      val goal = memberCode (pairCode (t,terms ms),r)
                      val th = derive gl D (closedTerm tagFact :: known) (map closedTerm ms) whole
                                 (ListPair.map (fn (f,m) => memberAt f (lift gl m)) (members,ms)) goal
                      val th = rw (eqSym same) (provable (D,memberCode (pairCode (#2 (read tag),terms ms),r))) th
                    in provableAt (D,r) all th end
                | _ => err name
            in go [] args eq (fn v => pairCode (#2 (read tag),v)) n end))) end
      | _ => err name)
  in
    val thm_derives_unary = tagged "thm_derives_unary" [va] [vc]
      (plain (fn (t,[a],r) => unaryStepCode (t,a,r) | _ => err "thm_derives_unary"))
    val thm_derives_binary = tagged "thm_derives_binary" [va,vb] [vc,vh]
      (plain (fn (t,[a,b],r) => binaryStepCode (t,a,b,r) | _ => err "thm_derives_binary"))
    val thm_derives_ternary = tagged "thm_derives_ternary" [va,vb,vc] [vari "d",vh,vm]
      (fn (D,t,cs,r) => [derivesTernaryStep (D :: t :: cs @ [r])],
       fn (D,t,cs,r) => fn facts => ClosureKit.splitAnd 5 (fwd (unf def_derives_ternary_step_cert (D :: t :: cs @ [r])) (hd facts)))
  end

  (* ---- names, bit by bit ---- *)
  fun ruleAt i ts facts = apply codeTermClosure thm_code_term_pairs_closed codeTermPairs i ts facts
  val zero = Thm.PedestalDef (hd numeral_certs) []                                              (* set0 = the empty set *)
  (* |- (setk, its code term) in CodeTermPairs *)
  fun tagTerm 0 = rw (eqSym zero) (isCodeTerm (num 0,emptySetCode)) (ruleAt 0 [] [])
    | tagTerm k = ruleAt k [] []
  fun byTerm (D,c,t,r) isTerm th = use (freshAll thm_derives_member_by_term [D,c,t,r]) (both isTerm th)
  fun nameStep i th = List.nth (splitAnd (length nameSteps) (fwd (unf def_derives_name_steps_cert [case concl th of
      EInject (HP (TpSymbol (_,_,[EInject (HLO (VClass D))]))) => D | _ => err "nameStep"]) th),i)
  (* m : b in 2 ==> goal, from  prove i (b = seti)  for i = 0, 1 *)
  fun bitCases m goal prove =
    let
      val (b,_) = dest_in (concl m)
      fun go k m =
        let val a = num (k - 1)
            val m = rw (Thm.PedestalDef (List.nth (numeral_certs,k)) []) (In b (ord_succ_of a)) m
            val m = rw (freshAll (Thm.PedestalDef def_successor_cert [va]) [a]) (In b (succ a)) m
            fun none m = botE (negE (at (allE thm_not_in_emptyset [b]) m) (rw zero (In b emp) m)) goal
        in VonNeumannStageKit.succCases a m (if k = 1 then none else go (k - 1)) (prove (k - 1)) end
    in go 2 m end
  (* a bit is a member of 2 *)
  val lem_derives_bit = law2 "lem_derives_bit" (vD,vb) (fn D => fn b =>
    suppose [] (And (derivesNameSteps D) (In b (num 2))) (fn h =>
      let val goal = derivesMember (D,b,tagCode 2)
      in bitCases (andE2 h) goal (fn k => fn e =>
           rw (eqSym e) goal (byTerm (D,num k,tagCode k,tagCode 2) (lift (gl_of e) (tagTerm k)) (at (nameStep (k + 1) (andE1 h)) e))) end))
  val thm_derives_one_bit_longer = law "thm_derives_one_bit_longer" [vD,va,vb,vn] (fn [D,a,b,n] =>
      suppose [] (conjAll [derivesNameSteps D,closedTermCode a,In b (num 2),derivesMember (D,n,a)]) (fn h =>
        case splitAnd 4 h of
          [steps,ca,bit,rest] =>
            let
              val gl = gl_of h val r = oneBitLongerCode a
              val step = derive gl D [] [closedValue ca] (nameStep 3 steps) [] (pairStepCode (tagCode 2,a,r))
              val two = lift gl (use (freshAll thm_code_term_closed [num 2,tagCode 2]) (tagTerm 2))
              val cr = use (freshAll lem_one_bit_longer_code_closed [a]) ca
              val bitFact = use (freshAll lem_derives_bit [D,b]) (andI steps bit)
            in use (freshAll thm_derives_pair [D,tagCode 2,a,r,b,n]) (joinAnd [two,ca,cr,step,bitFact,rest]) end
        | _ => err "thm_derives_one_bit_longer")
    | _ => err "thm_derives_one_bit_longer")
  (* m : c in K ==> DerivesMember(D,c,r), from the closure condition of the class of these c *)
  val member = DefGen.fresh_var ()
  fun derivedClass (D,r) = CKappa (ClassBound member (derivesMember (D,EVar member,r)))
  fun intoClass (D,r) setC th = let val c = valOf (setPart (concl setC)) in bwd (kappa_iff (derivedClass (D,r)) c) (andI (lift (gl_of th) setC) th) end
  fun outOfClass (D,r) m = andE2 (fwd (kappa_iff (derivedClass (D,r)) (#1 (dest_in (concl m)))) m)
  val pairSet = EqSubst.freshen thm_dunaev_pair_set
  fun pairIsSet a b = use (allE pairSet [valOf (setPart (concl a)),valOf (setPart (concl b))]) (both a b)
  val thm_derives_name_codes = law2 "thm_derives_name_codes" (vD,vc) (fn D => fn c =>
    suppose [] (derivesNameSteps D) (fn steps => suppose (gl_of steps) (In c nameCodes) (fn m =>
      let
        val classed = (D,nameClass)
        val closed = NameClosureKit.nameClosedI (gl_of steps) (derivedClass classed)
          (intoClass classed emptySet (byTerm (D,emp,emptySetCode,nameClass) (lift (gl_of steps) (ruleAt 0 [] [])) (nameStep 0 steps)))
          (fn n :: bits =>
            let
              val steps = at steps n val gl = gl_of n
              val closedLonger = List.foldl (fn (_,cs) => use (freshAll lem_one_bit_longer_code_closed
                  [case concl (hd cs) of EInject (HP (TpSymbol (_,_,[EInject (HLO (VClass t))]))) => t | _ => err "closed"]) (hd cs) :: cs)
                [lem_name_codes_code_closed] (List.tabulate (8,fn i => i))                    (* the longest class first *)
              fun closedAt k = lift gl (List.nth (closedLonger,8 - k))
              fun add (bit,(k,setN,fact)) =
                let val (b,_) = dest_in (concl bit) val n = valOf (setPart (concl setN))
                in (k + 1,pairIsSet (in_set bit) setN,
                    use (freshAll thm_derives_one_bit_longer [D,longerClass k,b,n]) (joinAnd [steps,closedAt k,bit,fact])) end
              val (_,setN,fact) = List.foldr add (0,in_set n,outOfClass classed n) bits
              val c = valOf (setPart (concl setN))
              val last = use (freshAll thm_derives_included [D,longerClass 8,nameClass,c]) (joinAnd [closedAt 8,closedAt 0,nameStep 4 steps,fact])
            in intoClass classed setN last end
          | [] => err "thm_derives_name_codes")
      in outOfClass classed (into (use (freshAll thm_name_codes_induction [derivedClass classed]) closed) m) end)))
  fun codeStep cert i n th = List.nth (splitAnd n (fwd (unf cert [case concl th of
      EInject (HP (TpSymbol (_,_,[EInject (HLO (VClass D))]))) => D | _ => err "codeStep"]) th),i)
  val thm_derives_variable_codes = law2 "thm_derives_variable_codes" (vD,vc) (fn D => fn c =>
    suppose [] (derivesVariableSteps D) (fn steps => suppose (gl_of steps) (In c variableCodes) (fn m =>
      choose (andE2 (fwd (elem def_variable_codes_cert [] c) m)) (fn _ => fn fact =>
        let
          val steps = at steps fact and gl = gl_of fact val (n,_) = dest_in (concl (andE1 fact)) and k = tagOf "variable"
          val name = use (use (freshAll thm_derives_name_codes [D,n]) (codeStep def_derives_variable_steps_cert 0 2 steps)) (andE1 fact)
          val th = use (freshAll thm_derives_unary [D,num k,tagCode k,nameClass,variableClass,n])
            (joinAnd [lift gl (tagTerm k),lift gl lem_name_codes_code_closed,lift gl lem_variable_codes_code_closed,
                      codeStep def_derives_variable_steps_cert 1 2 steps,name])
        in rw (eqSym (andE2 fact)) (derivesMember (D,c,variableClass)) th end))))
end
end;

(* ---- terms, formulas and lists of terms ---- *)
structure SyntaxStepKit =
struct
local
  open GlobVar ThmWithPrf SeqKit SyntaxCodeKit ClosureKit SyntaxRelationKit SyntaxCodeTermKit SyntaxProvabilityKit SyntaxSortKit
in
  fun classCode Name = nameClass
    | classCode Var = variableClass
    | classCode SyntaxCodeKit.Term = termClass
    | classCode SyntaxCodeKit.Formula = formulaClass
    | classCode Arguments = argumentClass
  (* the code of the closed formula for a formation step *)
  fun stepCode ({domain,shape,result} : step) =
    let val r = classCode result
    in case (shape,map classCode domain) of
         (Empty,_) => memberCode (emptySetCode,r)
       | (Pair (Tag k,_),[]) => memberCode (pairCode (tagCode k,emptySetCode),r)
       | (Pair (Tag k,_),[a]) => unaryStepCode (tagCode k,a,r)
       | (Pair (Tag k,_),[a,b]) => binaryStepCode (tagCode k,a,b,r)
       | (Pair (Tag k,_),[a,b,c]) => ternaryStepCode (tagCode k,a,b,c,r)
       | (_,[a,b]) => pairStepCode (a,b,r)
       | _ => err "stepCode" end
  (* The formation steps in groups, in their order: the symbol for "the formulas of the group are provable from D", and their number.
     [WHY] One conjunction of all would exceed the limit of a statement, 160 symbols. *)
  val groups =
    [("def_derives_negation_steps","DerivesNegationSteps",5),
     ("def_derives_connective_steps","DerivesConnectiveSteps",4),
     ("def_derives_quantifier_steps","DerivesQuantifierSteps",4),
     ("def_derives_predicate_steps","DerivesPredicateSteps",3),
     ("def_derives_formula_binding_steps","DerivesFormulaBindingSteps",4),
     ("def_derives_comprehension_steps","DerivesComprehensionSteps",4),
     ("def_derives_operator_steps","DerivesOperatorSteps",3),
     ("def_derives_term_binding_steps","DerivesTermBindingSteps",4),
     ("def_derives_argument_steps","DerivesArgumentSteps",2)]
  fun derivesSyntaxSteps D = EInject (HP (TpSymbol ("DerivesSyntaxSteps",false,[lo D])))
  local
    fun define (_,[]) = [] | define (steps,(name,symbol,n) :: rest) =
          premise name symbol (map stepCode (List.take (steps,n))) [] :: define (List.drop (steps,n),rest)
    val _ = if List.foldl (fn ((_,_,n),m) => m + n) 0 groups = length syntaxSteps then ()
            else err "syntax_code_sorts.ML: the groups are not the formation steps"
  in
    val groupDefs = define (syntaxSteps,groups)
    val syntaxStepsDef = premise "def_derives_syntax_steps" "DerivesSyntaxSteps" [] ("DerivesVariableSteps" :: map #2 groups)
  end
  (* |- Provable(D,stepCode st), for the formation step number i, from steps : DerivesSyntaxSteps(D) *)
  fun stepFact D steps i =
    let
      val all = splitAnd (1 + length groups) (fwd (unf syntaxStepsDef [D]) steps)
      fun find (i,(cert,(_,_,n)) :: rest,th :: ths) =
            if i < n then List.nth (splitAnd n (fwd (unf cert [D]) th),i) else find (i - n,rest,ths)
        | find _ = err "stepFact"
    in find (i,ListPair.zip (groupDefs,groups),tl all) end
  fun variableFact D steps = hd (splitAnd (1 + length groups) (fwd (unf syntaxStepsDef [D]) steps))
end
end;
val def_derives_negation_steps_cert = List.nth (SyntaxStepKit.groupDefs,0);
val def_derives_connective_steps_cert = List.nth (SyntaxStepKit.groupDefs,1);
val def_derives_quantifier_steps_cert = List.nth (SyntaxStepKit.groupDefs,2);
val def_derives_predicate_steps_cert = List.nth (SyntaxStepKit.groupDefs,3);
val def_derives_formula_binding_steps_cert = List.nth (SyntaxStepKit.groupDefs,4);
val def_derives_comprehension_steps_cert = List.nth (SyntaxStepKit.groupDefs,5);
val def_derives_operator_steps_cert = List.nth (SyntaxStepKit.groupDefs,6);
val def_derives_term_binding_steps_cert = List.nth (SyntaxStepKit.groupDefs,7);
val def_derives_argument_steps_cert = List.nth (SyntaxStepKit.groupDefs,8);
val def_derives_syntax_steps_cert = SyntaxStepKit.syntaxStepsDef;

local
  open GlobVar ThmWithPrf SeqKit CardinalKit SyntaxCodeKit LeastClassKit SyntaxCodeTermKit SyntaxProvabilityKit SyntaxSortKit SyntaxStepKit SyntaxMemberKit
  val vc = vari "c"
  fun subject m = #1 (dest_in (concl m))
  fun closedLemma Name = lem_name_codes_code_closed
    | closedLemma Var = lem_variable_codes_code_closed
    | closedLemma SyntaxCodeKit.Term = lem_term_codes_code_closed
    | closedLemma SyntaxCodeKit.Formula = lem_formula_codes_code_closed
    | closedLemma Arguments = lem_argument_codes_code_closed
  (* the classes of the codes for which T derives that they are in TermCodes, FormulaCodes, ArgumentCodes *)
  fun classes D = (derivedClass (D,termClass),derivedClass (D,formulaClass),derivedClass (D,argumentClass))
  fun setOf facts =
    let fun go (Part i) = in_set (List.nth (facts,i))
          | go (Tag k) = numeralSet k
          | go Empty = emptySet
          | go (Pair (a,b)) = pairIsSet (go a) (go b)
    in go end
  val lem_derives_syntax_codes = law1 "lem_derives_syntax_codes" vD (fn D =>
    let
      val (T,F,L) = classes D
      fun included (A,B) = Sub A B
      val goal = And (And (included (termCodes,T)) (included (formulaCodes,F))) (included (argumentCodes,L))
      fun sortFact steps (Name,m) = use (use (freshAll thm_derives_name_codes [D,subject m]) (codeStep def_derives_variable_steps_cert 0 2 (variableFact D steps))) m
        | sortFact steps (Var,m) = use (use (freshAll thm_derives_variable_codes [D,subject m]) (variableFact D steps)) m
        | sortFact _ (sort,m) = outOfClass (D,classCode sort) m
      val rules : rule list = map (fn ({domain,shape,...} : step) =>
        {letters = length domain, premises = fn ts => ListPair.map (fn (t,s) => Fact (In t (sortClass (classes D) s))) (ts,domain),
         result = fn ts => fill ts shape}) syntaxSteps
      val closure : closure = {ruleAt = fn _ => err "not used", join = fn _ => SyntaxClosureKit.syntaxClosedI (classes D)}
    in suppose [] (derivesSyntaxSteps D) (fn steps =>
      let
        fun prove i ts ms =
          let
            val {domain,shape,result} = List.nth (syntaxSteps,i)
            val gl = if null ms then gl_of steps else gl_of (hd ms)
            val steps = lift gl steps
            val step = stepFact D steps i
            val r = classCode result
            val facts = ListPair.map (sortFact steps) (domain,ms)
            val closedFacts = map (lift gl o closedLemma) (domain @ [result])
            fun byLaw th args premises = use (freshAll th (D :: args)) (joinAnd premises)
            fun tagged th k = byLaw th (num k :: tagCode k :: map classCode domain @ [r] @ ts) (lift gl (tagTerm k) :: closedFacts @ step :: facts)
            val th = case (shape,length domain) of
                (Empty,_) => byTerm (D,emp,emptySetCode,r) (lift gl (ruleAt 0 [] [])) step
              | (Pair (Tag k,_),0) => byTerm (D,pr (num k,emp),pairCode (tagCode k,emptySetCode),r)
                                        (lift gl (ruleAt pairPlace [num k,emp,tagCode k,emptySetCode] [tagTerm k,ruleAt 0 [] []])) step
              | (Pair (Tag k,_),1) => tagged thm_derives_unary k
              | (Pair (Tag k,_),2) => tagged thm_derives_binary k
              | (Pair (Tag k,_),3) =>
                  let val args = D :: tagCode k :: map classCode domain @ [r]
                      val whole = bwd (unf def_derives_ternary_step_cert args) (joinAnd (closedFacts @ [step]))
                  in byLaw thm_derives_ternary (num k :: tagCode k :: map classCode domain @ [r] @ ts) (lift gl (tagTerm k) :: whole :: facts) end
              | _ => byLaw thm_derives_pair (map classCode domain @ [r] @ ts) (closedFacts @ step :: facts)
          in intoClass (D,r) (setOf ms shape) th end
        val closed = closedI [va,vb,vd] rules closure (gl_of steps) emp prove
        val th = use (freshAll thm_syntax_code_induction [T,F,L]) closed
      in if concl th = goal then th else err "lem_derives_syntax_codes" end) end)
  fun sorted name (sort,K) choose = law2 name (vD,vc) (fn D => fn c =>
    suppose [] (derivesSyntaxSteps D) (fn steps => suppose (gl_of steps) (In c K) (fn m =>
      outOfClass (D,classCode sort) (into (choose (use (freshAll lem_derives_syntax_codes [D]) steps)) m))))
in
  val lem_derives_syntax_codes = lem_derives_syntax_codes
  val thm_derives_term_codes = sorted "thm_derives_term_codes" (SyntaxCodeKit.Term,termCodes) (andE1 o andE1)
  val thm_derives_formula_codes = sorted "thm_derives_formula_codes" (SyntaxCodeKit.Formula,formulaCodes) (andE2 o andE1)
  val thm_derives_argument_codes = sorted "thm_derives_argument_codes" (Arguments,argumentCodes) andE2
end;

fun name_codes_code_def_entry_fm () = PedestalDefinitions.def_formula def_name_codes_code_cert;
fun variable_codes_code_def_entry_fm () = PedestalDefinitions.def_formula def_variable_codes_code_cert;
fun term_codes_code_def_entry_fm () = PedestalDefinitions.def_formula def_term_codes_code_cert;
fun formula_codes_code_def_entry_fm () = PedestalDefinitions.def_formula def_formula_codes_code_cert;
fun argument_codes_code_def_entry_fm () = PedestalDefinitions.def_formula def_argument_codes_code_cert;
fun ternary_step_at_code_def_entry_fm () = PedestalDefinitions.def_formula def_ternary_step_at_code_cert;
fun derives_ternary_step_def_entry_fm () = PedestalDefinitions.def_formula def_derives_ternary_step_cert;
fun one_bit_longer_code_def_entry_fm () = PedestalDefinitions.def_formula def_one_bit_longer_code_cert;
fun closed_term_code_def_entry_fm () = PedestalDefinitions.def_formula def_closed_term_code_cert;
fun inclusion_code_def_entry_fm () = PedestalDefinitions.def_formula def_inclusion_code_cert;
fun pair_step_code_def_entry_fm () = PedestalDefinitions.def_formula def_pair_step_code_cert;
fun unary_step_code_def_entry_fm () = PedestalDefinitions.def_formula def_unary_step_code_cert;
fun binary_step_code_def_entry_fm () = PedestalDefinitions.def_formula def_binary_step_code_cert;
fun ternary_step_code_def_entry_fm () = PedestalDefinitions.def_formula def_ternary_step_code_cert;
fun bit_step_code_def_entry_fm () = PedestalDefinitions.def_formula def_bit_step_code_cert;
fun derives_member_def_entry_fm () = PedestalDefinitions.def_formula def_derives_member_cert;
fun derives_name_steps_def_entry_fm () = PedestalDefinitions.def_formula def_derives_name_steps_cert;
fun derives_variable_steps_def_entry_fm () = PedestalDefinitions.def_formula def_derives_variable_steps_cert;
fun derives_negation_steps_def_entry_fm () = PedestalDefinitions.def_formula def_derives_negation_steps_cert;
fun derives_connective_steps_def_entry_fm () = PedestalDefinitions.def_formula def_derives_connective_steps_cert;
fun derives_quantifier_steps_def_entry_fm () = PedestalDefinitions.def_formula def_derives_quantifier_steps_cert;
fun derives_predicate_steps_def_entry_fm () = PedestalDefinitions.def_formula def_derives_predicate_steps_cert;
fun derives_formula_binding_steps_def_entry_fm () = PedestalDefinitions.def_formula def_derives_formula_binding_steps_cert;
fun derives_comprehension_steps_def_entry_fm () = PedestalDefinitions.def_formula def_derives_comprehension_steps_cert;
fun derives_operator_steps_def_entry_fm () = PedestalDefinitions.def_formula def_derives_operator_steps_cert;
fun derives_term_binding_steps_def_entry_fm () = PedestalDefinitions.def_formula def_derives_term_binding_steps_cert;
fun derives_argument_steps_def_entry_fm () = PedestalDefinitions.def_formula def_derives_argument_steps_cert;
fun derives_syntax_steps_def_entry_fm () = PedestalDefinitions.def_formula def_derives_syntax_steps_cert;
