(* The steps from the closed formulas about NotFreeCodes(x) and SubstitutionPairs(x,s) to their members.

   SyntaxRelationStepKit        the instances of the closed formulas, one rule for each kind,
   SyntaxRelationMemberKit      the proofs that a pair or a code with given parts is in one of the two classes, for the code terms of the parts. *)
use "mktd1/library/syntax_relation_codes.ML";
structure SyntaxRelationStepKit =
struct
local
  open GlobVar ThmWithPrf SeqKit DunaevPairRules CardinalKit SyntaxCodeKit ClosureKit SyntaxCodeTermKit SyntaxProvabilityKit SyntaxSortKit SyntaxImageKit SyntaxInstanceKit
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
         instance (fn given => use (allE th (D :: ps @ ts)) (joinAnd given)) (closed @ whole :: facts) end
end
end;

structure SyntaxRelationMemberKit =
struct
local
  open GlobVar ThmWithPrf SeqKit DunaevPairRules CardinalKit SyntaxCodeKit ClosureKit SyntaxRelationKit SyntaxCodeTermKit SyntaxProvabilityKit SyntaxSortKit
       SyntaxStepKit SyntaxImageKit SyntaxInstanceKit SyntaxMemberKit SyntaxInequalityKit SyntaxStepShapeKit SyntaxRelationCodeKit SyntaxRelationStepKit
  fun relationParts f = case f of EInject (HP (TpSymbol (_,_,vals))) => map (fn EInject (HLO (VClass t)) => t | _ => err "relationParts") vals
    | _ => err "relationParts"
in
  fun subject m = #1 (dest_in (concl m))
  (* m : (c,t) in CodeTermPairs *)
  fun codeTermOf m = #2 (pairParts (subject m))
  fun setOfCodeTerm m = #1 (pairParts (subject m))
  (* fact : DerivesMember(D,(p,q),r) ==> Provable(D,<PairCode(t,u) is a member of r>), for the code terms t of p and u of q *)
  fun pairAt fact first second =
    memberAt fact (ruleAt pairPlace [setOfCodeTerm first,setOfCodeTerm second,codeTermOf first,codeTermOf second] [first,second])
  fun closedByTerm m = use (allE thm_code_term_closed [setOfCodeTerm m,codeTermOf m]) m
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
  (* steps : DerivesSyntaxSteps(D),  m : c in the class of a sort ==> DerivesMember(D,c,the code of this class); Var stands for the name.
     [WHY] The steps are taken apart in their own context, once for all members. *)
  fun sortMember D steps (sort,m) =
    let
      fun nameSteps () = List.nth (splitAnd 2 (fwd (unf def_derives_variable_steps_cert [D]) (variableFact D steps)),0)
      fun by law premise = use (use (allE law [D,subject m]) (at premise m)) m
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
