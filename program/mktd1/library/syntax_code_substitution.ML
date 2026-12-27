(* Substitution of a code term in the code of a given formula, GitLab #8553 (plan 10, step 4.3).

   substitute s x c proves that <c,d> is in SubstitutionPairs(x,s), for a closed code c of a term, a formula or a list of terms, and
   computes d.  s may be a variable; its facts are "s is the code of a term" and "no name is free in s", so nothing is captured.
   codeInstance gives TermInstance(x,s,c,d), the premise of the rules for the quantifiers.
   [WHY] One proof for each formula, by its formation steps: the code of a formula is a closed term, and an induction over all
   codes would prove only that some d exists.  Two names are compared bit by bit (namesDiffer). *)
structure SyntaxCodeSubstitutionKit =
struct
local
  open GlobVar ThmWithPrf SeqKit CardinalKit SyntaxCodeKit LeastClassKit SyntaxRelationKit SyntaxRelationClosureKit SyntaxNameKit SyntaxQuantifierKit
  exception NoMatch
  val injective = EqSubst.freshen thm_dunaev_opair_injective
  fun subject m = #1 (dest_in (concl m))
  fun parts t = case t of EInject h => (case destCHOPair h of SOME ab => ab | NONE => raise NoMatch) | _ => raise NoMatch
  (* the first four bits of the code of a name, and the rest *)
  fun nibble t = case t of
      EInject (HC (CpSymbol (_,_,[EInject (HLO (VClass n))]))) =>
        (case List.find (fn k => bits_in_front k n = t) (List.tabulate (16,fn k => k)) of SOME k => SOME (k,n) | NONE => raise NoMatch)
    | _ => if t = emp then NONE else raise NoMatch
  fun string t = case nibble t of
      NONE => ""
    | SOME (high,t) => (case nibble t of SOME (low,rest) => str (chr (16 * high + low)) ^ string rest | NONE => raise NoMatch)
  val differentBits = use (freshAll lem_member_not_equal [num 0,num 1]) (memberOfNumeral 0 1)                 (* |- ~ set0 = set1 *)
  (* e : one name = another name ==> Bot *)
  fun absurdNames e =
    let
      val (s,t) = dest_eq (concl e)
      fun ofPair e = negE (at (freshAll lem_dunaev_pair_not_empty (let val (a,b) = parts (#1 (dest_eq (concl e))) in [a,b] end)) e) e
      fun along [] e = absurdNames e
        | along ((a,b) :: bits) e =
            let val ((p,r),(q,u)) = (parts (#1 (dest_eq (concl e))),parts (#2 (dest_eq (concl e))))
                val same = use (allE injective [p,r,q,u]) e
            in if a = b then along bits (andE2 same)
               else negE (at differentBits e) (if a = 0 then andE1 same else eqSym (andE1 same)) end
      fun opened (k,n) = at (bitsEqual k n) e
    in case (nibble s,nibble t) of
         (SOME a,SOME b) => along (ListPair.zip (four_bits (#1 a),four_bits (#1 b))) (eqTrans (eqSym (opened a)) (eqTrans e (opened b)))
       | (SOME a,NONE) => ofPair (eqTrans (eqSym (opened a)) e)
       | (NONE,SOME b) => ofPair (eqSym (eqTrans e (opened b)))
       | _ => err "namesDiffer: the names are equal" end
  (* the parts of a code of this shape, by their places *)
  fun read (Part i,t) = [(i,t)]
    | read (Tag k,t) = if t = num k then [] else raise NoMatch
    | read (Empty,t) = if t = emp then [] else raise NoMatch
    | read (Pair (a,b),t) = let val (p,q) = parts t in read (a,p) @ read (b,q) end
  fun partAt found i = #2 (valOf (List.find (fn (j,_) => i = j) found))
  val formation = SyntaxClosureKit.syntaxStepsOf leastClasses thm_syntax_codes_closed
  (* the steps, with the place of their first rule for substitution *)
  val steps =
    let fun go (_,_,[]) = [] | go (i,k,st :: rest) = (i,k,st) :: go (i + 1,if isVariable st then k + 2 else k + 1,rest)
    in go (0,0,syntaxSteps) end
  fun formed i facts =
    let
      val {domain,...} : step = List.nth (syntaxSteps,i)
      val codes = ListPair.map (fn (Var,f) => use (freshAll lem_variable_code [subject f]) f | (_,f) => f) (domain,facts)
      val th = List.nth (formation,i)
    in if null codes then th else use (allE th (map subject codes)) (joinAnd codes) end
in
  (* |- ~ m = n, for the codes m and n of two given names *)
  fun namesDiffer m n = negI (absurdNames (Ident Fau (Eq m n)))
  fun nameFact n = nameMember (string n)
  (* isTerm : s in TermCodes,  notFree y : s in NotFreeCodes(y), for the code y of a name,  x : the code of a name *)
  type value = {isTerm : Thm, notFree : Class.Expression -> Thm}
  (* from  <c,t> in CodeTermPairs *)
  fun codeTermValue m : value =
    let val (c,t) = parts (subject m)
    in {isTerm = use (freshAll thm_code_term_is_term [c,t]) m,notFree = fn y => use (freshAll thm_code_term_not_free [y,c,t]) m} end
  (* c in its class, d in its class, <c,d> in SubstitutionPairs(x,s) *)
  fun substitute ({isTerm,notFree} : value) x sort c : Thm * Thm * Thm =
    let
      val s = subject isTerm
      val closed = freshAll thm_substitution_pairs_closed [x,s]
      fun rule place ts facts = apply (substitutionClosure (x,s)) closed (substitutionPairs (x,s)) place ts facts
      fun go (sort,c) =
        let
          fun try [] = raise NoMatch
            | try ((i,place,st as {domain,shape,result}) :: rest) =
                if result <> sort then try rest else (step (i,place,st) (read (shape,c)) handle NoMatch => try rest)
          and step (i,place,st as {domain,...}) found =
            if isVariable st then
              let val n = partAt found 0 val f = nameFact n val m = formed i [f]
              in if n <> x then (m,m,rule (place + 1) [n] [f,namesDiffer n x])
                 else if sort = Term then (m,isTerm,rule place [] [f,isTerm])
                 else err "substitute: a formula variable has the name of the substituted variable" end
            else
              let
                (* a bound variable is given by its name *)
                fun name t = partAt (read (Pair (Tag (tagOf "variable"),Part 0),t)) 0
                val bound = Option.map (fn i => name (partAt found i)) (boundLetter domain)
                (* the fact for a part, the fact for its image, and the premise of the rule *)
                fun part (j,Name) = let val f = nameFact (partAt found j) in (f,f,NONE) end
                  | part (j,Var) = let val f = nameFact (valOf bound) in (f,f,NONE) end
                  | part (j,kind) =
                      let val p = partAt found j in
                        if binds domain j andalso bound = SOME x then
                          let val (f,_,_) = go (kind,p)
                          in (f,f,SOME (orI1 (skipped x p p) (andI (eqRefl [] x) (eqRefl [] p)))) end
                        else
                          let val (f,g,m) = go (kind,p) val q = subject g
                          in (f,g,SOME (if not (binds domain j) then m else
                                let val y = valOf bound
                                in orI2 (And (Eq y x) (Eq q p)) (both (namesDiffer y x) (both m (orI2 (In p (notFreeCodes x)) (notFree y)))) end)) end end
                and skipped y p q = And (Neg (Eq y x)) (And (In (pr (p,q)) (substitutionPairs (x,s)))
                                      (Or (In p (notFreeCodes x)) (In s (notFreeCodes y))))
                val all = map part (indexed domain)
                val facts = map #1 all and images = map #2 all
                val trees = List.filter (fn (_,_,premise) => isSome premise) all
              in (formed i facts,formed i images,
                  rule place (map subject facts @ map (subject o #2) trees) (facts @ map #2 trees @ map (valOf o #3) trees)) end
        in try steps end
    in go (sort,c) handle NoMatch => err "substitute: no code of a term, a formula or a list" end
  (* |- TermInstance(x,s,c,d), and d in FormulaCodes, for the code c of a formula *)
  fun codeInstance (value : value) x c =
    let val (m,n,pair) = substitute value x Formula c
        val s = subject (#isTerm value)
    in {instance = bwd (unf def_term_instance_cert [x,s,c,subject n]) (joinAnd [nameFact x,#isTerm value,m,n,pair]),formula = n} end
end
end;

(* [WHY] A formula with a substitution under binders, in a value and in a scope of the same name: the code that is computed is the code
   of the formula that the substitution of the pedestal gives. *)
local
  open GlobVar ThmWithPrf SeqKit CardinalKit SyntaxCodeKit SyntaxQuantifierKit SyntaxCodeTermKit SyntaxNameKit SyntaxEncodingKit SyntaxCodeSubstitutionKit
  val (x,y) = (EVar vx,EVar vy)
  fun value t = EInject (HLO (VClass t))
  val term = EIf (In x y,CKappa (ClassBound vy (Sub y (Power x))),ELet (CEps (ClassBound vx (In x y)),value x,vy))
  val formula = Iff (Impl (Ex vy (In x y)) (Neg (Fa vx (In x x))))
    (And (Or Bot (Eq x term)) (EIf (ESubst (In x y,value (CEpsClass (ClassBound vy (In y x))),vy),Top,EVar vphi)))
  fun codeOf f = #2 (dest_eq (concl (evaluate (encFormula f))))
  fun nameOf (IVariable_t (EInject (IName_Expre (HS s)))) = nameTerm s | nameOf _ = err "a computed name"
  val (c,t) = (DefGen.fresh_var (),DefGen.fresh_var ())
  val hypothesis = In (pr (EVar c,EVar t)) codeTermPairs
  val {instance,formula = result} = codeInstance (codeTermValue (Ident Fau hypothesis)) (nameOf vx) (codeOf formula)
  fun substituted u v f = case Truth_Expression_subst (lo u) Nat.zero v f of SOME g => g | NONE => err "syntax_code_substitution.ML: a capture"
  val emptyCode = #2 (dest_eq (concl (evaluate (encTerm emp))))
in
  val _ =
    if gl_of (ThmWithPrf.InT instance) = [hypothesis]
       andalso concl instance = termInstance (nameOf vx,EVar t,codeOf formula,#1 (dest_in (concl result)))
       andalso substituted emptyCode t (concl result) = In (codeOf (substituted emp vx formula)) formulaCodes then ()
    else err "syntax_code_substitution.ML: a wrong instance"
end;
