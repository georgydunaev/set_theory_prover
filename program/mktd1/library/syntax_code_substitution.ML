(* Substitution of a code term in the code of a given formula, GitLab #8553 (plan 10, step 4.3).

   substitute s x c proves that <c,d> is in SubstitutionPairs(x,s), for a closed code c of a term, a formula or a list of terms, and
   computes d.  s may be a variable; its facts are "s is the code of a term" and "no name is free in s", so nothing is captured.
   codeInstance gives TermInstance(x,s,c,d), the premise of the rules for the quantifiers.
   notFreeIn y proves that c is in NotFreeCodes(y), for the code y of a name that is not free in the formula with the code c.
   closedInstance known is codeInstance for a code in which the closed class terms of the list known may stand as variables.
   freshCodeInstance gives FreshInstance(x,y,c,d), the premise of the rules with a new name; it refuses a name y that would be captured.
   [WHY] One proof for each formula, by its formation steps: the code of a formula is a closed term, and an induction over all
   codes would prove only that some d exists.  Two names are compared bit by bit (namesDiffer). *)
structure SyntaxCodeSubstitutionKit =
struct
  (* prove, where the result for each key is computed once.
     [WHY] One proof for each name, for each pair of names, and for each part of one formula: a formula with many quantifiers has the same few
     names and class terms in every subformula, and a new proof each time took most of the time (#8557). *)
  fun remembered prove =
    let val known = ref []
    in fn key => case List.find (fn (k,_) => k = key) (!known) of
         SOME (_,th) => th
       | NONE => let val th = prove key in known := (key,th) :: !known; th end end
local
  open GlobVar ThmWithPrf SeqKit DunaevPairRules CardinalKit SyntaxCodeKit LeastClassKit SyntaxRelationKit SyntaxRelationClosureKit SyntaxNameKit
       SyntaxQuantifierKit
  exception NoMatch
  fun subject m = #1 (dest_in (concl m))
  fun parts t = pairParts t handle NotAPair => raise NoMatch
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
      fun along [] e = absurdNames e
        | along ((a,b) :: bits) e =
            let val same = equalParts e
            in if a = b then along bits (andE2 same)
               else negE (at differentBits e) (if a = 0 then andE1 same else eqSym (andE1 same)) end
      fun opened (k,n) = at (bitsEqual k n) e
    in case (nibble s,nibble t) of
         (SOME a,SOME b) => along (ListPair.zip (four_bits (#1 a),four_bits (#1 b))) (eqTrans (eqSym (opened a)) (eqTrans e (opened b)))
       | (SOME a,NONE) => emptyIsNoPair (eqSym (eqTrans (eqSym (opened a)) e))
       | (NONE,SOME b) => emptyIsNoPair (eqTrans e (opened b))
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
  (* the name of the variable with this code *)
  fun nameIn t = partAt (read (Pair (Tag (tagOf "variable"),Part 0),t)) 0
  (* use (i,place,st) found, for the first formation step that has this sort and shape and with which use finds a proof *)
  fun byStep (sort,c) use =
    let fun try [] = raise NoMatch
          | try ((i,place,st as {shape,result,...} : step) :: rest) =
              if result <> sort then try rest else (use (i,place,st) (read (shape,c)) handle NoMatch => try rest)
    in try steps end
  val differentNames = remembered (fn (s,t) => negI (absurdNames (Ident Fau (Eq (nameTerm s) (nameTerm t))))) : string * string -> Thm
  (* [WHY] A named lemma for each letter of the closed formulas that T uses (syntax_code_relations.ML): their instances use these facts often,
     and each proof goes through the eight bits. *)
  val letterNames = map (fn s => (s,DefGen.verify ("lem_letter_" ^ s ^ "_is_name") (nameMember s))) ["x","y","s","p","q","u","v","a","b"]
  val memberName = remembered (fn s => case List.find (fn (l,_) => l = s) letterNames of SOME (_,th) => th | NONE => nameMember s) : string -> Thm
  (* apply closure closed W, where each rule is taken out of closed once. [WHY] That goes through the conjunction of all rules, for each
     subformula again. *)
  fun rulesOf ({ruleAt,join} : closure) closed W =
    let val once = remembered (ruleAt W closed)
    in apply {ruleAt = fn _ => fn _ => once,join = join} closed W end
  (* the rules of NotFreeCodes(y), for the code y of a name *)
  val notFreeRulesAt = remembered (fn y => rulesOf (notFreeClosure y) (freshAll thm_not_free_codes_closed [y]) (notFreeCodes y))
                         : Class.Expression -> int -> Class.Expression list -> Thm list -> Thm
in
  (* the name with this code *)
  val stringOfName = string
  (* |- ~ m = n, for the codes m and n of two given names *)
  fun namesDiffer m n = differentNames (string m,string n)
  fun nameFact n = memberName (string n)
  (* isTerm : s in TermCodes,  notFree y : s in NotFreeCodes(y), for the code y of a name, or NONE when y is free in s *)
  type value = {isTerm : Thm, notFree : Class.Expression -> Thm option}
  (* the closed class term with the code c, if it is one of known: its code may be a variable, and it is not taken apart *)
  fun isKnown known (Term,c) = List.find (fn ({isTerm,...} : value) => subject isTerm = c) known
    | isKnown _ _ = NONE
  fun closedFact ({notFree,...} : value) y = case notFree y of SOME free => free | NONE => err "a known class term is not closed"
  (* c in its class, for the code c;  given (sort,c) is this fact for the parts that are not taken apart *)
  fun codeFactBy given =
    let
      val table = ref (fn _ => err "codeFactBy")
      fun go (sort,c) = case given (sort,c) of
          SOME th => th
        | NONE => byStep (sort,c) (fn (i,_,{domain,...}) => fn found =>
            formed i (map (fn (j,Name) => nameFact (partAt found j)
                            | (j,Var) => nameFact (nameIn (partAt found j))
                            | (j,kind) => !table (kind,partAt found j)) (indexed domain)))
      val () = table := remembered go
    in !table end
  fun codeFactWith known = codeFactBy (fn key => Option.map #isTerm (isKnown known key))
  val codeFact = codeFactWith []
  (* c in its class, c in NotFreeCodes(y), for the code y of a name *)
  fun notFreeWith known y sort c : Thm * Thm =
    let
      val ruleAt = notFreeRulesAt y
      val table = ref (fn _ => err "notFreeWith")
      val factOf = codeFactWith known
      fun go (sort,c) = case isKnown known (sort,c) of
        SOME t => (#isTerm t,closedFact t y)
      | NONE => byStep (sort,c) (fn (i,_,st as {domain,...}) => fn found =>
        let
          fun rule facts premises = ruleAt i (map subject facts) (facts @ premises)
        in
          if isVariable st then
            let val n = partAt found 0 val f = nameFact n
            in if n = y then err "notFreeIn: the name is free" else (formed i [f],rule [f] [namesDiffer n y]) end
          else
            let
              val bound = Option.map (fn i => nameIn (partAt found i)) (boundLetter domain)
              fun part (j,Name) = (nameFact (partAt found j),NONE)
                | part (_,Var) = (nameFact (valOf bound),NONE)
                | part (j,kind) =
                    let val p = partAt found j in
                      if not (binds domain j) then let val (f,m) = !table (kind,p) in (f,SOME m) end
                      else if bound = SOME y then (factOf (kind,p),SOME (orI1 (In p (notFreeCodes y)) (eqRefl [] y)))
                      else let val (f,m) = !table (kind,p) in (f,SOME (orI2 (Eq (valOf bound) y) m)) end
                    end
              val all = map part (indexed domain) val facts = map #1 all
            in (formed i facts,rule facts (List.mapPartial #2 all)) end
        end)
      val () = table := remembered go
    in !table (sort,c) handle NoMatch => err "notFreeIn: no code of a term, a formula or a list" end
  val notFreeIn = notFreeWith []
  (* from  <c,t> in CodeTermPairs *)
  fun codeTermValue m : value =
    let val (c,t) = parts (subject m)
    in {isTerm = use (freshAll thm_code_term_is_term [c,t]) m,notFree = fn y => SOME (use (freshAll thm_code_term_not_free [y,c,t]) m)} end
  (* the variable with the name n *)
  fun variableValue n : value =
    {isTerm = codeFact (Term,variableCode n),
     notFree = fn y => if y = n then NONE else SOME (#2 (notFreeIn y Term (variableCode n)))}
  (* c in its class, d in its class, <c,d> in SubstitutionPairs(x,s);  given (sort,c) is these three for the parts that are not taken apart *)
  fun substituteBy (given : sort * Class.Expression -> (Thm * Thm * Thm) option) known ({isTerm,notFree} : value) x sort c : Thm * Thm * Thm =
    let
      val s = subject isTerm
      val closed = freshAll thm_substitution_pairs_closed [x,s]
      val rule = rulesOf (substitutionClosure (x,s)) closed (substitutionPairs (x,s))
      val table = ref (fn _ => err "substituteWith")
      val factOf = codeFactWith known
      fun go (sort,c) =
        let
          fun step (i,place,st as {domain,...}) found =
            if isVariable st then
              let val n = partAt found 0 val f = nameFact n val m = formed i [f]
              in if n <> x then (m,m,rule (place + 1) [n] [f,namesDiffer n x])
                 else if sort = Term then (m,isTerm,rule place [] [f,isTerm])
                 else err "substitute: a formula variable has the name of the substituted variable" end
            else
              let
                val bound = Option.map (fn i => nameIn (partAt found i)) (boundLetter domain)
                (* the fact for a part, the fact for its image, and the premise of the rule *)
                fun part (j,Name) = let val f = nameFact (partAt found j) in (f,f,NONE) end
                  | part (j,Var) = let val f = nameFact (valOf bound) in (f,f,NONE) end
                  | part (j,kind) =
                      let val p = partAt found j in
                        if binds domain j andalso bound = SOME x then
                          let val f = factOf (kind,p)
                          in (f,f,SOME (orI1 (skipped x p p) (andI (eqRefl [] x) (eqRefl [] p)))) end
                        else
                          let val (f,g,m) = !table (kind,p) val q = subject g
                          in (f,g,SOME (if not (binds domain j) then m else
                                let val y = valOf bound
                                    (* x may stand below the binder of y only if y is not free in s *)
                                    val noCapture = case notFree y of SOME free => orI2 (In p (notFreeCodes x)) free
                                      | NONE => orI1 (In s (notFreeCodes y)) (#2 (notFreeWith known x kind p))
                                in orI2 (And (Eq y x) (Eq q p)) (both (namesDiffer y x) (both m noCapture)) end)) end end
                and skipped y p q = And (Neg (Eq y x)) (And (In (pr (p,q)) (substitutionPairs (x,s)))
                                      (Or (In p (notFreeCodes x)) (In s (notFreeCodes y))))
                val all = map part (indexed domain)
                val facts = map #1 all and images = map #2 all
                val trees = List.filter (fn (_,_,premise) => isSome premise) all
              in (formed i facts,formed i images,
                  rule place (map subject facts @ map (subject o #2) trees) (facts @ map #2 trees @ map (valOf o #3) trees)) end
        in case given (sort,c) of SOME facts => facts | NONE => byStep (sort,c) step end
      val () = table := remembered go
    in !table (sort,c) handle NoMatch => err "substitute: no code of a term, a formula or a list" end
  (* these three for the codes of "for all y, p" and "for all y, q", from those for p and q, when the name y is not x and not free in s *)
  fun quantifierImage (x,s) yName different free facts =
    case facts of
      [pF,qF,pair] =>
        let
          val (y,p,q) = (subject yName,subject pF,subject qF)
          val (i,place,_) = valOf (List.find (fn (_,_,{shape = Pair (Tag k,_),...} : step) => k = tagOf "forall" | _ => false) steps)
          val scope = orI2 (And (Eq y x) (Eq q p)) (both different (both pair (orI2 (In p (notFreeCodes x)) free)))
        in (formed i [yName,pF],formed i [yName,qF],
            rulesOf (substitutionClosure (x,s)) (freshAll thm_substitution_pairs_closed [x,s]) (substitutionPairs (x,s)) place [y,p,q] [yName,pF,qF,scope]) end
    | _ => err "quantifierImage"
  (* the same for the variable with the name x, whose image is s, and for the variable with another name *)
  local
    val (i,place,_) = valOf (List.find (fn (_,_,st : step) => isVariable st andalso #result st = Term) steps)
    fun rule (x,s) = rulesOf (substitutionClosure (x,s)) (freshAll thm_substitution_pairs_closed [x,s]) (substitutionPairs (x,s))
  in
    fun variableImage sTerm xName =
      let val x = subject xName in (formed i [xName],sTerm,rule (x,subject sTerm) place [] [xName,sTerm]) end
    fun otherVariableImage (x,s) nName different =
      let val m = formed i [nName] in (m,m,rule (x,s) (place + 1) [subject nName] [nName,different]) end
  end
  (* the same for a known term: it is its own image *)
  fun knownImage (x,s) (t : value) =
    let val c = subject (#isTerm t) in (#isTerm t,#isTerm t,use (freshAll thm_substitution_not_free [x,s,c]) (closedFact t x)) end
  fun substituteWith known (value : value) x =
    substituteBy (fn key => Option.map (knownImage (x,subject (#isTerm value))) (isKnown known key)) known value x
  val substitute = substituteWith []
  (* |- TermInstance(x,s,c,d), and d in FormulaCodes, for the code c of a formula *)
  fun closedInstance known (value : value) x c =
    let val (m,n,pair) = substituteWith known value x Formula c
        val s = subject (#isTerm value)
    in {instance = bwd (unf def_term_instance_cert [x,s,c,subject n]) (joinAnd [nameFact x,#isTerm value,m,n,pair]),formula = n} end
  val codeInstance = closedInstance []
  (* |- FreshInstance(x,y,c,d), and d in FormulaCodes, for the code c of a formula and the codes x, y of names *)
  fun freshCodeInstance x y c =
    let
      val {instance,formula} = codeInstance (variableValue y) x c
      val universal = unf def_universal_code_cert [x,c]
      val (symbol,code) = dest_eq (concl universal)
      val notFree = rw (eqSym universal) (In symbol (notFreeCodes y)) (#2 (notFreeIn y Formula code))
    in {instance = bwd (unf def_fresh_instance_cert [x,y,c,subject formula]) (joinAnd [nameFact y,instance,notFree]),formula = formula} end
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

  (* a new name: the code that is computed is the code of the formula that the substitution of the pedestal gives *)
  val z = vari "z"
  val {instance,formula = result} = freshCodeInstance (nameOf vx) (nameOf z) (codeOf formula)
  val _ =
    if null (gl_of (ThmWithPrf.InT instance))
       andalso concl instance = freshInstance (nameOf vx,nameOf z,codeOf formula,codeOf (substituted (EVar z) vx formula)) then ()
    else err "syntax_code_substitution.ML: a wrong fresh instance"
  fun refused f = (ignore (f ()); false) handle SeqKitError _ => true
  (* y is bound where x is not free, so nothing is captured; x is free below the binder of y, so y is refused; y is free in the formula *)
  val harmless = And (Ex vy (In y y)) (In x x)
  val _ = if concl (#instance (freshCodeInstance (nameOf vx) (nameOf vy) (codeOf harmless)))
               = freshInstance (nameOf vx,nameOf vy,codeOf harmless,codeOf (substituted y vx harmless)) then ()
          else err "syntax_code_substitution.ML: a wrong instance at a bound name"
  val _ = if List.all (fn f => refused (fn () => freshCodeInstance (nameOf vx) (nameOf vy) (codeOf f))) [Ex vy (In x y),In x y] then ()
          else err "syntax_code_substitution.ML: a capture or a free name is not refused"
end;
