(* Free variables, substitution and sequents on codes, GitLab #8263 (plan 10, step 2).

   NotFreeCodes(x)          the codes in which the name with code x is not free,
   SubstitutionPairs(x,s)   the pairs <c,d> with d the result of putting s for x in c without capture,
   ContextCodes             the lists of codes of formulas,
   SequentCodes             the pairs <context, formula>.
   The first three are least classes closed under rules.  The rules of the first two are computed from
   the formation steps of syntax_codes.ML, so a new former of EncAx is covered by its formation step.
   [WHY] "Not free" is defined, not "free": then the rules for substitution, and later Prf_T, have no negation
   except the inequality of names, and a derivation of "x is not free in c" follows the code c.
   [WHY] A name is bound and free without regard to its sort, as in the kernel (free_vars_truth), and a substitution
   that would capture has no result, as in the kernel (Variable_simSubst): nothing is renamed. *)
structure LeastClassKit =
struct
local
  open ThmWithPrf SeqKit CardinalKit SyntaxCodeKit
in
  (* A premise of a rule: a formula without the class that is being defined, or a membership in it. *)
  datatype premise = Fact of Truth.Expression | Member of Class.Expression
                   | Either of premise * premise | Both of premise * premise
  (* for all letters: if the premises hold, the result is in the class *)
  type rule = {letters: int, premises: Class.Expression list -> premise list, result: Class.Expression list -> Class.Expression}
  fun premiseAt _ (Fact f) = f
    | premiseAt W (Member t) = In t W
    | premiseAt W (Either (a,b)) = Or (premiseAt W a) (premiseAt W b)
    | premiseAt W (Both (a,b)) = And (premiseAt W a) (premiseAt W b)
  fun ruleFormula names W ({letters,premises,result} : rule) =
    let
      val vs = List.take (names,letters)
      val ts = map EVar vs
      val conclusion = In (result ts) W
      val body = case premises ts of [] => conclusion
                   | ps => Impl (conjAll (map (premiseAt W) ps)) conclusion
    in List.foldr (fn (v,f) => Fa v f) body vs end
  fun closedFormula names rules W = conjAll (map (ruleFormula names W) rules)

  fun splitAnd n th = if n <= 1 then [th] else andE1 th :: splitAnd (n - 1) (andE2 th)
  fun joinAnd [] = err "joinAnd" | joinAnd [t] = t | joinAnd (t :: ts) = both t (joinAnd ts)
  (* the premise with every membership t in W replaced by a membership in V; move : |- t in W ==> |- t in V *)
  fun carry V move premise th =
    case premise of
      Fact _ => th
    | Member _ => move th
    | Both (a,b) => both (carry V move a (andE1 th)) (carry V move b (andE2 th))
    | Either (a,b) =>
        let
          val (fa,fb) = dest_or (concl th)
          fun side p f = carry V move p (hyp (f :: gl_of th) f)
        in orE th (orI1 (premiseAt V b) (side a fa)) (orI2 (premiseAt V a) (side b fb)) end

  (* closed W from its rules: prove i ts facts is the i-th result in W, from its premises *)
  fun closedI names rules closedIff gl W prove =
    let
      fun one (i,{letters,premises,...} : rule) =
        let
          val vs = List.take (names,letters)
          val ws = map (fn _ => DefGen.fresh_var ()) vs
          val ts = map EVar ws
          val ps = premises ts
          val body = if null ps then prove i ts []
            else suppose gl (conjAll (map (premiseAt W) ps)) (fn h => prove i ts (splitAnd (length ps) h))
        (* proved at fresh letters: the names of the rule may be bound in the definitions that occur in it *)
        in List.foldr (fn (v,t) => allI v t) (allE (List.foldr (fn (w,t) => allI w t) body ws) (map EVar vs)) vs end
      val numbered = ListPair.zip (List.tabulate (length rules,fn i => i),rules)
    in bwd (closedIff W) (joinAnd (map one numbered)) end
  (* the i-th rule of closed W, at ts, from its premises *)
  fun apply rules closedIff c W i ts facts =
    let val th = allE (List.nth (splitAnd (length rules) (fwd (closedIff W) c),i)) ts
    in if null facts then th else let val h = joinAnd facts in use (at th h) h end end

  (* The least class: elemIff t is  t in least <-> t set /\ forall W (closed W --> t in W). *)
  fun leave elemIff W m c = use (allE (andE2 (fwd (elemIff (#1 (dest_in (concl m)))) m)) [W]) (at c m)
  (* closed least; setOf i ts facts proves that the i-th result is a set *)
  fun leastClosed names rules (closed,closedIff,elemIff,least,wVar) setOf =
    closedI names rules closedIff [] least (fn i => fn ts => fn facts =>
      let
        val gl = if null facts then [] else gl_of (hd facts)
        val {premises,result,...} = List.nth (rules,i)
        val w = DefGen.fresh_var ()
        val W = EVar w
        val inside = suppose gl (closed W) (fn c =>
          apply rules closedIff c W i ts
            (ListPair.map (fn (p,f) => carry W (fn m => leave elemIff W m c) p (at f c)) (premises ts,facts)))
        val x = result ts
      in bwd (elemIff x) (andI (lift gl (setOf i ts facts)) (allI wVar (allE (allI w inside) [EVar wVar]))) end)
  (* closed W ==> least is a part of W *)
  fun leastInduction elemIff least W c =
    let val v = DefGen.fresh_var ()
    in subI least W v (leave elemIff W (hyp (In (EVar v) least :: gl_of c) (In (EVar v) least)) c) end
end
end;

structure SyntaxRelationKit =
struct
local
  open GlobVar ThmWithPrf SeqKit CardinalKit SyntaxCodeKit LeastClassKit
in
  fun notFreeCodes x = EInject (HC (CpSymbol ("NotFreeCodes",false,[lo x])))
  fun notFreeClosed (x,W) = EInject (HP (TpSymbol ("NotFreeClosed",false,[lo x,lo W])))
  fun substitutionPairs (x,s) = EInject (HC (CpSymbol ("SubstitutionPairs",false,[lo x,lo s])))
  fun substitutionClosed (x,s,W) = EInject (HP (TpSymbol ("SubstitutionClosed",false,[lo x,lo s,lo W])))
  val contextCodes = classConstant "ContextCodes"
  fun contextClosed W = EInject (HP (TpSymbol ("isContextClosed",false,[lo W])))
  val sequentCodes = classConstant "SequentCodes"

  (* A formation step with the name of the bound variable as a letter, in place of the code of the variable. *)
  fun byName ({domain,shape,...} : step) =
    let
      fun name (Part i) = if List.nth (domain,i) = Var then Pair (Tag (tagOf "variable"),Part i) else Part i
        | name (Pair (a,b)) = Pair (name a,name b)
        | name s = s
    in name shape end
  fun sortOf Var = nameCodes
    | sortOf s = sortClass leastClasses s
  fun isTree s = s = Term orelse s = Formula orelse s = Arguments
  fun isVariable ({domain,...} : step) = domain = [Name]
  fun indexed xs = ListPair.zip (List.tabulate (length xs,fn i => i),xs)
  (* the letter of the bound variable, which is bound in the last part only *)
  fun boundLetter (domain : sort list) = Option.map #1 (List.find (fn (_,s) => s = Var) (indexed domain))
  fun sorted ts domain = ListPair.map (fn (t,s) => Fact (In t (sortOf s))) (ts,domain)
  fun binds domain i = isSome (boundLetter domain) andalso i = length domain - 1

  fun notFreeRules x : rule list = map (fn (st as {domain,...} : step) =>
    {letters = length domain,
     premises = fn ts => sorted ts domain @
       (if isVariable st then [Fact (Neg (Eq (hd ts) x))]
        else List.mapPartial (fn (i,s) =>
          if not (isTree s) then NONE
          else let val p = List.nth (ts,i) in
            SOME (if binds domain i then Either (Fact (Eq (List.nth (ts,valOf (boundLetter domain))) x),Member p) else Member p) end)
          (indexed domain)),
     result = fn ts => fill ts (byName st)}) syntaxSteps

  (* The letters of a rule are the parts, then the images of the parts that are trees. *)
  fun trees domain = List.filter (fn (_,s) => isTree s) (indexed domain)
  fun images domain ts =
    let
      val n = length domain
      val pairs = ListPair.zip (trees domain,List.drop (ts,n))
    in map (fn (i,_) => case List.find (fn ((j,_),_) => i = j) pairs of SOME (_,q) => q | NONE => List.nth (ts,i)) (indexed domain) end
  fun substitutionRules (x,s) : rule list = List.concat (map (fn (st as {domain,shape,result} : step) =>
    if isVariable st then
      [{letters = 0, premises = fn _ => [Fact (In x nameCodes),Fact (In s (sortOf result))],
        result = fn _ => kpair (fill [x] shape,s)},
       {letters = 1, premises = fn ts => [Fact (In (hd ts) nameCodes),Fact (Neg (Eq (hd ts) x))],
        result = fn ts => kpair (fill ts shape,fill ts shape)}]
    else
      [{letters = length domain + length (trees domain),
        premises = fn ts =>
          let val qs = images domain ts in
            sorted ts domain @ map (fn (i,k) => Fact (In (List.nth (qs,i)) (sortOf k))) (trees domain)
            @ map (fn (i,_) =>
                let val p = List.nth (ts,i) and q = List.nth (qs,i) in
                  if binds domain i then
                    let val y = List.nth (ts,valOf (boundLetter domain)) in
                      Either (Both (Fact (Eq y x),Fact (Eq q p)),
                              Both (Fact (Neg (Eq y x)),
                                    Both (Member (kpair (p,q)),Fact (Or (In p (notFreeCodes x)) (In s (notFreeCodes y))))))
                    end
                  else Member (kpair (p,q)) end) (trees domain)
          end,
        result = fn ts => kpair (fill ts (byName st),fill (images domain ts) (byName st))}]) syntaxSteps)

  val contextRules : rule list =
    [{letters = 0, premises = fn _ => [], result = fn _ => emp},
     {letters = 2, premises = fn ts => [Fact (In (hd ts) formulaCodes),Member (List.nth (ts,1))],
      result = fn ts => kpair (hd ts,List.nth (ts,1))}]
  val letterNames = map vari ["p","q","r","u","v","w"]
end
end;

local
  open GlobVar ThmWithPrf SeqKit SyntaxCodeKit LeastClassKit SyntaxRelationKit
  val vR = vari "R" and vs = vari "s" and vz = vari "z"
  fun least closed z W = CKappa (ClassBound z (Fa W (Impl (closed (EVar W)) (In (EVar z) (EVar W)))))
in
  val def_not_free_closed_cert = KernelDefinitions.new_pred_definition {
    name = "def_not_free_closed", params = [vx,vR], extra_bound = List.take (letterNames,3),
    lhs = fn [x,W] => notFreeClosed (x,W) | _ => err "NotFreeClosed arity",
    rhs = fn [x,W] => (fn names => closedFormula names (notFreeRules x) W) | _ => err "NotFreeClosed arguments"
  }
  val def_not_free_codes_cert = KernelDefinitions.new_class_definition {
    name = "def_not_free_codes", params = [vx], extra_bound = [vz,vR],
    lhs = fn [x] => notFreeCodes x | _ => err "NotFreeCodes arity",
    rhs = fn [x] => (fn [z,W] => least (fn w => notFreeClosed (x,w)) z W | _ => err "NotFreeCodes binders")
      | _ => err "NotFreeCodes argument"
  }
  val def_substitution_closed_cert = KernelDefinitions.new_pred_definition {
    name = "def_substitution_closed", params = [vx,vs,vR], extra_bound = letterNames,
    lhs = fn [x,s,W] => substitutionClosed (x,s,W) | _ => err "SubstitutionClosed arity",
    rhs = fn [x,s,W] => (fn names => closedFormula names (substitutionRules (x,s)) W) | _ => err "SubstitutionClosed arguments"
  }
  val def_substitution_pairs_cert = KernelDefinitions.new_class_definition {
    name = "def_substitution_pairs", params = [vx,vs], extra_bound = [vz,vR],
    lhs = fn [x,s] => substitutionPairs (x,s) | _ => err "SubstitutionPairs arity",
    rhs = fn [x,s] => (fn [z,W] => least (fn w => substitutionClosed (x,s,w)) z W | _ => err "SubstitutionPairs binders")
      | _ => err "SubstitutionPairs arguments"
  }
  val def_context_closed_cert = KernelDefinitions.new_pred_definition {
    name = "def_context_closed", params = [vR], extra_bound = List.take (letterNames,2),
    lhs = fn [W] => contextClosed W | _ => err "isContextClosed arity",
    rhs = fn [W] => (fn names => closedFormula names contextRules W) | _ => err "isContextClosed argument"
  }
  val def_context_codes_cert = KernelDefinitions.new_class_definition {
    name = "def_context_codes", params = [], extra_bound = [vz,vR],
    lhs = fn [] => contextCodes | _ => err "ContextCodes arity",
    rhs = fn [] => (fn [z,W] => least contextClosed z W | _ => err "ContextCodes binders") | _ => err "ContextCodes argument"
  }
  val def_sequent_codes_cert = KernelDefinitions.new_class_definition {
    name = "def_sequent_codes", params = [], extra_bound = [vz,vari "p",vari "q"],
    lhs = fn [] => sequentCodes | _ => err "SequentCodes arity",
    rhs = fn [] => (fn [z,p,q] => CKappa (ClassBound z (Ex p (Ex q
        (And (And (In (EVar p) contextCodes) (In (EVar q) formulaCodes)) (Eq (EVar z) (kpair (EVar p,EVar q)))))))
      | _ => err "SequentCodes binders") | _ => err "SequentCodes argument"
  }
end;

local
  open GlobVar ThmWithPrf SeqKit CardinalKit SyntaxCodeKit LeastClassKit SyntaxRelationKit
  val vR = vari "R" and vs = vari "s"
  val pairSet = EqSubst.freshen lem_kuratowski_pair_set
  val pairInHf = EqSubst.freshen thm_hf_kuratowski_pair_closed
  fun numeralSet k = in_set (numeralInOmega k)
  val emptySet = in_set thm_hf_empty_member
  fun pairOf sa sb = use (allE pairSet [valOf (setPart (concl sa)),valOf (setPart (concl sb))]) (both sa sb)
  (* the shape at ts is a set, when the ts are *)
  fun shapeSet sets shape =
    case shape of Part i => List.nth (sets,i) | Tag k => numeralSet k | Empty => emptySet
      | Pair (a,b) => pairOf (shapeSet sets a) (shapeSet sets b)
  fun notFree x = (fn W => notFreeClosed (x,W),fn W => unf def_not_free_closed_cert [x,W],
                   elem def_not_free_codes_cert [x],notFreeCodes x,vR)
  fun substitution (x,s) = (fn W => substitutionClosed (x,s,W),fn W => unf def_substitution_closed_cert [x,s,W],
                            elem def_substitution_pairs_cert [x,s],substitutionPairs (x,s),vR)
  val contexts = (contextClosed,fn W => unf def_context_closed_cert [W],elem def_context_codes_cert [],contextCodes,vR)
  fun closedOf (_,closedIff,_,_,_) = closedIff
  fun elemOf (_,_,elemIff,_,_) = elemIff
  fun sets n facts = map in_set (List.take (facts,n))
  (* the formation step of each rule for substitution, with the place of the rule: 0 for the variable itself, 1 for others *)
  val substitutionSteps = List.concat (map (fn st => if isVariable st then [(st,0),(st,1)] else [(st,2)]) syntaxSteps)
  (* The formation step i at codes of the right sorts; a letter for a bound variable is the name of the variable. *)
  fun formed i facts =
    let
      val {domain,...} = List.nth (syntaxSteps,i)
      val codes = ListPair.map (fn (Var,f) => use (freshAll lem_variable_code [#1 (dest_in (concl f))]) f | (_,f) => f) (domain,facts)
      val th = List.nth (splitAnd (length syntaxSteps)
                 (fwd (unf def_syntax_closed_cert [termCodes,formulaCodes,argumentCodes]) thm_syntax_codes_closed),i)
    in if null codes then th else use (allE th (map (fn f => #1 (dest_in (concl f))) codes)) (joinAnd codes) end
  fun stepIndex st = #1 (valOf (List.find (fn (_,t) => #shape t = #shape st andalso #domain t = #domain st) (indexed syntaxSteps)))
  (* the images among the letters of a rule for substitution, as facts "image in its sort" in the order of the parts *)
  fun imageFacts domain facts =
    let val n = length domain
        val pairs = ListPair.zip (trees domain,List.drop (facts,n))
    in map (fn (i,_) => case List.find (fn ((j,_),_) => i = j) pairs of SOME (_,f) => f | NONE => List.nth (facts,i)) (indexed domain) end
  fun oneOf t = Or (In t termCodes) (Or (In t formulaCodes) (In t argumentCodes))
  (* a member of one of the three sorts is in one of them *)
  fun someSort m =
    let val (t,S) = dest_in (concl m) val (T,F,L) = (In t termCodes,In t formulaCodes,In t argumentCodes)
    in if S = termCodes then orI1 (Or F L) m
       else if S = formulaCodes then orI2 T (orI1 L m)
       else if S = argumentCodes then orI2 T (orI2 F m) else err "someSort" end
  fun kappaIn W m = bwd (kappa_iff W (valOf (setPart (concl (andE1 m))))) m
in
  val thm_not_free_codes_closed = law1 "thm_not_free_codes_closed" vx (fn x =>
    leastClosed (List.take (letterNames,3)) (notFreeRules x) (notFree x) (fn i => fn _ => fn facts =>
      let val st = List.nth (syntaxSteps,i) in shapeSet (sets (length (#domain st)) facts) (byName st) end))

  val thm_not_free_codes_induction = law2 "thm_not_free_codes_induction" (vx,vR) (fn x => fn W =>
    suppose [] (notFreeClosed (x,W)) (leastInduction (elemOf (notFree x)) (notFreeCodes x) W))

  val thm_substitution_pairs_closed = law2 "thm_substitution_pairs_closed" (vx,vs) (fn x => fn s =>
    leastClosed letterNames (substitutionRules (x,s)) (substitution (x,s)) (fn i => fn _ => fn facts =>
      let val (st as {domain,shape,...},kind) = List.nth (substitutionSteps,i)
          val n = length domain
      in case kind of
           0 => pairOf (shapeSet (sets 1 facts) shape) (in_set (List.nth (facts,1)))
         | 1 => let val c = shapeSet (sets 1 facts) shape in pairOf c c end
         | _ => pairOf (shapeSet (sets n facts) (byName st))
                       (shapeSet (map in_set (imageFacts domain (List.take (facts,n + length (trees domain))))) (byName st))
      end))

  val thm_substitution_pairs_induction = law3 "thm_substitution_pairs_induction" (vx,vs,vR) (fn x => fn s => fn W =>
    suppose [] (substitutionClosed (x,s,W)) (leastInduction (elemOf (substitution (x,s))) (substitutionPairs (x,s)) W))

  (* a member of NotFreeCodes(x) is the code of a term, of a formula or of a list of terms *)
  val thm_not_free_codes_are_codes = law2 "thm_not_free_codes_are_codes" (vx,vari "c") (fn x => fn c =>
    let
      val v = DefGen.fresh_var ()
      val W = CKappa (ClassBound v (oneOf (EVar v)))
      val closed = closedI (List.take (letterNames,3)) (notFreeRules x) (closedOf (notFree x)) [] W (fn i => fn _ => fn facts =>
        let val m = formed i (List.take (facts,length (#domain (List.nth (syntaxSteps,i)))))
        in kappaIn W (andI (in_set m) (someSort m)) end)
      val sub = use (freshAll thm_not_free_codes_induction [x,W]) closed
    in suppose [] (In c (notFreeCodes x)) (fn m => andE2 (fwd (kappa_iff W c) (into sub m))) end)

  (* the two codes of a substitution pair are of the same sort *)
  val thm_substitution_pairs_same_sort = law3 "thm_substitution_pairs_same_sort" (vx,vs,vari "z") (fn x => fn s => fn z =>
    let
      val (v,c,d) = (DefGen.fresh_var (),vari "c",vari "d")        (* c and d stay in the statement *)
      fun same (a,b) S = And (In a S) (In b S)
      fun sameSort ab = Or (same ab termCodes) (Or (same ab formulaCodes) (same ab argumentCodes))
      fun body t = Ex c (Ex d (And (Eq t (kpair (EVar c,EVar d))) (sameSort (EVar c,EVar d))))
      val W = CKappa (ClassBound v (body (EVar v)))
      fun chosen m n =
        let val (a,S) = dest_in (concl m) val (b,_) = dest_in (concl n)
            val (T,F,L) = (same (a,b) termCodes,same (a,b) formulaCodes,same (a,b) argumentCodes) and h = both m n
        in if S = termCodes then orI1 (Or F L) h else if S = formulaCodes then orI2 T (orI1 L h) else orI2 T (orI2 F h) end
      fun member m n =
        let
          val (a,b) = (#1 (dest_in (concl m)),#1 (dest_in (concl n)))
          val p = kpair (a,b)
          val fact = andI (eqRefl (gl_of m) p) (chosen m n)
          val inner = Ex d (And (Eq p (kpair (a,EVar d))) (sameSort (a,EVar d)))
        in bwd (kappa_iff W p) (andI (pairOf (in_set m) (in_set n)) (exI (body p) a (exI inner b fact))) end
      val closed = closedI letterNames (substitutionRules (x,s)) (closedOf (substitution (x,s))) [] W (fn i => fn _ => fn facts =>
        let val (st as {domain,...},kind) = List.nth (substitutionSteps,i)
            val step = stepIndex st and n = length domain
        in case kind of
             0 => member (formed step [hd facts]) (List.nth (facts,1))
           | 1 => let val m = formed step [hd facts] in member m m end
           | _ => member (formed step (List.take (facts,n))) (formed step (imageFacts domain (List.take (facts,n + length (trees domain)))))
        end)
      val sub = use (freshAll thm_substitution_pairs_induction [x,s,W]) closed
    in suppose [] (In z (substitutionPairs (x,s))) (fn m => andE2 (fwd (kappa_iff W z) (into sub m))) end)

  (* a substitution for a name that is not free changes nothing *)
  val thm_substitution_not_free = law3 "thm_substitution_not_free" (vx,vs,vari "c") (fn x => fn s => fn c =>
    let
      val v = DefGen.fresh_var ()
      fun diagonal t = In (kpair (t,t)) (substitutionPairs (x,s))
      val W = CKappa (ClassBound v (And (In (EVar v) (notFreeCodes x)) (diagonal (EVar v))))
      val rules = substitutionRules (x,s)
      val notFreeHere = freshAll thm_not_free_codes_closed [x]
      val pairsClosed = freshAll thm_substitution_pairs_closed [x,s]
      fun inside m = andE2 (fwd (kappa_iff W (#1 (dest_in (concl m)))) m)
      val closed = closedI (List.take (letterNames,3)) (notFreeRules x) (closedOf (notFree x)) [] W (fn i => fn ts => fn facts =>
        let
          val st as {domain,...} = List.nth (syntaxSteps,i)
          val n = length domain
          val notFreePremises = #premises (List.nth (notFreeRules x,i)) ts
          val m = apply (notFreeRules x) (closedOf (notFree x)) notFreeHere (notFreeCodes x) i ts
                    (ListPair.map (fn (p,f) => carry (notFreeCodes x) (fn h => andE1 (inside h)) p f) (notFreePremises,facts))
          val place = #1 (valOf (List.find (fn (_,(t,kind)) => kind <> 0 andalso stepIndex t = i) (indexed substitutionSteps)))
          val sortFacts = List.take (facts,n)
          fun change ((j,_),f) =
            let val p = List.nth (ts,j) in
              if not (binds domain j) then andE2 (inside f)
              else
                let
                  val y = List.nth (ts,valOf (boundLetter domain))
                  val e = Eq y x and gl = gl_of f
                  val left = And e (Eq p p)
                  val free = Or (In p (notFreeCodes x)) (In s (notFreeCodes y))
                  val right = And (Neg e) (And (diagonal p) free)
                  val ge = e :: gl and gn = Neg e :: gl
                  fun fromMember h = andI (hyp (gl_of h) (Neg e))
                    (andI (andE2 (inside h)) (orI1 (In s (notFreeCodes y)) (andE1 (inside h))))
                  val (a,b) = dest_or (concl f)
                in cases gl e (orI1 right (andI (hyp ge e) (eqRefl ge p)))
                     (orI2 left (orE (lift gn f) (botE (negE (hyp (a :: gn) (Neg e)) (hyp (a :: gn) a)) right)
                                                 (fromMember (hyp (b :: gn) b)))) end
            end
          val m2 =
            if isVariable st then apply rules (closedOf (substitution (x,s))) pairsClosed (substitutionPairs (x,s)) place ts facts
            else
              let val changes = ListPair.map change (trees domain,List.drop (facts,n))
                  val imageSorts = map (fn (j,_) => List.nth (sortFacts,j)) (trees domain)
              in apply rules (closedOf (substitution (x,s))) pairsClosed (substitutionPairs (x,s)) place
                   (ts @ map (fn (j,_) => List.nth (ts,j)) (trees domain)) (sortFacts @ imageSorts @ changes) end
        in kappaIn W (andI (in_set m) (both m m2)) end)
      val sub = use (freshAll thm_not_free_codes_induction [x,W]) closed
    in suppose [] (In c (notFreeCodes x)) (fn m => andE2 (inside (into sub m))) end)

  val thm_context_codes_closed = DefGen.verify "thm_context_codes_closed"
    (leastClosed (List.take (letterNames,2)) contextRules contexts (fn i => fn _ => fn facts =>
       if i = 0 then emptySet else pairOf (in_set (hd facts)) (in_set (List.nth (facts,1)))))

  val thm_context_codes_induction = law1 "thm_context_codes_induction" vR (fn W =>
    suppose [] (contextClosed W) (leastInduction (elemOf contexts) contextCodes W))

  val lem_sequent_code = law2 "lem_sequent_code" (vari "g",vari "c") (fn g => fn c =>
    suppose [] (And (In g contextCodes) (In c formulaCodes)) (fn h =>
      let
        val z = kpair (g,c)
        val rule = elem def_sequent_codes_cert [] z
        val ex = #2 (conj (rhsOf rule))
        val (p,inner) = dest_ex ex
        val fact = andI h (eqRefl (gl_of h) z)
        val atG = case Truth_Expression_subst (lo g) Nat.zero p inner of SOME f => f | NONE => err "lem_sequent_code"
      in bwd rule (andI (pairOf (in_set (andE1 h)) (in_set (andE2 h))) (exI ex g (exI atG c fact))) end))

  val thm_sequent_codes_in_hf = DefGen.verify "thm_sequent_codes_in_hf"
    (let
       val formulasInHf = andE2 (andE1 thm_syntax_codes_in_hf)
       fun pairIn ma mb = use (allE pairInHf [#1 (dest_in (concl ma)),#1 (dest_in (concl mb))]) (both ma mb)
       val closed = closedI (List.take (letterNames,2)) contextRules (closedOf contexts) [] hf (fn i => fn _ => fn facts =>
         if i = 0 then thm_hf_empty_member else pairIn (into formulasInHf (hd facts)) (List.nth (facts,1)))
       val contextsInHf = use (freshAll thm_context_codes_induction [hf]) closed
       val v = DefGen.fresh_var ()
       val m = Ident Fau (In (EVar v) sequentCodes)
     in subI sequentCodes hf v
          (choose (andE2 (fwd (elem def_sequent_codes_cert [] (EVar v)) m)) (fn _ => fn ex => choose ex (fn _ => fn fact =>
             rw (eqSym (andE2 fact)) (In (EVar v) hf)
                (pairIn (into contextsInHf (andE1 (andE1 fact))) (into formulasInHf (andE2 (andE1 fact))))))) end)
end;

(* [WHY] As in syntax_codes.ML: Prov_T is to be a formula of T, so these facts must hold in T. *)
val _ = List.app (ignore o ThmWithPrf.InT)
  [thm_not_free_codes_closed,thm_not_free_codes_induction,thm_not_free_codes_are_codes,
   thm_substitution_pairs_closed,thm_substitution_pairs_induction,thm_substitution_pairs_same_sort,thm_substitution_not_free,
   thm_context_codes_closed,thm_context_codes_induction,lem_sequent_code,thm_sequent_codes_in_hf];

fun not_free_closed_def_entry_fm () = KernelDefinitions.def_formula def_not_free_closed_cert;
fun not_free_codes_def_entry_fm () = KernelDefinitions.def_formula def_not_free_codes_cert;
fun substitution_closed_def_entry_fm () = KernelDefinitions.def_formula def_substitution_closed_cert;
fun substitution_pairs_def_entry_fm () = KernelDefinitions.def_formula def_substitution_pairs_cert;
fun context_closed_def_entry_fm () = KernelDefinitions.def_formula def_context_closed_cert;
fun context_codes_def_entry_fm () = KernelDefinitions.def_formula def_context_codes_cert;
fun sequent_codes_def_entry_fm () = KernelDefinitions.def_formula def_sequent_codes_cert;
