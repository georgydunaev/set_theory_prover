(* T derives the true facts of NotFreeCodes(x), GitLab #8557 (plan 10, step 4.7): thm_derives_not_free_codes.
   [WHY] As in syntax_code_inequality.ML: step 4 is about facts that T proves, so the theorem must hold in T. *)
use "mktd1/library/syntax_relation_members.ML";
local
  open GlobVar ThmWithPrf SeqKit DunaevPairRules CardinalKit SyntaxCodeKit LeastClassKit SyntaxRelationKit SyntaxRelationClosureKit SyntaxCodeTermKit SyntaxProvabilityKit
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
                             val unequal = use (use (allE thm_derives_names_unequal [D,y,x]) (lift gl pairs))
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
             outOfClass (D,r) (into (use (allE thm_not_free_codes_induction [x,W]) closed) m)) end))
    | _ => err "thm_derives_not_free_codes")
end;

val _ = ThmWithPrf.InT thm_derives_not_free_codes;
