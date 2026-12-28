(* A substitution in a code has at most one result, GitHub #7 (plan 10, step 5).

   thm_substitution_pairs_unique   SubstitutionPairs(x,s) is single-valued: from (c,d) and (c,e) in it follows d = e.

   lem_term_code_is_pair           the code of a term is a pair, so a list of terms with a first term has no tag before it.
   lem_substitution_pair_cases     which rule gave (c,e): c has the shape of the rule, and e is made from images of the parts.
   Then by induction on (c,d): the rule that gave (c,e) is that of (c,d), since the tags differ otherwise, and the parts have one image each.
   [WHY] The cases are written without the sorts of the parts: two rules for one shape (the value of a let is a term or a
   formula) are then one case, and no theorem is needed that a term is not a formula. *)
structure SyntaxSubstitutionUniqueKit =
struct
local
  open GlobVar ThmWithPrf SeqKit DunaevPairRules CardinalKit SyntaxCodeKit LeastClassKit SyntaxRelationKit SyntaxRelationClosureKit
  val (vs,vt,va,vb,vc,ve) = (vari "s",vari "t",vari "a",vari "b",vari "c",vari "e")
  fun subject m = #1 (dest_in (concl m))
  fun isPair t = Ex va (Ex vb (Eq t (pr (EVar va,EVar vb))))
  fun aPair t (a,b) e = exI (isPair t) a (exI (Ex vb (Eq t (pr (a,EVar vb)))) b e)
  fun kappaIn W m = bwd (kappa_iff W (valOf (setPart (concl (andE1 m))))) m
  fun law4 name (v,w,x,y) prove = law name [v,w,x,y] (fn [a,b,c,d] => prove (a,b,c,d) | _ => err "law4")
  fun proveStep classOf ({domain,...} : step) k =
    let val vs = List.take (letterNames,length domain)
    in if null vs then k []
       else List.foldr (fn (v,t) => allI v t) (suppose [] (conjAll (ListPair.map (fn (v,s) => In (EVar v) (classOf s)) (vs,domain)))
              (fn h => k (splitAnd (length vs) h))) vs end
in
  val lem_term_code_is_pair = law1 "lem_term_code_is_pair" vt (fn t =>
    let
      val v = DefGen.fresh_var ()
      val pairs = CKappa (ClassBound v (isPair (EVar v)))
      (* the parts of the sort T are in the class of pairs only; they are sets, and that is all that a step needs *)
      val everything = CKappa (ClassBound v (Set (EVar v)))
      val classes = (pairs,everything,everything)
      val steps = map (fn (st as {domain,shape,result} : step) =>
        proveStep (sortClass classes) st (fn facts =>
          let
            val gl = if null facts then [] else gl_of (hd facts)
            fun set (Part i) = in_set (List.nth (facts,i)) | set (Tag k) = lift gl (numeralSet k) | set Empty = lift gl emptySet
              | set (Pair (a,b)) = pairIsSet (set a) (set b)
            val t = fill (map subject facts) shape
            val s = set shape
          in if result = Term then kappaIn pairs (andI s (aPair t (pairParts t) (eqRefl gl t))) else kappaIn everything (andI s s) end)) syntaxSteps
      val sub = andE1 (andE1 (use (freshAll thm_syntax_code_induction [pairs,everything,everything]) (SyntaxClosureKit.syntaxClosedI classes steps)))
    in suppose [] (In t termCodes) (fn m => andE2 (fwd (kappa_iff pairs t) (into sub m))) end)

  val emptyIsZero = Thm.PedestalDef (hd numeral_certs) []                                         (* set0 = the empty set *)
  (* e : set_i = (a,b) ==> Bot *)
  fun numeralIsNoPair i e =
    let val (a,b) = pairParts (#2 (dest_eq (concl e)))
    in if i = 0 then emptyIsNoPair (eqTrans (at (eqSym emptyIsZero) e) e)
       else negE (at (freshAll lem_dunaev_pair_no_empty_member [a,b]) e)
              (rw e (In emp (pr (a,b))) (at (rw emptyIsZero (In emp (num i)) (memberOfNumeral 0 i)) e)) end
  fun numeralsDiffer i j e =
    if i < j then negE (at (use (freshAll lem_member_not_equal [num i,num j]) (memberOfNumeral i j)) e) e else numeralsDiffer j i (eqSym e)
  (* e : t = u, with t of the shape a and u of the shape b.  SOME proof of Bot, if the shapes differ at a tag; first and second
     are the facts "is the code of a term" of the first part of a list. *)
  fun clash (first,second) (a,b) e =
    case (a,b) of
      (Tag i,Tag j) => if i = j then NONE else SOME (numeralsDiffer i j e)
    | (Empty,Pair _) => SOME (emptyIsNoPair e)
    | (Pair _,Empty) => SOME (emptyIsNoPair (eqSym e))
    | (Pair (a,b),Pair (c,d)) =>
        let val same = equalParts e
        in case clash (first,second) (a,c) (andE1 same) of NONE => clash (first,second) (b,d) (andE2 same) | found => found end
    | (Tag i,Part _) => tagIsNoTerm second i e
    | (Part _,Tag i) => tagIsNoTerm first i (eqSym e)
    | _ => NONE
  and tagIsNoTerm (SOME m) i e =
        let val m = if length (gl_of m) < length (gl_of e) then at m e else m
        in SOME (choose (use (at (freshAll lem_term_code_is_pair [subject m]) m) m) (fn _ => fn ex => choose ex (fn _ => fn p =>
             numeralIsNoPair i (eqTrans (at e p) p)))) end
    | tagIsNoTerm NONE _ _ = NONE

  (* ---- the rules as cases ---- *)
  (* The place in syntaxSteps, and Itself (x, with the image s), Other (another name) or Parts (every other step). *)
  datatype kind = Itself | Other | Parts
  val substitutionKinds = List.concat (map (fn st => if isVariable st then [(st,Itself),(st,Other)] else [(st,Parts)]) syntaxSteps)
  fun shapeOf (st,Parts) = byName st | shapeOf (st : step,_) = #shape st
  fun isLongerList (st : step,_) = case #shape st of Pair (Part _,Part _) => true | _ => false
  fun lettersIn (_,Itself) = 0 | lettersIn (_,Other) = 1
    | lettersIn (st : step,Parts) = length (#domain st) + length (trees (#domain st))
  (* what the rule says of the parts ts and the images, without the sorts *)
  fun relations (x,s) i (rule as (st : step,kind)) ts =
    case kind of
      Itself => []
    | Other => [Fact (Neg (Eq (hd ts) x))]
    | Parts => let val premises = #premises (List.nth (substitutionRules (x,s),i)) ts
               in List.drop (premises,length (#domain st) + length (trees (#domain st)))
                  @ (if isLongerList rule then [Fact (In (hd ts) termCodes)] else []) end
  fun result (x,s) i ts = pairParts (#result (List.nth (substitutionRules (x,s),i)) ts)
  (* "(c,e) is a result of the rule i" at the letters ts *)
  fun factAt (x,s) (c,e) i ts =
    let val (c',e') = result (x,s) i ts
    in conjAll ([Eq c c',Eq e e'] @ map (premiseAt (substitutionPairs (x,s))) (relations (x,s) i (List.nth (substitutionKinds,i)) ts)) end
  fun existsFrom fact given [] = fact given
    | existsFrom fact given (v :: vs) = Ex v (existsFrom fact (given @ [EVar v]) vs)
  fun caseAt xs ce i given =
    existsFrom (factAt xs ce i) given (List.drop (List.take (letterNames,lettersIn (List.nth (substitutionKinds,i))),length given))
  (* The case of each rule: the number of the first rule with the same case. *)
  val places =
    let
      val xs = (EVar vx,EVar vs) and ce = (EVar vc,EVar ve)
      val cases = List.tabulate (length substitutionKinds,fn i => (i,caseAt xs ce i []))
    in map (fn (_,f) => #1 (valOf (List.find (fn (_,g) => f = g) cases))) cases end
  fun placeOf i = List.nth (places,i)
  val distinct = List.filter (fn i => placeOf i = i) (List.tabulate (length places,fn i => i))
  (* [WHY] A balanced tree: in a list the proof of the last case would repeat the formulas of all others at each step. *)
  datatype tree = Leaf of int | Fork of tree * tree
  fun balanced [i] = Leaf i
    | balanced is = let val half = length is div 2 in Fork (balanced (List.take (is,half)),balanced (List.drop (is,half))) end
  fun has i (Leaf j) = i = j | has i (Fork (a,b)) = has i a orelse has i b
  val allCases = balanced distinct
  fun anyOf xs ce (Leaf i) = caseAt xs ce i []
    | anyOf xs ce (Fork (a,b)) = Or (anyOf xs ce a) (anyOf xs ce b)

  (* P(c,d) for every pair in SubstitutionPairs(x,s), by induction: prove i ts facts is P at the pair of the rule i, from its premises,
     where a premise (p,q) in SubstitutionPairs(x,s) is (p,q) in W;  known m = (its membership, P(p,q)).
     The pair of the rule is given by two equations, c = its first part and d = its second part.
     [WHY] Not P at the pair itself: to rewrite the long formula P of the cases takes most of the time of its proof. *)
  fun forSubstitutionPairs (x,s) P prove =
    let
      val (v,c,d) = (DefGen.fresh_var (),DefGen.fresh_var (),DefGen.fresh_var ())
      val S = substitutionPairs (x,s)
      fun body t = And (In t S) (Fa c (Fa d (Impl (Eq t (pr (EVar c,EVar d))) (P (EVar c,EVar d)))))
      val W = CKappa (ClassBound v (body (EVar v)))
      fun inside m = andE2 (fwd (kappa_iff W (subject m)) m)
      fun known m = let val z = subject m val h = inside m in (andE1 h,use (allE (andE2 h) [#1 (pairParts z),#2 (pairParts z)]) (eqRefl (gl_of m) z)) end
      fun toS premise f = carry S (fn m => andE1 (inside m)) premise f
      val closedS = freshAll thm_substitution_pairs_closed [x,s]
      val closed = closedI letterNames (substitutionRules (x,s)) (substitutionClosure (x,s)) [] W (fn i => fn ts => fn facts =>
        let
          val premises = #premises (List.nth (substitutionRules (x,s),i)) ts
          val m = apply (substitutionClosure (x,s)) closedS S i ts (ListPair.map (fn (p,f) => toS p f) (premises,facts))
          val z = subject m
          val all = allI c (allI d (suppose (gl_of m) (Eq z (pr (EVar c,EVar d))) (fn e =>
            let val same = equalParts e in prove known i ts (map (fn f => at f e) facts) (eqSym (andE1 same),eqSym (andE2 same)) end)))
        in kappaIn W (andI (in_set m) (andI m all)) end)
      val sub = use (freshAll thm_substitution_pairs_induction [x,s,W]) closed
    in fn m => #2 (known (into sub m)) end

  (* m : (c,e) in SubstitutionPairs(x,s)  ==>  the case of one of the rules *)
  val lem_substitution_pair_cases = law4 "lem_substitution_pair_cases" (vx,vs,vc,ve) (fn (x,s,c,e) =>
    suppose [] (In (pr (c,e)) (substitutionPairs (x,s))) (forSubstitutionPairs (x,s) (fn ce => anyOf (x,s) ce allCases)
      (fn known => fn i => fn ts => fn facts => fn (eqC,eqD) =>
        let
          val rule as (st,kind) = List.nth (substitutionKinds,i)
          val ce = (#1 (dest_eq (concl eqC)),#1 (dest_eq (concl eqD)))
          val place = placeOf i
          val given = case kind of Itself => [] | Other => [List.nth (facts,1)]
            | Parts => let val premises = #premises (List.nth (substitutionRules (x,s),i)) ts
                           val n = length (#domain st) + length (trees (#domain st))
                       in ListPair.map (fn (p,f) => carry (substitutionPairs (x,s)) (fn m => #1 (known m)) p f)
                            (List.drop (premises,n),List.drop (facts,n)) @ (if isLongerList rule then [hd facts] else []) end
          val fact = joinAnd ([eqC,eqD] @ given)
          fun close given 0 = fact
            | close given k = exI (caseAt (x,s) ce place given) (List.nth (ts,length given)) (close (given @ [List.nth (ts,length given)]) (k - 1))
          val th = close [] (length ts)
          fun inject (Leaf _) = th
            | inject (Fork (a,b)) = if has place a then orI1 (anyOf (x,s) ce b) (inject a) else orI2 (anyOf (x,s) ce a) (inject b)
        in inject allCases end)))

  val thm_substitution_pairs_unique = law2 "thm_substitution_pairs_unique" (vx,vs) (fn x => fn s =>
    let
      val S = substitutionPairs (x,s)
      fun P (c,d) = Fa ve (Impl (In (pr (c,EVar ve)) S) (Eq d (EVar ve)))
      val unique = forSubstitutionPairs (x,s) P (fn known => fn i => fn ts => fn facts => fn (eqC,eqD) =>
        let
          val rule as (st,kind) = List.nth (substitutionKinds,i)
          val gl = gl_of eqC
          val (c,d) = result (x,s) i ts
          val n = length (#domain st)
          (* fact: the case j at the letters us, for the same c *)
          fun compare e j us fact =
            let
              val other as (_,kind') = List.nth (substitutionKinds,j)
              val goal = Eq d e
              val count = length (relations (x,s) j other us)
              val parts = splitAnd (2 + count) fact
              val (same,image,given) = case parts of a :: b :: rest => (a,b,rest) | _ => err "compare"
              fun terms (rule,m) = if isLongerList rule then SOME (m ()) else NONE
              fun back q = rw (eqSym image) goal q                     (* q : d = the result of the rule j *)
              fun namesEqual () = andE2 (equalParts same)              (* of two variables with one tag *)
              fun refute no yes = botE (negE no yes) goal
            in
              case clash (terms (rule,fn () => at (hd facts) fact),terms (other,fn () => List.last given)) (shapeOf rule,shapeOf other) same of
                SOME bot => botE bot goal
              | NONE =>
                 (case (kind,kind') of
                    (Itself,Itself) => back (eqRefl (gl_of fact) d)
                  | (Itself,Other) => refute (hd given) (eqSym (namesEqual ()))
                  | (Other,Itself) => refute (at (List.nth (facts,1)) fact) (namesEqual ())
                  | (Other,Other) => back (rw (namesEqual ()) (Eq d (fill us (#shape st))) (eqRefl (gl_of fact) d))
                  | _ => back (equalImages us fact same given)) end
          (* the parts of c are equal by the shape; then each image is unique; so the results are equal *)
          and equalImages us fact same given =
            let
              val {domain,...} = st
              fun walk (Pair (a,b)) e = let val two = equalParts e in walk a (andE1 two) @ walk b (andE2 two) end
                | walk (Part k) e = [(k,e)]
                | walk _ _ = []
              val equal = walk (byName st) same                         (* part k of ts = part k of us *)
              fun partEqual k = #2 (valOf (List.find (fn (j,_) => j = k) equal))
              (* the relations of the rule j at the parts ts instead of us *)
              fun replace k = List.take (ts,k) @ List.drop (us,k)
              val place = placeOf i
              fun relation r letters = premiseAt S (List.nth (relations (x,s) place (List.nth (substitutionKinds,place)) letters,r))
              fun moved r th = List.foldl (fn (k,th) => rw (eqSym (partEqual k)) (relation r (replace (k + 1))) th) th (List.tabulate (n,fn k => k))
              fun imageEqual (r,(k,_)) =
                let
                  val (q,q') = (List.nth (ts,n + r),List.nth (us,n + r))
                  val goal = Eq q q'
                  val f = at (List.nth (facts,n + length (trees domain) + r)) fact
                  val f' = moved r (List.nth (given,r))
                  fun unique m m' = use (allE (at (#2 (known (at m m'))) m') [q']) m'
                in
                  if not (binds domain k) then unique f f'
                  else
                    let
                      val (here,there) = dest_or (concl f) and (here',there') = dest_or (concl f')
                      val g = gl_of f
                      fun with2 h h' prove = let val gl = h' :: h :: g in prove (hyp gl h) (hyp gl h') end
                    in
                      orE f
                        (orE (lift (here :: g) f')
                           (with2 here here' (fn a => fn b => eqTrans (andE2 a) (eqSym (andE2 b))))
                           (with2 here there' (fn a => fn b => botE (negE (andE1 b) (andE1 a)) goal)))
                        (orE (lift (there :: g) f')
                           (with2 there here' (fn a => fn b => botE (negE (andE1 a) (andE1 b)) goal))
                           (with2 there there' (fn a => fn b => unique (andE1 (andE2 a)) (andE1 (andE2 b)))))
                    end
                end
              val equalities = map (fn (r,(k,_)) => (n + r,imageEqual (r,(k,())))) (indexed (trees domain))
              fun value letters = #2 (result (x,s) i letters)
              fun step (k,e,(letters,th)) =
                let val letters = List.take (letters,k) @ [List.nth (us,k)] @ List.drop (letters,k + 1)
                in (letters,rw e (Eq d (value letters)) th) end
            in #2 (List.foldl (fn ((k,e),acc) => step (k,e,acc)) (ts,eqRefl (gl_of fact) d) (equal @ equalities)) end
          fun choices e j us 0 th = compare e j us th
            | choices e j us k th = choose th (fn u => fn h => choices e j (us @ [u]) (k - 1) h)
          fun eliminate e (Leaf j) th = choices e j [] (lettersIn (List.nth (substitutionKinds,j))) th
            | eliminate e (Fork (l,r)) th =
                let val (a,b) = dest_or (concl th) val gl = gl_of th
                in orE th (eliminate e l (hyp (a :: gl) a)) (eliminate e r (hyp (b :: gl) b)) end
          val (c',d') = (#1 (dest_eq (concl eqC)),#1 (dest_eq (concl eqD)))
        in generalize ve (fn e => suppose gl (In (pr (c',e)) S) (fn m =>
             let val m = rw (at eqC m) (In (pr (c,e)) S) m
             in rw (eqSym (at eqD m)) (Eq d' e) (eliminate e allCases (use (at (freshAll lem_substitution_pair_cases [x,s,c,e]) m) m)) end)) end)
      val rule = unf TypeFormerModels.def_single_valued_cert [S]
      val names = ClosureKit.lettersOf (rhsOf rule)
      val (c,d,e) = case map EVar names of [c,d,e] => (c,d,e) | _ => err "isSingleValued"
    in bwd rule (List.foldr (fn (v,t) => allI v t)
         (suppose [] (And (In (pr (c,d)) S) (In (pr (c,e)) S)) (fn h => use (allE (unique (andE1 h)) [e]) (andE2 h))) names) end)
end
end;

val lem_term_code_is_pair = SyntaxSubstitutionUniqueKit.lem_term_code_is_pair;
val thm_substitution_pairs_unique = SyntaxSubstitutionUniqueKit.thm_substitution_pairs_unique;

(* [WHY] As in syntax_codes.ML: the diagonal lemma is about formulas that T proves, so this fact must hold in T. *)
val _ = ThmWithPrf.InT thm_substitution_pairs_unique;
