(* What a substitution does to a code, for the proof that it has at most one result, GitHub #7 (plan 10, step 5).

   lem_term_code_is_pair           the code of a term is a pair, so a list of terms with a first term has no tag before it.
   shapeWith, kindOf, conclusion   the shapes of the codes, their kinds, and what is said of an image,
   forSubstitutionPairs            the induction over the pairs of SubstitutionPairs(x,s). *)
use "mktd1/library/syntax_code_substitution.ML";
structure SyntaxSubstitutionShapeKit =
struct
local
  open GlobVar ThmWithPrf SeqKit DunaevPairRules CardinalKit SyntaxCodeKit LeastClassKit SyntaxRelationKit SyntaxRelationClosureKit
  val (vs,vt,va,vb,ve,vk) = (vari "s",vari "t",vari "a",vari "b",vari "e",vari "k")
  fun subject m = #1 (dest_in (concl m))
  fun isPair t = Ex va (Ex vb (Eq t (pr (EVar va,EVar vb))))
  fun aPair t (a,b) e = exI (isPair t) a (exI (Ex vb (Eq t (pr (a,EVar vb)))) b e)
  fun kappaIn W m = bwd (kappa_iff W (valOf (setPart (concl (andE1 m))))) m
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
      val steps = map (fn (st as {shape,result,...} : step) =>
        proveStep (sortClass classes) st (fn facts =>
          let
            val gl = if null facts then [] else gl_of (hd facts)
            fun set (Part i) = in_set (List.nth (facts,i)) | set (Tag k) = lift gl (numeralSet k) | set Empty = lift gl emptySet
              | set (Pair (a,b)) = pairIsSet (set a) (set b)
            val t = fill (map subject facts) shape
            val s = set shape
          in if result = Term then kappaIn pairs (andI s (aPair t (pairParts t) (eqRefl gl t))) else kappaIn everything (andI s s) end)) syntaxSteps
      val sub = andE1 (andE1 (use (allE thm_syntax_code_induction [pairs,everything,everything]) (SyntaxClosureKit.syntaxClosedI classes steps)))
    in suppose [] (In t termCodes) (fn m => andE2 (fwd (kappa_iff pairs t) (into sub m))) end)

  (* |- ~ set0 = setk /\ ... : each other tag is not the tag k.  [WHY] Named: a proof about the codes with the tag k uses it for
     each other tag, and each time showed again that the smaller tag is in the larger one. *)
  val differentTags =
    let
      val tags = 1 + List.foldl Int.max 0 (List.mapPartial (fn {shape = Pair (Tag k,_),...} => SOME k | _ => NONE) (syntaxSteps : step list))
      fun differ i j = use (allE (Mktd1Reader.theorem "lem_member_not_equal") [num i,num j]) (memberOfNumeral i j)
      fun different k i =
        if i < k then differ i k
        else let val e = hyp [Eq (num i) (num k)] (Eq (num i) (num k)) in negI (negE (at (differ k i) e) (eqSym e)) end
      fun lemma k =
        let val others = List.filter (fn i => i <> k) (List.tabulate (tags,fn i => i))
        in DefGen.verify ("lem_tag_" ^ Int.toString k ^ "_is_no_other") (joinAnd (map (different k) others)) end
    in List.tabulate (tags,lemma) end
  (* |- ~ seti = setj, for two tags *)
  fun tagsDiffer i j = conjunct (length differentTags - 1) (if i < j then i else i - 1) (List.nth (differentTags,j))
  (* e : seti = setj, for two tags  ==>  Bot *)
  fun numeralsDiffer i j e = negE (at (tagsDiffer i j) e) e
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
        in SOME (choose (use (at (allE lem_term_code_is_pair [subject m]) m) m) (fn _ => fn ex => choose ex (fn _ => fn p =>
             numeralIsNoPair i (eqTrans (at e p) p)))) end
    | tagIsNoTerm NONE _ _ = NONE

  (* ---- the kinds of shapes ---- *)
  (* The rules of substitution: for a formation step of a variable Itself (x, with the image s) and Other (another name), else Parts. *)
  datatype rule = Itself | Other | Parts
  val substitutionRulesOf = List.concat (map (fn st => if isVariable st then [(st,Itself),(st,Other)] else [(st,Parts)]) syntaxSteps)
  (* The kind of a step: the shape without its tag, the parts that are trees, the letter of the bound variable. *)
  datatype form = Tagged of shape | Untagged of shape
  fun formOf st = case byName st of Pair (Tag _,rest) => Tagged rest | shape => Untagged shape
  fun kindOf (st as {domain,...} : step) = (formOf st,map #1 (trees domain),boundLetter domain,isVariable st)
  fun tagIn st = case byName st of Pair (Tag k,_) => SOME k | _ => NONE
  fun different [] = [] | different (y :: ys) = y :: different (List.filter (fn z => z <> y) ys)
  fun isLongerList st = case #shape (st : step) of Pair (Part _,Part _) => true | _ => false
  (* t = <k,a> of the kind of st with the parts ps, where k is a term; k is not used without a tag *)
  fun shapeWith st k ps = case formOf st of Tagged rest => pr (k,fill ps rest) | Untagged shape => fill ps shape
  fun anyTag k tags =
    let val fs = map (fn i => Eq k (num i)) tags in List.foldr (fn (f,g) => Or f g) (List.last fs) (List.take (fs,length fs - 1)) end
  (* what the rule i says of the parts ps and the images qs, without the sorts *)
  fun relations (x,s) i (st : step) (ps,qs) =
    let val premises = #premises (List.nth (substitutionRules (x,s),i)) (ps @ qs)
    in map (premiseAt (substitutionPairs (x,s))) (List.drop (premises,length (#domain st) + length (trees (#domain st)))) end
  fun imageFact (x,s) i st k (ps,qs) e =
    conjAll (Eq e (shapeWith st k (images (#domain st) (ps @ qs))) :: relations (x,s) i st (ps,qs))
  fun imageLetters (st : step) = List.take (List.drop (letterNames,length (#domain st)),length (trees (#domain st)))
  fun existsFrom fact given [] = fact given
    | existsFrom fact given (v :: vs) = Ex v (existsFrom fact (given @ [EVar v]) vs)
  (* what the lemma says of e *)
  fun conclusion (x,s) i st k ps e =
    if isVariable st then Or (And (Eq (hd ps) x) (Eq e s)) (And (Neg (Eq (hd ps) x)) (Eq e (shapeWith st k ps)))
    else existsFrom (fn qs => imageFact (x,s) i st k (ps,qs) e) [] (imageLetters st)

  (* A part under a bound variable has an image by two rules: the letter of the variable is x, and the part stays; or it is another
     letter, and the part has an image.  A lemma speaks of one of the two cases, or of a kind without a bound variable. *)
  datatype letters = NoLetter | SameLetter | OtherLetter
  (* the parts that are trees, by number: does the lemma say that they have an image *)
  fun keeps letters (st : step) = map (fn (part,_) => letters <> SameLetter orelse not (binds (#domain st) part)) (trees (#domain st))
  fun chosen flags ys = List.mapPartial (fn (true,y) => SOME y | _ => NONE) (ListPair.zip (flags,ys))
  (* all images, from those that the lemma names: the part itself for the others *)
  fun allImages letters (st : step) ps us =
    let
      fun go (true :: flags,_ :: parts) (u :: us) = u :: go (flags,parts) us
        | go (_ :: flags,(part,_) :: parts) us = List.nth (ps,part) :: go (flags,parts) us
        | go _ _ = []
    in go (keeps letters st,trees (#domain st)) us end
  fun shortFact (x,s) letters (st : step) k ps us e =
    let val parts = map (fn (part,_) => List.nth (ps,part)) (chosen (keeps letters st) (trees (#domain st)))
    in conjAll (Eq e (shapeWith st k (images (#domain st) (ps @ allImages letters st ps us)))
                :: ListPair.map (fn pair => In (pr pair) (substitutionPairs (x,s))) (parts,us)) end
  fun shortConclusion (x,s) i letters st k ps e =
    if isVariable st then conclusion (x,s) i st k ps e
    else existsFrom (fn us => shortFact (x,s) letters st k ps us e) [] (chosen (keeps letters st) (imageLetters st))
  (* th : conclusion ps e  ==>  shortConclusion ps e; the letter in ps is x for SameLetter, and other : the letter <> x for OtherLetter *)
  fun shorter (x,s) i letters (st as {domain,...} : step) k ps e other th =
    if letters = NoLetter then th
    else
      let
        val parts = trees domain
        val goal = shortConclusion (x,s) i letters st k ps e
        fun pick us 0 fact =
              let
                val (image,given) = case splitAnd (1 + length parts) fact of a :: rest => (a,rest) | _ => err "shorter"
                fun each ((r,(part,_)),given) prove =
                  fn done => if not (binds domain part) then prove (done @ [List.nth (given,r)])
                  else orE (List.nth (given,r))
                    (let val a = hyp (#1 (dest_or (concl (List.nth (given,r)))) :: gl_of image) (#1 (dest_or (concl (List.nth (given,r)))))
                     in if letters = SameLetter then prove (done @ [andE2 a]) else botE (negE (at other a) (andE1 a)) goal end)
                    (let val b = hyp (#2 (dest_or (concl (List.nth (given,r)))) :: gl_of image) (#2 (dest_or (concl (List.nth (given,r)))))
                     in if letters = SameLetter then botE (negE (andE1 b) (eqRefl (gl_of b) x)) goal
                        else prove (done @ [andE1 (andE2 b)]) end)
                fun finish done =
                  let
                    val gl = List.foldl (fn (f,g) => if length (gl_of f) > length g then gl_of f else g) (gl_of image) done
                    val done = map (fn f => lift gl f) done
                    val flags = keeps letters st
                    val names = chosen flags us
                    fun value us = shapeWith st k (images domain (ps @ us))
                    val (_,image) = List.foldl (fn (((r,flag),f),(us,th)) => if flag then (us,th) else
                        let val us = List.take (us,r) @ [#2 (dest_eq (concl f))] @ List.drop (us,r + 1) in (us,rw f (Eq e (value us)) th) end)
                      (us,lift gl image) (ListPair.zip (indexed flags,done))
                    val fact = joinAnd (image :: chosen flags done)
                    fun close _ [] = fact
                      | close given (u :: more) = exI (existsFrom (fn us => shortFact (x,s) letters st k ps us e) given
                          (List.drop (chosen flags (imageLetters st),length given))) u (close (given @ [u]) more)
                  in close [] names end
              in List.foldr (fn (p,prove) => each (p,given) prove) finish (indexed parts) [] end
          | pick us m fact = choose fact (fn u => fn h => pick (us @ [u]) (m - 1) h)
      in pick [] (length parts) th end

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
      val closedS = allE thm_substitution_pairs_closed [x,s]
      val closed = closedI letterNames (substitutionRules (x,s)) (substitutionClosure (x,s)) [] W (fn i => fn ts => fn facts =>
        let
          val premises = #premises (List.nth (substitutionRules (x,s),i)) ts
          val m = apply (substitutionClosure (x,s)) closedS S i ts (ListPair.map (fn (p,f) => toS p f) (premises,facts))
          val z = subject m
          val all = allI c (allI d (suppose (gl_of m) (Eq z (pr (EVar c,EVar d))) (fn e =>
            let val same = equalParts e in prove known i ts (map (fn f => at f e) facts) (eqSym (andE1 same),eqSym (andE2 same)) end)))
        in kappaIn W (andI (in_set m) (andI m all)) end)
      val sub = use (allE thm_substitution_pairs_induction [x,s,W]) closed
    in fn m => #2 (known (into sub m)) end
end
end;
val lem_term_code_is_pair = SyntaxSubstitutionShapeKit.lem_term_code_is_pair;
