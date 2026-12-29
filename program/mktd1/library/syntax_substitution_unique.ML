(* A substitution in a code has at most one result, GitHub #7 (plan 10, step 5).

   thm_substitution_pairs_unique   SubstitutionPairs(x,s) is single-valued: from (c,d) and (c,e) in it follows d = e.

   lem_term_code_is_pair           the code of a term is a pair, so a list of terms with a first term has no tag before it.
   lem_substitution_in_KIND        what a substitution makes of a code of this kind: if (c,e) is in it and c has the shape of the
                                   kind, with one of its tags, then e has the same shape, made from images of the parts.
   lem_substitution_in_KIND_of_same_letter, _of_other_letter
                                   the two cases of a kind with a bound variable: its letter is x, and what it binds stays;
                                   or it is another letter, and what it binds has an image.
   Then by induction on (c,d): the lemma of the kind of c gives the shape of e, and the parts have one image each.
   [WHY] A lemma for each kind of shape, and not one lemma with a case for each rule: that statement had 2778 symbols.
   The lemmas do not name the sorts of the parts: two rules for one shape (the value of a let is a term or a formula)
   are then one, and no theorem is needed that a term is not a formula. *)
structure SyntaxSubstitutionUniqueKit =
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

  (* The lemma of the kind of the rule i with these tags (one tag: the lemma names it; more: a variable k).  The rule j of a pair
     (c,d) gives c the tag of j: if that is no tag of the lemma, c cannot have its shape; if it is, the parts are equal. *)
  fun substitutionIn name (i,tags,letters) =
    let
      val (st,_) = List.nth (substitutionRulesOf,i)
      val n = length (#domain st)
      val tagged = length tags > 1
      val letterAt = if letters = SameLetter then boundLetter (#domain st) else NONE       (* the part that is x *)
      val places = List.filter (fn r => SOME r <> letterAt) (List.tabulate (n,fn r => r))
      val names = [vx,vs] @ (if tagged then [vk] else []) @ map (fn r => List.nth (letterNames,r)) places @ [ve]
    in law name names (fn x :: s :: rest =>
      let
        val (k,rest) = if tagged then (hd rest,tl rest) else (case tags of [t] => num t | _ => emp,rest)
        val (letterParts,e) = (List.take (rest,length places),List.last rest)
        val ps = case letterAt of NONE => letterParts | SOME r => List.take (letterParts,r) @ [x] @ List.drop (letterParts,r)
        val S = substitutionPairs (x,s)
        (* what is known of the shape: the tag, or that the first part of a list is a term *)
        val given = if tagged then [anyTag k tags] else if isLongerList st then [In (hd ps) termCodes] else []
        fun underGiven gl prove = case given of [] => prove NONE | f :: _ => suppose gl f (prove o SOME)
        fun P (c,d) = List.foldr (fn (f,g) => Impl f g) (Impl (Eq c (shapeWith st k ps)) (conclusion (x,s) i st k ps d)) given
        val all = forSubstitutionPairs (x,s) P (fn known => fn j => fn ts => fn facts => fn (eqC,eqD) =>
          let
            val (st',rule) = List.nth (substitutionRulesOf,j)
            val (c,d) = (#1 (dest_eq (concl eqC)),#1 (dest_eq (concl eqD)))
            val goal = conclusion (x,s) i st k ps d
          in underGiven (gl_of eqC) (fn fact =>
            suppose (case fact of SOME f => gl_of f | NONE => gl_of eqC) (Eq c (shapeWith st k ps)) (fn h =>
            let
              val same = eqTrans (eqSym (at eqC h)) h                              (* the shape of the rule j = the shape of the kind *)
              val firstIsTerm = if isLongerList st' then SOME (hd facts) else NONE
              fun refuted bot = botE bot goal
              fun byTag prove =                                                    (* prove t e, for each tag t of the kind, e : k = t *)
                let
                  fun go th [t] = prove t th
                    | go th (t :: more) =
                        let val (a,b) = dest_or (concl th) val gl = gl_of th
                        in orE th (prove t (hyp (a :: gl) a)) (go (hyp (b :: gl) b) more) end
                    | go _ [] = err "byTag"
                in go (if tagged then at (valOf fact) h else eqRefl (gl_of h) k) tags end
              (* the parts of the rule j are the parts ps:  th : body (the parts of j)  ==>  body ps *)
              fun toParts equal body th =
                #2 (List.foldl (fn ((r,q),(letters,th)) =>
                      let val letters = List.take (letters,r) @ [List.nth (ps,r)] @ List.drop (letters,r + 1)
                      in (letters,rw (at q th) (body letters) th) end) (List.take (ts,length ps),th) equal)
              fun walk (Pair (a,b)) e = let val two = equalParts e in walk a (andE1 two) @ walk b (andE2 two) end
                | walk (Part r) e = [(r,e)]
                | walk _ _ = []
              fun matches (tagEqual,equal) =                                       (* tagEqual : the tag of j = k *)
                let
                  fun finish body th = toParts equal (body k) (case tagEqual of SOME q => rw q (body k (List.take (ts,n))) th | NONE => th)
                  val eqD = at eqD h
                in
                  case rule of
                    Itself =>
                      (* the letter is x itself *)
                      let val isX = eqSym (#2 (hd equal))
                      in orI1 (#2 (dest_or goal)) (andI isX eqD) end
                  | Other => orI2 (#1 (dest_or goal)) (finish (fn k => fn ps => And (Neg (Eq (hd ps) x)) (Eq d (shapeWith st k ps)))
                               (andI (at (List.nth (facts,1)) h) eqD))
                  | Parts =>
                      let
                        val {domain,...} = st'
                        val m = n + length (trees domain)
                        val premises = List.drop (#premises (List.nth (substitutionRules (x,s),j)) ts,m)
                        val related = ListPair.map (fn (p,f) => at (carry S (fn m => #1 (known m)) p f) h) (premises,List.drop (facts,m))
                        val qs = List.drop (ts,n)
                        val th = finish (fn k => fn ps => imageFact (x,s) i st k (ps,qs) d) (joinAnd (eqD :: related))
                        fun close _ [] = th
                          | close given (q :: more) =
                              exI (existsFrom (fn qs => imageFact (x,s) i st k (ps,qs) d) given (List.drop (imageLetters st,length given))) q
                                (close (given @ [q]) more)
                      in close [] qs end
                end
            in
              case (tagIn st',tags) of
                (SOME t,_ :: _) =>
                  if List.exists (fn u => u = t) tags then
                    let val two = equalParts same
                    in matches (SOME (andE1 two),walk (case formOf st of Tagged rest => rest | _ => Empty) (andE2 two)) end
                  else byTag (fn u => fn q => refuted (numeralsDiffer t u (eqTrans (at (andE1 (equalParts same)) q) q)))
              | (NONE,_ :: _) =>
                  (case #shape st' of
                     Empty => refuted (emptyIsNoPair same)
                   | _ => byTag (fn u => fn q => refuted (valOf (tagIsNoTerm firstIsTerm u
                            (eqTrans (eqSym q) (eqSym (at (andE1 (equalParts same)) q)))))))
              | (_,[]) =>
                  if kindOf st' = kindOf st then matches (NONE,walk (byName st) same)
                  else refuted (valOf (clash (firstIsTerm,if isLongerList st then SOME (at (valOf fact) h) else NONE) (byName st',byName st) same))
            end)) end)
        val shape = shapeWith st k ps
        fun finish fact =
          let
            val gl = case fact of SOME f => gl_of f | NONE => []
            fun image other m =
              let val th = all m
              in shorter (x,s) i letters st k ps e other (use (case fact of SOME f => use th (at f m) | NONE => th) (eqRefl (gl_of m) shape)) end
            val member = In (pr (shape,e)) S
          in if letters <> OtherLetter then suppose gl member (fn m => image m m)
             else suppose gl (Neg (Eq (List.nth (ps,valOf (boundLetter (#domain st)))) x)) (fn other => suppose (gl_of other) member (image other)) end
      in underGiven [] finish end | _ => err "substitutionIn") end

  (* The lemmas: name, the formers of its codes (none: a list), and the case of the bound letter.
     [WHY] Formers of one shape share a lemma, as far as its statement keeps to the limit of 160 symbols. *)
  val substitutionLemmas =
    let
      fun lemma (name,formers,letters) =
        let
          val tags = map tagOf formers
          fun isRule (_,(st,_)) = case tagIn st of
              SOME t => List.exists (fn u => u = t) tags
            | NONE => null tags andalso isLongerList st = (name = "lem_substitution_in_longer_list")
          val rules = map #1 (List.filter isRule (indexed substitutionRulesOf))
          val kinds = different (map (fn i => kindOf (#1 (List.nth (substitutionRulesOf,i)))) rules)
          val _ = if length kinds = 1 then () else err (name ^ ": its formers have different shapes")
        in {rules = rules,letters = letters,tagged = length tags > 1,lemma = substitutionIn name (hd rules,tags,letters)} end
      val bindings = ["formula_substitution","formula_let","class_substitution","class_let"]
    in map lemma
      ([("lem_substitution_in_constant",["bot","top","and_empty","or_empty"],NoLetter),
        ("lem_substitution_in_negation",["neg"],NoLetter),
        ("lem_substitution_in_connective",["impl","and","or","iff"],NoLetter),
        ("lem_substitution_in_membership",["in"],NoLetter),
        ("lem_substitution_in_variable",["variable","formula_variable"],NoLetter),
        ("lem_substitution_in_symbol",["predicate","operator"],NoLetter),
        ("lem_substitution_in_formula_conditional",["formula_conditional"],NoLetter),
        ("lem_substitution_in_class_conditional",["class_conditional"],NoLetter),
        ("lem_substitution_in_empty_list",[],NoLetter),
        ("lem_substitution_in_longer_list",[],NoLetter),
        ("lem_substitution_in_binder_of_same_letter",["forall","exists","comprehension","set_epsilon","class_epsilon"],SameLetter),
        ("lem_substitution_in_binder_of_other_letter",["forall","exists","comprehension","set_epsilon","class_epsilon"],OtherLetter),
        ("lem_substitution_in_named_binder_of_same_letter",["formula_binder","class_binder"],SameLetter),
        ("lem_substitution_in_named_binder_of_other_letter",["formula_binder","class_binder"],OtherLetter),
        ("lem_substitution_in_binding_of_same_letter",bindings,SameLetter)]
       @ map (fn former => ("lem_substitution_in_" ^ former ^ "_of_other_letter",[former],OtherLetter)) bindings) end
  fun lemmaFor i letters =
    case List.find (fn {rules,letters = l,...} => l = letters andalso List.exists (fn j => j = i) rules) substitutionLemmas of
      SOME {tagged,lemma,...} => (tagged,lemma) | NONE => err "a rule of substitution without a lemma"

  val thm_substitution_pairs_unique = law2 "thm_substitution_pairs_unique" (vx,vs) (fn x => fn s =>
    let
      val S = substitutionPairs (x,s)
      fun P (c,d) = Fa ve (Impl (In (pr (c,EVar ve)) S) (Eq d (EVar ve)))
      val unique = forSubstitutionPairs (x,s) P (fn known => fn i => fn ts => fn facts => fn (eqC,eqD) =>
        let
          val (st as {domain,...},rule) = List.nth (substitutionRulesOf,i)
          val gl = gl_of eqC
          val (c,d) = pairParts (#result (List.nth (substitutionRules (x,s),i)) ts)
          val n = length domain
          val ps = case rule of Itself => [x] | _ => List.take (ts,n)      (* Itself: the letter of the variable is x *)
          val letterAt = boundLetter domain
          (* m : (c,e) in S  ==>  the conclusion of the lemma for e;  other : the bound letter <> x, for OtherLetter *)
          fun shapeOfImage letters ps e other m =
            let
              val (tagged,lemma) = lemmaFor i letters
              val tag = num (Option.getOpt (tagIn st,0))
              val parts = if letters = SameLetter then List.take (ps,valOf letterAt) @ List.drop (ps,valOf letterAt + 1) else ps
              val th = freshAll lemma ([x,s] @ (if tagged then [tag] else []) @ parts @ [e])
              fun isTag fm = case (SOME (dest_or fm) handle _ => NONE) of
                  SOME (a,b) => if a = Eq tag tag then orI1 b (eqRefl (gl_of m) tag) else orI2 a (isTag b)
                | NONE => eqRefl (gl_of m) tag
              val th = if tagged then use th (isTag (#1 (dest_impl (concl th)))) else if isLongerList st then use th (at (hd facts) m) else th
              val th = case other of SOME f => use th (at f m) | NONE => th
            in use th m end
          fun compare e m =
            let
              val goal = Eq d e
              fun with2 th left right = let val (a,b) = dest_or (concl th) val g = gl_of th
                in orE th (left (hyp (a :: g) a)) (right (hyp (b :: g) b)) end
              fun refute no yes = botE (negE no yes) goal
              fun premiseOf r = List.nth (facts,n + length (trees domain) + r)
              (* the letter of the bound variable is x (same), or not (other) *)
              fun byLetter r =
                let val at_ = valOf letterAt
                in with2 (at (premiseOf r) m)
                  (fn a =>
                    let
                      val ps' = List.take (ps,at_) @ [x] @ List.drop (ps,at_ + 1)
                      val m' = rw (andE1 a) (In (pr (fill ps' (byName st),e)) S) (at m a)
                    in imagesOf SameLetter ps' (SOME (andE1 a)) (andE2 a) [] (shapeOfImage SameLetter ps' e NONE m') end)
                  (fn b => imagesOf OtherLetter ps NONE (andE1 (andE2 b)) [] (shapeOfImage OtherLetter ps e (SOME (andE1 b)) (at m b))) end
            in case rule of
                Itself => with2 (shapeOfImage NoLetter ps e NONE m) (fn a => eqSym (andE2 a)) (fn b => refute (andE1 b) (eqRefl (gl_of b) x))
              | Other => with2 (shapeOfImage NoLetter ps e NONE m) (fn a => refute (at (List.nth (facts,1)) a) (andE1 a)) (fn b => eqSym (andE2 b))
              | Parts =>
                  case List.find (fn (_,(part,_)) => binds domain part) (indexed (trees domain)) of
                    SOME (r,_) => byLetter r
                  | NONE => imagesOf NoLetter ps NONE m [] (shapeOfImage NoLetter ps e NONE m) end
          (* the images us that the lemma names; under : what is known of the part under the bound variable *)
          and imagesOf letters ps' letterIsX under us fact =
            if length us < length (List.filter (fn b => b) (keeps letters st))
            then choose fact (fn u => fn h => imagesOf letters ps' letterIsX under (us @ [u]) h)
            else
            (* each part has one image, so the results are equal *)
            let
              val flags = keeps letters st
              val (image,given) = case splitAnd (1 + length us) fact of a :: rest => (a,rest) | _ => err "imagesOf"
              val us = allImages letters st ps' us
              fun unique m m' = use (allE (at (#2 (known (at m m'))) m') [#2 (pairParts (subject m'))]) m'
              (* the images of the parts are equal: from given for the parts that the lemma names *)
              fun equalities (_,[],_) = []
                | equalities (r,(part,_) :: parts,given) =
                    if not (List.nth (flags,r)) then at under fact :: equalities (r + 1,parts,given)
                    else unique (if binds domain part then under else List.nth (facts,n + length (trees domain) + r)) (at (hd given) fact)
                         :: equalities (r + 1,parts,tl given)
              fun value ps qs = fill (images domain (ps @ qs)) (byName st)
              val qs = List.drop (ts,n)
              val start = eqRefl (gl_of fact) d
              val start = case letterIsX of SOME same => rw (at same fact) (Eq d (value ps' qs)) start | NONE => start
              val moved = List.foldl (fn ((r,q),(qs,th)) =>
                  let val qs = List.take (qs,r) @ [List.nth (us,r)] @ List.drop (qs,r + 1) in (qs,rw q (Eq d (value ps' qs)) th) end)
                (qs,start) (indexed (equalities (0,trees domain,given)))
            in eqTrans (#2 moved) (eqSym image) end
          val (c',d') = (#1 (dest_eq (concl eqC)),#1 (dest_eq (concl eqD)))
        in generalize ve (fn e => suppose gl (In (pr (c',e)) S) (fn m =>
             let val m = rw (at eqC m) (In (pr (c,e)) S) m
             in rw (eqSym (at eqD m)) (Eq d' e) (compare e m) end)) end)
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
