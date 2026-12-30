(* What a substitution makes of a code, one lemma for each kind of its shape, GitHub #7 (plan 10, step 5).

   lem_substitution_in_KIND        what a substitution makes of a code of this kind: if (c,e) is in it and c has the shape of the
                                   kind, with one of its tags, then e has the same shape, made from images of the parts.
   lem_substitution_in_KIND_of_same_letter, _of_other_letter
                                   the two cases of a kind with a bound variable: its letter is x, and what it binds stays;
                                   or it is another letter, and what it binds has an image.
   [WHY] A lemma for each kind of shape, and not one lemma with a case for each rule: that statement had 2778 symbols.
   The lemmas do not name the sorts of the parts: two rules for one shape (the value of a let is a term or a formula)
   are then one, and no theorem is needed that a term is not a formula. *)
use "mktd1/library/syntax_substitution_restriction.ML";
structure SyntaxSubstitutionLemmaKit =
struct
local
  open GlobVar ThmWithPrf SeqKit DunaevPairRules CardinalKit SyntaxCodeKit LeastClassKit SyntaxRelationKit SyntaxRelationClosureKit SyntaxSubstitutionShapeKit
       SyntaxSubstitutionRestrictionKit
  val (vs,vt,va,vb,ve,vk) = (vari "s",vari "t",vari "a",vari "b",vari "e",vari "k")
  fun subject m = #1 (dest_in (concl m))
  (* The lemma of the kind of the rule i with these tags (one tag: the lemma names it; more: a variable k).  The rule j of a pair
     (c,d) gives c the tag of j: if that is no tag of the lemma, c cannot have its shape (otherTags); if it is, the parts are equal. *)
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
        val isTagged = not (null tags)
        (* what is known of the shape: the tag, or that the first part of a list is a term *)
        val given = if tagged then [anyTag k tags] else if isLongerList st then [In (hd ps) termCodes] else []
        fun underGiven gl prove = case given of [] => prove NONE | f :: _ => suppose gl f (prove o SOME)
        fun P (c,d) = List.foldr (fn (f,g) => Impl f g) (Impl (Eq c (shapeWith st k ps)) (conclusion (x,s) i st k ps d)) given
        (* the pairs with another tag do not have the shape:  j is another tag  ==>  P holds for the pairs of S with the tag j.
           Proved once for all j, and used at each other tag. *)
        fun otherTags (S,V,inV) =
          let
            val (vj,va,vd) = (vari "j",vari "a",vari "d")
            val (j,a,d) = (EVar vj,EVar va,EVar vd)
            val z = pr (pr (j,a),d)
            (* what is known of j: it is none of the tags; or, for a list with a first term, it is no pair, by its member 0 *)
            val conditions = if isTagged then map (fn t => Neg (Eq j (num t))) tags
                             else if isLongerList st then [Or (Eq j (num 0)) (In (num 0) j)] else []
            fun assuming gl [] prove = prove gl []
              | assuming gl (f :: fs) prove = suppose gl f (fn h => assuming (gl_of h) fs (fn gl => fn hs => prove gl (h :: hs)))
            (* same : (j,a) = the shape  ==>  Bot *)
            fun refute conditions fact same =
              if null conditions then emptyIsNoPair (eqSym same)
              else
                let
                  val e = andE1 (equalParts same)                                      (* e : j = the first part of the shape *)
                  fun byCases th (no :: more) =
                        if null more then negE (at no th) th
                        else let val (a,b) = dest_or (concl th) val gl = gl_of th
                             in orE th (byCases (hyp (a :: gl) a) [no]) (byCases (hyp (b :: gl) b) more) end
                    | byCases _ [] = err "refute"
                in if isTagged then byCases (case fact of SOME g => rw (eqSym e) (anyTag j tags) (at g same) | NONE => e) conditions
                   else choose (use (at (allE lem_term_code_is_pair [hd ps]) same) (at (valOf fact) same)) (fn _ => fn ex => choose ex (fn _ => fn p =>
                     let val pair = eqTrans (at e p) p                                  (* pair : j = (a,b) *)
                         val either = at (hd conditions) p
                         val (f,g) = dest_or (concl either) val gl = gl_of p
                         val zero = hyp (f :: gl) f val member = hyp (g :: gl) g
                     in orE either (emptyIsNoPair (eqTrans (at (eqSym emptyIsZero) zero) (eqTrans (eqSym zero) (at pair zero))))
                                   (negE (citeLaw lem_containing_empty_is_no_pair (j :: (fn (a,b) => [a,b]) (pairParts (#2 (dest_eq (concl pair)))))
                                            [rw (at emptyIsZero member) (In emp j) member]) (at pair member)) end)) end
            val all = allI vj (assuming [] conditions (fn gl => fn conditions =>
              allI va (allI vd (suppose gl (In z S) (fn m => inV (in_set m) z (fn cd => fn e => underGiven (gl_of e) (fn fact =>
                suppose (case fact of SOME f => gl_of f | NONE => gl_of e) (Eq (#1 cd) (shapeWith st k ps)) (fn h =>
                  botE (refute conditions fact (eqTrans (at (andE1 (equalParts e)) h) h)) (conclusion (x,s) i st k ps (#2 cd))))))))))
            fun known t =
              if isTagged then map (tagsDiffer t) tags
              else if isLongerList st then
                let val (zero,member) = (Eq (num t) (num 0),In (num 0) (num t))
                in [if t = 0 then orI1 member (eqRefl [] (num 0)) else orI2 zero (memberOfNumeral 0 t)] end
              else []
          in fn t => if List.exists (fn u => u = t) tags then NONE
                     else SOME (List.foldl (fn (h,th) => use th h) (allE all [num t]) (known t)) end
        val all = forPairsOfShape (x,s) P otherTags (fn j => fn ts => fn facts => fn (eqC,eqD) =>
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
                        val related = map (fn f => at f h) (List.drop (facts,m))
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
                (SOME _,_ :: _) =>                                                     (* one of the tags: otherTags has the others *)
                  let val two = equalParts same
                  in matches (SOME (andE1 two),walk (case formOf st of Tagged rest => rest | _ => Empty) (andE2 two)) end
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
in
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
end
end;
