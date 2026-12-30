(* A substitution in a code has at most one result, GitHub #7 (plan 10, step 5).

   thm_substitution_pairs_unique   SubstitutionPairs(x,s) is single-valued: from (c,d) and (c,e) in it follows d = e.

   By induction on (c,d): the lemma of the kind of c (syntax_substitution_lemmas.ML) gives the shape of e, and the parts have one image each. *)
use "mktd1/library/syntax_substitution_lemmas.ML";
local
  open GlobVar ThmWithPrf SeqKit DunaevPairRules CardinalKit SyntaxCodeKit LeastClassKit SyntaxRelationKit SyntaxRelationClosureKit SyntaxSubstitutionShapeKit SyntaxSubstitutionLemmaKit
  val (vs,vt,va,vb,ve,vk) = (vari "s",vari "t",vari "a",vari "b",vari "e",vari "k")
  fun subject m = #1 (dest_in (concl m))
in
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
              val th = allE lemma ([x,s] @ (if tagged then [tag] else []) @ parts @ [e])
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
      val rule = unf (PedestalDefinitions.lookup_cert "def_single_valued") [S]
      val names = ClosureKit.lettersOf (rhsOf rule)
      val (c,d,e) = case map EVar names of [c,d,e] => (c,d,e) | _ => err "isSingleValued"
    in bwd rule (List.foldr (fn (v,t) => allI v t)
         (suppose [] (And (In (pr (c,d)) S) (In (pr (c,e)) S)) (fn h => use (allE (unique (andE1 h)) [e]) (andE2 h))) names) end)
end;

(* [WHY] As in syntax_codes.ML: the diagonal lemma is about formulas that T proves, so this fact must hold in T. *)
val _ = ThmWithPrf.InT thm_substitution_pairs_unique;
