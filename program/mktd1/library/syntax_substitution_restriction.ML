(* The rules of SubstitutionPairs(x,s) in a part R /\ V of a class R, for the lemmas of syntax_substitution_lemmas.ML.

   lem_KIND_compatible_in_part     a rule of this kind with the tag k holds in the class R n V, if it holds in R and V contains
                                   each pair <<k,a>,d> of R.
   restrictedClosed                SubstitutionPairs(x,s) n V is closed under all rules, from these lemmas for the tags that V
                                   does not depend on, and from a proof for each other rule.
   [WHY] A lemma on the codes with one tag is an induction over about 30 rules, and only the rules with this tag matter.
   With one lemma for each kind of rule, each of the others takes three steps. *)
use "mktd1/library/syntax_substitution_shapes.ML";
structure SyntaxSubstitutionRestrictionKit =
struct
local
  open GlobVar ThmWithPrf SeqKit DunaevPairRules CardinalKit SyntaxCodeKit ClosureKit LeastClassKit SyntaxRelationKit
       SyntaxRelationClosureKit SyntaxSubstitutionShapeKit
  val (vk,vR,vs,vS,vV,vW,va,vd) = (vari "k",vari "R",vari "s",vari "S",vari "V",vari "W",vari "a",vari "d")
  fun meet A B = EInject (CHBinInter (A,B))
  fun subject m = #1 (dest_in (concl m))
  fun unfolding f = case f of
      EInject (HP (TpIn (t,EInject h))) => Option.map (fn (A,B) => elem def_bininter_cert [A,B] t) (destCHBinInter h)
    | _ => unfoldRelated f
  (* th : f with R n V in some memberships  ==>  goal : f with R there *)
  fun weaken goal th =
    if concl th = goal then th
    else case (concl th,goal) of
        (EInject (HP (TpConj [_,_])),EInject (HP (TpConj [a,b]))) => andI (weaken a (andE1 th)) (weaken b (andE2 th))
      | (EInject (HP (TpDisj [f,g])),EInject (HP (TpDisj [a,b]))) =>
          let val gl = gl_of th
          in orE th (orI1 b (weaken a (hyp (f :: gl) f))) (orI2 a (weaken b (hyp (g :: gl) g))) end
      | (EInject (HP (TpIn (_,A))),EInject (HP (TpIn (_,B)))) => andE1 (andE2 (fwd (valOf (unfolding (concl th))) th))
      | (f,_) => bwd (valOf (unfoldRelated goal)) (weaken (rhsOf (valOf (unfoldRelated goal))) (fwd (valOf (unfoldRelated f)) th))
  (* V contains the pairs of R with the tag k *)
  fun covers k R V =
    let val z = pr (pr (k,EVar va),EVar vd) in Fa va (Fa vd (Impl (In z R) (In z V))) end
  (* m : z in R  ==>  z in R n V *)
  fun intoPart V covered m =
    let val (c,d) = pairParts (subject m) val R = #2 (dest_in (concl m))
        val inV = use (at (allE covered [#2 (pairParts c),d]) m) m
    in bwd (elem def_bininter_cert [R,V] (subject m)) (andI (in_set m) (andI m inV)) end
  (* The lemma of a kind: the predicate at its parameters, of which the first is the tag and the last is the class. *)
  fun inPart name (p : predicate) params rules =
    law name (params @ [vR,vV]) (fn ts =>
      let
        val n = length params
        val (args,R,V) = (List.take (ts,n),List.nth (ts,n),List.nth (ts,n + 1))
        val (whole,part) = (unf (#cert p) (args @ [R]),unf (#cert p) (args @ [meet R V]))
      in suppose [] (#at p (args @ [R])) (fn h => suppose (gl_of h) (covers (hd args) R V) (fn covered =>
        let
          fun result goal m =
            if concl m = goal then m
            else case unfoldRelated goal of
                SOME iff => bwd iff (result (rhsOf iff) (fwd (valOf (unfoldRelated (concl m))) m))
              | NONE => intoPart V covered m
          fun rule (goal,th) =
            let
              val vs = lettersOf goal
              val th = allE th (map EVar vs)
              val inner = #2 (List.foldl (fn (_,(_,f)) => dest_fora f) (hd (vs @ [vk]),goal) vs)
              val body = case (SOME (dest_impl inner) handle _ => NONE) of
                  SOME (premise,goal) => suppose (gl_of th) premise (fn q =>
                    result goal (use (at th q) (weaken (#1 (dest_impl (concl th))) q)))
                | NONE => result inner th
            in List.foldr (fn (v,t) => allI v t) body vs end
          val facts = splitAnd rules (fwd whole (at h covered))
        in bwd part (joinAnd (map rule (ListPair.zip (splitFormula rules (rhsOf part),facts)))) end)) end)
in
  val kindLemmas =
    map (fn (name,symbol,p,params,rules) => (symbol,inPart ("lem_" ^ name ^ "_compatible_in_part") p params rules))
      [("nullary","NullaryCompatible",nullaryCompatible,[vk],1),
       ("unary","UnaryCompatible",unaryCompatible,[vk,vA],1),
       ("binary","BinaryCompatible",binaryCompatible,[vk,vA,vB],1),
       ("ternary","TernaryCompatible",ternaryCompatible,[vk,vA,vB,vC],1),
       ("symbol","SymbolCompatible",symbolCompatible,[vk],1),
       ("binder","BinderCompatible",binderCompatible,[vk,vx,vs],1),
       ("named_binder","NamedBinderCompatible",namedBinderCompatible,[vk,vx,vs],1),
       ("binding","BindingCompatible",bindingCompatible,[vk,vx,vs,vW,vS],1),
       ("variable_substitution","VariableSubstitution",variableSubstitution,[vk,vx,vs,vS],2)]
  (* SubstitutionClosed(x,s,S n V) for S = SubstitutionPairs(x,s):  covered k : V contains the pairs of S with the tag k, or NONE;
     prove i is the rule number i for S n V, asked where covered gives NONE and for lists. *)
  fun restrictedClosed (x,s) V covered prove =
    let
      val S = substitutionPairs (x,s)
      val W = meet S V
      fun lemmaOf (EInject (HP (TpSymbol (symbol,_,_)))) = Option.map #2 (List.find (fn (name,_) => name = symbol) kindLemmas)
        | lemmaOf _ = NONE
      fun ruleIn (Rule (_,i)) = i | ruleIn (Named (_,_,i)) = i | ruleIn (Group (_,_,cs)) = ruleIn (hd cs)
      fun go (clause,th) =
        let
          val goal = clauseFormula clause
          fun byLemma () = case lemmaOf goal of
              NONE => NONE
            | SOME lemma => (case covered (valOf (tagIn (#1 (List.nth (substitutionRulesOf,ruleIn clause))))) of
                NONE => NONE
              | SOME c =>
                  let val args = case clause of Named (_,args,_) => args | Group (_,args,_) => args | _ => []
                  in SOME (use (use (allE lemma (List.take (args,length args - 1) @ [S,V])) th) c) end)
        in case byLemma () of
             SOME done => done
           | NONE =>
               case clause of
                 Rule (_,i) => convert unfoldRelated goal (prove i)
               | Named (p,args,i) => let val iff = unf (#cert p) args in bwd iff (convert unfoldRelated (rhsOf iff) (prove i)) end
               | Group (p,args,clauses) =>
                   let val n = length clauses
                       val ths = splitAnd n (fwd (unf (#cert p) (List.take (args,length args - 1) @ [S])) th)
                   in bwd (unf (#cert p) args) (joinAnd (map go (ListPair.zip (clauses,ths)))) end end
    in go (Group (substitutionClosedDef,[x,s,W],substitutionClauses [x,s,W]),allE thm_substitution_pairs_closed [x,s]) end
  (* P(c,d) for every pair in S = SubstitutionPairs(x,s), where P says something of the codes of one shape only: covered k is
     "V contains the pairs of S with the tag k", V = the pairs with P, or NONE for a tag that P speaks of.  For the other rules
     prove i ts facts is P at the pair of the rule i, from its premises, given by two equations as in forSubstitutionPairs. *)
  fun forPairsOfShape (x,s) P coveredBy prove =
    let
      val (v,c,d) = (DefGen.fresh_var (),DefGen.fresh_var (),DefGen.fresh_var ())
      val S = substitutionPairs (x,s)
      fun body t = Fa c (Fa d (Impl (Eq t (pr (EVar c,EVar d))) (P (EVar c,EVar d))))
      val V = CKappa (ClassBound v (body (EVar v)))
      (* set : z is a set,  prove c d e : P(c,d) for e : z = (c,d)  ==>  z in V *)
      fun inV set z prove =
        bwd (kappa_iff V z) (andI set (allI c (allI d (suppose (gl_of set) (Eq z (pr (EVar c,EVar d))) (prove (EVar c,EVar d))))))
      val W = meet S V
      fun fromW m = andE1 (andE2 (fwd (elem def_bininter_cert [S,V] (subject m)) m))
      val rules = substitutionRules (x,s)
      val closed = restrictedClosed (x,s) V (coveredBy (S,V,inV)) (ruleI letterNames rules [] W (fn i => fn ts => fn facts =>
        let
          val facts = ListPair.map (fn (p,f) => carry S fromW p f) (#premises (List.nth (rules,i)) ts,facts)
          val m = apply (substitutionClosure (x,s)) (allE thm_substitution_pairs_closed [x,s]) S i ts facts
          val z = subject m
          val v = inV (in_set m) z (fn _ => fn e =>
            let val same = equalParts e in prove i ts (map (fn f => at f e) facts) (eqSym (andE1 same),eqSym (andE2 same)) end)
        in bwd (elem def_bininter_cert [S,V] z) (andI (in_set m) (andI m v)) end))
      val sub = use (allE thm_substitution_pairs_induction [x,s,W]) closed
    in fn m => use (allE (andE2 (fwd (kappa_iff V (subject m)) (andE2 (andE2 (fwd (elem def_bininter_cert [S,V] (subject m)) (into sub m))))))
                 [#1 (pairParts (subject m)),#2 (pairParts (subject m))]) (eqRefl (gl_of m) (subject m)) end
end
end;
