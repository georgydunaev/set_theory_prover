(* The premises DerivesNotFreeSteps(D) and DerivesSubstitutionSteps(D) speak about theorems of T: see syntax_premise_proofs.ML. *)
use "mktd1/library/syntax_premise_proofs.ML";
local
  open GlobVar ThmWithPrf SeqKit DunaevPairRules CardinalKit SyntaxCodeKit LeastClassKit SyntaxRelationKit SyntaxRelationClosureKit SyntaxEncodingKit
       SyntaxSortKit SyntaxStepKit SyntaxImageKit SyntaxInstanceKit SyntaxMemberKit SyntaxStepShapeKit SyntaxRelationCodeKit SyntaxPremiseKit
  fun classes st = map (sortClass leastClasses) (treeSorts st)
  fun tagWritten st (w : (Class.Expression,Truth.Expression) writing) = Option.map (#tag w) (tagIn st)
  fun terms (w : (Class.Expression,Truth.Expression) writing) which parts =
    ListPair.map (fn (VarPart,(l,_)) => #var w (if which = Own then "x" else l) | (_,(l,_)) => #var w l) (parts,partLetters parts)
  fun notFreeTheorem which (i,st as {domain,...} : step) =
    let val parts = partsOf st
    in theorem (notFreeLetters which parts)
         (fn w => notFreeRule w which (tagWritten st w) parts (classes st) (#var w "x",terms w which parts))
         (fn value => fn facts =>
           let
             val x = value "x" and ts = terms (writing value) which parts
             (* the facts in the order of the rule: the sorts of the parts, then the premises about the trees *)
             fun go (_,[],rest,sorts,others) = List.rev sorts @ List.rev others @ rest
               | go (j,kind :: kinds,f :: rest,sorts,others) =
                   if kind <> TreePart then go (j + 1,kinds,rest,f :: sorts,others)
                   else if which = Own andalso binds parts j then
                     go (j + 1,kinds,rest,f :: sorts,orI1 (In (List.nth (ts,j)) (notFreeCodes x)) (eqRefl (gl_of f) x) :: others)
                   else
                     let val m = hd rest
                         val m = if binds parts j then orI2 (Eq (List.nth (ts,valOf (boundLetter domain))) x) m else m
                     in go (j + 1,kinds,tl rest,f :: sorts,m :: others) end
               | go _ = err "notFreeTheorem"
           in apply (notFreeClosure x) (allE thm_not_free_codes_closed [x]) (notFreeCodes x) i ts (go (0,parts,facts,[],[])) end) end
  val substitutionPlaces = List.concat (map (fn (i,st) => if SyntaxRelationKit.isVariable st then [(i,0),(i,1)] else [(i,2)]) (indexed syntaxSteps))
  fun placeOf key = #1 (valOf (List.find (fn (_,k) => k = key) (indexed substitutionPlaces)))
  fun bySubstitution (x,s) place ts facts =
    apply (substitutionClosure (x,s)) (allE thm_substitution_pairs_closed [x,s]) (substitutionPairs (x,s)) place ts facts
  fun openScope f = case concl f of
      EInject (HP (TpSymbol (_,_,vals))) => fwd (unf (#cert scopeSubstitution) (map (fn EInject (HLO (VClass t)) => t | _ => err "openScope") vals)) f
    | _ => err "openScope"
  fun substitutionTheorem (i,st : step) =
    let val parts = partsOf st val ls = partLetters parts
        val variable = SyntaxRelationKit.isVariable st
    in theorem (substitutionLetters parts)
         (fn w => substitutionRule w (tagWritten st w) parts (classes st) (#var w "x",#var w "s",map (#var w o #1) ls,map (#var w o #2) ls))
         (fn value => fn facts =>
           let
             val ts = map (value o #1) ls
             val us = List.mapPartial (fn (TreePart,(_,l)) => SOME (value l) | _ => NONE) (ListPair.zip (parts,ls))
             (* sorts of the parts, sorts of the images, the premises about the trees; for a binder all come from ScopeSubstitution *)
             fun go (_,[],_,a,b,c) = List.rev a @ List.rev b @ List.rev c
               | go (j,NamePart :: ks,f :: rest,a,b,c) = go (j + 1,ks,rest,f :: a,b,c)
               | go (j,VarPart :: ks,facts,a,b,c) = go (j + 1,ks,facts,hd (ClosureKit.splitAnd 4 (openScope (List.last facts))) :: a,b,c)
               | go (j,TreePart :: ks,facts,a,b,c) =
                   (if binds parts j then
                      case ClosureKit.splitAnd 4 (openScope (hd facts)) of
                        [_,p,q,either] => go (j + 1,ks,tl facts,p :: a,q :: b,either :: c)
                      | _ => err "substitutionTheorem"
                    else case facts of
                        p :: q :: m :: rest => go (j + 1,ks,rest,p :: a,q :: b,m :: c)
                      | _ => err "substitutionTheorem")
               | go _ = err "substitutionTheorem"
           in if variable then bySubstitution (value "x",value "s") (placeOf (i,1)) ts facts
              else bySubstitution (value "x",value "s") (placeOf (i,2)) (ts @ us) (go (0,parts,facts,[],[],[])) end) end
  fun ownVariableTheorem (i,st : step) =
    theorem ["x","s"] (fn w => ownVariableRule w (valOf (tagWritten st w)) (sortClass leastClasses (#result st)) (#var w "x",#var w "s"))
      (fn value => fn facts => bySubstitution (value "x",value "s") (placeOf (i,0)) [] facts)
  fun scopeTheorem which = theorem (scopeLetters which)
    (fn w => let val v = #var w in scopeRule w which (v "x",v "s",v "y",v "a",v "p",v "q") end)
    (fn value => fn facts =>
      let
        val [x,s,y,N,p,q] = map value ["x","s","y","a","p","q"]
        val r = substitutionPairs (x,s)
        fun scope (y,q) parts = bwd (unf (#cert scopeSubstitution) [x,s,y,N,p,q,r]) (ClosureKit.joinAnd parts)
        fun right (y,q) = And (Neg (Eq y x)) (And (In (pr (p,q)) r) (Or (In p (notFreeCodes x)) (In s (notFreeCodes y))))
      in case (which,facts) of
           (Bound,[xIn,pIn]) =>
             scope (x,p) [xIn,pIn,pIn,orI1 (right (x,p)) (andI (eqRefl (gl_of xIn) x) (eqRefl (gl_of xIn) p))]
         | (_,[yIn,pIn,qIn,related,different,free]) =>
             let val reason = if which = NotFreeInPart then orI1 (In s (notFreeCodes y)) free else orI2 (In p (notFreeCodes x)) free
             in scope (y,q) [yIn,pIn,qIn,orI2 (And (Eq y x) (Eq q p)) (ClosureKit.joinAnd [different,related,reason])] end
         | _ => err "scopeTheorem" end)
  val steps = indexed syntaxSteps
in
  val _ = List.app (fn (i,st) => check (notFreeStep Other st) (notFreeTheorem Other (i,st))) steps
  val _ = List.app (fn (i,st) => check (notFreeStep Own st) (notFreeTheorem Own (i,st))) (List.filter (hasBinder o #2) steps)
  val _ = List.app (fn (i,st) => check (substitutionStep st) (substitutionTheorem (i,st))) steps
  val _ = List.app (fn (i,st) => check (ownVariableStep st) (ownVariableTheorem (i,st))) ownVariables
  val _ = List.app (fn which => check (scopeStep which) (scopeTheorem which)) scopeCases
end;
