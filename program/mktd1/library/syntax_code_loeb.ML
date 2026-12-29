(* Löb's theorem and the second incompleteness theorem for Provable, GitHub #8 (plan 10, step 6).

   DerivesClosureCode(t)            the code of the formula with this symbol, for the code t of its argument,
   DetachmentInsideStepCode         the code of the closed formula "from p --> q and p, both provable from a, q is provable from a",
   ProvableCodeTerm(n,m,v,q)        the code of the code term of the formula "p is provable from the members of l", for the codes v and q of the code terms
                                    of l and p,
   ProvableName, ContextMembersName   the codes of the two names,
   ReflectionStepCode(n,m)          the code of the closed formula D3: what is provable from the list l is provably provable from it, if DerivesClosure
                                    holds for l; here n and m are the code terms of the names Provable and ContextMembers,
   DerivesLoebSteps(l,k)            these formulas, those of D3 and of the diagonal lemma, and DerivesClosure for the list with the code term k, are provable from l.
   thm_loeb            if "p is provable, so p" is provable from l, then p is provable from l,
   thm_second_incompleteness   if the consistency of l is provable from l, then l is inconsistent.
   [WHY] These are theorems of T about codes: T proves Löb's theorem for each list l that satisfies the premises, and no axiom about Holds is used.
   [WHY] The formula p has neither x nor y free: x is the letter of the diagonal lemma here, and y the one inside it. A formula with these letters
   has to be renamed first; for closed formulas, where the theorem is used, this is no restriction. *)
use "mktd1/library/syntax_code_provability.ML";
use "mktd1/library/syntax_code_diagonal.ML";
structure SyntaxLoebKit =
struct
local
  open GlobVar ThmWithPrf SeqKit DunaevPairRules CardinalKit SyntaxCodeKit SyntaxRelationKit SyntaxDerivationKit SyntaxRuleKit SyntaxQuantifierKit
       SyntaxAxiomKit SyntaxNameKit SyntaxSchemaKit SyntaxCodeTermKit SyntaxProvabilityKit SyntaxImageKit SyntaxSortKit SyntaxMemberKit SyntaxStepShapeKit
       SyntaxRelationCodeKit SyntaxContextCodeKit SyntaxProvabilityCodeKit SyntaxDiagonalKit
  val registered = ref ([] : (string * PedestalDefinitions.def_cert) list)
  fun define symbol vs body =
    let val cert = PedestalDefinitions.new_class_definition {
          name = "def" ^ snake symbol, params = vs, extra_bound = [], lhs = codeSymbol symbol, rhs = fn ts => fn _ => body ts }
    in registered := (symbol,cert) :: !registered; cert end
  val (vl,vk,vn,vm) = (vari "l",vari "k",vari "n",vari "m")
in
  fun derivesClosureCode t = codeSymbol "DerivesClosureCode" [t]
  val derivesClosureCodeDef = define "DerivesClosureCode" [vari "t"] (predicateApplied (derivesClosure emp))

  (* ---- the closed formulas, for codes and for the formulas themselves (as SyntaxStepShapeKit) ---- *)
  type ('c,'f) loebWriting = {derivation : ('c,'f) derivationWriting, codeTerms : 'c, members : 'c -> 'c, closure : 'c -> 'f,
                               provableTerm : ('c * 'c * 'c * 'c -> 'c) option}     (* NONE: written with pairs *)
  val codesOfLoeb : (Class.Expression,Class.Expression) loebWriting =
    {derivation = codesOfDerivations, codeTerms = codeTermClass, members = membersCode, closure = derivesClosureCode,
     provableTerm = SOME (fn (n,m,v,q) => codeSymbol "ProvableCodeTerm" [n,m,v,q])}
  val termsOfLoeb : (Class.Expression,Class.Expression) loebWriting =
    {derivation = termsOfDerivations, codeTerms = codeTermClass, members = membersCode, closure = derivesClosureCode,
     provableTerm = NONE}
  val insideLetters = ["a","p","q"]
  fun insideRule (w : ('c,'f) writing) (k : ('c,'f) loebWriting) ts = case ts of
      [a,p,q] =>
        let val d = #derivation k fun formula c = One (#member w (c,#formulas (#contexts d))) fun given c = #provable d (a,c)
        in {premises = [formula p,formula q],result = #implies w (given (#code d ("ImplicationCode",[p,q])),#implies w (given p,given q))} end
    | _ => err "insideRule"
  val reflectionLetters = ["u","v","p","q"]
  (* the term <predicate,<n,<<operator,<m,<c,{}>>>,<t,{}>>>>, the code of the formula Provable(ContextMembers(l),p) when n and m are the names
     and c and t are the codes of l and p, as terms *)
  fun provablePairs (w : ('c,'f) writing) (n,m,c,t) =
    let val pair = #pair w
    in pair (#tag w (tagOf "predicate"),pair (n,pair (pair (#tag w (tagOf "operator"),pair (m,pair (c,#empty w))),pair (t,#empty w)))) end
  (* [WHY] A symbol of its own: written out, ReflectionStepCode has more than 160 symbols. *)
  val provableTermDef = define "ProvableCodeTerm" [vn,vm,vari "v",vari "q"]
    (fn [n,m,v,q] => provablePairs codes (n,m,v,q) | _ => err "ProvableCodeTerm")
  (* n and m are the names Provable and ContextMembers *)
  fun reflectionRule (w : ('c,'f) writing) (k : ('c,'f) loebWriting) (n,m) ts = case ts of
      [l,c,p,t] =>
        let
          val D = #members k l
          fun isTerm cd = One (#member w (#pair w cd,#codeTerms k))
          fun given q = #provable (#derivation k) (D,q)
          val code = Option.getOpt (#provableTerm k,provablePairs w) (n,m,c,t)
        in {premises = [isTerm (l,c),isTerm (p,t),One (#closure k D)],result = #implies w (given p,given code)} end
    | _ => err "reflectionRule"
  val insideStepCode = codeSymbol "DetachmentInsideStepCode" []
  val insideStepDef = define "DetachmentInsideStepCode" []
    (fn _ => closed codes insideLetters (insideRule codes codesOfLoeb (map letterCode insideLetters)))
  fun reflectionStepCode (n,m) = codeSymbol "ReflectionStepCode" [n,m]
  val reflectionStepDef = define "ReflectionStepCode" [vn,vm]
    (fn [n,m] => closed codes reflectionLetters (reflectionRule codes codesOfLoeb (n,m) (map letterCode reflectionLetters)) | _ => err "ReflectionStepCode")
  val () = defineCodes (!registered)
  val () = uniform [("DerivesClosureCode",([SyntaxCodeKit.Term],SyntaxCodeKit.Formula))]

  (* ---- the premise ---- *)
  val provableName = nameTerm "Provable" and membersName = nameTerm "ContextMembers"
  fun nameSymbol symbol t = (codeSymbol symbol [],PedestalDefinitions.new_class_definition {
    name = "def" ^ snake symbol, params = [], extra_bound = [], lhs = fn _ => codeSymbol symbol [], rhs = fn _ => fn _ => t})
  val (provableSymbol,provableNameDef) = nameSymbol "ProvableName" provableName
  val (membersSymbol,membersNameDef) = nameSymbol "ContextMembersName" membersName
  fun derivesLoebSteps (l,k) = EInject (HP (TpSymbol ("DerivesLoebSteps",false,[lo l,lo k])))
  val loebStepsDef = PedestalDefinitions.new_pred_definition {
    name = "def_derives_loeb_steps", params = [vl,vk], extra_bound = [vn,vm],
    lhs = fn [l,k] => derivesLoebSteps (l,k) | _ => err "DerivesLoebSteps arity",
    rhs = fn [l,k] => (fn [n,m] =>
        let val D = contextMembers l
        in conjAll [derivesClosure D,derivesDiagonalSteps D,provable (D,insideStepCode),
             Fa n (Fa m (Impl (And (In (pr (provableSymbol,EVar n)) codeTermPairs) (In (pr (membersSymbol,EVar m)) codeTermPairs))
                          (provable (D,reflectionStepCode (EVar n,EVar m))))),
             provable (D,derivesClosureCode (membersCode k))] end
      | _ => err "DerivesLoebSteps binders") | _ => err "DerivesLoebSteps arguments" }

  (* |- t = t', where the codes of the formula Provable and of the class term ContextMembers are written with pairs; names n is |- n = n', or NONE *)
  fun withoutProvableCode names = writtenBy (fn c => case (names c,c) of
      (SOME eq,_) => SOME eq
    | (NONE,EInject (HC (CpSymbol (symbol,_,vals)))) =>
        Option.map (fn cert => unf cert (map (fn EInject (HLO (VClass t)) => t | _ => err "a code") vals))
          (if symbol = "ProvableCode" then SOME provableCodeDef else if symbol = "ContextMembersCode" then SOME membersCodeDef else NONE)
    | _ => NONE)
end
end;
val def_derives_closure_code_cert = SyntaxLoebKit.derivesClosureCodeDef;
val def_detachment_inside_step_code_cert = SyntaxLoebKit.insideStepDef;
val def_provable_code_term_cert = SyntaxLoebKit.provableTermDef;
val def_provable_name_cert = SyntaxLoebKit.provableNameDef;
val def_context_members_name_cert = SyntaxLoebKit.membersNameDef;
val def_reflection_step_code_cert = SyntaxLoebKit.reflectionStepDef;
val def_derives_loeb_steps_cert = SyntaxLoebKit.loebStepsDef;

(* ---- the two closed formulas are proved in T, and their codes are the codes in the premise ---- *)
local
  open GlobVar ThmWithPrf SeqKit DunaevPairRules CardinalKit SyntaxCodeKit LeastClassKit SyntaxRelationKit SyntaxDerivationKit SyntaxNameKit SyntaxSchemaKit
       SyntaxCodeTermKit SyntaxProvabilityKit SyntaxImageKit SyntaxSortKit SyntaxMemberKit SyntaxStepShapeKit SyntaxRelationCodeKit SyntaxPremiseKit
       SyntaxContextCodeKit SyntaxAxiomKit SyntaxRuleKit SyntaxQuantifierKit SyntaxProvabilityCodeKit SyntaxDiagonalKit SyntaxDiagonalProofKit SyntaxLoebKit
  fun pairsOf t = #2 (dest_eq (concl (withPairs t)))
  val formulas : (Class.Expression,Truth.Expression) loebWriting =
    {derivation = {contexts = formulasOfContexts, terms = termCodes, code = fn (symbol,ts) => pairsOf (codeSymbol symbol ts),
                   axiom = axiomSymbol "LogicalAxiom", sequents = derivableSequents, provable = provable, termInstance = termInstance,
                   freshInstance = freshInstance},
     codeTerms = codeTermPairs, members = contextMembers, closure = derivesClosure,
     provableTerm = NONE}
  fun nameIn t = pairParts (#1 (dest_in t))
in
  val _ = check insideStepCode (theorem insideLetters (fn w => insideRule w formulas (map (#var w) insideLetters))
    (fn value => fn facts => case (map value insideLetters,facts) of
        ([a,p,q],[pF,qF]) =>
          suppose (gl_of pF) (provable (a,pairsOf (implicationCode (p,q)))) (fn h => suppose (gl_of h) (provable (a,p)) (fn h' =>
            let val gl = gl_of h' val same = lift gl (eqSym (withPairs (implicationCode (p,q))))
            in use (allE thm_provable_detachment [a,p,q])
                 (ClosureKit.joinAnd [lift gl pF,lift gl qF,rw same (provable (a,implicationCode (p,q))) (lift gl h),h']) end))
      | _ => err "detachment inside"))
  val _ =
    let
      val ((eqN,termN),(eqM,termM)) = (nameWritten provableName,nameWritten membersName)
      val ((n,tn),(m,tm)) = (nameIn (concl termN),nameIn (concl termM))
    in check (reflectionStepCode (tn,tm)) (theorem reflectionLetters
         (fn w => reflectionRule w formulas (n,m) (map (#var w) reflectionLetters))
         (fn value => fn facts => case (map value reflectionLetters,facts) of
             ([l,k,p,t],[kT,pT,closure]) =>
               let
                 val th = use (use (allE thm_provable_is_provable [l,k,p,t]) closure) (both kT pT)
                 (* the code ProvableCode(ContextMembersCode(k),t), written with pairs and with the written names *)
                 val eq = withoutProvableCode (fn c => if c = provableName then SOME eqN else if c = membersName then SOME eqM else NONE)
                            (provableCode (membersCode k,t))
                 val D = contextMembers l
               in rw (lift (gl_of th) eq) (Impl (provable (D,p)) (provable (D,#2 (dest_eq (concl eq))))) th end
           | _ => err "reflection")) end
end;

(* ---- Löb's theorem ---- *)
local
  open GlobVar ThmWithPrf SeqKit DunaevPairRules CardinalKit SyntaxCodeKit LeastClassKit SyntaxRelationKit SyntaxRelationClosureKit SyntaxDerivationKit
       SyntaxRuleKit SyntaxQuantifierKit SyntaxAxiomKit SyntaxNameKit SyntaxSchemaKit SyntaxCodeTermKit SyntaxProvabilityKit SyntaxImageKit
       SyntaxSortKit SyntaxInstanceKit SyntaxMemberKit SyntaxStepShapeKit SyntaxRelationCodeKit SyntaxRelationStepKit SyntaxRelationMemberKit
       SyntaxContextCodeKit SyntaxProvabilityCodeKit SyntaxDiagonalKit SyntaxDiagonalProofKit SyntaxLoebKit
  structure S = SyntaxCodeSubstitutionKit
  structure C = SyntaxCalculusKit
  val (splitAnd,joinAnd) = (ClosureKit.splitAnd,ClosureKit.joinAnd)
  val (vl,vk,vp,vt) = (vari "l",vari "k",vari "p",vari "t")
  val formula = SyntaxCodeKit.Formula
  val (X,Y) = (nameTerm "x",nameTerm "y")
  val implies = implicationCode
  val insideAt = stepRule (0,length insideLetters) (fn _ => insideStepCode) (fn _ => insideRule atTerms termsOfLoeb)
  val reflectionAt = stepRule (2,length reflectionLetters) (fn [n,m] => reflectionStepCode (n,m) | _ => err "ReflectionStepCode")
    (fn [n,m] => reflectionRule atTerms termsOfLoeb (n,m) | _ => err "ReflectionStepCode")
  val implicationShape = Pair (Tag (tagOf "impl"),Pair (Part 0,Part 1))
  val provableShape = Pair (Tag (tagOf "predicate"),Pair (Part 0,Pair (Pair (Tag (tagOf "operator"),Pair (Part 1,Pair (Part 2,Empty))),Pair (Part 3,Empty))))
  (* t = the code term made of those in found, for  m : t is a code term of the code c, and  whole : c = the code of this shape *)
  fun partsOfTerm found (shape,whole) m =
    let val gl = gl_of m
    in parts gl (indexed (map (lift gl) found)) (shape,rw (lift gl whole) (isCodeTerm (#2 (dest_eq (concl whole)),codeTermOf m)) m) end
  fun provableParts th = case concl th of
      EInject (HP (TpSymbol (_,_,[EInject (HLO (VClass D)),EInject (HLO (VClass p))]))) => (D,p) | _ => err "Provable"
  (* What is provable from l, from the premise steps : DerivesLoebSteps(l,k) and the code terms of k and of the two names. *)
  fun conditions (l,k) steps kT (nT,mT) =
    let
      val D = contextMembers l and M = membersCode k
      val (closure,_,inside,reflection,within) = case apart 5 (unf loebStepsDef [l,k]) steps of
          [a,b,c,d,e] => (a,b,c,d,e) | _ => err "DerivesLoebSteps"
      val closedM = use (allE lem_context_members_code_closed [k]) (closedByTerm kT)
      fun under gl th = lift gl th
      (* D1 inside: from h : D |- p, D |- "p is provable" *)
      fun necessitation cT h =
        let val gl = gl_of h val c = setOfCodeTerm cT
        in use (use (use (allE thm_provable_is_provable [l,k,c,codeTermOf cT]) (under gl closure)) (both (under gl kT) (under gl cT))) h end
      (* D2 inside: D |- "p --> q is provable" --> "p is provable" --> "q is provable" *)
      fun detachment (pF,pT) (qF,qT) cT =
        let
          val gl = gl_of cT
          val sorted = #sorted (SyntaxDerivedFactKit.deriving gl D (under gl closure)) formula
          val (p,q) = (setOfCodeTerm pT,setOfCodeTerm qT)
        in partsOfTerm [pT,qT] (implicationShape,unf def_implication_code_cert [p,q]) cT (fn (gl,_,eq) =>
             let
               fun up th = under gl th
               val th = insideAt (D,[],[M,codeTermOf pT,codeTermOf qT]) (map up [closedM,closedByTerm pT,closedByTerm qT]) (up inside)
                          [up (sorted pF pT),up (sorted qF qT)]
               fun given t = provableCode (M,t)
             in rw (eqSym eq) (provable (D,implies (given (codeTermOf cT),implies (given (codeTermOf pT),given (codeTermOf qT))))) th end) end
      (* D3 inside: D |- "p is provable" --> "it is provable that p is provable" *)
      fun reflect pT kTT pTT uT =
        let
          val u = setOfCodeTerm uT
          val whole = withoutProvableCode (fn _ => NONE) u
        in partsOfTerm [nT,mT,kTT,pTT] (provableShape,whole) uT (fn (gl,_,eq) =>
             let
               fun up th = under gl th
               val codeTermSteps = hd (tl (apart 5 (unf diagonalStepsDef [D]) (up (hd (tl (apart 5 (unf loebStepsDef [l,k]) steps))))))
               fun termFact m m' =
                 pairAt (use (use (allE thm_derives_code_term_pairs [D,subject m]) codeTermSteps) (up m)) (up m) (up m')
               fun named (symbol,def) m = rw (at (eqSym (unf def [])) m) (isCodeTerm (symbol,codeTermOf m)) m
               val step = use (allE (up reflection) [codeTermOf nT,codeTermOf mT])
                 (both (named (provableSymbol,provableNameDef) (up nT)) (named (membersSymbol,membersNameDef) (up mT)))
               val th = reflectionAt (D,[codeTermOf nT,codeTermOf mT],[k,codeTermOf kTT,codeTermOf pT,codeTermOf pTT])
                          (map (up o closedByTerm) [nT,mT] @ map (up o closedByTerm) [kT,kTT,pT,pTT]) step
                          [termFact kT kTT,termFact pT pTT,up within]
               fun given t = provableCode (M,t)
             in rw (eqSym eq) (provable (D,implies (given (codeTermOf pT),given (codeTermOf uT)))) th end) end
    in {necessitation = necessitation,detachment = detachment,reflect = reflect,closedM = closedM} end
  (* p has neither x nor y free *)
  fun premises (l,k,p,t) = [derivesLoebSteps (l,k),isCodeTerm (l,k),In p formulaCodes,isCodeTerm (p,t),In p (notFreeCodes X),In p (notFreeCodes Y)]
in
  val thm_loeb = law "thm_loeb" [vl,vk,vp,vt] (fn [l,k,p,t] =>
      suppose [] (conjAll (premises (l,k,p,t))) (fn h =>
      suppose (gl_of h) (provable (contextMembers l,implies (provableCode (membersCode k,t),p))) (fn h' =>
        let val D = contextMembers l and M = membersCode k fun given t = provableCode (M,t)
        in withTerm thm_name_codes_have_code_terms (lift (gl_of h') (S.nameFact provableName)) (fn nT =>
           withTerm thm_name_codes_have_code_terms (lift (gl_of nT) (S.nameFact membersName)) (fn mT =>
        let
          val gl = gl_of mT
          fun known th = splitAnd 6 (lift gl th)
          val (steps,kT,pF,pT,freeX,freeY) = case known h of [a,b,c,d,e,f] => (a,b,c,d,e,f) | _ => err "Loeb"
          val xN = lift gl (S.nameFact X)
          val vxT = use (allE thm_variable_code_is_term [X]) xN
          val mV = closedValue (use (allE lem_context_members_code_closed [k]) (closedByTerm kT))
          val R = implies (given (var X),p)
          (* the instance of "if x is provable, then p" at s *)
          fun instanceOf sT =
            let val s = subject sT
                val image = imaged (X,s) [ownImage s xN sT,closedImage (X,s) mV,
                              imageI (X,s,formulaCodes) (pF,pF,use (allE thm_substitution_not_free [X,s,p]) (lift (gl_of sT) freeX))] R
            in termInstanceOf (lift (gl_of sT) xN) sT image end
          (* y is not free in it *)
          val freeR =
            let
              val u = given (var X)
              val eq = writtenBy (fn c => if c = k then NONE else Option.map (fn (s,ts) => valOf (lookup codeDefinitions s) ts) (symbolOf c)) u
              val (uF,uFree) = S.notFreeWith [closedValue (closedByTerm kT)] Y formula (#2 (dest_eq (concl eq)))
              fun back K th = rw (lift gl (eqSym eq)) (In u K) (lift gl th)
              val i = SyntaxClosureKit.stepNumber "impl" [formula,formula]
              val th = apply (notFreeClosure Y) (allE thm_not_free_codes_closed [Y]) (notFreeCodes Y) i [u,p]
                         [back formulaCodes uF,pF,back (notFreeCodes Y) uFree,freeY]
            in rw (lift gl (eqSym (unf def_implication_code_cert [given (var X),p]))) (In R (notFreeCodes Y)) th end
          val diagonalSteps = List.nth (apart 5 (unf loebStepsDef [l,k]) steps,1)
          val lemma = use (allE thm_diagonal_lemma [D,X,R]) (joinAnd [diagonalSteps,lift gl (S.namesDiffer X Y),instanceOf vxT,freeR])
        in choose lemma (fn _ => fn ex => choose ex (fn _ => fn fact =>
        let
          val (qF,qT,equivalence) = case splitAnd 3 fact of [a,b,c] => (a,b,c) | _ => err "Loeb"
          val (q,tq) = (subject qF,codeTermOf qT)
          val u = given tq val g = implies (u,p)
          val isTerm = #isTerm o closedValue o closedByTerm
          fun sort th = sorted (map (lift (gl_of th)) [#isTerm mV,isTerm qT,isTerm pT,pF,qF])
          val uF = sort qT u val gF = sort qT g val aF = sort qT (implies (q,g))
        in withTerm (andE1 (andE1 thm_syntax_codes_have_code_terms)) (lift (gl_of aF) (isTerm kT)) (fn kTT =>
           withTerm (andE1 (andE1 thm_syntax_codes_have_code_terms)) (lift (gl_of kTT) (isTerm qT)) (fn qTT =>
           withTerm (andE2 (andE1 thm_syntax_codes_have_code_terms)) (lift (gl_of qTT) uF) (fn uT =>
           withTerm (andE2 (andE1 thm_syntax_codes_have_code_terms)) (lift (gl_of uT) gF) (fn gT =>
           withTerm (andE2 (andE1 thm_syntax_codes_have_code_terms)) (lift (gl_of gT) aF) (fn aT =>
        let
          val gl = gl_of aT
          fun up th = lift gl th
          val (steps,pF,qF,uF,gF) = (up steps,up pF,up qF,up uF,up gF)
          val (kT,pT,qT,nT,mT,kTT,qTT,uT,gT) = (up kT,up pT,up qT,up nT,up mT,up kTT,up qTT,up uT,up gT)
          val {necessitation,detachment,reflect,...} = conditions (l,k) steps kT (nT,mT)
          fun sort t = sorted [up (#isTerm mV),isTerm qT,isTerm pT,isTerm uT,isTerm gT,isTerm aT,pF,qF,
                                use (allE thm_biconditional_code_is_formula [q,g]) (both qF gF)] t
          fun derived th = let val (_,p) = provableParts th in {context = [],formula = sort p,sequent = fwd (provableIff (D,p)) (up th)} : C.derivation end
          fun concluded ({formula,sequent,...} : C.derivation) = bwd (provableIff (D,subject formula)) sequent
          fun mp (d1 : C.derivation) d2 = case symbolOf (subject (#formula d1)) of
              SOME (_,[_,c]) => C.detach D (sort c) d1 d2 | _ => err "Loeb: no implication"
          (* q iff "q is provable" --> p *)
          val same = use (allE (up equivalence) [g]) (instanceOf (isTerm qT))
          fun direction i =
            let val z = SyntaxAxiomKit.codeOf [q,g,truthCode] (List.nth (#2 biconditionalAxiom,i))
                val iff = unf def_propositional_axiom_cert [z]
            in axiomAt D (logical z (bwd iff (member (rhsOf iff)
                 (schemaAxiom def_biconditional_axiom_cert z [q,g,truthCode] [qF,gF,up thm_truth_code_is_formula])))) end
          val forward = mp (direction 0) (derived same)
          val backward = mp (direction 1) (derived same)
          (* "q is provable" --> "g is provable" --> "u is provable" --> "p is provable", and "q is provable" --> "u is provable" *)
          val toG = mp (derived (detachment (qF,qT) (gF,gT) aT)) (derived (necessitation aT (concluded forward)))
          val toP = derived (detachment (uF,uT) (pF,pT) gT)
          val toU = derived (reflect qT kTT qTT uT)
          val assumed = C.assumption D [uF] 0
          fun under d = C.weaken D uF d
          val p' = mp (mp (under toP) (mp (under toG) assumed)) (mp (under toU) assumed)
          val gD = C.discharge D (mp (under (derived h')) p')
          val qD = mp backward gD
        in concluded (mp gD (derived (necessitation qT (concluded qD)))) end))))) end)) end)) end))
    | _ => err "thm_loeb")

  (* the case p = falsity *)
  val thm_second_incompleteness = law "thm_second_incompleteness" [vl,vk,vt] (fn [l,k,t] =>
      suppose [] (conjAll [derivesLoebSteps (l,k),isCodeTerm (l,k),isCodeTerm (falsityCode,t)]) (fn h =>
      suppose (gl_of h) (provable (contextMembers l,negationCode (provableCode (membersCode k,t)))) (fn h' =>
        let
          val gl = gl_of h' val D = contextMembers l
          fun up th = lift gl th
          val (steps,kT,fT) = case splitAnd 3 (up h) of [a,b,c] => (a,b,c) | _ => err "consistency"
          val u = provableCode (membersCode k,t)
          val fF = up thm_falsity_code_is_formula
          val uF = sorted [#isTerm (closedValue (use (allE lem_context_members_code_closed [k]) (closedByTerm kT))),#isTerm (closedValue (closedByTerm fT))] u
          val nF = use (allE thm_negation_code_is_formula [u]) uF
          fun free y =
            let val eq = unf def_falsity_code_cert []
                val (_,th) = S.notFreeIn y formula (#2 (dest_eq (concl eq)))
            in up (rw (eqSym eq) (In falsityCode (notFreeCodes y)) th) end
          val z = SyntaxAxiomKit.codeOf [u,truthCode,truthCode] (hd (#2 negationAxiom))
          val iff = unf def_propositional_axiom_cert [z]
          val truth = up thm_truth_code_is_formula
          val ax = axiomAt D (logical z (bwd iff (member (rhsOf iff) (schemaAxiom def_negation_axiom_cert z [u,truthCode,truthCode] [uF,truth,truth]))))
          val iF = use (allE thm_implication_code_is_formula [u,falsityCode]) (both uF fF)
          val th = C.detach D iF ax {context = [],formula = nF,sequent = fwd (provableIff (D,negationCode u)) h'}
        in use (use (allE thm_loeb [l,k,falsityCode,t]) (joinAnd [steps,kT,fF,fT,free X,free Y]))
             (bwd (provableIff (D,implies (u,falsityCode))) (#sequent th)) end))
    | _ => err "thm_second_incompleteness")
end;

val _ = List.app (ignore o ThmWithPrf.InT) [thm_loeb,thm_second_incompleteness];
