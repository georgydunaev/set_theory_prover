(* The diagonal lemma, GitHub #7 (plan 10, step 5).

   DiagonalPairs(y)             the pairs <c,d> with d the result of putting the code term of c for the name y in c,
   CodeTermPairsCode, DiagonalPairsCode(t)   the codes of the class terms with these symbols,
   PairTermStepCode(n)          the code of the closed formula "pairs of code terms are code terms", for the code term n of the name of the pair,
   DiagonalStepCode, ...        the codes of three closed formulas about DiagonalPairs(y): how its pairs are formed; the second part is a set;
                                a class with the second part contains every other second part,
   DerivesCodeTermSteps(D), DerivesDiagonalSteps(D)   these formulas are provable from D.
   thm_diagonal_lemma           for a formula p and a name x: a formula q with the code term t, such that "q iff p at t for x" is provable from D.
   [WHY] q is "for all x, if <b,x> is in DiagonalPairs(y), then p", at the code term b of this formula itself with the name y for b. The name y
   is one given name, the letter y: it is also the bound variable of the third closed formula, and so nothing is captured there.
   [WHY] The equality of two results is used inside D in the form "a class with one has the other": then no axiom of equality is needed. *)
structure SyntaxDiagonalKit =
struct
local
  open GlobVar ThmWithPrf SeqKit DunaevPairRules CardinalKit SyntaxCodeKit SyntaxRelationKit SyntaxDerivationKit SyntaxRuleKit SyntaxQuantifierKit
       SyntaxAxiomKit SyntaxNameKit SyntaxSchemaKit SyntaxCodeTermKit SyntaxProvabilityKit SyntaxImageKit SyntaxSortKit SyntaxStepShapeKit
       SyntaxRelationCodeKit
  val registered = ref ([] : (string * PedestalDefinitions.def_cert) list)
  fun define symbol vs body =
    let val cert = PedestalDefinitions.new_class_definition {
          name = "def" ^ snake symbol, params = vs, extra_bound = [], lhs = codeSymbol symbol, rhs = fn ts => fn _ => body ts }
    in registered := (symbol,cert) :: !registered; cert end
  val vy = vari "y"
in
  fun diagonalPairs y = codeSymbol "DiagonalPairs" [y]
  fun isDiagonal y (c,d) t = And (In (pr (c,t)) codeTermPairs) (In (pr (c,d)) (substitutionPairs (y,t)))
  val diagonalPairsDef = PedestalDefinitions.new_class_definition {
    name = "def_diagonal_pairs", params = [vy], extra_bound = [vari "z",vari "c",vari "d",vari "t"],
    lhs = fn [y] => diagonalPairs y | _ => err "DiagonalPairs arity",
    rhs = fn [y] => (fn [z,c,d,t] => CKappa (ClassBound z (Ex c (Ex d (And (Eq (EVar z) (pr (EVar c,EVar d))) (Ex t (isDiagonal y (EVar c,EVar d) (EVar t)))))))
                       | _ => err "DiagonalPairs binders") | _ => err "DiagonalPairs argument" }
  val codeTermClass = codeSymbol "CodeTermPairsCode" []
  fun diagonalCode t = codeSymbol "DiagonalPairsCode" [t]
  val codeTermClassDef = define "CodeTermPairsCode" [] (operatorApplied codeTermPairs)
  val diagonalCodeDef = define "DiagonalPairsCode" [vari "t"] (operatorApplied (diagonalPairs emp))
  fun sethoodCode t = codeSymbol "SethoodCode" [t]

  (* ---- the closed formulas, for codes and for the formulas themselves (as SyntaxStepShapeKit) ---- *)
  type ('c,'f) diagonalWriting = {codeTerms : 'c, diagonal : 'c -> 'c, isSet : 'c -> 'f}
  val codesOfDiagonals : (Class.Expression,Class.Expression) diagonalWriting = {codeTerms = codeTermClass, diagonal = diagonalCode, isSet = sethoodCode}
  val formulasOfDiagonals : (Class.Expression,Truth.Expression) diagonalWriting = {codeTerms = codeTermPairs, diagonal = diagonalPairs, isSet = Set}
  val pairTermLetters = ["a","b","p","q"]
  (* n is the name of the pair *)
  fun pairTermRule (w : ('c,'f) writing) (k : ('c,'f) diagonalWriting) n ts = case ts of
      [a,b,p,q] =>
        let val pair = #pair w fun isIn cd = One (#member w (pair cd,#codeTerms k))
            val code = pair (#tag w (tagOf "operator"),pair (n,pair (p,pair (q,#empty w))))
        in {premises = [isIn (a,p),isIn (b,q)],result = #member w (pair (pair (a,b),code),#codeTerms k)} end
    | _ => err "pairTermRule"
  datatype diagonalStep = DiagonalStep | SecondPartStep | SameSecondPartStep
  fun diagonalLetters DiagonalStep = ["x","p","q","s"] | diagonalLetters SecondPartStep = ["x","p","q"] | diagonalLetters SameSecondPartStep = ["x","p","q","a"]
  fun diagonalRule (w : ('c,'f) writing) (k : ('c,'f) diagonalWriting) step ts =
    let val pair = #pair w and isIn = #member w fun related x cd = isIn (pair cd,#diagonal k x)
        val (premises,result) = case (step,ts) of
            (DiagonalStep,[x,p,q,s]) => ([isIn (pair (p,s),#codeTerms k),isIn (pair (p,q),#substitution w (x,s))],related x (p,q))
          | (SecondPartStep,[x,p,q]) => ([related x (p,q)],#isSet k q)
          | (SameSecondPartStep,[x,p,q,a]) =>
              ([related x (p,q),isIn (q,a)],#all w ("y",#implies w (related x (p,#var w "y"),isIn (#var w "y",a))))
          | _ => err "diagonalRule"
    in {premises = map One premises,result = result} end
  fun pairTermStepCode n = codeSymbol "PairTermStepCode" [n]
  val pairTermStepDef = define "PairTermStepCode" [vari "n"]
    (fn [n] => closed codes pairTermLetters (pairTermRule codes codesOfDiagonals n (map letterCode pairTermLetters)) | _ => err "PairTermStepCode")
  val diagonalSteps = map (fn (step,symbol) => (step,(codeSymbol symbol [],define symbol [] (fn _ =>
      closed codes (diagonalLetters step) (diagonalRule codes codesOfDiagonals step (map letterCode (diagonalLetters step)))))))
    [(DiagonalStep,"DiagonalStepCode"),(SecondPartStep,"SecondPartStepCode"),(SameSecondPartStep,"SameSecondPartStepCode")]
  val () = defineCodes (("SethoodCode",def_sethood_code_cert) :: ("SethoodName",def_sethood_name_cert) :: !registered)
  val () = uniform [("DiagonalPairsCode",([SyntaxCodeKit.Term],SyntaxCodeKit.Term)),("SethoodCode",([SyntaxCodeKit.Term],SyntaxCodeKit.Formula))]

  (* ---- the premises ---- *)
  val pairName = nameTerm (case pr (emp,emp) of EInject (HC (CpSymbol (s,_,_))) => s | _ => err "the symbol of the pair")
  (* the codes z such that T derives "z is in CodeTermPairs" at the code term of z *)
  fun derivedPairs D = codeSymbol "DerivedCodeTermPairs" [D]
  val derivedPairsDef = PedestalDefinitions.new_class_definition {
    name = "def_derived_code_term_pairs", params = [vD], extra_bound = [vari "z"],
    lhs = codeSymbol "DerivedCodeTermPairs",
    rhs = fn [D] => (fn [z] => CKappa (ClassBound z (derivesMember (D,EVar z,codeTermClass))) | _ => err "DerivedCodeTermPairs binder")
      | _ => err "DerivedCodeTermPairs argument" }
  (* [WHY] The pairs for the empty set and the tags are premises as members of this class, not as the codes of closed formulas: the code term of
     NumeralCode(n) written out has more than 160 symbols. The groups of the tags are those of isCodeTermClosed. *)
  fun derivesCodeTermSteps D = EInject (HP (TpSymbol ("DerivesCodeTermSteps",false,[lo D])))
  val codeTermStepsDef = PedestalDefinitions.new_pred_definition {
    name = "def_derives_code_term_steps", params = [vD], extra_bound = [vari "n"],
    lhs = fn [D] => derivesCodeTermSteps D | _ => err "DerivesCodeTermSteps arity",
    rhs = fn [D] => (fn [n] => conjAll (In (pr (emp,emptySetCode)) (derivedPairs D) :: map (fn (p,_) => #at p [derivedPairs D]) numeralGroups
                       @ [Fa n (Impl (In (pr (pairName,EVar n)) codeTermPairs) (provable (D,pairTermStepCode (EVar n))))])
                       | _ => err "DerivesCodeTermSteps binder") | _ => err "DerivesCodeTermSteps argument" }
  fun derivesDiagonalSteps D = EInject (HP (TpSymbol ("DerivesDiagonalSteps",false,[lo D])))
  val diagonalStepsDef = premise "def_derives_diagonal_steps" "DerivesDiagonalSteps" (map (#1 o #2) diagonalSteps)
    ["DerivesSubstitutionSteps","DerivesCodeTermSteps"]
end
end;
val def_diagonal_pairs_cert = SyntaxDiagonalKit.diagonalPairsDef;
val def_code_term_pairs_code_cert = SyntaxDiagonalKit.codeTermClassDef;
val def_diagonal_pairs_code_cert = SyntaxDiagonalKit.diagonalCodeDef;
val def_pair_term_step_code_cert = SyntaxDiagonalKit.pairTermStepDef;
val def_derived_code_term_pairs_cert = SyntaxDiagonalKit.derivedPairsDef;
val def_derives_code_term_steps_cert = SyntaxDiagonalKit.codeTermStepsDef;
val def_derives_diagonal_steps_cert = SyntaxDiagonalKit.diagonalStepsDef;

(* ---- DiagonalPairs(y) ---- *)
local
  open GlobVar ThmWithPrf SeqKit DunaevPairRules CardinalKit SyntaxCodeKit SyntaxRelationKit SyntaxCodeTermKit SyntaxMemberKit SyntaxDiagonalKit
  val (vy,vc,vd,vt,ve,vk) = (vari "y",vari "c",vari "d",vari "t",vari "e",vari "k")
in
  val thm_diagonal_pair = law "thm_diagonal_pair" [vy,vc,vd,vt] (fn [y,c,d,t] =>
      suppose [] (And (In (pr (c,t)) codeTermPairs) (In (pr (c,d)) (substitutionPairs (y,t)))) (fn h =>
        let
          val z = pr (c,d) val rule = elem def_diagonal_pairs_cert [y] z
          fun at' t f = let val (v,g) = dest_ex f in case Truth_Expression_subst (lo t) Nat.zero v g of SOME g => g | NONE => err "thm_diagonal_pair" end
          val all = #2 (conj (rhsOf rule)) val inC = at' c all val inD = at' d inC
          val (_,exT) = conj inD
        in bwd rule (andI (in_set (andE2 h)) (exI all c (exI inC d (andI (eqRefl (gl_of h) z) (exI exT t h))))) end)
    | _ => err "thm_diagonal_pair")
  (* k (t is a code term of c, d is the result with t), from  m : (c,d) in DiagonalPairs(y) *)
  fun parts m k =
    let val (z,K) = dest_in (concl m) val (c,d) = pairParts z
        val y = case K of EInject (HC (CpSymbol (_,_,[EInject (HLO (VClass y))]))) => y | _ => err "DiagonalPairs"
    in choose (andE2 (fwd (elem def_diagonal_pairs_cert [y] z) m)) (fn c' => fn ex => choose ex (fn d' => fn both => choose (andE2 both) (fn t => fn fact =>
         let val same = equalParts (at (andE1 both) fact)
             val term = rw (eqSym (andE1 same)) (In (pr (c,t)) codeTermPairs) (andE1 fact)
             val S = substitutionPairs (y,t)
             val image = rw (eqSym (andE2 same)) (In (pr (c,d)) S) (rw (eqSym (andE1 same)) (In (pr (c,d')) S) (andE2 fact))
         in k (term,image) end))) end
  val thm_diagonal_unique = law "thm_diagonal_unique" [vy,vc,vd,ve] (fn [y,c,d,e] =>
      suppose [] (And (In (pr (c,d)) (diagonalPairs y)) (In (pr (c,e)) (diagonalPairs y))) (fn h =>
        parts (andE1 h) (fn (term,image) => parts (at (andE2 h) image) (fn (term',image') =>
          let
            val (t,S) = (#2 (pairParts (#1 (dest_in (concl term)))),fn t => substitutionPairs (y,t))
            val image' = rw (sameTerm term' (at term image')) (In (pr (c,e)) (S t)) image'
            val single = fwd (unf TypeFormerModels.def_single_valued_cert [S t]) (freshAll thm_substitution_pairs_unique [y,t])
          in use (allE (EqSubst.freshen single) [c,d,e]) (both (at image image') image') end)))
    | _ => err "thm_diagonal_unique")
end;

(* ---- T derives the true facts of CodeTermPairs ---- *)
local
  open GlobVar ThmWithPrf SeqKit DunaevPairRules CardinalKit SyntaxCodeKit LeastClassKit SyntaxCodeTermKit SyntaxProvabilityKit SyntaxSortKit SyntaxImageKit
       SyntaxInstanceKit SyntaxMemberKit SyntaxStepShapeKit SyntaxRelationCodeKit SyntaxRelationStepKit SyntaxRelationMemberKit SyntaxDiagonalKit
  val splitAnd = ClosureKit.splitAnd
  val vz = vari "z"
  val pairRule = stepRule (1,length pairTermLetters) (fn [n] => pairTermStepCode n | _ => err "PairTermStepCode")
    (fn [n] => pairTermRule atTerms codesOfDiagonals n | _ => err "PairTermStepCode")
  val pairNameFact = SyntaxCodeSubstitutionKit.nameFact pairName
  val shape = Pair (Pair (Part 0,Part 1),Pair (Tag (tagOf "operator"),Pair (Part 4,Pair (Part 2,Pair (Part 3,Empty)))))
in
  val thm_derives_code_term_pairs = law2 "thm_derives_code_term_pairs" (vD,vz) (fn D => fn z =>
    suppose [] (derivesCodeTermSteps D) (fn steps => suppose (gl_of steps) (In z codeTermPairs) (fn m =>
      let
        val W = derivedPairs D and r = codeTermClass
        fun iff c = elem derivedPairsDef [D] c
        fun out m = andE2 (fwd (iff (subject m)) m)
        val given = splitAnd (2 + length numeralGroups) (fwd (unf codeTermStepsDef [D]) steps)
        val named = List.last given
        val numerals = List.concat (ListPair.map (fn ((p,(first,last)),th) => splitAnd (last - first + 1) (fwd (unf (#cert p) [W]) th))
                         (numeralGroups,List.tl given))
        val closed = closedI letters codeTermRules codeTermClosure (gl_of steps) W (fn i => fn ts => fn facts =>
          if i = 0 then hd given else if i < pairPlace then List.nth (numerals,i - 1)
          else
            let
              val (a,b,s,t) = case ts of [a,b,s,t] => (a,b,s,t) | _ => err "thm_derives_code_term_pairs"
              val (f,g) = case facts of [f,g] => (f,g) | _ => err "thm_derives_code_term_pairs"
              val def = unf def_pair_code_cert [s,t]
              val c = pr (pr (a,b),pairCode (s,t)) and c' = fill (ts @ [pairName]) shape
              val same = equalPairs (eqRefl [] (pr (a,b))) def
              val fact = memberI (gl_of f) (D,c',r) (fn m => parts (gl_of m) [] (shape,m) (fn (gl,found,eq) =>
                let
                  fun term i = case List.find (fn (j,_) => i = j) found of SOME (_,m) => lift gl m | NONE => err "no such letter"
                  val terms = List.tabulate (4,term) val n = term 4
                  val whole = use (allE (lift gl named) [codeTermOf n]) n
                  val th = pairRule (D,[codeTermOf n],map codeTermOf terms) (map closedByTerm (n :: terms)) whole
                             [pairAt (lift gl (out f)) (term 0) (term 2),pairAt (lift gl (out g)) (term 1) (term 3)]
                in provableAt (D,r) eq th end))
              fun partSets m = partsAreSets (in_set m)
              val gl = gl_of f
              fun setAt u = if u = s then andE2 (partSets f) else if u = t then andE2 (partSets g) else if u = pairName then lift gl (in_set pairNameFact)
                            else if u = emp then lift gl emptySet else if u = num (tagOf "operator") then lift gl (numeralSet (tagOf "operator"))
                            else let val (u,v) = pairParts u in pairIsSet (setAt u) (setAt v) end
              val setC = pairIsSet (pairIsSet (andE1 (partSets f)) (andE1 (partSets g)))
                           (rw (lift gl (eqSym def)) (Set (pairCode (s,t))) (setAt (#2 (dest_eq (concl def)))))
            in bwd (iff c) (andI setC (rw (lift (gl_of fact) (eqSym same)) (derivesMember (D,c,r)) fact)) end)
      in out (into (use (freshAll thm_code_term_pairs_induction [W]) closed) m) end)))
end;

(* ---- what the diagonal lemma and Löb's theorem share: codes with the symbols of SyntaxImageKit, and logical axioms in a derivation from D ---- *)
structure SyntaxDiagonalProofKit =
struct
local
  open GlobVar ThmWithPrf SeqKit DunaevPairRules CardinalKit SyntaxCodeKit LeastClassKit SyntaxRelationKit SyntaxRelationClosureKit SyntaxDerivationKit
       SyntaxRuleKit SyntaxQuantifierKit SyntaxAxiomKit SyntaxNameKit SyntaxSchemaKit SyntaxCodeTermKit SyntaxProvabilityKit SyntaxImageKit
       SyntaxSortKit SyntaxInstanceKit SyntaxMemberKit SyntaxStepShapeKit SyntaxRelationCodeKit SyntaxRelationMemberKit SyntaxDiagonalKit
  structure S = SyntaxCodeSubstitutionKit
  structure C = SyntaxCalculusKit
  val (splitAnd,joinAnd) = (ClosureKit.splitAnd,ClosureKit.joinAnd)
  val formula = SyntaxCodeKit.Formula
in
  (* |- n = n' and |- (n', t) in CodeTermPairs, where n' is the code n of a given name, written with pairs and the empty set for the bit 0 *)
  fun nameWritten n =
    let
      (* the four bits in front of the rest m of a name, as pairs *)
      fun bits t = if t = num 0 then SOME (Thm.PedestalDef (hd numeral_certs) []) else case t of
          EInject (HC (CpSymbol (_,_,[EInject (HLO (VClass m))]))) =>
            Option.map (fn k => bitsEqual k m) (List.find (fn k => bits_in_front k m = t) (List.tabulate (16,fn k => k)))
        | _ => NONE
      val eq = SyntaxImageKit.writtenBy bits n
      fun codeTerm m = #2 (pairParts (#1 (dest_in (concl m))))
      fun term c = if c = emp then ruleAt 0 [] [] else if c = num 1 then tagTerm 1 else
            let val (a,b) = pairParts c val (first,second) = (term a,term b)
            in ruleAt pairPlace [a,b,codeTerm first,codeTerm second] [first,second] end
    in (eq,term (#2 (dest_eq (concl eq)))) end
  fun var n = codeSymbol "VariableCode" [n]
  fun comprehension (x,p) = codeSymbol "ComprehensionCode" [x,p]
  fun apart n iff th = splitAnd n (fwd iff th)
  (* k (a proof that some t is a code term of c), from the theorem that the codes of this sort have code terms *)
  fun withTerm law m k = choose (andE2 (fwd (elem def_big_domain_cert [codeTermPairs] (subject m)) (into law m))) (fn _ => k)
  val (termsHave,formulasHave) = (andE1 (andE1 thm_syntax_codes_have_code_terms),andE2 (andE1 thm_syntax_codes_have_code_terms))
  (* that a code with the symbols of SyntaxImageKit has its sort, from facts for its parts *)
  fun sorted facts t = case List.find (fn f => subject f = t) facts of
      SOME f => f
    | NONE => (case symbolOf t of
          SOME (symbol,ts) => use (freshAll (uniformSort symbol) ts) (joinAnd (map (sorted facts) ts))
        | NONE => err "diagonal lemma: a code of an unknown sort")
  (* CodeImage(x,s,...) for such a code, from the images of its parts *)
  fun imaged (x,s) leaves t = case List.find (fn i => source i = t) leaves of
      SOME i => i
    | NONE => (case symbolOf t of
          SOME (symbol,ts) => let val all = map (imaged (x,s) leaves) ts
                              in use (freshAll (uniformImage symbol) ([x,s] @ ts @ map target all)) (joinAnd all) end
        | NONE => err "diagonal lemma: a part without an image")
  and source i = subject (hd (imageE i))
  fun closedImage (x,s) (v : S.value) =
    let val t = subject (#isTerm v) in use (freshAll lem_closed_code_image [x,s,t]) (both (#isTerm v) (valOf (#notFree v x))) end
  fun ownImage s xN sT = use (freshAll lem_variable_code_image [subject xN,s]) (both xN sT)
  fun termInstanceOf xN sT image =
    case imageE image of
      [pF,qF,pair] => bwd (unf def_term_instance_cert [subject xN,subject sT,subject pF,subject qF]) (joinAnd [xN,sT,pF,qF,pair])
    | _ => err "diagonal lemma: an image"
  (* the code of a binder with the bound variable x and the scope p is in NotFreeCodes(y), from  p in NotFreeCodes(y)  or from  x = y *)
  fun binderNotFree (former,def) y xN pF scope =
    let
      val i = SyntaxClosureKit.stepNumber former [Var,Formula]
      val (x,p) = (subject xN,subject pF)
      val m = apply (notFreeClosure y) (freshAll thm_not_free_codes_closed [y]) (notFreeCodes y) i [x,p] [xN,pF,scope]
      val eq = unf def [x,p]
    in rw (at (eqSym eq) m) (In (#1 (dest_eq (concl eq))) (notFreeCodes y)) m end
  (* the variable with the name n is in NotFreeCodes(y), for another name y *)
  fun variableNotFree y nN different =
    let val n = subject nN
        val m = apply (notFreeClosure y) (freshAll thm_not_free_codes_closed [y]) (notFreeCodes y) (SyntaxClosureKit.stepNumber "variable" [Name]) [n] [nN,different]
        val eq = unf def_variable_code_cert [n]
    in rw (at (eqSym eq) m) (In (var n) (notFreeCodes y)) m end
  (* the logical axiom z, by the disjunction and the group that has it *)
  fun member goal th =                                                                     (* goal: a disjunction with the member concl th *)
    if goal = concl th then th else
      let val (a,b) = dest_or goal in if a = concl th then orI1 b th else orI2 a (member b th) end
  fun witnessed goal facts [] = foldConj goal facts
    | witnessed goal facts (t :: ts) =
        let val (v,f) = dest_ex goal
        in exI goal t (witnessed (case Truth_Expression_subst (lo t) Nat.zero v f of SOME g => g | NONE => err "witnessed") facts ts) end
  and foldConj goal facts = case List.find (fn f => concl f = goal) facts of
      SOME f => f
    | NONE => (case goal of
          EInject (HP (TpConj [a,b])) => andI (foldConj a facts) (foldConj b facts)
        | EInject (HP (TpDisj [a,b])) => (orI1 b (foldConj a facts) handle SeqKitError _ => orI2 a (foldConj b facts))
        | _ => let val (a,b) = dest_eq goal in if a = b then eqRefl (gl_of (hd facts)) a else err "foldConj" end)
  fun schemaAxiom cert z ts facts = let val iff = unf cert [z] in bwd iff (witnessed (rhsOf iff) facts ts) end
  fun logical z th = let val iff = unf def_logical_axiom_cert [z] in bwd iff (member (rhsOf iff) th) end
  val comprehensionForms = #forms (valOf (List.find (fn a => #symbol a = "ComprehensionAxiom") axiomTable))
  fun axiomAt D ax =
    let val z = (case concl ax of EInject (HP (TpSymbol (_,_,[EInject (HLO (VClass z))]))) => z | _ => err "LogicalAxiom")
    in C.axiom D [] (use (freshAll thm_logical_axiom_is_formula [z]) ax) (orI1 (In z D) ax) end
end
end;

(* ---- the closed formulas are proved in T, and their codes are the codes in the premises ---- *)
local
  open GlobVar ThmWithPrf SeqKit DunaevPairRules CardinalKit SyntaxCodeKit LeastClassKit SyntaxRelationKit SyntaxNameKit SyntaxCodeTermKit SyntaxSortKit
       SyntaxImageKit SyntaxMemberKit SyntaxStepShapeKit SyntaxRelationCodeKit SyntaxPremiseKit SyntaxDiagonalKit SyntaxDiagonalProofKit
  fun prove step ts facts = case (step,ts,facts) of
      (DiagonalStep,_,[term,image]) => use (freshAll thm_diagonal_pair ts) (both term image)
    | (SecondPartStep,_,[m]) => andE2 (partsAreSets (in_set m))
    | (SameSecondPartStep,[x,p,q,a],[m,inA]) =>
        generalize (vari "y") (fn y => suppose (gl_of m) (In (pr (p,y)) (diagonalPairs x)) (fn n =>
          rw (use (freshAll thm_diagonal_unique [x,p,q,y]) (both (at m n) n)) (In y a) (at inA n)))
    | _ => err "a step for DiagonalPairs"
in
  val _ =
    let val (eq,fact) = nameWritten pairName
        val (name,t) = pairParts (#1 (dest_in (concl fact)))
    in check (pairTermStepCode t) (theorem pairTermLetters
         (fn w => pairTermRule w formulasOfDiagonals name (map (#var w) pairTermLetters))
         (fn value => fn facts =>
            let val ts = map value pairTermLetters
                val (p,q) = (List.nth (ts,2),List.nth (ts,3)) val def = unf def_pair_code_cert [p,q]
                val m = ruleAt pairPlace ts facts
                val (ab,_) = pairParts (#1 (dest_in (concl m)))
                val m = rw (lift (gl_of m) def) (In (pr (ab,#2 (dest_eq (concl def)))) codeTermPairs) m
            in rw (lift (gl_of m) eq) (In (pr (ab,pr (num (tagOf "operator"),pr (name,pr (p,pr (q,emp)))))) codeTermPairs) m end)) end
  val _ = List.app (fn (step,(code,_)) =>
    let val letters = diagonalLetters step
    in check code (theorem letters (fn w => diagonalRule w formulasOfDiagonals step (map (#var w) letters)) (fn value => prove step (map value letters))) end) diagonalSteps
end;

(* ---- the diagonal lemma ---- *)
local
  open GlobVar ThmWithPrf SeqKit DunaevPairRules CardinalKit SyntaxCodeKit LeastClassKit SyntaxRelationKit SyntaxRelationClosureKit SyntaxDerivationKit
       SyntaxRuleKit SyntaxQuantifierKit SyntaxAxiomKit SyntaxNameKit SyntaxSchemaKit SyntaxCodeTermKit SyntaxProvabilityKit SyntaxImageKit
       SyntaxSortKit SyntaxInstanceKit SyntaxMemberKit SyntaxStepShapeKit SyntaxRelationCodeKit SyntaxRelationMemberKit SyntaxDiagonalKit SyntaxDiagonalProofKit
  structure S = SyntaxCodeSubstitutionKit
  structure C = SyntaxCalculusKit
  val (splitAnd,joinAnd) = (ClosureKit.splitAnd,ClosureKit.joinAnd)
  val (vp,vq,vr,vt) = (vari "p",vari "q",vari "r",vari "t")
  val formula = SyntaxCodeKit.Formula
  val Y = nameTerm "y"
  val yName = S.nameFact Y
in
  val thm_diagonal_lemma = law "thm_diagonal_lemma" [vD,vx,vp] (fn [D,x,p] =>
      suppose [] (conjAll [derivesDiagonalSteps D,Neg (Eq x Y),termInstance (x,var x,p,p),In p (notFreeCodes Y)]) (fn h0 =>
        let val yName = at yName h0
        in withTerm thm_name_codes_have_code_terms yName (fn yTerm =>
        let
          val ty = codeTermOf yTerm and dc = diagonalCode (codeTermOf yTerm)
          val (steps,different,own,pFree) = case splitAnd 4 (at h0 yTerm) of [a,b,c,d] => (a,b,c,d) | _ => err "thm_diagonal_lemma"
          val (xN,vxT,pF,ownPair) = case apart 5 (unf def_term_instance_cert [x,var x,p,p]) own of [a,b,c,_,d] => (a,b,c,d) | _ => err "thm_diagonal_lemma"
          val yN = at yName yTerm
          fun delta (a,w) = memberCode (pairCode (a,w),dc)
          fun bodyAt a w = implicationCode (delta (a,w),p)
          val dcV = closedValue (closedCode [closedValue (closedByTerm yTerm)] dc)
          val vyT = at (use (freshAll thm_variable_code_is_term [Y]) (S.nameFact Y)) yTerm
          val b = universalCode (x,bodyAt (var Y) (var x))
          val bCode = use (freshAll thm_universal_code_is_formula [x,bodyAt (var Y) (var x)]) (both xN (sorted [#isTerm dcV,vxT,vyT,pF] (bodyAt (var Y) (var x))))
        in withTerm formulasHave bCode (fn bTerm =>
        let
          val tb = codeTermOf bTerm
          val bV = closedValue (closedByTerm bTerm)
          fun up th = at th bTerm
          fun upV ({isTerm,notFree} : S.value) : S.value = {isTerm = up isTerm,notFree = Option.map up o notFree}
          val (xN,yN,vxT,vyT,pF,dcV,different) = (up xN,up yN,up vxT,up vyT,up pF,upV dcV,up different)
          (* q, and <b,q> in SubstitutionPairs(y,tb) *)
          val image = imaged (Y,tb)
            [ownImage tb yN (#isTerm bV),use (freshAll lem_other_variable_code_image [Y,tb,x]) (both xN different),closedImage (Y,tb) dcV,
             imageI (Y,tb,formulaCodes) (pF,pF,use (freshAll thm_substitution_not_free [Y,tb,p]) (up pFree))] (bodyAt (var Y) (var x))
          val body = target image
          val (_,qF,pair) = case imageE (use (freshAll lem_universal_code_image [Y,tb,x,bodyAt (var Y) (var x),body])
              (joinAnd [xN,different,valOf (#notFree bV x),image])) of [a,b,c] => (a,b,c) | _ => err "thm_diagonal_lemma"
          val q = subject qF
        in withTerm formulasHave qF (fn qTerm => withTerm termsHave (at (#isTerm bV) qTerm) (fn bTermTerm =>
        let
          val gl = gl_of bTermTerm val tq = codeTermOf qTerm
          fun up th = lift gl th
          val (yTerm,bTerm,qTerm) = (up yTerm,up bTerm,up qTerm)
          val (yV,bV,qV,bbV) = (closedValue (closedByTerm yTerm),closedValue (closedByTerm bTerm),closedValue (closedByTerm qTerm),
                                closedValue (closedByTerm bTermTerm))
          val (substitutionSteps,codeTermSteps,first,second,same) = case apart 5 (unf diagonalStepsDef [D]) (up steps) of
              [a,b,c,d,e] => (a,b,c,d,e) | _ => err "thm_diagonal_lemma"
          fun lawAt th ts facts = List.foldl (fn (f,th) => use th f) (freshAll th ts) facts
          (* D |- <b,q> is in DiagonalPairs(y) *)
          val self = derive gl D [] [yV,bV,qV,bbV] first
            [pairAt (lawAt thm_derives_code_term_pairs [D,pr (b,tb)] [codeTermSteps,bTerm]) bTerm bTermTerm,
             pairAt (lawAt thm_derives_substitution_pairs [D,Y,tb,ty,codeTermOf bTermTerm,pr (b,q)]
                       [substitutionSteps,joinAnd [up yN,yTerm,bTermTerm],up pair]) bTerm qTerm] (delta (tb,tq))
          val isSet = derive gl D [] [yV,bV,qV] second [self] (sethoodCode tq)
          val K = comprehension (x,p)
          val main = generalize vr (fn r => suppose gl (termInstance (x,tq,p,r)) (fn given =>
            let
              val gl = gl_of given
              fun up th = lift gl th
              fun upV ({isTerm,notFree} : S.value) : S.value = {isTerm = up isTerm,notFree = Option.map up o notFree}
              val (xN,yN,vxT,vyT,pF,qF,dcV) = (up xN,up yN,up vxT,up vyT,up pF,up qF,upV dcV)
              val (yV,bV,qV) = (upV yV,upV bV,upV qV) val different = up different
              val (rF,rPair) = case apart 5 (unf def_term_instance_cert [x,tq,p,r]) given of [_,_,_,a,b] => (a,b) | _ => err "thm_diagonal_lemma"
              val kT = use (freshAll thm_comprehension_code_is_term [x,p]) (both xN pF)
              val compr = ("comprehension",def_comprehension_code_cert)
              val kX = binderNotFree compr x xN pF (orI1 (In p (notFreeCodes x)) (eqRefl gl x))
              val kY = binderNotFree compr Y xN pF (orI2 (Eq x Y) (up pFree))
              val kV : S.value = {isTerm = kT,notFree = fn n => if n = Y then SOME kY else if n = x then SOME kX else NONE}
              val vyV : S.value = {isTerm = vyT,notFree = fn n => if n = x then SOME (variableNotFree x yN
                  (negI (let val h = hyp (Eq Y x :: gl) (Eq Y x) in negE (at different h) (eqSym h) end))) else NONE}
              val sort = sorted [vxT,vyT,pF,qF,rF,kT,#isTerm dcV,#isTerm bV,#isTerm qV]
              val implies = implicationCode
              fun given' p th = {context = [],formula = sort p,sequent = fwd (provableIff (D,p)) (up th)} : C.derivation
              (* the instance of  for all n, f  at s, from the images of the parts *)
              fun instanceAt nN sT leaves f d =
                let val image = imaged (subject nN,subject sT) leaves f
                in C.instance D (subject nN,subject sT,f,target image) (List.nth (imageE image,1)) (termInstanceOf nN sT image) d end
              val selfD = given' (delta (tb,tq)) self
              val pAtQ = imageI (x,tq,formulaCodes) (pF,rF,rPair)
              val atQ = [ownImage tq xN (#isTerm qV),closedImage (x,tq) dcV,closedImage (x,tq) bV,closedImage (x,tq) kV,pAtQ]
              (* q gives r: the instance at tq *)
              val forward = C.discharge D (C.detach D rF (instanceAt xN (#isTerm qV) atQ body (C.assumption D [qF] 0)) (C.weaken D qF selfD))
              (* r gives "tq is in {x | p}", so every x with <b,x> in DiagonalPairs(y) is in it *)
              fun comprehensionAxiom k =
                let val z = exprCode [x,p] (List.nth (comprehensionForms,k))
                in axiomAt D (logical z (schemaAxiom def_comprehension_axiom_cert z [x,p] [xN,pF])) end
              val inside = implies (sethoodCode (var x),implies (p,memberCode (var x,K)))
              val intro = instanceAt xN (#isTerm qV) atQ inside (comprehensionAxiom 1)
              val rest = C.detach D (sort (implies (r,memberCode (tq,K)))) intro (given' (sethoodCode tq) isSet)
              val inK = C.detach D (sort (memberCode (tq,K))) (C.weaken D rF rest) (C.assumption D [rF] 0)
              val each = implies (delta (tb,var Y),memberCode (var Y,K))
              val A = universalCode (Y,each)
              val aF = use (freshAll thm_universal_code_is_formula [Y,each]) (both yN (sort each))
              val sameAt = derive gl D [] [yV,bV,qV,kV] (up same) [up self] (implies (memberCode (tq,K),A))
              val stepA = {context = [],formula = use (freshAll thm_implication_code_is_formula [memberCode (tq,K),A]) (both (sort (memberCode (tq,K))) aF),
                           sequent = fwd (provableIff (D,implies (memberCode (tq,K),A))) sameAt} : C.derivation
              val allIn = C.detach D aF (C.weaken D rF stepA) inK
              (* from "for all y, if <b,y> is in DiagonalPairs(y'), then y is in {x | p}" to q *)
              val atX = instanceAt yN vxT [ownImage (var x) yN vxT,closedImage (Y,var x) dcV,closedImage (Y,var x) bV,closedImage (Y,var x) kV]
                          each (C.assumption D [aF] 0)
              val deltaF = sort (delta (tb,var x))
              val memberX = C.detach D (sort (memberCode (var x,K))) (C.weaken D deltaF atX) (C.assumption D [deltaF,aF] 0)
              val vX = [ownImage (var x) xN vxT,closedImage (x,var x) dcV,closedImage (x,var x) bV,closedImage (x,var x) kV,
                        imageI (x,var x,formulaCodes) (pF,pF,up ownPair)]
              val elim = instanceAt xN vxT vX (implies (memberCode (var x,K),p)) (comprehensionAxiom 0)
              val bodyD = C.discharge D (C.detach D pF (C.weaken D deltaF (C.weaken D aF elim)) memberX)
              val fresh =
                let
                  val iff = unf def_fresh_instance_cert [x,x,body,body]
                  val here = termInstanceOf xN vxT (imaged (x,var x) vX body)
                  val free = binderNotFree ("forall",def_universal_code_cert) x xN (sort body) (orI1 (In body (notFreeCodes x)) (eqRefl gl x))
                  val parts = #2 (conj (rhsOf iff)) val (wanted,_) = conj parts
                  val here = if concl here = wanted then here else rw (up (unf def_variable_code_cert [x])) wanted here
                in bwd iff (joinAnd [xN,here,free]) end
              (* x is not free in A: its other parts are closed, and the variable of its quantifier is y *)
              val aFree =
                let
                  val known = [bV,dcV,kV,vyV]
                  val eq = writtenBy (fn t => if List.exists (fn v => subject (#isTerm v) = t) known then NONE
                                              else Option.map (fn (s,ts) => valOf (lookup codeDefinitions s) ts) (symbolOf t)) each
                  val (_,free) = S.notFreeWith known x formula (#2 (dest_eq (concl eq)))
                in binderNotFree ("forall",def_universal_code_cert) x yN (sort each)
                     (orI2 (Eq Y x) (rw (eqSym (up eq)) (In each (notFreeCodes x)) (up free))) end
              val general = C.generalize D (x,x,body,body) fresh (C.freeOfContext x [aFree]) bodyD
              val backward = C.discharge D (C.detach D qF (C.weaken D rF (C.discharge D general)) allIn)
              (* the two directions *)
              val truth = up thm_truth_code_is_formula
              val z = SyntaxAxiomKit.codeOf [q,r,truthCode] (List.nth (#2 biconditionalAxiom,2))
              val ax = logical z (let val iff = unf def_propositional_axiom_cert [z]
                                  in bwd iff (member (rhsOf iff) (schemaAxiom def_biconditional_axiom_cert z [q,r,truthCode] [qF,rF,truth])) end)
              val iffF = use (freshAll thm_biconditional_code_is_formula [q,r]) (both qF rF)
              val one = C.detach D (use (freshAll thm_implication_code_is_formula [implies (r,q),biconditionalCode (q,r)]) (both (sort (implies (r,q))) iffF))
                          (axiomAt D ax) forward
            in bwd (provableIff (D,biconditionalCode (q,r))) (#sequent (C.detach D iffF one backward)) end))
          val result = joinAnd [up qF,qTerm,main]
          fun claim q t = conjAll [In q formulaCodes,In (pr (q,t)) codeTermPairs,Fa vr (Impl (termInstance (x,t,p,EVar vr)) (provable (D,biconditionalCode (q,EVar vr))))]
        in exI (Ex vq (Ex vt (claim (EVar vq) (EVar vt)))) q (exI (Ex vt (claim q (EVar vt))) tq result) end)) end) end) end)
    | _ => err "thm_diagonal_lemma")
end;

val _ = List.app (ignore o ThmWithPrf.InT) [thm_diagonal_pair,thm_diagonal_unique,thm_derives_code_term_pairs,thm_diagonal_lemma];
