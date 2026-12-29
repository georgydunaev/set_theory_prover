(* T derives that two different names are different, GitLab #8554 (plan 10, step 4.4).

   BitLists                      the least class with the empty set that contains (b,n) for b in 2 and n in it,
   PairNotEmptyCode, ...         the codes of four closed formulas about pairs,
   DerivesPairFacts(D)           these, "the empty set is not set1" and "set1 is not the empty set" are provable from D,
   DerivesUnequal(D,c,d)         for all code terms s of c and t of d, the formula "s is not equal to t" is provable from D.
   [WHY] The induction goes bit by bit, and a name without its first bit is no name: so it is an induction over BitLists, which contains
   the names (thm_name_codes_are_bit_lists).
   [WHY] The formula for the first parts and the one for the second parts are two formulas: T derives the inequality of one of the parts,
   and which one depends on the names. *)
structure SyntaxInequalityKit =
struct
local
  open GlobVar ThmWithPrf SeqKit DunaevPairRules CardinalKit SyntaxCodeKit LeastClassKit SyntaxRelationKit SyntaxRuleKit SyntaxQuantifierKit SyntaxAxiomKit
       SyntaxNameKit SyntaxSchemaKit SyntaxCodeTermKit SyntaxProvabilityKit SyntaxSortKit
  val (vc,vd,vs,vt,vR) = (vari "c",vari "d",vari "s",vari "t",vari "R")
  fun relation name args = EInject (HP (TpSymbol (name,false,map lo args)))
  fun condition name symbol params bound body = PedestalDefinitions.new_pred_definition {
    name = name, params = params, extra_bound = bound, lhs = relation symbol, rhs = body }
in
  val bitLists = classConstant "BitLists"
  val bitListRules : rule list =
    [{letters = 0, premises = fn _ => [], result = fn _ => emp},
     {letters = 2, premises = fn [b,n] => [Fact (In b (num 2)),Member n] | _ => err "the rule for one bit more",
      result = fn [b,n] => pr (b,n) | _ => err "the rule for one bit more"}]
  val bitLetters = map vari ["b","n"]
  fun bitListClosed W = relation "isBitListClosed" [W]
  val bitListClosedDef = condition "def_bit_list_closed" "isBitListClosed" [vR] bitLetters
    (fn [W] => (fn names => closedFormula names bitListRules W) | _ => err "isBitListClosed")
  val bitListClosure = conjunction bitListRules (fn W => unf bitListClosedDef [W])
  val bitListsDef = PedestalDefinitions.new_class_definition {
    name = "def_bit_lists", params = [], extra_bound = [vari "z",vR],
    lhs = fn _ => bitLists, rhs = fn _ => (fn [z,W] => least bitListClosed z W | _ => err "BitLists") }

  fun unequalCode (s,t) = negationCode (codeSymbol "EqualityCode" [s,t])
  val pairNotEmptyCode = codeSymbol "PairNotEmptyCode" []
  val emptyNotPairCode = codeSymbol "EmptyNotPairCode" []
  val firstPartsCode = codeSymbol "FirstPartsDifferCode" []
  val secondPartsCode = codeSymbol "SecondPartsDifferCode" []
  local
    val [p,q,u,v] = map variableNamed ["p","q","u","v"]
    fun define name symbol names f = PedestalDefinitions.new_class_definition {
      name = name, params = [], extra_bound = [], lhs = codeSymbol symbol,
      rhs = fn _ => fn _ => List.foldr (fn (s,f) => universalCode (nameTerm s,f)) f names }
  in
    val pairNotEmptyDef = define "def_pair_not_empty_code" "PairNotEmptyCode" ["p","q"] (unequalCode (pairCode (p,q),emptySetCode))
    val emptyNotPairDef = define "def_empty_not_pair_code" "EmptyNotPairCode" ["p","q"] (unequalCode (emptySetCode,pairCode (p,q)))
    val firstPartsDef = define "def_first_parts_differ_code" "FirstPartsDifferCode" ["p","q","u","v"]
      (implicationCode (unequalCode (p,u),unequalCode (pairCode (p,q),pairCode (u,v))))
    val secondPartsDef = define "def_second_parts_differ_code" "SecondPartsDifferCode" ["p","q","u","v"]
      (implicationCode (unequalCode (q,v),unequalCode (pairCode (p,q),pairCode (u,v))))
  end
  val pairFacts = [pairNotEmptyCode,emptyNotPairCode,firstPartsCode,secondPartsCode,
                   unequalCode (tagCode 0,tagCode 1),unequalCode (tagCode 1,tagCode 0)]
  fun derivesPairFacts D = relation "DerivesPairFacts" [D]
  val pairFactsDef = premise "def_derives_pair_facts" "DerivesPairFacts" pairFacts []
  fun derivesUnequal (D,c,d) = relation "DerivesUnequal" [D,c,d]
  val derivesUnequalDef = condition "def_derives_unequal" "DerivesUnequal" [vD,vc,vd] [vs,vt]
    (fn [D,c,d] => (fn [s,t] => Fa s (Fa t (Impl (And (In (pr (c,EVar s)) codeTermPairs) (In (pr (d,EVar t)) codeTermPairs))
                                               (provable (D,unequalCode (EVar s,EVar t))))) | _ => err "DerivesUnequal")
      | _ => err "DerivesUnequal")
end
end;
val def_bit_list_closed_cert = SyntaxInequalityKit.bitListClosedDef;
val def_bit_lists_cert = SyntaxInequalityKit.bitListsDef;
val def_pair_not_empty_code_cert = SyntaxInequalityKit.pairNotEmptyDef;
val def_empty_not_pair_code_cert = SyntaxInequalityKit.emptyNotPairDef;
val def_first_parts_differ_code_cert = SyntaxInequalityKit.firstPartsDef;
val def_second_parts_differ_code_cert = SyntaxInequalityKit.secondPartsDef;
val def_derives_pair_facts_cert = SyntaxInequalityKit.pairFactsDef;
val def_derives_unequal_cert = SyntaxInequalityKit.derivesUnequalDef;

local
  open GlobVar ThmWithPrf SeqKit DunaevPairRules CardinalKit SyntaxCodeKit LeastClassKit SyntaxRelationKit SyntaxCodeTermKit SyntaxProvabilityKit SyntaxSortKit
       SyntaxImageKit SyntaxInstanceKit SyntaxMemberKit SyntaxInequalityKit
  val (va,vb,vc,vd,vs,vt,vR) = (vari "a",vari "b",vari "c",vari "d",vari "s",vari "t",vari "R")
  val elemIff = elem def_bit_lists_cert []
  fun subject m = #1 (dest_in (concl m))
in
  val thm_bit_lists_closed = DefGen.verify "thm_bit_lists_closed"
    (leastClosed bitLetters bitListRules (bitListClosed,bitListClosure,elemIff,bitLists,vR)
      (fn i => fn _ => fn facts => if i = 0 then emptySet else pairIsSet (in_set (hd facts)) (in_set (List.nth (facts,1)))))
  val thm_bit_lists_induction = law1 "thm_bit_lists_induction" vR (fn W =>
    suppose [] (bitListClosed W) (leastInduction elemIff bitLists W))
  fun longer bit n = apply bitListClosure thm_bit_lists_closed bitLists 1 [subject bit,subject n] [bit,n]
  val thm_name_codes_are_bit_lists = DefGen.verify "thm_name_codes_are_bit_lists"
    (use (freshAll thm_name_codes_induction [bitLists])
      (NameClosureKit.nameClosedI [] bitLists (apply bitListClosure thm_bit_lists_closed bitLists 0 [] [])
        (fn n :: bits => List.foldr (fn (b,r) => longer b r) n bits | [] => err "thm_name_codes_are_bit_lists")))

  local
    val [b,n] = bitLetters
    fun parts c = conjAll [In (EVar b) (num 2),In (EVar n) bitLists,Eq c (pr (EVar b,EVar n))]
    fun second c x = case Truth_Expression_subst (lo x) Nat.zero b (parts c) of SOME f => Ex n f | NONE => err "lem_bit_list_cases"
    fun split c = Or (Eq c emp) (Ex b (Ex n (parts c)))
  in
    val lem_bit_list_cases = law1 "lem_bit_list_cases" vc (fn c =>
      suppose [] (In c bitLists) (fn m =>
        let
          val v = DefGen.fresh_var ()
          val W = CKappa (ClassBound v (And (In (EVar v) bitLists) (split (EVar v))))
          fun into' m th = bwd (kappa_iff W (subject m)) (andI (in_set m) (andI m th))
          val closed = closedI bitLetters bitListRules bitListClosure [] W (fn i => fn ts => fn facts =>
            if i = 0 then into' (apply bitListClosure thm_bit_lists_closed bitLists 0 [] []) (orI1 (Ex b (Ex n (parts emp))) (eqRefl [] emp))
            else
              let
                val [x,y] = ts val bit = hd facts
                val rest = andE1 (andE2 (fwd (kappa_iff W y) (List.nth (facts,1))))
                val z = pr (x,y)
                val th = exI (Ex b (Ex n (parts z))) x (exI (second z x) y (joinAnd [bit,rest,eqRefl (gl_of bit) z]))
              in into' (longer bit rest) (orI2 (Eq z emp) th) end)
        in andE2 (andE2 (fwd (kappa_iff W c) (into (use (freshAll thm_bit_lists_induction [W]) closed) m))) end))
  end

  (* DerivesUnequal(D,c,d), from  prove first second : Provable(D,<s is not equal to t>)  for the code terms s of c and t of d *)
  local
    fun unequalI gl (D,c,d) prove =
      bwd (unf def_derives_unequal_cert [D,c,d]) (generalize vs (fn s => generalize vt (fn t =>
        suppose gl (And (isCodeTerm (c,s)) (isCodeTerm (d,t))) (fn h => prove (andE1 h) (andE2 h)))))
    fun unequalAt (D,c,d) fact first second =
      use (allE (at (fwd (unf def_derives_unequal_cert [D,c,d]) fact) first) [termOf first,termOf second]) (both first second)
    and termOf m = #2 (pairParts (subject m))
    (* number i of pairFacts, where the code of a formula with a quantifier is replaced by its definition *)
    fun fact D i steps =
      let val th = List.nth (splitAnd (length pairFacts) (fwd (unf def_derives_pair_facts_cert [D]) steps),i)
          val certs = [def_pair_not_empty_code_cert,def_empty_not_pair_code_cert,def_first_parts_differ_code_cert,def_second_parts_differ_code_cert]
      in if i >= length certs then th else
           let val def = unf (List.nth (certs,i)) [] in rw def (provable (D,#2 (dest_eq (concl def)))) th end end
    fun move eq f goal th = let val (t,u) = dest_eq (concl eq) in rw (eqSym eq) goal (at th eq) end
    val gone = "a wrong list of facts"
    fun unequal (D,s,t) = provable (D,unequalCode (s,t))
    (* e : s = s', e' : t = t', th : Provable(D,<s' is not equal to t'>) ==> the same for s and t *)
    fun moved D e e' th =
      let val (s,_) = dest_eq (concl e) and (t,t') = dest_eq (concl e')
      in rw (eqSym e') (unequal (D,s,t)) (rw (eqSym e) (unequal (D,s,t')) th) end
    val emptyTerm = ruleAt 0 [] []
    fun partOf 2 (first,_) = first | partOf _ (_,second) = second
    (* the pairs (a,b) and (c,d), from the inequality of one of their parts; i is its place in pairFacts *)
    fun partsDiffer name i = law name [vD,va,vb,vc,vd] (fn [D,a,b,c,d] =>
        suppose [] (And (derivesPairFacts D) (derivesUnequal (D,partOf i (a,b),partOf i (c,d)))) (fn h =>
          unequalI (gl_of h) (D,pr (a,b),pr (c,d)) (fn m => fn m' =>
            takeApart m (fn (s1,s2,e) => takeApart (at m' e) (fn (t1,t2,e') =>
              let
                val (h,s1,s2,e) = (at h e',at s1 e',at s2 e',at e e')
                val part = unequalAt (D,partOf i (a,b),partOf i (c,d)) (andE2 h) (partOf i (s1,s2)) (partOf i (t1,t2))
                val goal = unequalCode (pairCode (termOf s1,termOf s2),pairCode (termOf t1,termOf t2))
              in moved D e e' (derive (gl_of e') D [] (map closedTerm [s1,s2,t1,t2]) (fact D i (andE1 h)) [part] goal) end))))
      | _ => err name)
  in
    val thm_derives_first_parts_unequal = partsDiffer "thm_derives_first_parts_unequal" 2
    val thm_derives_second_parts_unequal = partsDiffer "thm_derives_second_parts_unequal" 3
    val thm_derives_pair_not_empty = law3 "thm_derives_pair_not_empty" (vD,va,vb) (fn D => fn a => fn b =>
      suppose [] (derivesPairFacts D) (fn h => unequalI (gl_of h) (D,pr (a,b),emp) (fn m => fn m' =>
        takeApart m (fn (s1,s2,e) =>
          let val goal = unequalCode (pairCode (termOf s1,termOf s2),emptySetCode)
          in moved D e (sameTerm (at m' e) (lift (gl_of e) emptyTerm))
               (derive (gl_of e) D [] (map closedTerm [s1,s2]) (fact D 0 (at h e)) [] goal) end))))
    val thm_derives_empty_not_pair = law3 "thm_derives_empty_not_pair" (vD,va,vb) (fn D => fn a => fn b =>
      suppose [] (derivesPairFacts D) (fn h => unequalI (gl_of h) (D,emp,pr (a,b)) (fn m' => fn m =>
        takeApart m (fn (s1,s2,e) =>
          let val goal = unequalCode (emptySetCode,pairCode (termOf s1,termOf s2))
          in moved D (sameTerm (at m' e) (lift (gl_of e) emptyTerm)) e
               (derive (gl_of e) D [] (map closedTerm [s1,s2]) (fact D 1 (at h e)) [] goal) end))))
    val thm_derives_bits_unequal = law3 "thm_derives_bits_unequal" (vD,vb,vc) (fn D => fn b => fn c =>
      suppose [] (conjAll [derivesPairFacts D,In b (num 2),In c (num 2),Neg (Eq b c)]) (fn h =>
        case splitAnd 4 h of
          [steps,bIn,cIn,different] =>
            let
              val goal = derivesUnequal (D,b,c)
              (* e : b = seti, e' : c = setj *)
              fun both' (i,e) (j,e') =
                let val e = at e e' and gl = gl_of e'
                in if i = j then botE (negE (at different e') (eqTrans e (eqSym e'))) goal
                   else rw (eqSym e') goal (rw (eqSym e) (derivesUnequal (D,b,num j))
                     (unequalI gl (D,num i,num j) (fn m => fn m' =>
                        moved D (sameTerm m (lift (gl_of m) (tagTerm i))) (sameTerm m' (lift (gl_of m) (tagTerm j)))
                          (at (fact D (4 + i) steps) m)))) end
            in bitCases bIn goal (fn i => fn e => bitCases (at cIn e) goal (fn j => fn e' => both' (i,e) (j,e'))) end
        | _ => err gone))

    (* two different bit lists, by induction on the first: their first bits differ, or the rest *)
    val thm_derives_bit_lists_unequal = law3 "thm_derives_bit_lists_unequal" (vD,vc,vd) (fn D => fn c => fn d =>
      suppose [] (derivesPairFacts D) (fn steps =>
        suppose (gl_of steps) (conjAll [In c bitLists,In d bitLists,Neg (Eq c d)]) (fn h =>
          let
            val (v,w) = (DefGen.fresh_var (),DefGen.fresh_var ())
            fun P x = Fa w (Impl (And (In (EVar w) bitLists) (Neg (Eq x (EVar w)))) (derivesUnequal (D,x,EVar w)))
            val W = CKappa (ClassBound v (P (EVar v)))
            (* P(x), from  empty e : P for w = the empty set,  pair (bit,n,e) : P for w = (b,n) *)
            fun byCases gl x setX empty pair =
              bwd (kappa_iff W x) (andI (lift gl setX) (allI w (suppose gl (And (In (EVar w) bitLists) (Neg (Eq x (EVar w)))) (fn h =>
                let
                  val y = EVar w and goal = derivesUnequal (D,x,EVar w)
                  val either = use (freshAll lem_bit_list_cases [y]) (andE1 h)
                  val (l,r) = dest_or (concl either) and gl = gl_of h
                  val e = hyp (l :: gl) l
                in orE either (rw (eqSym e) goal (empty (at (andE2 h) e) e))
                     (choose (hyp (r :: gl) r) (fn _ => fn ex => choose ex (fn _ => fn fact =>
                       case splitAnd 3 fact of
                         [bit,n,e] => rw (eqSym e) goal (pair (at (andE2 h) e) (bit,n,e))
                       | _ => err gone))) end))))
            val closed = closedI bitLetters bitListRules bitListClosure (gl_of steps) W (fn i => fn ts => fn facts =>
              if i = 0 then
                byCases (gl_of steps) emp emptySet
                  (fn different => fn e => botE (negE different (eqSym e)) (derivesUnequal (D,emp,emp)))
                  (fn _ => fn (bit,n,e) => use (freshAll thm_derives_empty_not_pair [D,subject bit,subject n]) (at steps e))
              else
                let
                  val [a,m] = ts val (aIn,mIn) = (hd facts,List.nth (facts,1))
                in byCases (gl_of aIn) (pr (a,m)) (pairIsSet (in_set aIn) (in_set mIn))
                  (fn _ => fn e => use (freshAll thm_derives_pair_not_empty [D,a,m]) (at steps e))
                  (fn different => fn (bit,n,e) =>
                    let
                      val (b,n') = (subject bit,subject n) and gl = gl_of e
                      val goal = derivesUnequal (D,pr (a,m),pr (b,n'))
                      val same = Eq a b
                      val sameHere = hyp (same :: gl) same and notSame = hyp (Neg same :: gl) (Neg same)
                      fun byPart th fact = use (freshAll th [D,a,m,b,n']) (andI (at steps fact) fact)
                      val restDiffers = negI
                        (let val eq = hyp (Eq m n' :: same :: gl) (Eq m n')
                             val pairs = use (use (freshAll lem_dunaev_pair_equal [a,m,b,n']) (at sameHere eq)) eq
                         in negE (at different eq) (eqTrans pairs (eqSym (at e eq))) end)
                      val ih = allE (andE2 (fwd (kappa_iff W m) (at mIn sameHere))) [n']
                    in cases gl same
                         (byPart thm_derives_second_parts_unequal (use ih (andI (at n sameHere) restDiffers)))
                         (byPart thm_derives_first_parts_unequal
                           (use (freshAll thm_derives_bits_unequal [D,a,b]) (joinAnd [at steps notSame,at aIn notSame,at bit notSame,notSame]))) end) end)
            val sub = use (freshAll thm_bit_lists_induction [W]) closed
            val all = andE2 (fwd (kappa_iff W c) (into sub (andE1 h)))
          in use (allE all [d]) (andE2 h) end)))

    (* two different names *)
    val thm_derives_names_unequal = law3 "thm_derives_names_unequal" (vD,vc,vd) (fn D => fn c => fn d =>
      suppose [] (derivesPairFacts D) (fn steps =>
        suppose (gl_of steps) (conjAll [In c nameCodes,In d nameCodes,Neg (Eq c d)]) (fn h =>
          use (use (freshAll thm_derives_bit_lists_unequal [D,c,d]) (at steps h))
            (joinAnd [into thm_name_codes_are_bit_lists (andE1 h),into thm_name_codes_are_bit_lists (andE1 (andE2 h)),andE2 (andE2 h)]))))
  end
end;

(* [WHY] As in syntax_codes.ML: step 4 is about facts that T proves, so these facts must hold in T. *)
val _ = List.app (ignore o ThmWithPrf.InT)
  let open SyntaxMemberKit
  in [thm_code_term_closed,lem_one_bit_longer_code_closed,thm_derives_member_by_term,thm_derives_included,thm_derives_pair,
      thm_derives_unary,thm_derives_binary,thm_derives_ternary,lem_derives_bit,thm_derives_one_bit_longer,
      thm_derives_name_codes,thm_derives_variable_codes,thm_derives_term_codes,thm_derives_formula_codes,thm_derives_argument_codes,
      thm_bit_lists_closed,thm_bit_lists_induction,thm_name_codes_are_bit_lists,lem_bit_list_cases,
      thm_derives_first_parts_unequal,thm_derives_second_parts_unequal,thm_derives_pair_not_empty,thm_derives_empty_not_pair,
      thm_derives_bits_unequal,thm_derives_bit_lists_unequal,thm_derives_names_unequal] end;

(* The closed formulas whose codes are in the premises of step 4 (DerivesSyntaxSteps, ..., DerivesClosure), each with its proof in T.
   [WHY] The premises speak about codes that are defined by their shape. check code th checks that the code in a premise is the code of the
   theorem th by the rule EncAx. It keeps both: step 4.10 (program/experiments/mktd1_closure_list.ML) proves the premises from these proofs. *)
structure SyntaxClosedFormulaKit =
struct
local
  open ThmWithPrf SeqKit SyntaxCodeKit SyntaxEncodingKit SyntaxImageKit
in
  val proved = ref ([] : (Class.Expression * Thm) list)                                                                 (* the last one first *)
  fun check code th =
    let val _ = ThmWithPrf.InT th
        val coded = #2 (dest_eq (concl (evaluate (encFormula (concl th)))))
    in if null (gl_of th) andalso coded = #2 (dest_eq (concl (written code))) then proved := (code,th) :: !proved
       else err "a premise is not the code of its formula" end
end
end;

(* The premises DerivesSyntaxSteps(D) and DerivesPairFacts(D). *)
local
  open GlobVar ThmWithPrf SeqKit DunaevPairRules CardinalKit SyntaxCodeKit SyntaxCodeTermKit SyntaxEncodingKit SyntaxSortKit SyntaxStepKit SyntaxImageKit SyntaxInstanceKit
       SyntaxMemberKit SyntaxInequalityKit
  val names = map vari ["p","q","u"]
  (* tagCode 0 is the code term of the empty set, so the tag 0 is written as the empty set *)
  fun atTags (Tag 0) = Empty | atTags (Pair (a,b)) = Pair (atTags a,atTags b) | atTags s = s
  fun all vs th = List.foldr (fn (v,t) => allI v t) th vs
  (* |- if f1, then if f2, ...: prove [f1,f2,...] *)
  fun suppositions fs prove =
    let fun go gl [] = prove (map (hyp gl) fs)
          | go gl (f :: rest) = impI (go (f :: gl) rest)
    in go [] fs end
  val formation = SyntaxClosureKit.syntaxStepsOf leastClasses thm_syntax_codes_closed
  fun stepTheorem i =
    let
      val {domain,shape,result} = List.nth (syntaxSteps,i)
      val vs = List.take (names,length domain) val ts = map EVar vs
      val goal = In (fill ts (atTags shape)) (sortClass leastClasses result)
      val th = suppositions (ListPair.map (fn (t,s) => In t (sortClass leastClasses s)) (ts,domain)) (fn facts =>
        let val step = List.nth (formation,i)
            val th = if null facts then step else use (allE step ts) (ClosureKit.joinAnd facts)
        in if concl th = goal then th else rw zero goal th end)
    in all vs th end
  val nameClosure = fwd (unf def_name_closed_cert [nameCodes]) thm_name_codes_closed
  fun inclusion sub = let val (A,_) = dest_sub (concl sub) val v = hd names
                      in all [v] (suppositions [In (EVar v) A] (fn facts => into sub (hd facts))) end
  val [p,q,u,v] = map vari ["p","q","u","v"]
  val (P,Q,U,V) = (EVar p,EVar q,EVar u,EVar v)
  val vN = vari "N"
  val zeroInTwo = rw zero (In emp (num 2)) (memberOfNumeral 0 2)
  val bitStep = all [vN,p,q] (suppositions [In P (num 2),In Q (EVar vN)] (fn [b,n] => NameClosureKit.longerI (b,n) | _ => err "bitStep"))
  val notEmpty = freshAll DunaevPair.not_empty [P,Q]
  val differentBits = rw zero (Neg (Eq emp (num 1))) (use (freshAll lem_member_not_equal [num 0,num 1]) (memberOfNumeral 0 1))
  fun turned th = let val (a,b) = dest_eq (case concl th of EInject (HP (TpNeg f)) => f | _ => err "turned")
                  in negI (negE (lift [Eq b a] th) (eqSym (Ident Fau (Eq b a)))) end
  fun partsDiffer (a,c) pick =
    let val equal = Eq (pr (P,Q)) (pr (U,V))
    in all [p,q,u,v] (suppositions [Neg (Eq a c)] (fn facts =>
         let val e = hyp (equal :: gl_of (hd facts)) equal
             val parts = equalParts e
         in negI (negE (at (hd facts) e) (pick parts)) end)) end
  val variableTheorem = all [p] (suppositions [In P nameCodes] (fn facts => use (freshAll lem_variable_code [P]) (hd facts)))
  fun definedBy cert = #2 (dest_eq (concl (unf cert [])))
in
  val _ = List.app (fn (th,code) => SyntaxClosedFormulaKit.check code th)
    (ListPair.zip (List.tabulate (length syntaxSteps,stepTheorem),map stepCode syntaxSteps)
     @ ListPair.zip ([andE1 nameClosure,zeroInTwo,memberOfNumeral 1 2,bitStep,inclusion (andE2 nameClosure)],nameSteps)
     @ [(variableTheorem,variableStep),
        (all [p,q] notEmpty,definedBy def_pair_not_empty_code_cert),(all [p,q] (turned notEmpty),definedBy def_empty_not_pair_code_cert),
        (partsDiffer (P,U) andE1,definedBy def_first_parts_differ_code_cert),(partsDiffer (Q,V) andE2,definedBy def_second_parts_differ_code_cert),
        (differentBits,unequalCode (tagCode 0,tagCode 1)),(turned differentBits,unequalCode (tagCode 1,tagCode 0))])
end;

fun bit_list_closed_def_entry_fm () = PedestalDefinitions.def_formula def_bit_list_closed_cert;
fun bit_lists_def_entry_fm () = PedestalDefinitions.def_formula def_bit_lists_cert;
fun pair_not_empty_code_def_entry_fm () = PedestalDefinitions.def_formula def_pair_not_empty_code_cert;
fun empty_not_pair_code_def_entry_fm () = PedestalDefinitions.def_formula def_empty_not_pair_code_cert;
fun first_parts_differ_code_def_entry_fm () = PedestalDefinitions.def_formula def_first_parts_differ_code_cert;
fun second_parts_differ_code_def_entry_fm () = PedestalDefinitions.def_formula def_second_parts_differ_code_cert;
fun derives_pair_facts_def_entry_fm () = PedestalDefinitions.def_formula def_derives_pair_facts_cert;
fun derives_unequal_def_entry_fm () = PedestalDefinitions.def_formula def_derives_unequal_cert;
