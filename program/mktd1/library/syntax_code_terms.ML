(* Code terms, GitLab #8551 (plan 10, step 4.1).

   A code is a set built from the empty set, the tags set1, set2, ... and pairs.  A code term of the code c is the code of a
   closed class term that denotes c and is built from the terms for these sets:
   EmptySetCode           the code of the term for the empty set,
   NumeralCode(n)         the code of the numeral whose digits are the name with the code n,
   PairCode(s,t)          the code of the pair of the terms with the codes s and t,
   isCodeTermClosed(R)    R contains the pairs <c,t> of the empty set and the tags, and is closed under pairs,
   CodeTermPairs          the least such class: the pairs <c,t> with t a code term of c.
   [WHY] A relation, not a function on codes: it is a least class as SubstitutionPairs is, and so has the same induction.
   [WHY] set0 has no rule of its own: it is the empty set, and with a second code term thm_code_term_unique would be false.
   A pair is neither empty (lem_dunaev_pair_not_empty) nor a later numeral (lem_dunaev_pair_no_empty_member). *)
use "mktd1/library/syntax_encoding.ML";
structure SyntaxCodeTermKit =
struct
local
  open GlobVar ThmWithPrf SeqKit SyntaxCodeKit ClosureKit LeastClassKit SyntaxNameKit SyntaxSchemaKit
  val vR = vari "R"
  val operatorTag = num (tagOf "operator")
  val emptySetString = case emp of EInject (HC (CpSymbol (s,_,_))) => s | _ => err "the symbol of the empty set"
  val pairString = case pr (emp,emp) of EInject (HC (CpSymbol (s,_,_))) => s | _ => err "the symbol of the pair"
in
  (* Definitions of codes: what the files on codes need to state them. *)
  structure CodeDefinitions =
  struct
    fun operatorCode name ts = pr (operatorTag,pr (name,listOf ts))
    fun symbolString t = case t of EInject (HC (CpSymbol (s,_,_))) => s | _ => err "the symbol of a class"
    (* DerivesSteps -> _derives_steps *)
    fun snake symbol = String.translate (fn c => if Char.isUpper c then "_" ^ str (Char.toLower c) else str c) symbol
    fun relation name args = EInject (HP (TpSymbol (name,false,map lo args)))
    fun condition name symbol params bound body = PedestalDefinitions.new_pred_definition {
      name = name, params = params, extra_bound = bound, lhs = relation symbol, rhs = body }
    fun defineClass name symbol vs body = PedestalDefinitions.new_class_definition {
      name = name, params = vs, extra_bound = [], lhs = codeSymbol symbol, rhs = fn ts => fn _ => body ts }
    (* The definitions of one file: define takes the name from the symbol, defineAs a given one, and defined () is the list of
       them for defineCodes (syntax_code_images.ML), the newest first. *)
    fun table () =
      let
        val certs = ref ([] : (string * PedestalDefinitions.def_cert) list)
        fun defineAs name symbol vs body =
          let val cert = defineClass name symbol vs body in certs := (symbol,cert) :: !certs; cert end
      in {defineAs = defineAs, define = fn symbol => defineAs ("def" ^ snake symbol) symbol, defined = fn () => !certs} end
  end
  val operatorCode = CodeDefinitions.operatorCode
  val emptySetCode = codeSymbol "EmptySetCode" []
  fun numeralCode n = codeSymbol "NumeralCode" [n]
  fun pairCode (s,t) = codeSymbol "PairCode" [s,t]
  val codeTermPairs = codeSymbol "CodeTermPairs" []
  val lastTag = length enc_formers - 1
  (* the name whose letters are the digits of k *)
  fun digits k = nameTerm (Int.toString k)
  (* the symbol of the numeral k is this string before the digits of k *)
  val numeralString = "set"
  val _ = List.app (fn k => case num k of
      EInject (HC (CpSymbol (s,_,_))) => if s = numeralString ^ Int.toString k then () else err ("the symbol of the numeral is " ^ s)
    | _ => err "the symbol of a numeral") (List.tabulate (lastTag + 1,fn k => k))
  local
    val define = CodeDefinitions.defineClass
  in
    val emptySetDef = define "def_empty_set_code" "EmptySetCode" [] (fn _ => operatorCode (nameTerm emptySetString) [])
    val numeralDef = define "def_numeral_code" "NumeralCode" [vn]
      (fn [n] => operatorCode (nameTermBefore n numeralString) [] | _ => err "NumeralCode arity")
    val pairDef = define "def_pair_code" "PairCode" [vari "s",vari "t"] (operatorCode (nameTerm pairString))
  end

  (* the rules: the empty set, the tags 1, 2, ... at their places, the pair *)
  val pairPlace = lastTag + 1
  val letters = map vari ["a","b","s","t"]
  val codeTermRules : rule list =
    {letters = 0, premises = fn _ => [], result = fn _ => pr (emp,emptySetCode)}
    :: List.tabulate (lastTag,fn i => {letters = 0, premises = fn _ => [], result = fn _ => pr (num (i + 1),numeralCode (digits (i + 1)))})
    @ [{letters = 4,
        premises = fn [a,b,s,t] => [Member (pr (a,s)),Member (pr (b,t))] | _ => err "the rule for pairs",
        result = fn [a,b,s,t] => pr (pr (a,b),pairCode (s,t)) | _ => err "the rule for pairs"}]
  fun ruleClause names W i = Rule (ruleFormula names W (List.nth (codeTermRules,i)),i)
  (* [WHY] The rules for the tags in groups: one conjunction of all would exceed the limit of a statement, 160 symbols. *)
  fun numeralClauses (first,last) W = List.tabulate (last - first + 1,fn i => ruleClause [] W (first + i))
  fun numeralGroup name symbol places =
    (predicate {name = name,symbol = symbol,params = [vR],bound = [],
       body = fn [W] => (fn _ => clausesFormula (numeralClauses places W)) | _ => err symbol},places)
  val numeralGroups =
    [numeralGroup "def_numeral_codes_1_to_6" "hasNumeralCodes1To6" (1,6),
     numeralGroup "def_numeral_codes_7_to_11" "hasNumeralCodes7To11" (7,11),
     numeralGroup "def_numeral_codes_12_to_16" "hasNumeralCodes12To16" (12,16),
     numeralGroup "def_numeral_codes_17_to_21" "hasNumeralCodes17To21" (17,21),
     numeralGroup "def_numeral_codes_22_to_26" "hasNumeralCodes22To26" (22,26)]
  val _ = if List.concat (map (fn (_,(m,n)) => List.tabulate (n - m + 1,fn i => m + i)) numeralGroups) = List.tabulate (lastTag,fn i => i + 1)
          then () else err "syntax_code_terms.ML: the groups of numerals are not the tags of enc_formers"
  fun codeTermClauses names W =
    [ruleClause [] W 0] @ map (fn (p,places) => Group (p,[W],numeralClauses places W)) numeralGroups
    @ [ruleClause names W pairPlace]
  val codeTermClosedDef = predicate {name = "def_code_term_closed",symbol = "isCodeTermClosed",params = [vR],bound = letters,
    body = fn [W] => (fn names => clausesFormula (codeTermClauses names W)) | _ => err "isCodeTermClosed"}
  fun codeTermClosed W = #at codeTermClosedDef [W]
  val codeTermClosure = byClauses (fn _ => NONE) letters codeTermRules
    (fn W => Group (codeTermClosedDef,[W],codeTermClauses letters W))
  val codeTermPairsDef = PedestalDefinitions.new_class_definition {
    name = "def_code_term_pairs", params = [], extra_bound = [vari "z",vR],
    lhs = fn _ => codeTermPairs, rhs = fn _ => (fn [z,W] => least codeTermClosed z W | _ => err "CodeTermPairs binders") }
end
end;
val def_empty_set_code_cert = SyntaxCodeTermKit.emptySetDef;
val def_numeral_code_cert = SyntaxCodeTermKit.numeralDef;
val def_pair_code_cert = SyntaxCodeTermKit.pairDef;
local fun group i = #cert (#1 (List.nth (SyntaxCodeTermKit.numeralGroups,i))) in
  val def_numeral_codes_1_to_6_cert = group 0
  val def_numeral_codes_7_to_11_cert = group 1
  val def_numeral_codes_12_to_16_cert = group 2
  val def_numeral_codes_17_to_21_cert = group 3
  val def_numeral_codes_22_to_26_cert = group 4
end;
val def_code_term_closed_cert = #cert SyntaxCodeTermKit.codeTermClosedDef;
val def_code_term_pairs_cert = SyntaxCodeTermKit.codeTermPairsDef;

(* ---- code terms are codes of terms; CodeTermPairs is closed, and has induction ---- *)
local
  open GlobVar ThmWithPrf SeqKit DunaevPairRules CardinalKit SyntaxCodeKit LeastClassKit SyntaxRelationKit SyntaxRelationClosureKit SyntaxNameKit SyntaxSchemaKit
       SyntaxCodeTermKit
  val lettersOf = ClosureKit.lettersOf
  val (vs,vt,vc,vR) = (vari "s",vari "t",vari "c",vari "R")
  fun subject m = #1 (dest_in (concl m))
  fun stepOf former sorts = SyntaxClosureKit.stepNumber former sorts
  val emptyList = SyntaxClosureKit.argumentStepNumber 0 and longerList = SyntaxClosureKit.argumentStepNumber 1
  val operator = stepOf "operator" [Name,Arguments]
  val formationSteps = SyntaxClosureKit.syntaxStepsOf leastClasses thm_syntax_codes_closed
  fun formed i [] = List.nth (formationSteps,i)
    | formed i facts = use (allE (List.nth (formationSteps,i)) (map subject facts)) (joinAnd facts)
  (* the code of a symbol with the arguments in facts *)
  fun operatorTerm gl name facts =
    formed operator [name,List.foldr (fn (f,l) => formed longerList [f,l]) (lift gl (formed emptyList [])) facts]
  (* the same in NotFreeCodes(x): a fact is t in TermCodes and t in NotFreeCodes(x) *)
  fun notFreeOperator x gl name facts =
    let
      val closed = lift gl (allE thm_not_free_codes_closed [x])
      fun step i ts parts = apply (notFreeClosure x) closed (notFreeCodes x) i ts parts
      fun list [] = (lift gl (formed emptyList []),step emptyList [] [])
        | list ((f,n) :: rest) =
            let val (l,m) = list rest in (formed longerList [f,l],step longerList [subject f,subject l] [f,l,n,m]) end
      val (l,m) = list facts
    in step operator [subject name,subject l] [name,l,m] end
  val emptySetName = nameMember (case emp of EInject (HC (CpSymbol (s,_,_))) => s | _ => err "the symbol of the empty set")
  (* [WHY] Named (#29), as the code terms of the numerals below: every proof about code terms of pairs uses it. *)
  val pairName = nameMemberAs "lem_pair_symbol_is_name" (case pr (emp,emp) of EInject (HC (CpSymbol (s,_,_))) => s | _ => err "the symbol of the pair")
  fun fold def args K th = rw (eqSym (unf def args)) (In (#1 (dest_eq (concl (unf def args)))) K) th
  fun freeOf x t = In t (notFreeCodes x)
in
  val lem_empty_set_code_is_term = DefGen.verify "lem_empty_set_code_is_term"
    (fold def_empty_set_code_cert [] termCodes (operatorTerm [] emptySetName []))
  val lem_numeral_code_is_term = law1 "lem_numeral_code_is_term" vn (fn n =>
    suppose [] (In n nameCodes) (fn m =>
      fold def_numeral_code_cert [n] termCodes (operatorTerm (gl_of m) (nameMemberBefore m numeralString) [])))
  val lem_pair_code_is_term = law2 "lem_pair_code_is_term" (vs,vt) (fn s => fn t =>
    suppose [] (And (In s termCodes) (In t termCodes)) (fn h =>
      fold def_pair_code_cert [s,t] termCodes (operatorTerm (gl_of h) (at pairName h) [andE1 h,andE2 h])))

  val lem_empty_set_code_not_free = law1 "lem_empty_set_code_not_free" vx (fn x =>
    fold def_empty_set_code_cert [] (notFreeCodes x) (notFreeOperator x [] emptySetName []))
  val lem_numeral_code_not_free = law2 "lem_numeral_code_not_free" (vx,vn) (fn x => fn n =>
    suppose [] (In n nameCodes) (fn m =>
      fold def_numeral_code_cert [n] (notFreeCodes x) (notFreeOperator x (gl_of m) (nameMemberBefore m numeralString) [])))
  val lem_pair_code_not_free = law3 "lem_pair_code_not_free" (vx,vs,vt) (fn x => fn s => fn t =>
    suppose [] (conjAll [In s termCodes,In t termCodes,freeOf x s,freeOf x t]) (fn h =>
      case splitAnd 4 h of
        [sT,tT,sN,tN] => fold def_pair_code_cert [s,t] (notFreeCodes x) (notFreeOperator x (gl_of h) (at pairName h) [(sT,sN),(tT,tN)])
      | _ => err "lem_pair_code_not_free"))

  (* the i-th pair of the rules is a set, from its premises *)
  (* m : (a,b) in K ==> a set /\ b set *)
  fun partSets m = partsAreSets (in_set m)
  val numeralCodeTerms = List.tabulate (pairPlace - 1,fn i => let val k = Int.toString (i + 1) in
    DefGen.verify ("lem_code_term_of_" ^ k) (use (allE lem_numeral_code_is_term [digits (i + 1)]) (nameMember k)) end)
  fun numeralCodeTerm k = List.nth (numeralCodeTerms,k - 1)
  fun rulePairSet i facts =
    if i = 0 then pairIsSet emptySet (in_set lem_empty_set_code_is_term)
    else if i < pairPlace then pairIsSet (numeralSet i) (in_set (numeralCodeTerm i))
    else
      let
        val (first,second) = (partSets (hd facts),partSets (List.nth (facts,1)))
        val (setS,setT) = (andE2 first,andE2 second)
        val gl = gl_of first
        val code = pairIsSet (lift gl (numeralSet (tagOf "operator")))
                     (pairIsSet (lift gl (in_set pairName)) (pairIsSet setS (pairIsSet setT (lift gl emptySet))))
        val def = unf def_pair_code_cert [valOf (setPart (concl setS)),valOf (setPart (concl setT))]
      in pairIsSet (pairIsSet (andE1 first) (andE1 second)) (rw (eqSym def) (Set (#1 (dest_eq (concl def)))) code) end
  local val elemIff = elem def_code_term_pairs_cert [] in
    val thm_code_term_pairs_closed = DefGen.verify "thm_code_term_pairs_closed"
      (leastClosed letters codeTermRules (codeTermClosed,codeTermClosure,elemIff,codeTermPairs,vR)
        (fn i => fn _ => fn facts => rulePairSet i facts))
    val thm_code_term_pairs_induction = law1 "thm_code_term_pairs_induction" vR (fn W =>
      suppose [] (codeTermClosed W) (leastInduction elemIff codeTermPairs W))
  end

  local
    val (va,vb,vu) = (vari "a",vari "b",vari "u")
    fun isCodeTerm ct = In (pr ct) codeTermPairs
    fun ruleAt i ts facts = apply codeTermClosure thm_code_term_pairs_closed codeTermPairs i ts facts
    (* P(c,t) for every pair in CodeTermPairs, by induction: prove i ts facts is P at the pair of the rule i, from P at its premises *)
    fun forCodeTerms P prove =
      let
        val (v,c,t) = (DefGen.fresh_var (),DefGen.fresh_var (),DefGen.fresh_var ())
        val W = CKappa (ClassBound v (Fa c (Fa t (Impl (Eq (EVar v) (pr (EVar c,EVar t))) (P (EVar c,EVar t))))))
        fun out m =
          let val z = subject m val (a,b) = pairParts z
          in use (allE (andE2 (fwd (kappa_iff W z) m)) [a,b]) (eqRefl (gl_of m) z) end
        fun into' (a,b) setZ th =
          let val z = pr (a,b)
              val all = allI c (allI t (suppose (gl_of th) (Eq z (pr (EVar c,EVar t))) (fn e =>
                let val same = equalParts e
                in rw (andE2 same) (P (EVar c,EVar t)) (rw (andE1 same) (P (EVar c,b)) (at th e)) end)))
          in bwd (kappa_iff W z) (andI (lift (gl_of th) setZ) all) end
        val closed = closedI letters codeTermRules codeTermClosure [] W (fn i => fn ts => fn facts =>
          let val z = #result (List.nth (codeTermRules,i)) ts
              val ab = pairParts z
          in into' ab (rulePairSet i facts) (prove i ts (map out facts)) end)
        val sub = use (allE thm_code_term_pairs_induction [W]) closed
      in fn m => out (into sub m) end
    fun codeFact i = if i = 0 then lem_empty_set_code_is_term else numeralCodeTerm i
    (* e : c = (a,b) ==> Bot, for c the empty set (i = 0) or the tag i *)
    fun noPair i e = if i = 0 then emptyIsNoPair e else numeralIsNoPair i e
  in
    (* a code term is the code of a term *)
    val thm_code_term_is_term = law2 "thm_code_term_is_term" (vc,vt) (fn c => fn t =>
      suppose [] (isCodeTerm (c,t)) (forCodeTerms (fn (_,t) => In t termCodes) (fn i => fn ts => fn facts =>
        if i < pairPlace then codeFact i
        else use (allE lem_pair_code_is_term (List.drop (ts,2))) (joinAnd facts))))

    (* no name is free in a code term *)
    val thm_code_term_not_free = law3 "thm_code_term_not_free" (vx,vc,vt) (fn x => fn c => fn t =>
      suppose [] (isCodeTerm (c,t)) (fn m =>
        andE2 (forCodeTerms (fn (_,t) => And (In t termCodes) (In t (notFreeCodes x))) (fn i => fn ts => fn facts =>
          if i = 0 then andI lem_empty_set_code_is_term (allE lem_empty_set_code_not_free [x])
          else if i < pairPlace then
            andI (numeralCodeTerm i) (use (allE lem_numeral_code_not_free [x,digits i]) (nameMember (Int.toString i)))
          else
            let val (f,g) = (hd facts,List.nth (facts,1)) val (s,t) = (List.nth (ts,2),List.nth (ts,3))
            in andI (use (allE lem_pair_code_is_term [s,t]) (andI (andE1 f) (andE1 g)))
                    (use (allE lem_pair_code_not_free [x,s,t]) (joinAnd [andE1 f,andE1 g,andE2 f,andE2 g])) end) m)))

    (* a code term of a pair is the code of the pair of a code term of the first and one of the second part *)
    local
      fun second (a,b,t) s = Ex vu (conjAll [Eq t (pairCode (s,EVar vu)),isCodeTerm (a,s),isCodeTerm (b,EVar vu)])
      fun someParts (a,b,t) = Ex vs (second (a,b,t) (EVar vs))
    in
      val thm_code_term_of_pair = law3 "thm_code_term_of_pair" (va,vb,vt) (fn a => fn b => fn t =>
        suppose [] (isCodeTerm (pr (a,b),t)) (fn m =>
          let
            fun P (c,t) = And (isCodeTerm (c,t)) (Fa va (Fa vb (Impl (Eq c (pr (EVar va,EVar vb))) (someParts (EVar va,EVar vb,t)))))
            val th = forCodeTerms P (fn i => fn ts => fn facts =>
              let
                val member = ruleAt i ts (map andE1 facts)
                val (c,t) = pairParts (subject member)
                val (x,y) = (EVar va,EVar vb)
              in andI member (allI va (allI vb (suppose (gl_of member) (Eq c (pr (x,y))) (fn e =>
                   if i < pairPlace then botE (noPair i e) (someParts (x,y,t))
                   else
                     let
                       val [a,b,s,u] = ts
                       val same = equalParts e
                       fun part k eq goal = rw eq goal (at (andE1 (List.nth (facts,k))) e)
                     in exI (someParts (x,y,t)) s (exI (second (x,y,t) s) u (joinAnd
                          [eqRefl (gl_of e) t,part 0 (andE1 same) (isCodeTerm (x,s)),part 1 (andE2 same) (isCodeTerm (y,u))])) end)))) end) m
          in use (allE (andE2 th) [a,b]) (eqRefl (gl_of m) (pr (a,b))) end))
    end

    (* a single-valued class whose domain is a part of k stays single-valued with one pair (k,p) more; then the domain is a part of Succ(k) *)
    fun domain F = EInject (CHDom F)
    fun singleValued F = EInject (HP (TpSymbol ("isSingleValued",false,[lo F])))
    fun table F k = And (Sub (domain F) k) (singleValued F)
    fun oneMore F kp = EInject (CHBinUnion (F,sng (pr kp)))
    fun singleValuedI F prove =
      let val rule = unf (PedestalDefinitions.lookup_cert "def_single_valued") [F]
          val [x,y,z] = List.tabulate (3,fn _ => DefGen.fresh_var ())
          val th = List.foldr (fn (v,t) => allI v t) (prove (EVar x,EVar y,EVar z)) [x,y,z]
          val names = lettersOf (rhsOf rule)
      in bwd rule (List.foldr (fn (v,t) => allI v t) (allE th (map EVar names)) names) end
    fun atSingleValued th ts facts = use (allE (fwd (unf (PedestalDefinitions.lookup_cert "def_single_valued")
      [case concl th of EInject (HP (TpSymbol (_,_,[EInject (HLO (VClass F))]))) => F | _ => err "isSingleValued"]) th) ts) facts
    (* the domain of F is a part of K, from  (x,y) in F ==> x in K *)
    fun domainSub gl F K prove =
      let val v = DefGen.fresh_var ()
          val h = In (EVar v) (domain F)
      in subI (domain F) K v (choose (andE2 (fwd (elem def_big_domain_cert [F] (EVar v)) (hyp (h :: gl) h))) (fn _ => prove)) end
    fun inDomain m =
      let val (c,F) = dest_in (concl m) val (x,y) = pairParts c
          val rule = elem def_big_domain_cert [F] x
      in bwd rule (andI (andE1 (partSets m)) (exI (#2 (dest_and (rhsOf rule))) y m)) end
    val lem_single_valued_one_more = law3 "lem_single_valued_one_more" (vF,vari "k",vari "p") (fn F => fn k => fn p =>
      suppose [] (Set k) (fn setK => suppose (gl_of setK) (table F k) (fn h =>
        let
          val setK = at setK h and G = oneMore F (k,p)
          (* m : (x,y) in G: it is in F, or x = k and y = p *)
          fun split m old new =
            let val either = andE2 (fwd (elem def_binunion_cert [F,sng (pr (k,p))] (subject m)) m)
                val (l,r) = dest_or (concl either) and gl = gl_of m
                val (x,y) = pairParts (subject m)
            in orE either (old (hyp (l :: gl) l))
                 (new (equalParts (andE2 (fwd (elem def_singleton_cert [pr (k,p)] (subject m)) (hyp (r :: gl) r))))) end
          val sub = domainSub (gl_of h) G (ord_succ_of k) (fn m => split m
            (fn old => oldInSuccessor (into (at (andE1 h) old) (inDomain old)))
            (fn new => rw (eqSym (andE1 new)) (In (#1 (dest_eq (concl (andE1 new)))) (ord_succ_of k)) (at (selfInSuccessor setK) new)))
          (* (x,y) in F and x = k ==> Bot *)
          fun absurd goal old new =
            botE (VonNeumannStageKit.absurdSelf (rw (andE1 new) (In k k) (into (at (andE1 h) old) (inDomain old)))) goal
          val single = singleValuedI G (fn (x,y,z) =>
            suppose (gl_of h) (And (In (pr (x,y)) G) (In (pr (x,z)) G)) (fn two =>
              split (andE1 two)
                (fn a => split (at (andE2 two) a)
                  (fn b => atSingleValued (at (andE2 h) b) [x,y,z] (both a b))
                  (fn e => absurd (Eq y z) (at a e) e))
                (fn d => split (at (andE2 two) d)
                  (fn b => absurd (Eq y z) b (at d b))
                  (fn e => eqTrans (at (andE2 d) e) (eqSym (andE2 e))))))
        in andI sub single end)))

    (* two code terms of a set are equal, or the set is a pair.
       [WHY] The tags are compared in their order, by the lemma before, so that no inequality of two tags is written out. *)
    val lem_code_term_unique_or_pair = law3 "lem_code_term_unique_or_pair" (vc,vs,vt) (fn c => fn s => fn t =>
      let
        fun isPair c = Ex va (Ex vb (Eq c (pr (EVar va,EVar vb))))
        fun setAt 0 = emp | setAt k = num k
        fun codeAt 0 = emptySetCode | codeAt k = numeralCode (digits k)
        fun here k (c,t) = And (Eq c (setAt k)) (Eq t (codeAt k))
        fun place 0 ct = here 0 ct
          | place k ct = Or (place (k - 1) ct) (here k ct)
        fun climb k ct th = if k = lastTag then th else climb (k + 1) ct (orI1 (here (k + 1) ct) th)
        fun placed k ct th = climb k ct (if k = 0 then th else orI2 (place (k - 1) ct) th)
        val read = forCodeTerms (fn (c,t) => Or (isPair c) (place lastTag (c,t))) (fn i => fn ts => fn facts =>
          if i < pairPlace then
            let val ct = (setAt i,codeAt i)
            in orI2 (isPair (setAt i)) (placed i ct (andI (eqRefl [] (setAt i)) (eqRefl [] (codeAt i)))) end
          else
            let val [a,b,s,u] = ts val z = pr (a,b) val gl = gl_of (hd facts)
            in orI1 (place lastTag (z,pairCode (s,u))) (exI (isPair z) a (exI (Ex vb (Eq z (pr (a,EVar vb)))) b (eqRefl gl z))) end)
        (* the class of the pairs up to k *)
        fun tableAt k = oneMore (if k = 0 then emp else tableAt (k - 1)) (setAt k,codeAt k)
        (* |- its domain is a part of set(k+1), and it is single-valued *)
        fun isTable k =
          let
            fun none m = botE (negE (at (allE (Mktd1Reader.theorem "lem_empty_set_has_no_member") [subject m]) m) m)
            val before_k = if k > 0 then isTable (k - 1) else
              andI (domainSub [] emp emp (fn m => none m (In (#1 (pairParts (subject m))) emp)))
                   (singleValuedI emp (fn (x,y,z) => suppose [] (And (In (pr (x,y)) emp) (In (pr (x,z)) emp)) (fn h => none (andE1 h) (Eq y z))))
            val th = use (use (allE lem_single_valued_one_more [if k = 0 then emp else tableAt (k - 1),setAt k,codeAt k])
                              (if k = 0 then emptySet else numeralSet k)) before_k
            val sub = Sub (domain (tableAt k)) (num (k + 1))
          in andI (if k = lastTag then andE1 th
                   else toNumeral (k + 1) sub (if k > 0 then andE1 th else
                     rw (eqSym emptyIsZero) (Sub (domain (tableAt 0)) (ord_succ_of (num 0))) (andE1 th))) (andE2 th) end
        (* |- place k (c,u) --> (c,u) in the class up to k *)
        fun inTable k u =
          let
            val (x,F) = (pr (c,u),if k = 0 then emp else tableAt (k - 1))
            val kp = pr (setAt k,codeAt k)
            val union = elem def_binunion_cert [F,sng kp] x
            fun new h =
              let val self = bwd (elem def_singleton_cert [kp] kp) (andI (rulePairSet k []) (eqRefl [] kp))
                  val m = rw (eqSym (andE2 h)) (In x (sng kp)) (rw (eqSym (andE1 h)) (In (pr (c,codeAt k)) (sng kp)) (at self h))
              in bwd union (andI (in_set m) (orI2 (In x F) m)) end
          in if k = 0 then suppose [] (here 0 (c,u)) new
             else
               let val earlier = inTable (k - 1) u
               in suppose [] (place k (c,u)) (fn h =>
                    let val (l,r) = dest_or (concl h) val gl = gl_of h
                        val old = use earlier (hyp (l :: gl) l)
                    in orE h (bwd union (andI (in_set old) (orI1 (In x (sng kp)) old))) (new (hyp (r :: gl) r)) end) end end
        val single = andE2 (isTable lastTag)
        val placedIn = let val w = DefGen.fresh_var () in allI w (inTable lastTag (EVar w)) end
      in suppose [] (And (isCodeTerm (c,s)) (isCodeTerm (c,t))) (fn h =>
           let
             val (first,second) = (read (andE1 h),read (andE2 h))
             val (p,l) = dest_or (concl first) and (_,r) = dest_or (concl second)
             val gl = gl_of h
             val c1 = l :: gl val c2 = r :: c1
           in orE first (orI1 (Eq s t) (hyp (p :: gl) p))
                (orE (lift c1 second) (orI1 (Eq s t) (hyp (p :: c1) p))
                   (orI2 p (atSingleValued (lift c2 single) [c,s,t] (andI (use (allE placedIn [s]) (hyp c2 l)) (use (allE placedIn [t]) (hyp c2 r)))))) end) end)

    (* a set has at most one code term *)
    val thm_code_term_unique = DefGen.verify "thm_code_term_unique" (singleValuedI codeTermPairs (fn (c,s,t) =>
      suppose [] (And (isCodeTerm (c,s)) (isCodeTerm (c,t))) (fn h =>
        let
          fun P (c,s) = And (isCodeTerm (c,s)) (Fa vu (Impl (isCodeTerm (c,EVar vu)) (Eq s (EVar vu))))
          val th = forCodeTerms P (fn i => fn ts => fn facts =>
            let
              val member = ruleAt i ts (map andE1 facts)
              val (c,s) = pairParts (subject member)
              fun other u m =
                if i < pairPlace then
                  let val either = use (allE lem_code_term_unique_or_pair [c,s,u]) (both (at member m) m)
                      val (p,e) = dest_or (concl either) and gl = gl_of m
                  in orE either
                       (choose (hyp (p :: gl) p) (fn _ => fn ex => choose ex (fn _ => fn e => botE (noPair i e) (Eq s u))))
                       (hyp (e :: gl) e) end
                else
                  let val [a,b,_,s2] = ts
                  in choose (use (allE thm_code_term_of_pair [a,b,u]) m) (fn t1 => fn ex => choose ex (fn t2 => fn fact =>
                       let val [whole,first,second] = splitAnd 3 fact
                           fun same k m = use (allE (andE2 (at (List.nth (facts,k)) m)) [#2 (pairParts (subject m))]) m
                           val e1 = rw (same 0 first) (Eq s (pairCode (t1,s2))) (eqRefl (gl_of fact) s)
                           val e2 = rw (same 1 second) (Eq s (pairCode (t1,t2))) e1
                       in rw (eqSym whole) (Eq s u) e2 end)) end
            in andI member (generalize vu (fn u => suppose (gl_of member) (isCodeTerm (c,u)) (other u))) end) (andE1 h)
        in use (allE (andE2 th) [t]) (andE2 h) end)))
  end

  (* ---- every code has a code term: it is in the domain of CodeTermPairs ---- *)
  local
    val dom = EInject (CHDom codeTermPairs)
    fun hasTerm m =
      let val (c,t) = pairParts (subject m)
          val rule = elem def_big_domain_cert [codeTermPairs] c
      in bwd rule (andI (andE1 (partSets m)) (exI (#2 (dest_and (rhsOf rule))) t m)) end
    fun termOf m k = choose (andE2 (fwd (elem def_big_domain_cert [codeTermPairs] (subject m)) m)) k
    fun ruleAt i ts facts = apply codeTermClosure thm_code_term_pairs_closed codeTermPairs i ts facts
    val zero = Thm.PedestalDef (hd numeral_certs) []
    val emptyIn = hasTerm (ruleAt 0 [] [])
    fun tagIn 0 = rw (eqSym zero) (In (num 0) dom) emptyIn
      | tagIn k = hasTerm (ruleAt k [] [])
    val lem_pair_has_code_term = law2 "lem_pair_has_code_term" (vari "a",vari "b") (fn a => fn b =>
      suppose [] (And (In a dom) (In b dom)) (fn h =>
        termOf (andE1 h) (fn s => fn first => termOf (at (andE2 h) first) (fn t => fn second =>
          hasTerm (ruleAt pairPlace [a,b,s,t] [at first second,second])))))
    fun pairIn a b = use (allE lem_pair_has_code_term [subject a,subject b]) (both a b)
    fun shapeIn gl facts shape =
      let fun go (Part i) = List.nth (facts,i)
            | go (Tag k) = lift gl (tagIn k)
            | go Empty = lift gl emptyIn
            | go (Pair (a,b)) = pairIn (go a) (go b)
      in go shape end
    fun glOf facts = if null facts then [] else gl_of (hd facts)
    fun subset K prove = let val v = DefGen.fresh_var () in subI K dom v (prove (Ident Fau (In (EVar v) K))) end
    (* m : x in setk ==> x has a code term *)
    fun memberIn 0 m = botE (negE (at (allE (Mktd1Reader.theorem "lem_empty_set_has_no_member") [subject m]) m) (rw zero (In (subject m) emp) m)) (In (subject m) dom)
      | memberIn k m =
          let val (x,a) = (subject m,num (k - 1))
              val m = rw (Thm.PedestalDef (List.nth (numeral_certs,k)) []) (In x (ord_succ_of a)) m
              val m = rw (allE (Thm.PedestalDef def_successor_cert [va]) [a]) (In x (succ a)) m
          in VonNeumannStageKit.succCases a m (memberIn (k - 1)) (fn e => rw (eqSym e) (In x dom) (at (tagIn (k - 1)) e)) end
    val bitsSub = subset (num 2) (memberIn 2)
  in
    val lem_pair_has_code_term = lem_pair_has_code_term
    val thm_name_codes_have_code_terms = DefGen.verify "thm_name_codes_have_code_terms"
      (use (allE thm_name_codes_induction [dom])
        (NameClosureKit.nameClosedI [] dom emptyIn (fn facts =>
          List.foldr (fn (b,rest) => pairIn (into bitsSub b) rest) (hd facts) (tl facts))))
    val thm_variable_codes_have_code_terms = DefGen.verify "thm_variable_codes_have_code_terms"
      (subset variableCodes (fn m =>
        choose (andE2 (fwd (elem def_variable_codes_cert [] (subject m)) m)) (fn _ => fn fact =>
          rw (eqSym (andE2 fact)) (In (subject m) dom)
            (shapeIn (gl_of fact) [into thm_name_codes_have_code_terms (andE1 fact)] (Pair (Tag (tagOf "variable"),Part 0))))))
    val thm_syntax_codes_have_code_terms = DefGen.verify "thm_syntax_codes_have_code_terms"
      (let
         val classes = (dom,dom,dom)
         fun sortIn Name m = into thm_name_codes_have_code_terms m
           | sortIn Var m = into thm_variable_codes_have_code_terms m
           | sortIn _ m = m
         val rules : rule list = map (fn ({domain,shape,...} : step) =>
           {letters = length domain, premises = fn ts => ListPair.map (fn (t,s) => Fact (In t (sortClass classes s))) (ts,domain),
            result = fn ts => fill ts shape}) syntaxSteps
         val closure : closure = {ruleAt = fn _ => err "not used", join = fn _ => SyntaxClosureKit.syntaxClosedI classes}
         val closed = closedI [va,vb,vd] rules closure [] dom (fn i => fn _ => fn facts =>
           let val {domain,shape,...} = List.nth (syntaxSteps,i)
           in shapeIn (glOf facts) (ListPair.map (fn (s,m) => sortIn s m) (domain,facts)) shape end)
       in use (allE thm_syntax_code_induction [dom,dom,dom]) closed end)
    val formulasIn = andE2 (andE1 thm_syntax_codes_have_code_terms)
    val thm_context_codes_have_code_terms = DefGen.verify "thm_context_codes_have_code_terms"
      (use (allE thm_context_codes_induction [dom])
        (closedI (List.take (letterNames,2)) contextRules (conjunction contextRules (fn W => unf def_context_closed_cert [W])) [] dom
          (fn i => fn _ => fn facts => if i = 0 then emptyIn else pairIn (into formulasIn (hd facts)) (List.nth (facts,1)))))
    val thm_sequent_codes_have_code_terms = DefGen.verify "thm_sequent_codes_have_code_terms"
      (subset sequentCodes (fn m =>
        choose (andE2 (fwd (elem def_sequent_codes_cert [] (subject m)) m)) (fn _ => fn ex => choose ex (fn _ => fn fact =>
          rw (eqSym (andE2 fact)) (In (subject m) dom)
            (pairIn (into thm_context_codes_have_code_terms (andE1 (andE1 fact))) (into formulasIn (andE2 (andE1 fact))))))))
  end
end;

(* [WHY] As in syntax_codes.ML: step 4 is about facts that T proves, so these facts must hold in T. *)
val _ = List.app (ignore o ThmWithPrf.InT)
  [lem_dunaev_pair_no_empty_member,lem_empty_set_code_is_term,lem_numeral_code_is_term,lem_pair_code_is_term,
   lem_empty_set_code_not_free,lem_numeral_code_not_free,lem_pair_code_not_free,
   thm_code_term_pairs_closed,thm_code_term_pairs_induction,thm_code_term_is_term,thm_code_term_not_free,thm_code_term_of_pair,
   lem_single_valued_one_more,lem_code_term_unique_or_pair,thm_code_term_unique,lem_pair_has_code_term,
   thm_name_codes_have_code_terms,thm_variable_codes_have_code_terms,thm_syntax_codes_have_code_terms,
   thm_context_codes_have_code_terms,thm_sequent_codes_have_code_terms];

(* [WHY] The three symbols are defined here by their shape; this checks that they are the codes of the rule EncAx for the empty set,
   each tag and a pair. *)
local
  open ThmWithPrf SeqKit SyntaxCodeKit SyntaxEncodingKit SyntaxCodeTermKit
  fun codeOf t = #2 (dest_eq (concl (evaluate (encTerm t))))
  fun value cert args = #2 (dest_eq (concl (unf cert args)))
  val tags = List.tabulate (lastTag,fn i => i + 1)
in
  val _ =
    if codeOf emp = value def_empty_set_code_cert []
       andalso List.all (fn k => codeOf (num k) = value def_numeral_code_cert [digits k]) tags
       andalso codeOf (pr (emp,num 1)) = value def_pair_code_cert [codeOf emp,codeOf (num 1)] then ()
    else err "syntax_code_terms.ML: a code term is not the code of its term"
end;

fun empty_set_code_def_entry_fm () = PedestalDefinitions.def_formula def_empty_set_code_cert;
fun numeral_code_def_entry_fm () = PedestalDefinitions.def_formula def_numeral_code_cert;
fun pair_code_def_entry_fm () = PedestalDefinitions.def_formula def_pair_code_cert;
fun numeral_codes_1_to_6_def_entry_fm () = PedestalDefinitions.def_formula def_numeral_codes_1_to_6_cert;
fun numeral_codes_7_to_11_def_entry_fm () = PedestalDefinitions.def_formula def_numeral_codes_7_to_11_cert;
fun numeral_codes_12_to_16_def_entry_fm () = PedestalDefinitions.def_formula def_numeral_codes_12_to_16_cert;
fun numeral_codes_17_to_21_def_entry_fm () = PedestalDefinitions.def_formula def_numeral_codes_17_to_21_cert;
fun numeral_codes_22_to_26_def_entry_fm () = PedestalDefinitions.def_formula def_numeral_codes_22_to_26_cert;
fun code_term_closed_def_entry_fm () = PedestalDefinitions.def_formula def_code_term_closed_cert;
fun code_term_pairs_def_entry_fm () = PedestalDefinitions.def_formula def_code_term_pairs_cert;
