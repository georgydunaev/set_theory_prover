(* The conjunction and the disjunction of a list of formulas that is given by a variable, on codes, GitHub #40.

   isListConjunctionClosed(R)   R contains the pair of the empty list and the code of the empty conjunction, and with <l,u> the pair of the
                                list with p in front and ConjunctionCode(p,u),
   ListConjunctionPairs         the least such class,
   ListConjunctionCode(l)       its value at l: the code of the conjunction of the formulas in the list with the code l,
   and the same for the disjunction.
   [WHY] The formers TpConj and TpDisj hold a written list (decision mktd1/list-connectives). A former on lists given by a variable would be
   one more trusted construction; a list of formulas has a code already, the context, so a definition is enough.
   [WHY] A least class and its value, as every relation on codes here: the induction is then the definition itself. *)
use "mktd1/library/syntax_derivations.ML";
structure SyntaxListKit =
struct
local
  open GlobVar ThmWithPrf SeqKit CardinalKit SyntaxCodeKit LeastClassKit SyntaxRelationKit SyntaxAxiomKit
  fun code name ts = EInject (HC (CpSymbol (name,false,map lo ts)))
in
  (* what the laws need of a connective: the words in the names, the code of the empty one, the code of one member more, and the two
     laws that these are codes of formulas *)
  type connective = {word : string, symbol : string, none : Class.Expression, more : Class.Expression * Class.Expression -> Class.Expression,
                     noneFact : Thm, moreFact : Thm}
  val conjunctionOfLists : connective =
    {word = "conjunction",symbol = "ListConjunction",none = emptyConjunctionCode,more = conjunctionCode,
     noneFact = thm_empty_conjunction_code_is_formula,moreFact = thm_conjunction_code_is_formula}
  val disjunctionOfLists : connective =
    {word = "disjunction",symbol = "ListDisjunction",none = emptyDisjunctionCode,more = disjunctionCode,
     noneFact = thm_empty_disjunction_code_is_formula,moreFact = thm_disjunction_code_is_formula}
  fun listClosed ({symbol,...} : connective) W = EInject (HP (TpSymbol ("is" ^ symbol ^ "Closed",false,[lo W])))
  fun listPairs ({symbol,...} : connective) = code (symbol ^ "Pairs") []
  fun listCode ({symbol,...} : connective) l = code (symbol ^ "Code") [l]
  val listConjunctionCode = listCode conjunctionOfLists
  val listDisjunctionCode = listCode disjunctionOfLists
  val listLetters = map vari ["p","l","u"]
  fun listRules ({none,more,...} : connective) : rule list =
    [{letters = 0,premises = fn _ => [],result = fn _ => pr (emp,none)},
     {letters = 3,
      premises = fn [p,l,u] => [Fact (In p formulaCodes),Fact (In l contextCodes),Fact (In u formulaCodes),Member (pr (l,u))] | _ => err "a list",
      result = fn [p,l,u] => pr (pr (p,l),more (p,u)) | _ => err "a list"}]
  fun define (c as {word,...} : connective) =
    let val named = fn part => "def_list_" ^ word ^ "_" ^ part
        val closed = PedestalDefinitions.new_pred_definition {
          name = named "closed", params = [vari "R"], extra_bound = listLetters,
          lhs = fn [W] => listClosed c W | _ => err "a closed class of lists",
          rhs = fn [W] => (fn names => closedFormula names (listRules c) W) | _ => err "a closed class of lists" }
        val pairs = PedestalDefinitions.new_class_definition {
          name = named "pairs", params = [], extra_bound = [vari "z",vari "R"], lhs = fn _ => listPairs c,
          rhs = fn _ => (fn [z,W] => least (listClosed c) z W | _ => err "the pairs of lists") }
        val value = PedestalDefinitions.new_class_definition {
          name = named "code", params = [vari "l"], extra_bound = [],
          lhs = fn [l] => listCode c l | _ => err "the code of a list",
          rhs = fn [l] => (fn _ => EInject (CHValOf (listPairs c,l))) | _ => err "the code of a list" }
    in {closed = closed,pairs = pairs,value = value} end
  val conjunctionDefs = define conjunctionOfLists
  val disjunctionDefs = define disjunctionOfLists
end
end;
val def_list_conjunction_closed_cert = #closed SyntaxListKit.conjunctionDefs;
val def_list_conjunction_pairs_cert = #pairs SyntaxListKit.conjunctionDefs;
val def_list_conjunction_code_cert = #value SyntaxListKit.conjunctionDefs;
val def_list_disjunction_closed_cert = #closed SyntaxListKit.disjunctionDefs;
val def_list_disjunction_pairs_cert = #pairs SyntaxListKit.disjunctionDefs;
val def_list_disjunction_code_cert = #value SyntaxListKit.disjunctionDefs;

(* ---- each list has exactly one value, which is the code of a formula; the values at the empty list and at a longer one ---- *)
structure SyntaxListLawKit =
struct
local
  open GlobVar ThmWithPrf SeqKit DunaevPairRules CardinalKit SyntaxCodeKit LeastClassKit SyntaxRelationKit SyntaxDerivationKit SyntaxAxiomKit SyntaxListKit
  val (vR,vl,vu,vv,vp) = (vari "R",vari "l",vari "u",vari "v",vari "p")
  val contexts = conjunction contextRules (fn W => unf def_context_closed_cert [W])
  fun subject m = #1 (dest_in (concl m))
in
  val emptyContextFact = apply contexts thm_context_codes_closed contextCodes 0 [] []
  fun longerContextFact pF lC = apply contexts thm_context_codes_closed contextCodes 1 [subject pF,subject lC] [pF,lC]
  (* P(l) for every context code l, by induction: empty is |- P of the empty list; longer pF lC th is |- P of the list with p in front,
     from th : P(l).  All under gl. *)
  fun forContexts gl P empty longer =
    let
      val v = DefGen.fresh_var ()
      val W = CKappa (ClassBound v (And (In (EVar v) contextCodes) (P (EVar v))))
      fun into' lC th = bwd (kappa_iff W (subject lC)) (andI (at (in_set lC) th) (andI (at lC th) th))
      fun out m = andE2 (fwd (kappa_iff W (subject m)) m)
      val closed = closedI (List.take (letterNames,2)) contextRules contexts gl W (fn _ => fn _ => fn facts =>
        case facts of
          [pF,m] => let val lC = andE1 (out m) in into' (longerContextFact pF lC) (longer pF lC (andE2 (out m))) end
        | _ => into' (lift gl emptyContextFact) empty)
      val sub = use (allE thm_context_codes_induction [W]) closed
    in fn lC => andE2 (out (into sub lC)) end

  fun listLaws (c as {word,none,more,noneFact,moreFact,...} : connective) {closed = closedCert,pairs = pairsCert,value = valueCert} =
    let
      fun name part = "thm_list_" ^ word ^ "_" ^ part
      val P = listPairs c
      val rules = listRules c
      val closure = conjunction rules (fn W => unf closedCert [W])
      val elemIff = elem pairsCert []
      fun moreFormula pF uF = use (allE moreFact [subject pF,subject uF]) (both pF uF)
      val pairsClosed = DefGen.verify (name "pairs_closed")
        (leastClosed listLetters rules (listClosed c,closure,elemIff,P,vR) (fn _ => fn _ => fn facts =>
          case facts of
            pF :: lC :: uF :: _ => pairIsSet (in_set (longerContextFact pF lC)) (in_set (moreFormula pF uF))
          | _ => pairIsSet emptySet (in_set noneFact)))
      val pairsInduction = law1 (name "pairs_induction") vR (fn W => suppose [] (listClosed c W) (leastInduction elemIff P W))
      fun ruleAt i ts facts = apply closure pairsClosed P i ts facts
      (* what <l,u> in P says: l is a list, u a formula, and one of the two rules gives the pair *)
      val (q,g,w) = (vari "p",vari "g",vari "v")
      fun step (l,u) (q,g,w) = conjAll [Eq l (pr (q,g)),Eq u (more (q,w)),In (pr (g,w)) P]
      fun someStep (l,u) = Ex q (Ex g (Ex w (step (l,u) (EVar q,EVar g,EVar w))))
      fun read (l,u) = conjAll [In l contextCodes,In u formulaCodes,In (pr (l,u)) P,Or (And (Eq l emp) (Eq u none)) (someStep (l,u))]
      val inversion = law2 ("lem_list_" ^ word ^ "_pair_parts") (vl,vu) (fn l => fn u =>
        suppose [] (In (pr (l,u)) P) (fn m =>
          let
            val (z,x,y) = (DefGen.fresh_var (),DefGen.fresh_var (),DefGen.fresh_var ())
            val W = CKappa (ClassBound z (Fa x (Fa y (Impl (Eq (EVar z) (pr (EVar x,EVar y))) (read (EVar x,EVar y))))))
            fun out m = use (allE (andE2 (fwd (kappa_iff W (subject m)) m)) [#1 (pairParts (subject m)),#2 (pairParts (subject m))])
                            (eqRefl (gl_of m) (subject m))
            fun inside (b,d) member th =
              bwd (kappa_iff W (pr (b,d))) (andI (in_set member) (allI x (allI y
                (suppose (gl_of member) (Eq (pr (b,d)) (pr (EVar x,EVar y))) (fn e =>
                  let val same = equalParts e
                  in rw (andE2 same) (read (EVar x,EVar y)) (rw (andE1 same) (read (EVar x,d)) (at th e)) end)))))
            val closed = closedI listLetters rules closure [] W (fn i => fn ts => fn facts =>
              case (ts,facts) of
                ([p,l,u],[pF,lC,uF,inW]) =>
                  let
                    val inP = List.nth (splitAnd 4 (out inW),2)
                    val member = ruleAt 1 ts [pF,lC,uF,inP]
                    val (b,d) = pairParts (subject member)
                    val gl = gl_of member
                    val some = exIn (someStep (b,d)) [p,l,u] (joinAnd [eqRefl gl b,eqRefl gl d,inP])
                  in inside (b,d) member (joinAnd [longerContextFact pF lC,moreFormula pF uF,member,orI2 (And (Eq b emp) (Eq d none)) some]) end
              | _ =>
                  let val member = ruleAt 0 [] []
                  in inside (emp,none) member (joinAnd [emptyContextFact,noneFact,member,
                       orI1 (someStep (emp,none)) (andI (eqRefl [] emp) (eqRefl [] none))]) end)
          in out (into (use (allE pairsInduction [W]) closed) m) end))
      fun parts m = splitAnd 4 (use (allE inversion [#1 (pairParts (subject m)),#2 (pairParts (subject m))]) m)
      (* m : <emp,u> in P ==> u = none;   m : <(p,g),u> in P, k v (u = more(p,v)) (<g,v> in P) *)
      fun atEmpty m =
        let val either = List.nth (parts m,3) val (f,s) = dest_or (concl either) val gl = gl_of m val u = #2 (pairParts (subject m))
        in orE either (andE2 (hyp (f :: gl) f))
             (exEn 3 (hyp (s :: gl) s) (fn _ => fn h => botE (emptyIsNoPair (andE1 h)) (Eq u none))) end
      fun atLonger m goal k =
        let val either = List.nth (parts m,3) val (f,s) = dest_or (concl either) val gl = gl_of m
            val (l,u) = pairParts (subject m) val (p,g) = pairParts l
        in orE either (botE (emptyIsNoPair (eqSym (andE1 (hyp (f :: gl) f)))) goal)
             (exEn 3 (hyp (s :: gl) s) (fn [_,_,v] => (fn h =>
                let val [e,eu,inP] = splitAnd 3 h val same = equalParts e
                in k v (rw (eqSym (andE1 same)) (Eq u (more (p,v))) eu) (rw (eqSym (andE2 same)) (In (pr (g,v)) P) inP) end)
              | _ => fn _ => err "atLonger")) end
      val pairsUnique = law3 (name "pairs_unique") (vl,vu,vv) (fn l => fn u => fn v =>
        suppose [] (And (In (pr (l,u)) P) (In (pr (l,v)) P)) (fn h =>
          let
            val (x,y) = (DefGen.fresh_var (),DefGen.fresh_var ())
            fun same l = Fa x (Fa y (Impl (And (In (pr (l,EVar x)) P) (In (pr (l,EVar y)) P)) (Eq (EVar x) (EVar y))))
            fun prove gl l equal = allI x (allI y (suppose gl (And (In (pr (l,EVar x)) P) (In (pr (l,EVar y)) P)) (fn two => equal (andE1 two) (andE2 two))))
            val all = forContexts [] same (prove [] emp (fn m1 => fn m2 => eqTrans (atEmpty m1) (eqSym (atEmpty m2))))
              (fn pF => fn lC => fn th => prove (gl_of th) (pr (subject pF,subject lC)) (fn m1 => fn m2 =>
                let val goal = Eq (EVar x) (EVar y) in
                  atLonger m1 goal (fn v => fn e => fn n => atLonger (at m2 n) goal (fn v' => fn e' => fn n' =>
                    let val eq = use (allE (at th n') [v,v']) (both n n')
                    in eqTrans (rw eq (Eq (EVar x) (more (subject pF,v'))) (at e n')) (eqSym e') end)) end))
          in use (allE (all (hd (parts (andE1 h)))) [u,v]) h end))
      (* m : <l,u> in P ==> the value at l is u *)
      fun valueOf m =
        let
          val (l,u) = pairParts (subject m)
          val law = allE (Mktd1Reader.theorem "lem_eval_unique_pair") [P,l,u]
          val (z,_) = dest_fora (#2 (dest_and (#2 (dest_and (#1 (dest_impl (concl law)))))))
          val only = generalize z (fn x => suppose (gl_of m) (In (pr (l,x)) P) (fn n => use (allE pairsUnique [l,x,u]) (both n m)))
          val value = use law (andI m (andI (andE2 (partsAreSets (in_set m))) only))
        in rw (eqSym (unf valueCert [l])) (Eq (listCode c l) u) value end
      val isPair = fn l => And (In (pr (l,listCode c l)) P) (In (listCode c l) formulaCodes)
      (* m : <l,u> in P ==> the same with the value at l *)
      fun atValue m =
        let val (l,u) = pairParts (subject m) val e = eqSym (valueOf m) val [_,uF,_,_] = parts m
        in andI (rw e (In (pr (l,listCode c l)) P) m) (rw e (In (listCode c l) formulaCodes) uF) end
      val codeEmpty = DefGen.verify (name "code_empty") (valueOf (ruleAt 0 [] []))
      (* the pair for one member more, from  h : the pair at l *)
      fun longerPair pF lC h = ruleAt 1 [subject pF,subject lC,listCode c (subject lC)] [pF,lC,andE2 h,andE1 h]
      val pairAt = law1 (name "code_pair") vl (fn l =>
        suppose [] (In l contextCodes) (forContexts [] isPair (atValue (ruleAt 0 [] [])) (fn pF => fn lC => fn th => atValue (longerPair pF lC th))))
      val codeLonger = law2 (name "code_longer") (vp,vl) (fn p => fn l =>
        suppose [] (And (In p formulaCodes) (In l contextCodes)) (fn h =>
          valueOf (longerPair (andE1 h) (andE2 h) (use (allE pairAt [l]) (andE2 h)))))
      val codeFormula = law1 (name "code_is_formula") vl (fn l =>
        suppose [] (In l contextCodes) (fn lC => andE2 (use (allE pairAt [l]) lC)))
    in {pairsClosed = pairsClosed,pairsInduction = pairsInduction,inversion = inversion,pairsUnique = pairsUnique,pairAt = pairAt,
        codeEmpty = codeEmpty,codeLonger = codeLonger,codeFormula = codeFormula} end
  val conjunctionLaws = listLaws conjunctionOfLists conjunctionDefs
  val disjunctionLaws = listLaws disjunctionOfLists disjunctionDefs
end
end;

val thm_list_conjunction_pairs_closed = #pairsClosed SyntaxListLawKit.conjunctionLaws;
val thm_list_conjunction_pairs_induction = #pairsInduction SyntaxListLawKit.conjunctionLaws;
val lem_list_conjunction_pair_parts = #inversion SyntaxListLawKit.conjunctionLaws;
val thm_list_conjunction_pairs_unique = #pairsUnique SyntaxListLawKit.conjunctionLaws;
val thm_list_conjunction_code_pair = #pairAt SyntaxListLawKit.conjunctionLaws;
val thm_list_conjunction_code_empty = #codeEmpty SyntaxListLawKit.conjunctionLaws;
val thm_list_conjunction_code_longer = #codeLonger SyntaxListLawKit.conjunctionLaws;
val thm_list_conjunction_code_is_formula = #codeFormula SyntaxListLawKit.conjunctionLaws;
val thm_list_disjunction_pairs_closed = #pairsClosed SyntaxListLawKit.disjunctionLaws;
val thm_list_disjunction_pairs_induction = #pairsInduction SyntaxListLawKit.disjunctionLaws;
val lem_list_disjunction_pair_parts = #inversion SyntaxListLawKit.disjunctionLaws;
val thm_list_disjunction_pairs_unique = #pairsUnique SyntaxListLawKit.disjunctionLaws;
val thm_list_disjunction_code_pair = #pairAt SyntaxListLawKit.disjunctionLaws;
val thm_list_disjunction_code_empty = #codeEmpty SyntaxListLawKit.disjunctionLaws;
val thm_list_disjunction_code_longer = #codeLonger SyntaxListLawKit.disjunctionLaws;
val thm_list_disjunction_code_is_formula = #codeFormula SyntaxListLawKit.disjunctionLaws;

(* [WHY] As in syntax_codes.ML: these are facts of T, so they can be used about provability in T. *)
val _ = List.app (ignore o ThmWithPrf.InT)
  [thm_list_conjunction_pairs_closed,thm_list_conjunction_pairs_induction,lem_list_conjunction_pair_parts,thm_list_conjunction_pairs_unique,
   thm_list_conjunction_code_pair,thm_list_conjunction_code_empty,thm_list_conjunction_code_longer,thm_list_conjunction_code_is_formula,
   thm_list_disjunction_pairs_closed,thm_list_disjunction_pairs_induction,lem_list_disjunction_pair_parts,thm_list_disjunction_pairs_unique,
   thm_list_disjunction_code_pair,thm_list_disjunction_code_empty,thm_list_disjunction_code_longer,thm_list_disjunction_code_is_formula];
