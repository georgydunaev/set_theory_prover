(* The premise of Loeb's theorem for one list l, from the state that mktd1_loeb_second_list.sh saves (GitHub #111). Result:
     thm_closure_of_the_list          DerivesClosure(ContextMembers(l)),
     thm_loeb_steps_of_the_list       DerivesLoebSteps(l,k), where k is a code term of l,
     thm_loeb_of_the_list             Loeb's theorem for l,
     thm_incompleteness_of_the_list   if T derives from l that falsity is not provable from l, then falsity is provable from l.
   The last part of DerivesLoebSteps says that DerivesClosure is provable inside the theory. For each closed formula c of DerivesClosure, D3 gives
   that "c is provable" is derivable from l. The theorems of ClosureInsideExperiment, derived from l too, are taken at the class with the code term
   ContextMembersCode(k), and these steps end in DerivesClosure.
   [WHY] k is a constant, chosen among the code terms of l: written out, a code term of l has more than ten million symbols. *)
structure LoebPremiseExperiment =
struct
local
  open GlobVar ThmWithPrf SeqKit DunaevPairRules CardinalKit SyntaxCodeKit SyntaxNameKit SyntaxCodeTermKit SyntaxProvabilityKit SyntaxImageKit SyntaxSortKit
       SyntaxMemberKit SyntaxRelationMemberKit SyntaxContextCodeKit SyntaxAxiomStepKit SyntaxProvabilityCodeKit SyntaxDiagonalKit SyntaxLoebKit SyntaxProofKit
       ProofCodesKit ClosureInsideExperiment ClosureListExperiment
  fun sideOf eq = #2 (dest_eq (concl eq))
  fun codeAt symbol ts = EInject (HC (CpSymbol (symbol,false,map lo ts)))
  fun say s = (print ("#" ^ s ^ "\n"); TextIO.flushOut TextIO.stdOut)
  fun named nm th = (say ("  " ^ nm ^ ": " ^ seconds start ^ " s"); ThmWithPrf.name_theorem nm th)
  fun remembered key compute =
    let val table = ref []
    in fn x => let val k = key x in case List.find (fn (j,_) => j = k) (!table) of
         SOME (_,v) => v | NONE => let val v = compute x in table := (k,v) :: !table; v end end end
  (* |- a = b, for two codes that are the same when all but the terms in stops is written out *)
  fun sameCode stops (a,b) =
    let
      val expand = writtenBy (fn t => if List.exists (fn u => u = t) stops then NONE else
        case constantDefinition t of SOME (eq,_) => SOME eq | NONE => nextForm t)
      val (ea,eb) = (expand a,expand b)
    in if sideOf ea = sideOf eb then eqTrans ea (eqSym eb) else
      let
        fun show t = Class.Expression.dStr dStr_init t
        fun differ (t,u) = if t = u then () else case SOME (pairParts t,pairParts u) handle NotAPair => NONE of
            SOME ((a,b),(c,d)) => (differ (a,c); differ (b,d)) | NONE => err ("two codes that differ: " ^ show t ^ " and " ^ show u)
      in differ (sideOf ea,sideOf eb); err "two codes that differ" end end
in
  val X = contextMembers list
  (* th : |- P(D), as a statement goal about ContextMembers(l), and back *)
  fun forList goal th = rw asContext goal th
  fun forConstant goal th = rw (eqSym asContext) goal th

  (* ---- the code term k of l ---- *)
  val listSort = ThmWithPrf.named_theorem ("lem_axioms_of_closure_context_" ^ Int.toString (length axioms - 1))
  val (k,kTerm) =
    let
      val some = andE2 (fwd (elem def_big_domain_cert [codeTermPairs] list) (subE thm_context_codes_have_code_terms listSort))
      val (v,_) = dest_ex (concl some)
      val body = In (pr (list,EVar v)) codeTermPairs
      val choice = EpsChoiceAx (ClassBound v body)
      val nonempty = choose some (fn w => fn fact => exI (#1 (dest_impl (concl choice))) w (andI (andE2 (partsAreSets (in_set fact))) fact))
      val chosen = andE2 (fwd (kappa_iff (CKappa (ClassBound v body)) (CEps (ClassBound v body))) (use choice nonempty))
      val c = EInject (HC (CpSymbol ("CodeTermOfTheList",false,[])))
      val cert = PedestalDefinitions.new_class_definition {name = "def_code_term_of_the_list",params = [],extra_bound = [v],lhs = fn _ => c,
                   rhs = fn _ => fn [v] => CEps (ClassBound v (In (pr (list,EVar v)) codeTermPairs)) | _ => err "the code term of the list"}
    in (c,named "lem_code_term_of_the_list" (rw (eqSym (unf cert [])) (isCodeTerm (list,c)) chosen)) end

  (* ---- the closed formulas, provable from l ---- *)
  (* |- Provable(D,p) *)
  val closedFormula = remembered (fn p => p) (fn p => case List.find (fn (code,_) => code = p) (!table) of
      SOME (_,th) => th
    | NONE =>
        let val eq = writtenOut p
        in case List.find (fn (code,_) => sideOf (writtenOut code) = sideOf eq) (!table) of
             SOME (code,th) => rw (eqTrans (writtenOut code) (eqSym eq)) (provable (D,p)) th
           | NONE => err "a closed formula without a proof" end)
  (* |- (s,t) in CodeTermPairs, for a term s written with pairs, the empty set and tags, and the constant t for its code *)
  (* [WHY] Each one is named, and its proof released: a code has thousands of parts, and each formula inside cites them again. The tree of a pair is
     made from the trees of its parts, and the constant is put in by a lemma: treeOfTerm and rw read the whole code for each of its parts. *)
  val factCount = ref 0
  local
    val treesOfFacts = Array.array (65536,[])
    fun place c = case c of
        EInject (HC (CpSymbol (s,_,_))) => (CharVector.foldl (fn (x,h) => (h * 31 + ord x) mod 65536) 0 s,s) | _ => err "a code without a constant"
    fun treeAt fact = let val (i,s) = place (codeTermOf fact) in
      case List.find (fn (z,_) => z = s) (Array.sub (treesOfFacts,i)) of SOME (_,t) => t | NONE => err "a code term without a tree" end
    val sameCodeTerm = ThmWithPrf.name_theorem "lem_code_term_of_same_code" (generalize (vari "s") (fn s => generalize (vari "t") (fn t => generalize (vari "c") (fn c =>
      impI (suppose [Eq t c] (isCodeTerm (s,t)) (fn h => rw (hyp [Eq t c] (Eq t c)) (isCodeTerm (s,c)) h))))))
    fun atTree s stops tree fact =
      let val c = treeCode tree val (i,name) = place c
      in Array.update (treesOfFacts,i,(name,tree) :: Array.sub (treesOfFacts,i));
         use (use (allE sameCodeTerm [s,codeTermOf fact,c]) (sameCode stops (codeTermOf fact,c))) fact end
  in
  val termFact = tabulated (fn go => fn s =>
    if s = emp then atTree s [] (treeOfTerm s) (ruleAt 0 [] []) else case List.find (fn i => s = num i) (List.tabulate (lastTag,fn i => i + 1)) of
         SOME i => atTree s [] (treeOfTerm s) (tagTerm i)
       | NONE =>
           let
             val (a,b) = pairParts s val (fa,fb) = (go a,go b)
             val symbol = case s of EInject (HC (CpSymbol (z,_,_))) => z | _ => err "a pair without a symbol"
           in factCount := !factCount + 1;
              finished ("lem_inside_term_" ^ Int.toString (!factCount))
                (atTree s [codeTermOf fa,codeTermOf fb] (operatorTree symbol [treeAt fa,treeAt fb]) (pairTerm fa fb)) end)
  end
  (* |- z in DerivedCodeTermPairs(D), for the code term z of the empty set or of a tag, by the theorem that z, written out, is in CodeTermPairs *)
  val derivedPair = remembered (fn z => z) (fn z =>
    let
      val i = case List.find (fn (_,y) => y = z) (SyntaxStepShapeKit.indexed basePairs) of SOME (i,_) => i | NONE => err "no such pair"
      val eq = writtenOut z val fact = termFact (sideOf eq) val t = codeTermOf fact
      val name = "lem_inside_written_pair_" ^ Int.toString i
      val _ = ThmWithPrf.name_theorem name (rw eq (In (sideOf eq) codeTermPairs) (ruleAt i [] []))
      val v = provableByCode D (#named translation name)
      val code = List.last (#2 (certainly (concl v)))
      val goal = codeAt "MembershipCode" [t,codeTermClass]
      val th = rw (sameCode [t] (code,goal)) (provable (D,goal)) v
      val isTerm = rw (eqSym eq) (isCodeTerm (z,t)) fact
    in bwd (elem derivedPairsDef [D] z) (andI (in_set (ruleAt i [] [])) (byTerm (D,z,t,codeTermClass) isTerm th)) end)
  fun certFor symbol = case List.find (fn (p,_) => case concl (unf (#cert p) [emp]) of
                                EInject (HP (TpIff (EInject (HP (TpSymbol (s,_,_))),_))) => s = symbol | _ => false) numeralGroups of
      SOME (p,_) => #cert p | NONE => certOf symbol
  val lastPremise = provable (X,derivesClosureCode (membersCode k))
  (* |- f, for a premise f about ContextMembers(l); last : |- the premise that is stated inside *)
  fun premise last =
    let
      val known = ref ([] : (Truth.Expression * Thm) list)
      fun leaf f = case List.find (fn (g,_) => g = f) (!known) of
          SOME (_,th) => th | NONE => let val th = make f in known := (f,th) :: !known; th end
      and make f = case f of
          EInject (HP (TpIn (z,_))) => forList f (derivedPair z)
        | _ => if f = lastPremise then last () else if isProvable f then forList f (closedFormula (List.nth (#2 (certainly f),1)))
               else let val iff = unf (certFor (#1 (certainly f))) (#2 (certainly f)) in bwd iff (build leaf (rhsOf iff)) end
    in leaf end

  (* ---- the premises inside ---- *)
  val kTree = termWithCode (k,use (allE thm_code_term_is_term [list,k]) kTerm)
  val membersTree = operatorTree "ContextMembers" [kTree]
  fun insideTheorem s i = #instance translation membersTree (#named translation (s ^ Int.toString i))
  (* the derivation of the formula number i "c is provable" inside; its premise, that c is provable, by D3 *)
  fun insideCode closure i =
    let
      val c = List.nth (codes,i) val eq = writtenOut c val written = termFact (sideOf eq) val t = codeTermOf written
      (* [WHY] D3 at c, not at the code written out: that one has up to millions of symbols, and each step would copy it. *)
      val fact = finished ("lem_inside_code_term_" ^ Int.toString i) (rw (eqSym eq) (isCodeTerm (c,t)) written)
      val h = forList (provable (X,c)) (closedFormula c)
      val d3 = use (use (use (allE thm_provable_is_provable [list,k,c,t]) closure) (both kTerm fact)) h
      val step = insideTheorem "lem_inside_code_" i
      val (p,_) = implicationParts (formulaOf step)
      val given = provableCode (membersCode k,t)
      val th = rw (sameCode [k,t] (given,treeCode p)) (provable (D,treeCode p)) (forConstant (provable (D,given)) d3)
      val th = finished ("lem_inside_given_" ^ Int.toString i) th
    in #apply translation step (#ofCode translation p th) end
  val codesInside = ref []
  (* The first one: the list satisfies DerivesClosure. The second one: all closed formulas inside, 12 s for each; those in the table are not made again. *)
  fun closureOfTheList () = named "thm_closure_of_the_list" (premise (fn () => err "no premise inside here") (derivesClosure X))
  fun prepare () =
    let val closure = closureOfTheList ()
    in List.app (fn (i,_) => if List.exists (fn (j,_) => j = i) (!codesInside) then () else
         (codesInside := (i,insideCode closure i) :: !codesInside; #forget translation ();
          if i mod 10 = 0 then say ("  inside " ^ Int.toString i ^ ": " ^ seconds start ^ " s, peak " ^ peak ()) else ())) (SyntaxStepShapeKit.indexed codes) end
  (* then the steps for the predicates; the last one is DerivesClosure *)
  fun insideClosure () =
    let
      val known = ref (map (fn (_,v) => (treeNumber (formulaOf v),v)) (!codesInside))
      fun add v = (known := (treeNumber (formulaOf v),v) :: !known; v)
      fun find t = Option.map #2 (List.find (fn (n,_) => n = treeNumber t) (!known))
      fun steps v left = if left = 0 then v else
        let val (p,_) = implicationParts (formulaOf v)
        in case find p of SOME d => steps (#apply translation v d) (left - 1) | NONE => err "a premise inside without a derivation" end
      val all = map (fn (i,f) => add (steps (insideTheorem "lem_inside_step_" i) (length (leaves (premisesOf f))))) (SyntaxStepShapeKit.indexed predicates)
      val v = provableByCode D (List.last all)
      val goal = derivesClosureCode (membersCode k)
    in forList (provable (X,goal)) (rw (sameCode [k] (List.last (#2 (certainly (concl v))),goal)) (provable (D,goal)) v) end

  fun assemble () =
    let
      val closure = closureOfTheList () val () = prepare ()
      val inside = named "thm_closure_inside_the_list" (insideClosure ())
      val steps = named "thm_loeb_steps_of_the_list" (premise (fn () => inside) (derivesLoebSteps (list,k)))
      val loeb = named "thm_loeb_of_the_list" (generalize (vari "p") (fn p => generalize (vari "t") (fn t =>
        let val all = allE thm_loeb [list,k,p,t]
            val conditions = List.drop (ClosureKit.splitAnd 6 (Ident Fau (#1 (dest_impl (concl all)))),2)
            val given = conjAll (map concl conditions)
        in suppose [] given (fn h => use all (ClosureKit.joinAnd (map (at' h) [steps,kTerm] @ ClosureKit.splitAnd 4 h))) end)))
      val second = named "thm_incompleteness_of_the_list" (generalize (vari "t") (fn t =>
        suppose [] (isCodeTerm (codeAt "FalsityCode" [],t)) (fn h => use (allE thm_second_incompleteness [list,k,t]) (ClosureKit.joinAnd [at' h steps,at' h kTerm,h]))))
      (* [WHY] InT last: a statement of T does not combine with one of F. It refuses Omnis, Credo, Enc and unchecked assumptions. *)
      val all = map ThmWithPrf.InT [closure,inside,steps,loeb,second]
      val () = List.app (fn th => say (Truth.Expression.dStr dStr_init (concl th) ^ "\n#  open hypotheses: " ^ Int.toString (length (gl_of th)))) all
    in say ("done: " ^ seconds start ^ " s, peak " ^ peak ()); all end
  and at' h th = lift (gl_of h) th
end
end;
(* mktd1_loeb_second_list.sh saves the state now, and calls assemble in the next piece *)
val () = LoebPremiseExperiment.prepare ();
