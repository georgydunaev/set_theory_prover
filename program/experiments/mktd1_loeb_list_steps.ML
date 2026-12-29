(* The closed formulas by which a list proves its own premise DerivesClosure, GitHub #111 (plan 10, step 6).

   Löb's theorem for a list l asks that l proves "DerivesClosure(ContextMembers(l))". DerivesClosure(a) says that some closed formulas are
   provable from a, put together by definitions. Here T proves, for each definition X in it,
     X(a), if the closed formulas and the parts of X are provable from a, or true for a,
   and for each closed formula with the code p, whose form with pairs is w,
     p is provable from a, if w is.
   These are again closed formulas, and D1 proves them from l. That each w is provable from l is provable from l by D3
   (thm_provable_is_provable), and so l proves DerivesClosure(ContextMembers(l)): mktd1_loeb_list.ML.
   [WHY] w and not p in the premise: the code term of w, which D3 speaks about, is the code of the class term w, and not that of the constants in p.
   [WHY] Loaded after the library and before the list is made: the definitions and axioms in these proofs belong to the list. *)
use "experiments/mktd1_closure_list_kit.ML";

structure LoebListSteps =
struct
local
  open GlobVar ThmWithPrf SeqKit DunaevPairRules CardinalKit SyntaxCodeKit SyntaxNameKit SyntaxCodeTermKit SyntaxEncodingKit SyntaxProvabilityKit SyntaxImageKit
       SyntaxSortKit SyntaxStepShapeKit SyntaxRelationCodeKit SyntaxRelationMemberKit SyntaxContextCodeKit SyntaxPremiseKit SyntaxProvabilityCodeKit
       SyntaxSchemaKit SyntaxAxiomStepKit SyntaxMemberKit SyntaxDiagonalKit SyntaxLoebKit ClosureListKit
  val va = vari "a"
  fun symbolIn f = case f of EInject (HP (TpSymbol (s,_,_))) => s | _ => err "symbolIn"
  fun distinctOf xs = List.rev (List.foldl (fn (x,seen) => if List.exists (fn y => y = x) seen then seen else x :: seen) [] xs)
in
  val library = List.rev (!SyntaxClosedFormulaKit.proved)
  fun isStep p = List.exists (fn (code,_) => code = p) library
  val sizeBefore = length library

  (* ---- the definitions in DerivesClosure ---- *)
  datatype item = Step of Class.Expression | Group of string
  (* the closed formulas and the definitions with one argument in f *)
  fun itemsIn f = case f of
      EInject (HP (TpConj [a,b])) => itemsIn a @ itemsIn b
    | EInject (HP (TpSymbol ("Provable",_,vals))) => [Step (resolved isStep (List.nth (relationArguments vals,1)))]
    | EInject (HP (TpSymbol (symbol,_,[_]))) => [Group symbol]
    | EInject (HP (TpSymbol (symbol,_,vals))) => itemsIn (rhsOf (unf (certOf symbol) (relationArguments vals)))
    | EInject (HP (TpFora _)) => itemsIn (#2 (dest_impl (concl (allE (Ident Fau f) (map (codeTermOf o codeFact) (namesOf f))))))
    | _ => err "a premise of another form"
  fun relationOf symbol D = EInject (HP (TpSymbol (symbol,false,[lo D])))
  fun itemsOf symbol = distinctOf (itemsIn (rhsOf (unf (certOf symbol) [EVar va])))
  (* the definitions, each one after those in it *)
  val groups =
    let
      val found = ref ([] : (string * item list) list)
      fun visit symbol = if List.exists (fn (s,_) => s = symbol) (!found) then () else
        let val items = itemsOf symbol
        in List.app (fn Group s => visit s | _ => ()) items; found := (symbol,items) :: !found end
    in visit (symbolIn (derivesClosure emp)); List.rev (!found) end
  val closureSteps = distinctOf (List.concat (map (fn (_,items) => List.mapPartial (fn Step p => SOME p | _ => NONE) items) groups))

  (* ---- their codes ---- *)
  (* XCode(t): the code of the formula X(a), for the code t of a *)
  fun groupCode symbol t = codeSymbol (symbol ^ "Code") [t]
  val () = List.app (fn (symbol,_) => if symbol = "DerivesClosure" then () else
    let val cert = PedestalDefinitions.new_class_definition {
          name = "def" ^ snake (symbol ^ "Code"),params = [vari "t"],extra_bound = [],lhs = codeSymbol (symbol ^ "Code"),
          rhs = fn [t] => (fn _ => predicateApplied (relationOf symbol emp) [t]) | _ => err symbol}
    in defineCodes [(symbol ^ "Code",cert)]; uniform [(symbol ^ "Code",([SyntaxCodeKit.Term],SyntaxCodeKit.Formula))] end) groups
  (* the code of the class term c, written with pairs *)
  val codeOfTerm = SyntaxCodeSubstitutionKit.remembered (fn c => #2 (dest_eq (concl (evaluate (encTerm c)))))
  val letterA = letterCode "a"
  fun formOf p = #2 (dest_eq (concl (fullyWritten p)))
  val termOfForm = codeTermOf o termFact o formOf

  (* ---- p is provable from a, if its form w is ---- *)
  fun formRule given (a,p) = {premises = [One (given (a,formOf p))],result = given (a,p)}
  (* t is the code term of the form of p *)
  fun formStepCodeAt t p = closed codes ["a"] {premises = [One (provableCode (letterA,t))],result = provableCode (letterA,codeOfTerm p)}
  fun formStepCode p = formStepCodeAt (termOfForm p) p
  (* A constant for that code term, with its definition.
     [WHY] It has up to 20000 pairs, and each time the code of the step is written out its size counts for each of its parts: some seconds. As a
     constant it is written out only where the step is compared with its proof. *)
  val formTerm = SyntaxCodeSubstitutionKit.remembered
    let val count = ref 0
    in fn p =>
      let
        val _ = count := !count + 1
        val s = "FormTerm_" ^ Int.toString (!count) val t = termOfForm p val c = codeSymbol s []
      in (c,unf (PedestalDefinitions.new_class_definition
            {name = "def_form_term_" ^ Int.toString (!count),params = [],extra_bound = [],lhs = fn _ => c,rhs = fn _ => fn _ => t}) []) end end
  fun formStep (i,p) =
    let val same = ThmWithPrf.name_theorem ("lem_form_of_step_" ^ Int.toString i) (fullyWritten p)
    in check (formStepCode p) (theorem ["a"] (fn w => formRule provable (#var w "a",p)) (fn _ => fn [h] =>
         (case concl h of
            EInject (HP (TpSymbol (_,_,vals))) => rw (lift (gl_of h) (eqSym same)) (provable (hd (relationArguments vals),p)) h
          | _ => err "formStep") | _ => err "formStep")) end

  (* ---- X(a) from its parts ---- *)
  fun itemFormula a (Step p) = provable (a,p) | itemFormula a (Group s) = relationOf s a
  fun itemCode t (Step p) = provableCode (t,codeOfTerm p) | itemCode t (Group s) = groupCode s t
  fun groupStepCode (symbol,items) = closed codes ["a"] {premises = map (One o itemCode letterA) items,result = groupCode symbol letterA}
  fun groupStep (symbol,items) =
    check (groupStepCode (symbol,items))
      (theorem ["a"] (fn w => {premises = map (One o itemFormula (#var w "a")) items,result = relationOf symbol (#var w "a")}) (fn value => fn facts =>
         let
           val a = value "a" val gl = gl_of (hd facts)
           fun given f = List.find (fn th => concl th = f) facts
           val iff = unf (certOf symbol) [a]
         in bwd iff (proveFrom {given = given,step = fn _ => raise NoStep} gl (rhsOf iff)) end))

  (* ---- the pairs of CodeTermPairs in DerivesCodeTermSteps: <z,t>, for the empty set and the tags z with the code term t ---- *)
  val pairFacts = List.tabulate (lastTag + 1,fn 0 => ruleAt 0 [] [] | k => tagTerm k)
  fun pairStepCode' m = memberCode (termOfForm (subject m),codeTermClass)
  fun pairStep m =
    let val same = fullyWritten (subject m)
    in check (pairStepCode' m) (rw same (In (#2 (dest_eq (concl same))) codeTermPairs) m) end
end
end;

(* The premise of Löb's theorem, from the proofs that the closed formulas are provable from the list: derivable p is |- Provable(ContextMembers(list),p).
   [WHY] A function of these proofs: it can be tried without them. inT is ThmWithPrf.InT, but for such a trial. *)
structure LoebListAssembly =
struct
local
  open GlobVar ThmWithPrf SeqKit DunaevPairRules CardinalKit SyntaxCodeKit LeastClassKit SyntaxRelationKit SyntaxCodeTermKit SyntaxProvabilityKit SyntaxImageKit
       SyntaxSortKit SyntaxInstanceKit SyntaxMemberKit SyntaxStepShapeKit SyntaxRelationMemberKit SyntaxContextCodeKit SyntaxProvabilityCodeKit SyntaxDiagonalKit
       SyntaxLoebKit ProofCodesKit ClosureListKit LoebListSteps
  val joinAnd = ClosureKit.joinAnd
in
  fun assemble {list,derivable : Class.Expression -> Thm,inT : Thm -> Thm} =
    let
      val start = Time.now ()
      val D = contextMembers list
      val closure = ThmWithPrf.name_theorem "thm_closure_of_loeb_list" (proveFrom {given = fn _ => NONE,step = derivable o #2} [] (derivesClosure D))
      val _ = inT closure
      val () = say ("DerivesClosure: " ^ seconds start ^ " s")
      (* l derives DerivesClosure(ContextMembers(l)) *)
      val within = law1 "lem_loeb_list_derives_its_closure" (vari "k") (fn k => suppose [] (isCodeTerm (list,k)) (fn kT =>
        let
          val gl = gl_of kT val M = membersCode k
          val mV = closedValue (use (allE lem_context_members_code_closed [k]) (closedByTerm kT))
          fun constant c = closedValue (closedCode [] c)
          fun derived known whole facts goal = SyntaxImageKit.derive gl D known [mV] (lift gl whole) facts goal
          val formFacts = map (fn p =>
            let
              val (t,def) = formTerm p
              val w = rw (eqSym def) (isCodeTerm (formOf p,t)) (termFact (formOf p))
              val step = rw (eqSym def) (provable (D,formStepCodeAt t p)) (derivable (formStepCode p))
              val inside = use (use (use (allE thm_provable_is_provable [list,k,formOf p,t]) closure) (both kT (lift gl w)))
                             (lift gl (rw (fullyWritten p) (provable (D,formOf p)) (derivable p)))
            in (p,derived [closedValue (closedByTerm w),constant (codeOfTerm p)] step [inside] (provableCode (M,codeOfTerm p))) end) closureSteps
          fun find x table = #2 (valOf (List.find (fn (y,_) => y = x) table))
          fun group ((symbol,items),done) =
            let val facts = map (fn Step p => find p formFacts | Group s => find s done) items
                val known = List.mapPartial (fn Step p => SOME (constant (codeOfTerm p)) | _ => NONE) items
            in (symbol,derived known (derivable (groupStepCode (symbol,items))) facts (groupCode symbol M)) :: done end
        in find "DerivesClosure" (List.foldl group [] groups) end))
      val () = (ignore (inT within); say ("the list derives DerivesClosure for itself: " ^ seconds start ^ " s"))
      (* c in DerivedCodeTermPairs(D), for a pair c of pairFacts *)
      fun pairMember c =
        let val m = codeFact c val u = codeTermOf m
            val th = use (allE thm_derives_member_by_term [D,c,u,codeTermClass]) (both m (derivable (memberCode (u,codeTermClass))))
        in bwd (elem derivedPairsDef [D] c) (andI (andE1 (partsAreSets (in_set m))) th) end
      val premise = law1 "thm_loeb_steps_of_the_list" (vari "k") (fn k => suppose [] (isCodeTerm (list,k)) (fn kT =>
        let
          fun given f =
            if f = derivesClosure D then SOME closure
            else if f = provable (D,derivesClosureCode (membersCode k)) then SOME (use (allE within [k]) kT)
            else case f of
              EInject (HP (TpIn _)) => SOME (pairMember (#1 (dest_in f)))
            | _ => NONE
        in proveFrom {given = given,step = derivable o #2} (gl_of kT) (derivesLoebSteps (list,k)) end))
      val () = say ("the premises together: " ^ seconds start ^ " s")
      (* th : Löb's theorem or the second one, with the terms ts for its letters after l and k; its first premise is DerivesLoebSteps(l,k) *)
      fun without nm letters th = law nm (map vari ("k" :: letters)) (fn ts =>
        let
          val th = allE th (list :: ts)
          fun conjuncts (EInject (HP (TpConj [a,b]))) = a :: conjuncts b | conjuncts f = [f]
          val rest = tl (conjuncts (#1 (dest_impl (concl th))))
        in suppose [] (conjAll rest) (fn h =>
             let val facts = ClosureKit.splitAnd (length rest) h
             in use th (joinAnd (use (allE premise [hd ts]) (hd facts) :: facts)) end) end)
      val loeb = without "thm_loeb_for_the_list" ["p","t"] thm_loeb
      val second = without "thm_second_incompleteness_for_the_list" ["t"] thm_second_incompleteness
      (* [WHY] InT last: as in mktd1_closure_list.ML *)
      val results = map inT [premise,loeb,second]
      val () = List.app (fn th => say (Truth.Expression.dStr dStr_init (concl th) ^ "\n#  open hypotheses: " ^ Int.toString (length (gl_of th)))) results
    in say ("done: " ^ seconds start ^ " s, peak " ^ peak ()); results end
end
end;
