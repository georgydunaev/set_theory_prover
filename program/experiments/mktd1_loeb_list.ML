(* The premise of Löb's theorem for one list l, GitHub #111 (plan 10, step 6).

   l is the list of the definitions and closed axioms in the proofs of all closed formulas in DerivesLoebSteps, and of those in
   mktd1_loeb_list_steps.ML. Result, for each code term k of l:
     thm_loeb_steps_of_the_list                DerivesLoebSteps(l,k),
     thm_loeb_for_the_list                     Löb's theorem for l, without that premise,
     thm_second_incompleteness_for_the_list    the same for the second incompleteness theorem.
   The work is done in pieces: mktd1_closure_list_kit.ML; it needs about 10 GB of memory, more than the list of mktd1_closure_list.ML, for the proof of D3
   is translated too. *)
use "experiments/mktd1_loeb_list_steps.ML";

structure LoebListExperiment =
struct
local
  open GlobVar ThmWithPrf SeqKit DunaevPairRules CardinalKit SyntaxCodeKit LeastClassKit SyntaxRelationKit SyntaxCodeTermKit SyntaxProvabilityKit SyntaxImageKit
       SyntaxSortKit SyntaxInstanceKit SyntaxMemberKit SyntaxStepShapeKit SyntaxRelationMemberKit SyntaxContextCodeKit SyntaxProvabilityCodeKit SyntaxDiagonalKit
       SyntaxLoebKit ProofCodesKit ClosureListKit LoebListSteps
  val joinAnd = ClosureKit.joinAnd
  val () = List.app formStep (indexed closureSteps)
  val () = List.app groupStep groups
  val () = List.app pairStep pairFacts
  val steps = List.rev (!SyntaxClosedFormulaKit.proved)
  val {list,asContext,advance,step,...} = work {name = "axioms_of_loeb",steps = steps,needed = steps}
in
  val advance = advance
  fun assemble () =
    let
      val start = Time.now ()
      fun inT nm th = let val th = ThmWithPrf.name_theorem nm th val _ = ThmWithPrf.InT th in th end
      val D = contextMembers list
      fun derivable p = rw asContext (provable (D,p)) (step (D,p))
      val closure = inT "thm_closure_of_loeb_list" (proveFrom {given = fn _ => NONE,step = derivable o #2} [] (derivesClosure D))
      val () = say ("DerivesClosure: " ^ seconds start ^ " s")
      (* l derives DerivesClosure(ContextMembers(l)) *)
      val within = law1 "lem_loeb_list_derives_its_closure" (vari "k") (fn k => suppose [] (isCodeTerm (list,k)) (fn kT =>
        let
          val gl = gl_of kT val M = membersCode k
          val mV = closedValue (use (freshAll lem_context_members_code_closed [k]) (closedByTerm kT))
          fun constant c = closedValue (closedCode [] c)
          fun derived known whole facts goal = SyntaxImageKit.derive gl D known [mV] (lift gl (derivable whole)) facts goal
          val formFacts = map (fn p =>
            let
              val w = termFact (formOf p) val t = codeTermOf w
              val inside = use (use (use (freshAll thm_provable_is_provable [list,k,formOf p,t]) closure) (both kT (lift gl w)))
                             (lift gl (rw (fullyWritten p) (provable (D,formOf p)) (derivable p)))
            in (p,derived [closedValue (closedByTerm w),constant (codeOfTerm p)] (formStepCode p) [inside] (provableCode (M,codeOfTerm p))) end) closureSteps
          fun find x table = #2 (valOf (List.find (fn (y,_) => y = x) table))
          fun group ((symbol,items),done) =
            let val facts = map (fn Step p => find p formFacts | Group s => find s done) items
                val known = List.mapPartial (fn Step p => SOME (constant (codeOfTerm p)) | _ => NONE) items
            in (symbol,derived known (groupStepCode (symbol,items)) facts (groupCode symbol M)) :: done end
        in find "DerivesClosure" (List.foldl group [] groups) end))
      val () = (ignore (ThmWithPrf.InT within); say ("the list derives DerivesClosure for itself: " ^ seconds start ^ " s"))
      (* c in DerivedCodeTermPairs(D), for a pair c of pairFacts *)
      fun pairMember c =
        let val m = codeFact c val u = codeTermOf m
            val th = use (freshAll thm_derives_member_by_term [D,c,u,codeTermClass]) (both m (derivable (memberCode (u,codeTermClass))))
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
          val th = freshAll th (list :: ts)
          fun conjuncts (EInject (HP (TpConj [a,b]))) = a :: conjuncts b | conjuncts f = [f]
          val rest = tl (conjuncts (#1 (dest_impl (concl th))))
        in suppose [] (conjAll rest) (fn h =>
             let val facts = ClosureKit.splitAnd (length rest) h
             in use th (joinAnd (use (allE premise [hd ts]) (hd facts) :: facts)) end) end)
      val loeb = without "thm_loeb_for_the_list" ["p","t"] thm_loeb
      val second = without "thm_second_incompleteness_for_the_list" ["t"] thm_second_incompleteness
      (* [WHY] InT last: as in mktd1_closure_list.ML *)
      val results = map ThmWithPrf.InT [premise,loeb,second]
      val () = List.app (fn th => say (Truth.Expression.dStr dStr_init (concl th) ^ "\n#  open hypotheses: " ^ Int.toString (length (gl_of th)))) results
    in say ("done: " ^ seconds start ^ " s, peak " ^ peak ()); results end
end
end;
