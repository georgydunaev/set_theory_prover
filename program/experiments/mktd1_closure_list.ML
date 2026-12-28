(* DerivesClosure(D(l)) for one list l, GitLab #8560 (plan 10, step 4.10).

   The closed formulas in the premise DerivesClosure are proved in T when the library loads (SyntaxClosedFormulaKit.proved). Here l is the list
   of the definitions and closed axioms in all these proofs, each formula is proved again from D(l) by the program of step 4.5, and the
   premises are put together. Result:
     thm_closure_of_the_list             DerivesClosure(ContextMembers(l)),
     thm_provable_is_provable_from_list  D3 for this l, without the premise DerivesClosure.
   Run in program/ after a saved state (tools/heap_debug.sh gen experiments/mktd1_closure_list.ML). The lines of the measurement begin with #.
   With CLOSURE_COUNT=1 only the sizes are printed.
   [WHY] Not a part of the library: it takes minutes, and l and the constants for codes are definitions that only this result needs. *)
use "experiments/mktd1_proof_codes_rules.ML";
use "experiments/mktd1_proof_codes_translation.ML";
use "experiments/mktd1_proof_codes_axioms.ML";

structure ClosureListExperiment =
struct
local
  open GlobVar ThmWithPrf SeqKit DunaevPairRules CardinalKit SyntaxCodeKit SyntaxNameKit SyntaxCodeTermKit SyntaxProvabilityKit SyntaxImageKit SyntaxSortKit
       SyntaxMemberKit SyntaxRelationMemberKit SyntaxContextCodeKit SyntaxAxiomStepKit SyntaxProvabilityCodeKit SyntaxProofKit ProofCodesKit
  fun relationArguments vals = map (fn EInject (HLO (VClass t)) => t | _ => err "an argument that is no class term") vals
  fun say s = (print ("#" ^ s ^ "\n"); TextIO.flushOut TextIO.stdOut)
  fun pairTerm first second =
    ruleAt pairPlace [setOfCodeTerm first,setOfCodeTerm second,codeTermOf first,codeTermOf second] [first,second]
  (* |- (the name, its code term) in CodeTermPairs *)
  fun nameTermFact name =
    let
      val eq = writtenForm true [name] (SyntaxAxiomKit.L 0)
      fun term s = if s = emp then ruleAt 0 [] [] else if s = num 1 then tagTerm 1 else let val (a,b) = pairParts s in pairTerm (term a) (term b) end
      val fact = term (#2 (dest_eq (concl eq)))
    in rw (eqSym eq) (isCodeTerm (name,codeTermOf fact)) fact end
  val steps = List.rev (!SyntaxClosedFormulaKit.proved)
in
  val start = Time.now ()
  val (names,axioms,nodes) = cone (map (fn (_,th) => ThmWithPrf.prf th) steps)
  val () = say (Int.toString (length steps) ^ " closed formulas: " ^ Int.toString nodes ^ " nodes, " ^ Int.toString (length names)
                ^ " cited theorems, " ^ Int.toString (length axioms) ^ " definitions and axioms")
  fun run () =
    let
      val {D,list,asContext,member} = axiomClass "axioms_of_closure" axioms
      val () = say ("the class of the axioms: " ^ seconds start ^ " s")
      val count = ref 0
      fun keep nm th =
        (count := !count + 1;
         if size th > 20000 then say ("  " ^ nm ^ ": " ^ seconds start ^ " s, peak " ^ peak ()) else ();
         ThmWithPrf.name_theorem ("derivable_in_list_" ^ Int.toString (!count)) th)
      val translation = translate {D = D,member = member,keep = keep}
      (* the closed formula number i, with its code as in the premise *)
      fun derived (i,(code,th)) =
        let
          val v = provableByCode D (#proof translation ("step_" ^ Int.toString i) (ThmWithPrf.prf th))
          val same = SyntaxImageKit.written code
          val v = rw (eqSym same) (provable (D,code)) (writtenAs (provable (D,#2 (dest_eq (concl same)))) v)
        in if i mod 10 = 0 then say ("formula " ^ Int.toString i ^ ": " ^ seconds start ^ " s, peak " ^ peak ()) else ();
           (code,ThmWithPrf.name_theorem ("lem_step_from_list_" ^ Int.toString i) v) end
      val table = map derived (SyntaxStepShapeKit.indexed steps)
      fun step p = case List.find (fn (code,_) => code = p) table of
          SOME (_,th) => th
        | NONE => (case p of
              EInject (HC (CpSymbol (symbol,_,[]))) =>                                                     (* the premise has the name of the code *)
                let val eq = unf (certOf symbol) [] in rw (eqSym eq) (provable (D,p)) (step (#2 (dest_eq (concl eq)))) end
            | _ => err "a closed formula without a proof")
      (* the premise f: a conjunction of premises, a closed formula, or the steps for all code terms of the five names *)
      fun prove f = case f of
          EInject (HP (TpConj [a,b])) => andI (prove a) (prove b)
        | EInject (HP (TpSymbol ("Provable",_,vals))) => step (List.nth (relationArguments vals,1))
        | EInject (HP (TpSymbol (symbol,_,vals))) =>
            let val iff = unf (certOf symbol) (relationArguments vals) in bwd iff (prove (rhsOf iff)) end
        | EInject (HP (TpFora _)) => forNames f
        | _ => err "a premise of another form"
      (* f: for all n1, ..., n5, if these are code terms of the five names, then the premises for n1, ..., n5.
         A set has one code term, so n1, ..., n5 are the ones for which the closed formulas are proved. *)
      and forNames f =
        let
          val known = map nameTermFact symbolNames
          fun at' ns = dest_impl (concl (allE (Ident Fau f) ns))
          fun letters 0 ns k = k (List.rev ns)
            | letters i ns k = generalize (List.nth (nameLetters,length ns)) (fn n => letters (i - 1) (n :: ns) k)
        in letters (length known) [] (fn ns => suppose [] (#1 (at' ns)) (fn h =>
             let
               val same = ListPair.map (fn (m,k) => sameTerm m (at k h)) (ClosureKit.splitAnd (length known) h,known)
               (* done: the code terms in place of the first letters *)
               fun back done [] = at (prove (#2 (at' (List.rev done)))) h
                 | back done (e :: es) = rw (eqSym e) (#2 (at' (List.rev done @ List.drop (ns,length done)))) (back (#2 (dest_eq (concl e)) :: done) es)
             in back [] same end)) end
      val th = prove (derivesClosure D)
      val () = say ("the premises together: " ^ seconds start ^ " s")
      val closure = ThmWithPrf.InT (ThmWithPrf.name_theorem "thm_closure_of_the_list"
                      (rw asContext (derivesClosure (contextMembers list)) th))
      val last = law3 "thm_provable_is_provable_from_list" (vari "k",vari "p",vari "t") (fn k => fn p => fn t =>
        use (freshAll thm_provable_is_provable [list,k,p,t]) closure)
      val _ = ThmWithPrf.InT last
    in say ("done: " ^ seconds start ^ " s, peak " ^ peak ()); (closure,last) end
end
end;

val _ = if isSome (OS.Process.getEnv "CLOSURE_COUNT") then () else ignore (ClosureListExperiment.run ());
