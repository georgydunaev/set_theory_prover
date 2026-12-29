(* DerivesClosure(D(l)) for one list l, GitLab #8560 (plan 10, step 4.10).

   The closed formulas in the premise DerivesClosure are proved in T when the library loads (SyntaxClosedFormulaKit.proved). Here l is the list
   of the definitions and closed axioms in all these proofs, each formula is proved again from D(l) by the program of step 4.5, and the
   premises are put together. Result:
     thm_closure_of_the_list             DerivesClosure(ContextMembers(l)),
     thm_provable_is_provable_from_list  D3 for this l, without the premise DerivesClosure.
   The work is done in pieces: bash program/experiments/mktd1_closure_list.sh. Each call proves some of the cited theorems and closed formulas in a few
   minutes and saves the state of Poly/ML; the next call goes on from there, so nothing is proved twice. The lines of the measurement begin with #.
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
      val eq = writtenForm true [name] (SyntaxSchemaKit.L 0)
      fun term s = if s = emp then ruleAt 0 [] [] else if s = num 1 then tagTerm 1 else let val (a,b) = pairParts s in pairTerm (term a) (term b) end
      val fact = term (#2 (dest_eq (concl eq)))
    in rw (eqSym eq) (isCodeTerm (name,codeTermOf fact)) fact end
  (* [WHY] Without the two closed formulas for Löb's theorem (GitHub #111): the one for D3 cites the whole proof of D3, and with it the list
     would have 2304 definitions and axioms instead of 663. *)
  fun isForLoeb code = case code of
      EInject (HC (CpSymbol (s,_,_))) => List.exists (fn t => s = t) ["DetachmentInsideStepCode","ReflectionStepCode"] | _ => false
  val steps = List.filter (fn (code,_) => not (isForLoeb code)) (List.rev (!SyntaxClosedFormulaKit.proved))
in
  val start = Time.now ()
  val (names,axioms,nodes) = cone (map (fn (_,th) => ThmWithPrf.prf th) steps)
  val () = say (Int.toString (length steps) ^ " closed formulas: " ^ Int.toString nodes ^ " nodes, " ^ Int.toString (length names)
                ^ " cited theorems, " ^ Int.toString (length axioms) ^ " definitions and axioms")
  (* The closed formulas in the premise f. The list has the axioms for all proved closed formulas, but those for the diagonal lemma are not proved from it here. *)
  fun codesIn f = case f of
      EInject (HP (TpConj [a,b])) => codesIn a @ codesIn b
    | EInject (HP (TpSymbol ("Provable",_,vals))) => written' (List.nth (relationArguments vals,1))
    | EInject (HP (TpSymbol (symbol,_,vals))) => codesIn (rhsOf (unf (certOf symbol) (relationArguments vals)))
    | EInject (HP (TpFora _)) => codesIn (#2 (dest_impl (concl (allE (Ident Fau f) (map (codeTermOf o nameTermFact) symbolNames)))))
    | _ => err "a premise of another form"
  and written' p = if List.exists (fn (code,_) => code = p) steps then [p] else (case p of
      EInject (HC (CpSymbol (symbol,_,[]))) => written' (#2 (dest_eq (concl (unf (certOf symbol) []))))
    | _ => err "a closed formula without a proof")
  val needed = let val codes = codesIn (derivesClosure emp) in List.filter (fn (code,_) => List.exists (fn c => c = code) codes) steps end
  val () = say (Int.toString (length needed) ^ " of them are in the premise DerivesClosure")
  (* The cited theorems, each one after those that it cites: then a piece of work is one theorem, and can be stored. *)
  val order =
    let
      val (names,_,_) = cone (map (fn (_,th) => ThmWithPrf.prf th) needed)
      val seen = ref ([] : string list) and result = ref ([] : string list)
      fun visit nm = if List.exists (fn m => m = nm) (!seen) then () else
        (seen := nm :: !seen; List.app visit (#1 (cone [ThmWithPrf.prf (ThmWithPrf.named_theorem nm)])); result := nm :: !result)
    in List.app visit (List.rev names); List.rev (!result) end
  val {D,list,asContext,member} = axiomClass "axioms_of_closure" axioms
  val () = say ("the class of the axioms: " ^ seconds start ^ " s")
  (* [WHY] Checked for T at once: the pedestal remembers it for a named theorem, so the last InT is short. *)
  fun inT th = (ignore (ThmWithPrf.InT th); th)
  val count = ref 0
  fun keep nm th = (count := !count + 1; inT (ThmWithPrf.name_theorem ("derivable_in_list_" ^ Int.toString (!count)) th))
  val translation = translate {D = D,member = member,keep = keep}
  val table = ref ([] : (Class.Expression * Thm) list)
  (* the closed formula number i, with its code as in the premise *)
  fun derived (i,(code,th)) =
    let
      val v = provableAt (D,code) (provableByCode D (#proof translation ("step_" ^ Int.toString i) (ThmWithPrf.prf th)))
    in table := (code,inT (ThmWithPrf.name_theorem ("lem_step_from_list_" ^ Int.toString i) v)) :: !table end
  (* what is left to prove, with the names for the measurement *)
  val left = ref (map (fn nm => (nm,fn () => ignore (#named translation nm))) order
                  @ map (fn (i,step) => ("step_" ^ Int.toString i,fn () => derived (i,step))) (SyntaxStepShapeKit.indexed needed))
  (* work for about this many seconds; at least one piece *)
  fun advance budget =
    let
      val begun = Time.now ()
      fun go () = case !left of
          [] => ()
        | (nm,prove) :: rest =>
            (prove (); #forget translation (); left := rest;
             say ("  " ^ nm ^ ": " ^ seconds begun ^ " s, peak " ^ peak () ^ ", left " ^ Int.toString (length rest));
             if Time.< (Time.- (Time.now (),begun),Time.fromSeconds budget) then go () else ())
    in go (); null (!left) end
  fun assemble () =
    let
      fun step p = case List.find (fn (code,_) => code = p) (!table) of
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
      val closure = ThmWithPrf.name_theorem "thm_closure_of_the_list" (rw asContext (derivesClosure (contextMembers list)) th)
      val last = law3 "thm_provable_is_provable_from_list" (vari "k",vari "p",vari "t") (fn k => fn p => fn t =>
        use (freshAll thm_provable_is_provable [list,k,p,t]) closure)
      (* [WHY] InT last: a statement of T does not combine with one of F. It refuses Omnis, Credo, Enc and unchecked assumptions. *)
      val (closure,last) = (ThmWithPrf.InT closure,ThmWithPrf.InT last)
      val () = List.app (fn th => say (Truth.Expression.dStr dStr_init (concl th) ^ "\n#  open hypotheses: " ^ Int.toString (length (gl_of th)))) [closure,last]
    in say ("done: " ^ seconds start ^ " s, peak " ^ peak ()); (closure,last) end
end
end;
