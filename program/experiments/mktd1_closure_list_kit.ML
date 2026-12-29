(* What the proofs about one list of definitions and closed axioms share: mktd1_closure_list.ML (GitHub #38) and mktd1_loeb_list.ML (GitHub #111).

   proveFrom {given,step}  proves a premise that is made of "this closed formula is provable from D" by conjunctions, defined symbols and
                           "for all code terms of these names", from the proofs of the closed formulas,
   stepsIn                 the closed formulas in such a premise,
   work                    the list l of the definitions and closed axioms in given proofs, and a proof of each closed formula from D(l), in pieces.
   The work is done in pieces: bash program/experiments/mktd1_closure_list.sh. Each call proves some of the cited theorems and closed formulas in a few
   minutes and saves the state of Poly/ML; the next call goes on from there, so nothing is proved twice. The lines of the measurement begin with #. *)
use "experiments/mktd1_proof_codes_rules.ML";
use "experiments/mktd1_proof_codes_translation.ML";
use "experiments/mktd1_proof_codes_axioms.ML";

exception NoStep;                                                                 (* the closed formula has no proof of its own *)
structure ClosureListKit =
struct
local
  open GlobVar ThmWithPrf SeqKit DunaevPairRules CardinalKit SyntaxCodeKit SyntaxNameKit SyntaxCodeTermKit SyntaxProvabilityKit SyntaxImageKit SyntaxSortKit
       SyntaxMemberKit SyntaxRelationMemberKit SyntaxContextCodeKit SyntaxAxiomStepKit SyntaxProvabilityCodeKit SyntaxProofKit ProofCodesKit
  fun pairTerm first second =
    ruleAt pairPlace [setOfCodeTerm first,setOfCodeTerm second,codeTermOf first,codeTermOf second] [first,second]
in
  fun relationArguments vals = map (fn EInject (HLO (VClass t)) => t | _ => err "an argument that is no class term") vals
  fun say s = (print ("#" ^ s ^ "\n"); TextIO.flushOut TextIO.stdOut)
  (* |- (c, its code term) in CodeTermPairs, for c that is written with pairs, the empty set and tags *)
  val termFact = SyntaxCodeSubstitutionKit.remembered
    let
      val tags = List.tabulate (lastTag,fn i => (num (i + 1),i + 1))
      val table = ref (fn _ => err "termFact") : (Class.Expression -> Thm) ref
      fun go c = if c = emp then ruleAt 0 [] [] else case List.find (fn (t,_) => t = c) tags of
          SOME (_,k) => tagTerm k
        | NONE => let val (a,b) = pairParts c in pairTerm (!table a) (!table b) end
      val () = table := SyntaxCodeSubstitutionKit.remembered go
    in fn c => !table c end
  (* |- c = c', where c' is the code c written with pairs, the empty set and tags.
     [WHY] A named lemma for each name and each code without parameters: a name is four bits at a time some hundred steps, and the same names are in
     every closed formula. *)
  local
    val tags = List.tabulate (lastTag,fn i => num (i + 1))
    fun bits t = case t of
        EInject (HC (CpSymbol (_,_,[EInject (HLO (VClass m))]))) =>
          Option.map (fn k => bitsEqual k m) (List.find (fn k => bits_in_front k m = t) (List.tabulate (16,fn k => k)))
      | _ => NONE
    fun next t = if t = num 0 then SOME (Thm.PedestalDef (hd numeral_certs) []) else if List.exists (fn k => t = k) tags then NONE else case symbolOf t of
        SOME (s,ts) => Option.map (fn form => form ts) (lookup codeDefinitions s)
      | NONE => (case t of
            EInject (HC (CpSymbol (symbol,_,[]))) => if String.isSuffix "Name" symbol then SOME (unf (certOf symbol) []) else NONE
          | _ => bits t)
    fun hasParameters t = case symbolOf t of SOME (_,_ :: _) => true | _ => false
    val count = ref 0
    val byParts = ref (fn _ => err "fullyWritten") : (Class.Expression -> Thm) ref
    val lemmaOf = SyntaxCodeSubstitutionKit.remembered (fn t =>
      let val eq = valOf (next t)
          val rest = if isSome (bits t) then writtenBy next (#2 (dest_eq (concl eq))) else !byParts (#2 (dest_eq (concl eq)))
      in count := !count + 1; ThmWithPrf.name_theorem ("lem_written_code_" ^ Int.toString (!count)) (eqTrans eq rest) end)
    val () = byParts := writtenBy (fn t => if t = num 0 orelse hasParameters t then next t else Option.map (fn _ => lemmaOf t) (next t))
  in
    val fullyWritten = SyntaxCodeSubstitutionKit.remembered (fn c => !byParts c)
  end
  (* |- (c, a code term of c) in CodeTermPairs, for a code without variables *)
  val codeFact = SyntaxCodeSubstitutionKit.remembered (fn c =>
    let val eq = fullyWritten c val fact = termFact (#2 (dest_eq (concl eq)))
    in rw (eqSym eq) (isCodeTerm (c,codeTermOf fact)) fact end)
  (* the premises  (a name, n) in CodeTermPairs  of a formula "for all n1, ..., if these are code terms of these names, then f": the names *)
  fun namesOf f = case f of
      EInject (HP (TpFora _)) =>
        let fun open' (g as EInject (HP (TpFora _))) = open' (concl (allE (Ident Fau g) [EVar (DefGen.fresh_var ())])) | open' g = g
            fun parts (EInject (HP (TpConj [a,b]))) = parts a @ parts b | parts g = [#1 (pairParts (#1 (dest_in g)))]
        in parts (#1 (dest_impl (open' f))) end
    | _ => err "namesOf"

  (* ---- the closed formulas in a premise ---- *)
  (* isStep p: p is the code of a closed formula that is proved. A premise may have a name for such a code. *)
  fun resolved isStep p = if isStep p then p else case p of
      EInject (HC (CpSymbol (symbol,_,[]))) => resolved isStep (#2 (dest_eq (concl (unf (certOf symbol) []))))
    | _ => err "a closed formula without a proof"
  fun stepsIn isStep f = case f of
      EInject (HP (TpConj [a,b])) => stepsIn isStep a @ stepsIn isStep b
    | EInject (HP (TpSymbol ("Provable",_,vals))) => [resolved isStep (List.nth (relationArguments vals,1))]
    | EInject (HP (TpSymbol (symbol,_,vals))) => stepsIn isStep (rhsOf (unf (certOf symbol) (relationArguments vals)))
    | EInject (HP (TpFora _)) => stepsIn isStep (#2 (dest_impl (concl (allE (Ident Fau f) (map (codeTermOf o codeFact) (namesOf f))))))
    | _ => err "a premise of another form"

  (* ---- the proof of a premise ---- *)
  (* given f: a proof of f, if f is not taken apart; step (D,p): a proof that the closed formula with the code p is provable from D. gl is the context. *)
  fun proveFrom {given : Truth.Expression -> Thm option,step : Class.Expression * Class.Expression -> Thm} gl f =
    let
      fun prove f = case given f of SOME th => lift gl th | NONE => (case f of
          EInject (HP (TpConj [a,b])) => andI (prove a) (prove b)
        | EInject (HP (TpSymbol ("Provable",_,vals))) =>
            (case relationArguments vals of
               [D,p] => (lift gl (step (D,p)) handle NoStep => (case p of
                   EInject (HC (CpSymbol (symbol,_,[]))) =>                                               (* the premise has the name of the code *)
                     let val eq = unf (certOf symbol) [] val q = #2 (dest_eq (concl eq)) in rw (lift gl (eqSym eq)) f (prove (provable (D,q))) end
                 | _ => err "a closed formula without a proof"))
             | _ => err "Provable")
        | EInject (HP (TpSymbol (symbol,_,vals))) =>
            let val iff = unf (certOf symbol) (relationArguments vals) in bwd iff (prove (rhsOf iff)) end
        | EInject (HP (TpFora _)) => forNames f
        | _ => err "a premise of another form")
      (* f: for all n1, n2, ..., if these are code terms of these names, then the premises for n1, n2, ....
         A set has one code term, so n1, n2, ... are the ones for which the closed formulas are proved. *)
      and forNames f =
        let
          val known = map codeFact (namesOf f)
          fun at' ns = dest_impl (concl (allE (Ident Fau f) ns))
          fun letters 0 _ ns k = k (List.rev ns)
            | letters i g ns k = let val (v,_) = dest_fora g in
                generalize v (fn n => letters (i - 1) (concl (allE (Ident Fau g) [n])) (n :: ns) k) end
        in letters (length known) f [] (fn ns => suppose gl (#1 (at' ns)) (fn h =>
             let
               val same = ListPair.map (fn (m,k) => sameTerm m (at k h)) (ClosureKit.splitAnd (length known) h,known)
               (* done: the code terms in place of the first letters *)
               fun back done [] = at (prove (#2 (at' (List.rev done)))) h
                 | back done (e :: es) = rw (eqSym e) (#2 (at' (List.rev done @ List.drop (ns,length done)))) (back (#2 (dest_eq (concl e)) :: done) es)
             in back [] same end)) end
    in prove f end

  (* ---- the list and the pieces of work ---- *)
  (* steps: the closed formulas whose definitions and axioms make the list, needed: those that are proved from it, each a code with its proof in T *)
  fun work {name,steps : (Class.Expression * Thm) list,needed : (Class.Expression * Thm) list} =
    let
      val start = Time.now ()
      val (names,axioms,nodes) = cone (map (ThmWithPrf.prf o #2) steps)
      val () = say (Int.toString (length steps) ^ " closed formulas: " ^ Int.toString nodes ^ " nodes, " ^ Int.toString (length names)
                    ^ " cited theorems, " ^ Int.toString (length axioms) ^ " definitions and axioms")
      val () = say (Int.toString (length needed) ^ " of them are proved from the list")
      (* The cited theorems, each one after those that it cites: then a piece of work is one theorem, and can be stored. *)
      val order =
        let
          val seen = Array.array (65536,[]) : string list Array.array and result = ref ([] : string list)
          fun place nm = CharVector.foldl (fn (c,h) => (h * 31 + ord c) mod 65536) 0 nm
          fun visit nm = let val i = place nm in if List.exists (fn m => m = nm) (Array.sub (seen,i)) then () else
            (Array.update (seen,i,nm :: Array.sub (seen,i)); List.app visit (citedBy (ThmWithPrf.prf (ThmWithPrf.named_theorem nm))); result := nm :: !result) end
        in List.app (fn (_,th) => List.app visit (citedBy (ThmWithPrf.prf th))) needed; List.rev (!result) end
      val {D,list,asContext,member} = axiomClass name axioms
      val () = say ("the class of the axioms: " ^ seconds start ^ " s")
      (* th with the name nm. [WHY] Its proof is checked for T at once and released: the pedestal remembers the check, and all proofs together
         need 30 GB for the list of Loeb's theorem. *)
      fun finished nm th = let val th = ThmWithPrf.name_theorem nm th in ThmWithPrf.release_proof nm; th end
      val count = ref 0
      fun keep _ th = (count := !count + 1; finished ("derivable_in_" ^ name ^ "_" ^ Int.toString (!count)) th)
      val translation = translate {D = D,member = member,keep = keep}
      val table = ref ([] : (Class.Expression * Thm) list)
      (* the closed formula number i, with its code as in the premise *)
      fun derived (i,(code,th)) =
        let
          val v = provableAt (D,code) (provableByCode D (#proof translation ("step_" ^ Int.toString i) (ThmWithPrf.prf th)))
        in table := (code,finished ("lem_step_from_" ^ name ^ "_" ^ Int.toString i) v) :: !table end
      (* what is left to prove, with the names for the measurement *)
      val left = ref (map (fn nm => (nm,fn () => ignore (#named translation nm))) order
                      @ map (fn (i,step) => ("step_" ^ Int.toString i,fn () => derived (i,step))) (SyntaxStepShapeKit.indexed needed))
      (* work for about this many seconds; at least one piece *)
      fun advance budget =
        let
          val begun = Time.now ()
          fun late () = Time.>= (Time.- (Time.now (),begun),Time.fromSeconds budget)
          fun go () = case !left of
              [] => ()
            | (nm,prove) :: rest =>
                (prove (); #forget translation (); left := rest;
                 if length rest mod 25 = 0 orelse late ()
                 then say ("  " ^ nm ^ ": " ^ seconds begun ^ " s, peak " ^ peak () ^ ", left " ^ Int.toString (length rest)) else ();
                 if late () then () else go ())
        in go (); null (!left) end
      (* |- the closed formula with the code p is provable from D *)
      fun step (_,p) = case List.find (fn (code,_) => code = p) (!table) of SOME (_,th) => th | NONE => raise NoStep
    in {D = D,list = list,asContext = asContext,advance = advance,step = step} end
end
end;
