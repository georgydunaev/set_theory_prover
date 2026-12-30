(* Contexts and their members, on codes: a context with one formula more, the sorts of the parts of a pair in ContextMemberPairs, and
   the inclusion of the empty context and of a longer one. For the files on what T derives about contexts (syntax_code_contexts.ML)
   and on lists of formulas (syntax_list_conjunction.ML). *)
use "mktd1/library/syntax_derivations.ML";
local
  open GlobVar ThmWithPrf SeqKit DunaevPairRules CardinalKit SyntaxCodeKit LeastClassKit SyntaxRelationKit SyntaxDerivationKit
  val (vp,vg,vh) = (vari "p",vari "g",vari "h")
  val memberClosure = conjunction contextMemberRules (fn W => unf def_context_member_closed_cert [W])
  val contextClosure = conjunction contextRules (fn W => unf def_context_closed_cert [W])
  fun subject m = #1 (dest_in (concl m))
  fun inclusionIff (g,h) = unf def_context_inclusion_cert [g,h]
  (* the inclusion, from: for each formula code p in g, p is in h *)
  fun inclusionI gl (g,h) prove =
    let val iff = inclusionIff (g,h) val (x,_) = dest_fora (rhsOf iff)
    in bwd iff (generalize x (fn p => suppose gl (And (In p formulaCodes) (inContext p g)) (prove p))) end
in
  fun longerContext pF gC = apply contextClosure thm_context_codes_closed contextCodes 1 [subject pF,subject gC] [pF,gC]
  fun firstInContext pF gC = apply memberClosure thm_context_member_pairs_closed contextMemberPairs 0 [subject pF,subject gC] [pF,gC]
  fun laterInContext pF qF gC m = apply memberClosure thm_context_member_pairs_closed contextMemberPairs 1
    [subject pF,subject qF,subject gC] [pF,qF,gC,m]
  val lem_context_member_parts = law2 "lem_context_member_parts" (vp,vg) (fn p => fn g =>
    suppose [] (inContext p g) (fn m =>
      let
        val (v,a,b) = (DefGen.fresh_var (),DefGen.fresh_var (),DefGen.fresh_var ())
        fun sorted (p,g) = And (In p formulaCodes) (In g contextCodes)
        val W = CKappa (ClassBound v (Fa a (Fa b (Impl (Eq (EVar v) (pr (EVar a,EVar b))) (sorted (EVar a,EVar b))))))
        (* the pair of p and g, two sets of these sorts *)
        fun inside pF gC =
          let val (p,g) = (subject pF,subject gC)
          in bwd (kappa_iff W (pr (p,g))) (andI (pairIsSet (in_set pF) (in_set gC))
               (allI a (allI b (suppose (gl_of pF) (Eq (pr (p,g)) (pr (EVar a,EVar b))) (fn e =>
                 let val parts = equalParts e
                 in andI (rw (andE1 parts) (In (EVar a) formulaCodes) (at pF e)) (rw (andE2 parts) (In (EVar b) contextCodes) (at gC e)) end))))) end
        val closed = closedI (List.take (letterNames,3)) contextMemberRules memberClosure [] W (fn i => fn _ => fn facts =>
          case (i,facts) of
            (0,[pF,gC]) => inside pF (longerContext pF gC)
          | (_,pF :: qF :: gC :: _) => inside pF (longerContext qF gC)
          | _ => err "lem_context_member_parts")
        val all = andE2 (fwd (kappa_iff W (pr (p,g))) (into (use (allE thm_context_member_pairs_induction [W]) closed) m))
      in use (allE all [p,g]) (eqRefl (gl_of m) (pr (p,g))) end))
  val thm_empty_context_inclusion = law1 "thm_empty_context_inclusion" vh (fn h =>
    inclusionI [] (emp,h) (fn p => fn m => botE (negE (at (allE lem_empty_context_no_member [p]) m) (andE2 m)) (inContext p h)))
  val thm_longer_context_inclusion = law3 "thm_longer_context_inclusion" (vp,vg,vh) (fn p => fn g => fn h =>
    suppose [] (And (inContext p h) (contextInclusion (g,h))) (fn a =>
      inclusionI (gl_of a) (pr (p,g),h) (fn q => fn m =>
        let
          val cases = use (allE lem_context_member_cases [q,p,g]) (andE2 m)
          val (first,later) = dest_or (concl cases)
          val e = hyp (first :: gl_of m) first and n = hyp (later :: gl_of m) later
        in orE cases (rw (eqSym e) (inContext q h) (at (andE1 a) e))
             (use (allE (at (fwd (inclusionIff (g,h)) (andE2 a)) n) [q]) (andI (at (andE1 m) n) n)) end)))
end;
