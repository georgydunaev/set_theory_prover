(* The conjunction of a list l given by a variable, on codes: what a context g derives about it, for every D, GitHub #40.

   thm_derivable_list_conjunction          g derives the conjunction iff it derives each member,
   thm_derivable_from_list_conjunction     q follows from the list iff it follows from its conjunction,
   thm_derivable_empty_list_conjunction    every context derives the conjunction of the empty list,
   thm_derivable_longer_list_conjunction, thm_derivable_one_member_conjunction   the list with one formula more, and with one formula,
   thm_derivable_smaller_list_conjunction  a list whose members are all in another one: also another order, repetitions, a part of a list. *)
use "mktd1/library/syntax_list_derivations.ML";
local
  open GlobVar ThmWithPrf SeqKit CardinalKit SyntaxCodeKit ClosureKit SyntaxRelationKit SyntaxDerivationKit SyntaxRuleKit SyntaxAxiomKit SyntaxListKit
       SyntaxListLawKit SyntaxListDerivationKit
  val (vD,vg,vl,vk,vp,vq) = (vari "D",vari "g",vari "l",vari "k",vari "p",vari "q")
  fun subject m = #1 (dest_in (concl m))
  val [firstAxiom,secondAxiom,bothAxiom,emptyAxiom] = List.tabulate (4,fn i => ("ConjunctionAxiom",i))
  fun codeFact lC = use (allE thm_list_conjunction_code_is_formula [subject lC]) lC
  fun longer pF lC = use (allE thm_list_conjunction_code_longer [subject pF,subject lC]) (both pF lC)
  fun derivesList D g l = derives D (g,listConjunctionCode l)
  (* from the conjunction of p and the list l to p (side 0), or to the conjunction of l (side 1); and back *)
  fun part D gC pF lC side d =
    let val lF = codeFact lC
        val (wholeF,step) = (use (allE thm_conjunction_code_is_formula [subject pF,subject lF]) (both pF lF),
                             #2 (axiom D gC (if side = 0 then firstAxiom else secondAxiom) [pF,lF,pF]))
    in detach D gC wholeF (if side = 0 then pF else lF) step (rw (longer pF lC) (derives D (subject gC,subject wholeF)) d) end
  fun join D gC pF lC d1 d2 =
    let val lF = codeFact lC
        val wholeF = use (allE thm_conjunction_code_is_formula [subject pF,subject lF]) (both pF lF)
        val (_,step) = axiom D gC bothAxiom [pF,lF,pF]
        val th = detach D gC lF wholeF (detach D gC pF (implication lF wholeF) step d1) d2
    in rw (eqSym (longer pF lC)) (derivesList D (subject gC) (#1 (dest_in (concl (longerContext pF lC))))) th end
in
  val thm_derivable_list_conjunction = law3 "thm_derivable_list_conjunction" (vD,vg,vl) (fn D => fn g => fn l =>
    suppose [] (And (In g contextCodes) (In l contextCodes)) (fn a =>
      let
        val (gC,lC) = (andE1 a,andE2 a)
        val each = fn p => derives D (g,p)
        fun P l = Iff (derivesList D g l) (allIn l each)
        fun iffI gl f h there back = DefGen.iff_intro (suppose gl f there) (suppose gl h back)
        val gl = gl_of a
        fun atEmpty _ =
          let val (_,d) = axiom D gC emptyAxiom (let val f = lift gl thm_empty_conjunction_code_is_formula in [f,f,f] end)
          in rw (eqSym (lift gl thm_list_conjunction_code_empty)) (derivesList D g emp) d end
        val empty = iffI gl (derivesList D g emp) (allIn emp each)
          (fn d => allInI (gl_of d) emp each (fn m =>
             let val p = #1 (DunaevPairRules.pairParts (subject m))
             in botE (negE (at (allE lem_empty_context_no_member [p]) m) m) (each p) end))
          (fn e => at (atEmpty ()) e)
        fun step pF lC th =
          let val l' = subject (longerContext pF lC)
          in iffI (gl_of th) (derivesList D g l') (allIn l' each)
               (fn d => allInI (gl_of d) l' each (fn m =>
                  let
                    val p = #1 (DunaevPairRules.pairParts (subject m))
                    val cases = use (allE lem_context_member_cases [p,subject pF,subject lC]) m
                    val (first,later) = dest_or (concl cases)
                    val (e,n) = (hyp (first :: gl_of m) first,hyp (later :: gl_of m) later)
                    fun of' side m = part D (at gC m) (at pF m) (at lC m) side (at d m)
                  in orE cases (rw (eqSym e) (each p) (of' 0 e)) (allInE (fwd (at th n) (of' 1 n)) n) end))
               (fn e =>
                  let
                    val (gC,pF,lC) = (at gC e,at pF e,at lC e)
                    val rest = allInI (gl_of e) (subject lC) each (fn m => allInE (at e m) (laterInContext (formulaOf m) (at pF m) (at lC m) m))
                  in join D gC pF lC (allInE e (firstInContext pF lC)) (bwd (at th e) rest) end) end
      in forContexts gl P empty step lC end))

  fun membersOf D gC lC d = fwd (use (allE thm_derivable_list_conjunction [D,subject gC,subject lC]) (both gC lC)) d
  fun fromMembers D gC lC e = bwd (use (allE thm_derivable_list_conjunction [D,subject gC,subject lC]) (both gC lC)) e
  fun cutList D lC hC qF e d = use (use (use (allE thm_derivable_list_cut [D,subject lC,subject hC,subject qF]) (joinAnd [lC,hC,qF])) e) d

  val thm_derivable_from_list_conjunction = law3 "thm_derivable_from_list_conjunction" (vD,vl,vq) (fn D => fn l => fn q =>
    suppose [] (And (In l contextCodes) (In q formulaCodes)) (fn a =>
      let
        val lF = codeFact (andE1 a)
        val emptyC = lift (gl_of a) emptyContextFact
        val one = longerContext lF emptyC
        fun parts d = (at (andE1 a) d,at lF d,at one d,at (andE2 a) d)
      in DefGen.iff_intro
           (suppose (gl_of a) (derives D (l,q)) (fn d =>
              let val (lC,lF,one,qF) = parts d
              in cutList D lC one qF (membersOf D one lC (assume D one lF (firstInContext lF (at emptyC d)))) d end))
           (suppose (gl_of a) (derives D (subject one,q)) (fn d =>
              let
                val (lC,lF,one,qF) = parts d
                val whole = fromMembers D lC lC (allInI (gl_of d) l (fn p => derives D (l,p)) (fn m => assume D (at lC m) (formulaOf m) m))
                val each = allInI (gl_of d) (subject one) (fn p => derives D (l,p)) (fn m =>
                  let
                    val p = #1 (DunaevPairRules.pairParts (subject m))
                    val cases = use (allE lem_context_member_cases [p,subject lF,emp]) m
                    val (first,later) = dest_or (concl cases)
                    val (e,n) = (hyp (first :: gl_of m) first,hyp (later :: gl_of m) later)
                  in orE cases (rw (eqSym e) (derives D (l,p)) (at whole e))
                       (botE (negE (at (allE lem_empty_context_no_member [p]) n) n) (derives D (l,p))) end)
              in cutList D one lC qF each d end)) end))

  val thm_derivable_empty_list_conjunction = law2 "thm_derivable_empty_list_conjunction" (vD,vg) (fn D => fn g =>
    suppose [] (In g contextCodes) (fn gC => fromMembers D gC (lift (gl_of gC) emptyContextFact)
      (allInI (gl_of gC) emp (fn p => derives D (g,p)) (fn m =>
        let val p = #1 (DunaevPairRules.pairParts (subject m))
        in botE (negE (at (allE lem_empty_context_no_member [p]) m) m) (derives D (g,p)) end))))

  val thm_derivable_longer_list_conjunction = law "thm_derivable_longer_list_conjunction" [vD,vg,vp,vl] (fn [D,g,p,l] =>
      suppose [] (conjAll [In g contextCodes,In p formulaCodes,In l contextCodes]) (fn a =>
        let val [gC,pF,lC] = splitAnd 3 a
        in DefGen.iff_intro
             (suppose (gl_of a) (derivesList D g (pr (p,l))) (fn d => andI (part D (at gC d) (at pF d) (at lC d) 0 d) (part D (at gC d) (at pF d) (at lC d) 1 d)))
             (suppose (gl_of a) (And (derives D (g,p)) (derivesList D g l)) (fn d => join D (at gC d) (at pF d) (at lC d) (andE1 d) (andE2 d))) end)
    | _ => err "thm_derivable_longer_list_conjunction")

  val thm_derivable_one_member_conjunction = law3 "thm_derivable_one_member_conjunction" (vD,vg,vp) (fn D => fn g => fn p =>
    suppose [] (And (In g contextCodes) (In p formulaCodes)) (fn a =>
      let
        val emptyC = lift (gl_of a) emptyContextFact
        val iff = use (allE thm_derivable_longer_list_conjunction [D,g,p,emp]) (joinAnd [andE1 a,andE2 a,emptyC])
        fun none d = use (allE thm_derivable_empty_list_conjunction [D,g]) (at (andE1 a) d)
      in DefGen.iff_intro (suppose (gl_of a) (derivesList D g (pr (p,emp))) (fn d => andE1 (fwd (at iff d) d)))
                  (suppose (gl_of a) (derives D (g,p)) (fn d => bwd (at iff d) (andI d (none d)))) end))

  val thm_derivable_smaller_list_conjunction = law "thm_derivable_smaller_list_conjunction" [vD,vg,vl,vk] (fn [D,g,l,k] =>
      suppose [] (conjAll [In g contextCodes,In l contextCodes,In k contextCodes,contextInclusion (l,k)]) (fn a =>
        let val [gC,lC,kC,sub] = splitAnd 4 a
        in suppose (gl_of a) (derivesList D g k) (fn d =>
             let val members = membersOf D (at gC d) (at kC d) d
             in fromMembers D (at gC d) (at lC d) (allInI (gl_of d) l (fn p => derives D (g,p)) (fn m =>
                  allInE (at members m) (memberOfLarger (at sub m) m))) end) end)
    | _ => err "thm_derivable_smaller_list_conjunction")
end;
val _ = List.app (ignore o ThmWithPrf.InT)
  [thm_derivable_list_conjunction,thm_derivable_from_list_conjunction,thm_derivable_empty_list_conjunction,thm_derivable_longer_list_conjunction,
   thm_derivable_one_member_conjunction,thm_derivable_smaller_list_conjunction];
