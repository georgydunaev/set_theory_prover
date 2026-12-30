(* The disjunction of a list l given by a variable, on codes: what a context g derives about it, for every D, GitHub #40.

   thm_derivable_list_disjunction          it follows from each member,
   thm_derivable_from_list_disjunction     q follows from it iff q follows from each member: the use by cases,
   thm_derivable_from_empty_list_disjunction   from the disjunction of the empty list follows every formula,
   thm_derivable_from_longer_list_disjunction, thm_derivable_one_member_disjunction   the list with one formula more, and with one formula,
   thm_derivable_larger_list_disjunction   a list that has all members of another one. *)
use "mktd1/library/syntax_list_derivations.ML";
local
  open GlobVar ThmWithPrf SeqKit CardinalKit SyntaxCodeKit ClosureKit SyntaxRelationKit SyntaxDerivationKit SyntaxRuleKit SyntaxAxiomKit SyntaxListKit
       SyntaxListLawKit SyntaxListDerivationKit
  val (vD,vg,vl,vk,vp,vq) = (vari "D",vari "g",vari "l",vari "k",vari "p",vari "q")
  fun subject m = #1 (dest_in (concl m))
  val [firstAxiom,secondAxiom,casesAxiom,emptyAxiom] = List.tabulate (4,fn i => ("DisjunctionAxiom",i))
  fun member m = #1 (DunaevPairRules.pairParts (subject m))
  fun codeFact lC = use (allE thm_list_disjunction_code_is_formula [subject lC]) lC
  fun longer pF lC = use (allE thm_list_disjunction_code_longer [subject pF,subject lC]) (both pF lC)
  fun derivesList D g l = derives D (g,listDisjunctionCode l)
  (* g derives the disjunction of p and the list l, from p (side 0) or from the disjunction of l (side 1) *)
  fun extend D gC pF lC side d =
    let val lF = codeFact lC
        val wholeF = use (allE thm_disjunction_code_is_formula [subject pF,subject lF]) (both pF lF)
        val th = detach D gC (if side = 0 then pF else lF) wholeF
                   (#2 (axiom D gC (if side = 0 then firstAxiom else secondAxiom) [pF,lF,pF])) d
    in rw (eqSym (longer pF lC)) (derivesList D (subject gC) (subject (longerContext pF lC))) th end
  (* by cases on the last theorem of lem_context_member_cases *)
  fun byCases m (q,l) first later =
    let val cases = use (allE lem_context_member_cases [member m,q,l]) m
        val (a,b) = dest_or (concl cases)
    in orE cases (first (hyp (a :: gl_of m) a)) (later (hyp (b :: gl_of m) b)) end
  fun noMember m goal = botE (negE (at (allE lem_empty_context_no_member [member m]) m) m) goal
in
  val thm_derivable_list_disjunction = law "thm_derivable_list_disjunction" [vD,vg,vl,vp] (fn [D,g,l,p] =>
      suppose [] (conjAll [In g contextCodes,inContext p l,derives D (g,p)]) (fn a =>
        let
          val [gC,m,d] = splitAnd 3 a
          val lC = andE2 (use (allE lem_context_member_parts [p,l]) m)
          fun P l = allIn l (fn p => Impl (derives D (g,p)) (derivesList D g l))
          fun goal l m = Impl (derives D (g,member m)) (derivesList D g l)
          val all = forContexts (gl_of a) P
            (allInI (gl_of a) emp (fn p => Impl (derives D (g,p)) (derivesList D g emp)) (fn m => noMember m (goal emp m)))
            (fn pF => fn lC => fn th =>
              let val l' = subject (longerContext pF lC)
              in allInI (gl_of th) l' (fn p => Impl (derives D (g,p)) (derivesList D g l')) (fn m =>
                   let val p = member m
                   in suppose (gl_of m) (derives D (g,p)) (fn d => byCases (at m d) (subject pF,subject lC)
                        (fn e => extend D (at gC e) (at pF e) (at lC e) 0 (rw e (derives D (g,subject pF)) (at d e)))
                        (fn n => extend D (at gC n) (at pF n) (at lC n) 1 (use (allInE (at th n) n) (at d n)))) end) end) lC
        in use (allInE all m) d end)
    | _ => err "thm_derivable_list_disjunction")

  fun fromMember D gC m d = use (allE thm_derivable_list_disjunction [D,subject gC,#2 (DunaevPairRules.pairParts (subject m)),
                                                                      member m]) (joinAnd [gC,m,d])
  (* from rF, g |- q and p, g |- r to p, g |- q *)
  fun through D gC pF rF qF whole step =
    let val hC = longerContext pF gC
        val implied = weaken D pF gC (implication rF qF) (discharge D gC rF qF whole)
    in detach D hC rF qF implied step end

  val thm_derivable_from_list_disjunction = law "thm_derivable_from_list_disjunction" [vD,vg,vl,vq] (fn [D,g,l,q] =>
      suppose [] (conjAll [In g contextCodes,In l contextCodes,In q formulaCodes]) (fn a =>
        let
          val [gC,lC,qF] = splitAnd 3 a
          val each = fn p => derives D (pr (p,g),q)
          fun implied l = derives D (g,implicationCode (listDisjunctionCode l,q))
          val all = forContexts (gl_of a) (fn l => Impl (allIn l each) (implied l))
            (suppose (gl_of a) (allIn emp each) (fn e =>
              let
                val (gC,qF) = (at gC e,at qF e)
                val (_,d) = axiom D gC emptyAxiom [qF,qF,qF]
              in rw (eqSym (lift (gl_of e) thm_list_disjunction_code_empty)) (implied emp) d end))
            (fn pF => fn lC => fn th =>
              let val l' = subject (longerContext pF lC)
              in suppose (gl_of th) (allIn l' each) (fn e =>
                   let
                     val (gC,pF,lC,qF) = (at gC e,at pF e,at lC e,at qF e)
                     val lF = codeFact lC
                     val first = discharge D gC pF qF (allInE e (firstInContext pF lC))
                     val rest = use (at th e) (allInI (gl_of e) (subject lC) each (fn m =>
                       allInE (at e m) (laterInContext (formulaOf m) (at pF m) (at lC m) m)))
                     val wholeF = use (allE thm_disjunction_code_is_formula [subject pF,subject lF]) (both pF lF)
                     val (one,two,three) = (implication pF qF,implication lF qF,implication wholeF qF)
                     val (_,step) = axiom D gC casesAxiom [pF,lF,qF]
                     val made = detach D gC two three (detach D gC one (implication two three) step first) rest
                   in rw (eqSym (longer pF lC)) (implied l') made end) end) lC
          val lF = codeFact lC
        in DefGen.iff_intro
             (suppose (gl_of a) (derives D (pr (listDisjunctionCode l,g),q)) (fn d => allInI (gl_of d) l each (fn m =>
                let
                  val (gC,pF,lF,qF) = (at gC m,formulaOf m,at lF m,at qF m)
                  val hC = longerContext pF gC
                in through D gC pF lF qF (at d m) (fromMember D hC m (assume D hC pF (firstInContext pF gC))) end)))
             (suppose (gl_of a) (allIn l each) (fn e => undischarge D (at gC e) (at lF e) (at qF e) (use (at all e) e))) end)
    | _ => err "thm_derivable_from_list_disjunction")

  fun casesOf D gC lC qF = use (allE thm_derivable_from_list_disjunction [D,subject gC,subject lC,subject qF]) (joinAnd [gC,lC,qF])

  val thm_derivable_from_empty_list_disjunction = law3 "thm_derivable_from_empty_list_disjunction" (vD,vg,vq) (fn D => fn g => fn q =>
    suppose [] (And (In g contextCodes) (In q formulaCodes)) (fn a =>
      bwd (casesOf D (andE1 a) (lift (gl_of a) emptyContextFact) (andE2 a))
        (allInI (gl_of a) emp (fn p => derives D (pr (p,g),q)) (fn m => noMember m (derives D (pr (member m,g),q))))))

  val thm_derivable_from_longer_list_disjunction = law "thm_derivable_from_longer_list_disjunction" [vD,vg,vp,vl,vq] (fn [D,g,p,l,q] =>
      suppose [] (conjAll [In g contextCodes,In p formulaCodes,In l contextCodes,In q formulaCodes]) (fn a =>
        let
          val [gC,pF,lC,qF] = splitAnd 4 a
          val each = fn p => derives D (pr (p,g),q)
          val (whole,rest) = (casesOf D gC (longerContext pF lC) qF,casesOf D gC lC qF)
          fun fromList l = derives D (pr (listDisjunctionCode l,g),q)
        in DefGen.iff_intro
             (suppose (gl_of a) (fromList (pr (p,l))) (fn d =>
                let val members = fwd (at whole d) d
                in andI (allInE members (firstInContext (at pF d) (at lC d)))
                     (bwd (at rest d) (allInI (gl_of d) l each (fn m => allInE (at members m) (laterInContext (formulaOf m) (at pF m) (at lC m) m)))) end))
             (suppose (gl_of a) (And (each p) (fromList l)) (fn d =>
                bwd (at whole d) (allInI (gl_of d) (pr (p,l)) each (fn m => byCases m (p,l)
                  (fn e => rw (eqSym e) (each (member m)) (at (andE1 d) e))
                  (fn n => allInE (fwd (at rest n) (at (andE2 d) n)) n))))) end)
    | _ => err "thm_derivable_from_longer_list_disjunction")

  val thm_derivable_one_member_disjunction = law3 "thm_derivable_one_member_disjunction" (vD,vg,vp) (fn D => fn g => fn p =>
    suppose [] (And (In g contextCodes) (In p formulaCodes)) (fn a =>
      let
        val (gC,pF) = (andE1 a,andE2 a)
        val one = longerContext pF (lift (gl_of a) emptyContextFact)
        val each = fn r => derives D (pr (r,g),p)
        val same = assume D (longerContext pF gC) pF (firstInContext pF gC)
        val cases = bwd (casesOf D gC one pF) (allInI (gl_of a) (subject one) each (fn m => byCases m (p,emp)
          (fn e => rw (eqSym e) (each (member m)) (at same e))
          (fn n => noMember n (each (member m)))))
        val implied = discharge D gC (codeFact one) pF cases
      in DefGen.iff_intro (suppose (gl_of a) (derivesList D g (subject one)) (fn d => detach D (at gC d) (codeFact (at one d)) (at pF d) (at implied d) d))
                  (suppose (gl_of a) (derives D (g,p)) (fn d => fromMember D (at gC d) (firstInContext (at pF d) (lift (gl_of d) emptyContextFact)) d)) end))

  val thm_derivable_larger_list_disjunction = law "thm_derivable_larger_list_disjunction" [vD,vg,vl,vk] (fn [D,g,l,k] =>
      suppose [] (conjAll [In g contextCodes,In l contextCodes,In k contextCodes,contextInclusion (l,k)]) (fn a =>
        let
          val [gC,lC,kC,sub] = splitAnd 4 a
          val kF = codeFact kC
          val each = fn p => derives D (pr (p,g),listDisjunctionCode k)
          val cases = bwd (casesOf D gC lC kF) (allInI (gl_of a) l each (fn m =>
            let val (gC,pF) = (at gC m,formulaOf m) val hC = longerContext pF gC
            in fromMember D hC (memberOfLarger (at sub m) m) (assume D hC pF (firstInContext pF gC)) end))
          val implied = discharge D gC (codeFact lC) kF cases
        in suppose (gl_of a) (derivesList D g l) (fn d => detach D (at gC d) (codeFact (at lC d)) (at kF d) (at implied d) d) end)
    | _ => err "thm_derivable_larger_list_disjunction")
end;
val _ = List.app (ignore o ThmWithPrf.InT)
  [thm_derivable_list_disjunction,thm_derivable_from_list_disjunction,thm_derivable_from_empty_list_disjunction,thm_derivable_from_longer_list_disjunction,
   thm_derivable_one_member_disjunction,thm_derivable_larger_list_disjunction];
