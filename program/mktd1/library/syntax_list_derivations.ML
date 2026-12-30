(* What the laws on lists of formulas need of a derivation: steps in DerivableSequents(D) under a context that is any code of a context.
   SyntaxCalculusKit (syntax_calculus.ML) has the same steps for contexts written as SML lists.

   thm_derivable_list_cut   if h derives each formula of the list l, and l derives q, then h derives q. *)
use "mktd1/library/syntax_calculus.ML";
use "mktd1/library/syntax_context_members.ML";
use "mktd1/library/syntax_list_connectives.ML";
structure SyntaxListDerivationKit =
struct
local
  (* [WHY] First, because its generalize and discharge are other functions than those of SeqKit and of this file. *)
  open SyntaxCalculusKit
  open GlobVar ThmWithPrf SeqKit CardinalKit SyntaxCodeKit ClosureKit LeastClassKit SyntaxRelationKit SyntaxDerivationKit SyntaxRuleKit SyntaxAxiomKit
       SyntaxSchemaKit SyntaxProvabilityKit SyntaxListKit SyntaxListLawKit
  fun subject m = #1 (dest_in (concl m))
  fun rule lemma D ts facts = use (allE lemma (D :: ts)) (joinAnd facts)
in
  fun derives D (g,p) = In (pr (g,p)) (derivableSequents D)
  (* for each formula p of the list l: P(p) *)
  fun allIn l P = let val v = vari "p" in Fa v (Impl (inContext (EVar v) l) (P (EVar v))) end
  (* the same as a theorem, from  prove m, m : p in l;  and its use at m *)
  fun allInI gl l P prove = generalize (vari "p") (fn p => suppose gl (inContext p l) prove)
  fun allInE th m = use (allE th [#1 (DunaevPairRules.pairParts (subject m))]) m
  fun formulaOf m = andE1 (use (allE lem_context_member_parts [#1 (DunaevPairRules.pairParts (subject m)),#2 (DunaevPairRules.pairParts (subject m))]) m)
  (* sub : ContextInclusion(l,k),  m : p in l  ==>  p in k *)
  fun memberOfLarger sub m =
    let val (p,l) = DunaevPairRules.pairParts (subject m)
        val k = case concl sub of EInject (HP (TpSymbol (_,_,[_,EInject (HLO (VClass k))]))) => k | _ => err "ContextInclusion"
    in use (allE (at (fwd (unf def_context_inclusion_cert [l,k]) sub) m) [p]) (andI (formulaOf m) m) end
  fun implication pF qF = use (allE thm_implication_code_is_formula [subject pF,subject qF]) (both pF qF)

  (* ---- the steps: gC : g a context code, pF, qF : formula codes ---- *)
  fun assume D gC pF m = rule lem_derivable_by_assumption D [subject gC,subject pF] [gC,pF,m]
  (* from g |- p to h |- p, for  sub : ContextInclusion(g,h) *)
  fun enlarge D gC hC pF sub d = rule lem_derivable_by_inclusion D [subject gC,subject hC,subject pF] [gC,hC,pF,sub,d]
  fun weaken D qF gC pF d =
    enlarge D gC (longerContext qF gC) pF (use (allE thm_context_inclusion_cons [subject qF,subject gC]) (both qF gC)) d
  fun detach D gC pF qF d1 d2 = rule lem_derivable_by_detachment D [subject gC,subject pF,subject qF] [gC,pF,qF,d1,d2]
  fun discharge D gC pF qF d = rule lem_derivable_by_discharge D [subject gC,subject pF,subject qF] [gC,pF,qF,d]
  (* from g |- p --> q to p, g |- q *)
  fun undischarge D gC pF qF d =
    let val lC = longerContext pF gC
    in detach D lC pF qF (weaken D pF gC (implication pF qF) d) (assume D lC pF (firstInContext pF gC)) end

  (* ---- the axioms for the connectives ---- *)
  (* the formula number i of a disjunction disjAll fs, from its proof *)
  fun place [_] 0 th = th
    | place (_ :: fs) 0 th = orI1 (disjAll fs) th
    | place (f :: fs) i th = orI2 f (place fs (i - 1) th)
    | place [] _ _ = err "place"
  val groups = [(def_implication_axiom_cert,implicationAxiom),(def_conjunction_axiom_cert,conjunctionAxiom),
                (def_disjunction_axiom_cert,disjunctionAxiom),(def_negation_axiom_cert,negationAxiom),
                (def_biconditional_axiom_cert,biconditionalAxiom)]
  (* the form number i of the axiom with this symbol, at three formula codes: that it is a formula, and that g derives it *)
  fun axiom D gC (symbol,i) facts =
    let
      val (cert,(_,forms)) = valOf (List.find (fn (_,(s,_)) => s = symbol) groups)
      val gl = gl_of (List.foldl (fn (f,longest) => if length (gl_of f) > length (gl_of longest) then f else longest) gC facts)
      val facts = map (lift gl) facts
      val ts = map subject facts
      val z = codeOf ts (List.nth (forms,i))
      val equations = map (fn form => Eq z (codeOf ts form)) forms
      val iff = unf cert [z]
      val instance = bwd iff (exIn (rhsOf iff) ts (andI (joinAnd facts) (place equations i (eqRefl gl z))))
      val propositional = unf def_propositional_axiom_cert [z]
      val member = bwd propositional (place (map (fn (_,(s,_)) => axiomSymbol s z) groups)
                     (valOf (List.find (fn k => #1 (#2 (List.nth (groups,k))) = symbol) (List.tabulate (length groups,fn k => k)))) instance)
      val logical = unf def_logical_axiom_cert [z]
      val (_,others) = dest_or (rhsOf logical)
      val zF = use (allE thm_propositional_axiom_is_formula [z]) member
      val ax = orI1 (In z D) (bwd logical (orI1 others member))
    in (zF,rule lem_derivable_by_axiom D [subject gC,z] [at gC zF,zF,ax]) end
end
end;

local
  open GlobVar ThmWithPrf SeqKit CardinalKit SyntaxCodeKit ClosureKit SyntaxRelationKit SyntaxDerivationKit SyntaxRuleKit SyntaxListLawKit SyntaxListDerivationKit
  val (vD,vl,vh,vq) = (vari "D",vari "l",vari "h",vari "q")
in
  val thm_derivable_list_cut = law "thm_derivable_list_cut" [vD,vl,vh,vq] (fn [D,l,h,q] =>
      suppose [] (conjAll [In l contextCodes,In h contextCodes,In q formulaCodes]) (fn a =>
        let
          val [lC,hC,qF] = splitAnd 3 a
          val each = fn p => derives D (h,p)
          val v = DefGen.fresh_var ()
          fun conclusion l q = Impl (In q formulaCodes) (Impl (derives D (l,q)) (derives D (h,q)))
          fun P l = Impl (allIn l each) (Fa v (conclusion l (EVar v)))
          val all = forContexts (gl_of a) P
            (suppose (gl_of a) (allIn emp each) (fn e => allI v (suppose (gl_of e) (In (EVar v) formulaCodes) (fn qF =>
              suppose (gl_of qF) (derives D (emp,EVar v)) (fn d =>
                enlarge D emptyContextFact (at hC d) (at qF d) (allE thm_empty_context_inclusion [h]) d)))))
            (fn pF => fn lC => fn th => suppose (gl_of th) (allIn (pr (#1 (dest_in (concl pF)),#1 (dest_in (concl lC)))) each) (fn e =>
              let
                val (pF,lC,hC) = (at pF e,at lC e,at hC e)
                val here = allInE e (firstInContext pF lC)
                val earlier = allInI (gl_of e) (#1 (dest_in (concl lC))) each (fn m => allInE (at e m) (laterInContext (formulaOf m) pF lC m))
                val th = use (at th e) earlier
              in allI v (suppose (gl_of e) (In (EVar v) formulaCodes) (fn qF => suppose (gl_of qF)
                   (derives D (pr (#1 (dest_in (concl pF)),#1 (dest_in (concl lC))),EVar v)) (fn d =>
                     let val code = implication pF qF
                         val shorter = discharge D lC pF qF d
                         val whole = use (use (allE (at th d) [#1 (dest_in (concl code))]) (at code d)) shorter
                     in detach D (at hC d) (at pF d) qF whole (at here d) end))) end))
        in suppose (gl_of a) (allIn l each) (fn e => use (allE (use (at (all lC) e) e) [q]) (at qF e)) end)
    | _ => err "thm_derivable_list_cut")
end;
val _ = ThmWithPrf.InT thm_derivable_list_cut;
