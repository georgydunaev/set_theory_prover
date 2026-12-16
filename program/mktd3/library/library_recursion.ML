(**
  set_theory_prover/program/mktd3/library/library_recursion.ML
  Steps of transfinite recursion and the families of the ideal model.
  The records are listed in VerifiedTheorems.allTheorems (verified_theorems.ML).
**)

structure LibraryRecursion =
struct

  open LibraryRelations

  val thm_221_limit_ordinal_successor_closure_proj : TheoremRecord =
    let val a = Var "A" and b = Var "b"
        val limit = App (Const "LimitOrd", a)
        val parts = Let ("h", And (Ord a) (successorClosure a), Var "limit", Var "h")
        val conclusion = In (App (Const "SuccOrd", b)) a
    in {id = 221, name = "thm_limit_ordinal_successor_closure_proj",
        statement = Forall "A" TClass (Impl limit (Forall "b" TClass (Impl (In b a) conclusion))),
        proofProgram = Lam ("A", TClass, Lam ("limit", limit, Snd parts))} end

  (* 223. Universe Intersection with Ordinals Limit Irreflexivity Contradiction Step (MKTD3-theory mirror of Entry thm_universe_inter_on_is_limit_ordinal):
          forall U kap a.
            (((a in kap -> SuccOrd(a) in U) /\
              (SuccOrd(a) in U -> kap in kap)) /\
             ((kap in kap -> False) /\ a in kap)) ->
            False *)
  val thm_223_universe_inter_on_limit_irreflexivity_step : TheoremRecord = {
    id = 223,
    name = "thm_universe_inter_on_limit_irreflexivity_step",
    statement =
      Forall "U" TClass (
        Forall "kap" TClass (
          Forall "a" TClass (
            let
              val aInKap = In (Var "a") (Var "kap")
              val succInU = In (App (Const "SuccOrd", Var "a")) (Var "U")
              val kapInKap = In (Var "kap") (Var "kap")
            in
              Impl (And (And (Impl aInKap succInU) (Impl succInU kapInKap))
                        (And (Impl kapInKap (Const "False")) aInKap))
                   (Const "False")
            end))),
    proofProgram =
      Lam ("U", TClass,
        Lam ("kap", TClass,
          Lam ("a", TClass,
            let
              val aInKap = In (Var "a") (Var "kap")
              val succInU = In (App (Const "SuccOrd", Var "a")) (Var "U")
              val kapInKap = In (Var "kap") (Var "kap")
            in
              Lam ("h", And (And (Impl aInKap succInU) (Impl succInU kapInKap))
                            (And (Impl kapInKap (Const "False")) aInKap),
                App (Fst (Snd (Var "h")),
                     App (Snd (Fst (Var "h")),
                          App (Fst (Fst (Var "h")), Snd (Snd (Var "h"))))))
            end)))
  }

  (* 224. Von Neumann Cumulative Stage Subclass Inclusion in a Transitive Universe (MKTD3-theory mirror of Entry thm_von_neumann_stage_sub_universe):
          forall U Vstage kap a x.
            (((a in kap -> ValOf(Vstage, a) in U) /\
              (ValOf(Vstage, a) in U -> (x in ValOf(Vstage, a) -> x in U))) /\
             (a in kap /\ x in ValOf(Vstage, a))) ->
            x in U *)
  val thm_224_von_neumann_stage_sub_universe_step : TheoremRecord = {
    id = 224,
    name = "thm_von_neumann_stage_sub_universe_step",
    statement =
      Forall "U" TClass (
        Forall "Vstage" TClass (
          Forall "kap" TClass (
            Forall "a" TClass (
              Forall "x" TClass (
                let
                  val va = App (App (Const "ValOf", Var "Vstage"), Var "a")
                  val aKap = In (Var "a") (Var "kap")
                  val vaU = In va (Var "U")
                  val xVa = In (Var "x") va
                  val xU = In (Var "x") (Var "U")
                in
                  Impl (And (And (Impl aKap vaU) (Impl vaU (Impl xVa xU)))
                            (And aKap xVa))
                       xU
                end))))),
    proofProgram =
      Lam ("U", TClass,
        Lam ("Vstage", TClass,
          Lam ("kap", TClass,
            Lam ("a", TClass,
              Lam ("x", TClass,
                let
                  val va = App (App (Const "ValOf", Var "Vstage"), Var "a")
                  val aKap = In (Var "a") (Var "kap")
                  val vaU = In va (Var "U")
                  val xVa = In (Var "x") va
                  val xU = In (Var "x") (Var "U")
                in
                  Lam ("h", And (And (Impl aKap vaU) (Impl vaU (Impl xVa xU)))
                                (And aKap xVa),
                    App (App (Snd (Fst (Var "h")),
                              App (Fst (Fst (Var "h")), Fst (Snd (Var "h")))),
                         Snd (Snd (Var "h"))))
                end)))))
  }

  val thm_225_universe_sub_von_neumann_stage_rank_step : TheoremRecord = {
    id = 225,
    name = "thm_universe_sub_von_neumann_stage_rank_step",
    statement =
      Forall "U" TClass (
        Forall "Vstage" TClass (
          Forall "RankOp" TClass (
            Forall "kap" TClass (
              Forall "x" TClass (
                let
                  val srkx = App (Const "SuccOrd", App (App (Const "ValOf", Var "RankOp"), Var "x"))
                  val vsrk = App (App (Const "ValOf", Var "Vstage"), srkx)
                  val vkap = App (App (Const "ValOf", Var "Vstage"), Var "kap")
                  val xU = In (Var "x") (Var "U")
                  val srkKap = In srkx (Var "kap")
                  val xVsrk = In (Var "x") vsrk
                  val xVkap = In (Var "x") vkap
                in
                  Impl (And (And (Impl xU srkKap) (Impl xU xVsrk))
                            (Impl (And srkKap xVsrk) xVkap))
                       (Impl xU xVkap)
                end))))),
    proofProgram =
      Lam ("U", TClass,
        Lam ("Vstage", TClass,
          Lam ("RankOp", TClass,
            Lam ("kap", TClass,
              Lam ("x", TClass,
                let
                  val srkx = App (Const "SuccOrd", App (App (Const "ValOf", Var "RankOp"), Var "x"))
                  val vsrk = App (App (Const "ValOf", Var "Vstage"), srkx)
                  val vkap = App (App (Const "ValOf", Var "Vstage"), Var "kap")
                  val xU = In (Var "x") (Var "U")
                  val srkKap = In srkx (Var "kap")
                  val xVsrk = In (Var "x") vsrk
                  val xVkap = In (Var "x") vkap
                in
                  Lam ("h", And (And (Impl xU srkKap) (Impl xU xVsrk))
                                (Impl (And srkKap xVsrk) xVkap),
                    Lam ("hxU", xU,
                      App (Snd (Var "h"),
                           Pair (App (Fst (Fst (Var "h")), Var "hxU"),
                                 App (Snd (Fst (Var "h")), Var "hxU")))))
                end)))))
  }

  (* 226. Domain Restriction Membership Biconditional (MKTD3-theory mirror of Entry def_domain_restriction):
          forall F A z.
            (z in Restrict(F, A) -> (z in F /\ pr1(z) in A)) /\
            ((z in F /\ pr1(z) in A) -> z in Restrict(F, A))
          Proved directly by definitional conversion of Restrict(F, A) in DependentEval.unfoldDefs. *)
  val thm_226_domain_restriction_elem_iff : TheoremRecord = {
    id = 226,
    name = "thm_domain_restriction_elem_iff",
    statement =
      Forall "F" TClass (
        Forall "A" TClass (
          Forall "z" TClass (
            let
              val rFA = App (App (Const "Restrict", Var "F"), Var "A")
              val pr1z = App (Const "DunaevPr1", Var "z")
              val lhs = In (Var "z") rFA
              val rhs = And (In (Var "z") (Var "F")) (In pr1z (Var "A"))
            in
              Iff lhs rhs
            end))),
    proofProgram =
      Lam ("F", TClass,
        Lam ("A", TClass,
          Lam ("z", TClass,
            let
              val rFA = App (App (Const "Restrict", Var "F"), Var "A")
              val pr1z = App (Const "DunaevPr1", Var "z")
              val lhs = In (Var "z") rFA
              val rhs = And (In (Var "z") (Var "F")) (In pr1z (Var "A"))
            in
              DefIff lhs rhs
            end)))
  }

  (* 227. Step 1 of Transfinite Recursion on On: Coherence of Approximations (MKTD3-theory mirror of Entry thm_transfinite_approx_coherence):
          forall G g h B.
            (((B in Dom(g) -> ValOf(g, B) = ValOf(G, Restrict(g, B))) /\
              ((B in Dom(h) /\ Restrict(g, B) = Restrict(h, B)) ->
               ValOf(h, B) = ValOf(G, Restrict(g, B)))) /\
             ((B in Dom(g) /\ B in Dom(h)) /\ Restrict(g, B) = Restrict(h, B))) ->
            (ValOf(g, B) = ValOf(G, Restrict(g, B)) /\
             ValOf(g, B) = ValOf(h, B))
          Proved constructively using pst_eq_sym and pst_eq_trans to deduce ValOf(g, B) = ValOf(h, B). *)
  val thm_227_transfinite_approx_coherence_step : TheoremRecord = {
    id = 227,
    name = "thm_transfinite_approx_coherence_step",
    statement =
      Forall "G" TClass (
        Forall "g" TClass (
          Forall "h" TClass (
            Forall "B" TClass (
              let
                val bDomg = In (Var "B") (App (Const "Dom", Var "g"))
                val bDomh = In (Var "B") (App (Const "Dom", Var "h"))
                val rgB = App (App (Const "Restrict", Var "g"), Var "B")
                val rhB = App (App (Const "Restrict", Var "h"), Var "B")
                val gB = App (App (Const "ValOf", Var "g"), Var "B")
                val hB = App (App (Const "ValOf", Var "h"), Var "B")
                val gRgB = App (App (Const "ValOf", Var "G"), rgB)
                val eqR = Eq rgB rhB
                val eqgG = Eq gB gRgB
                val eqhG = Eq hB gRgB
                val eqgh = Eq gB hB
              in
                Impl (And (And (Impl bDomg eqgG)
                               (Impl (And bDomh eqR) eqhG))
                          (And (And bDomg bDomh) eqR))
                     (And eqgG eqgh)
              end)))),
    proofProgram =
      Lam ("G", TClass,
        Lam ("g", TClass,
          Lam ("h", TClass,
            Lam ("B", TClass,
              let
                val bDomg = In (Var "B") (App (Const "Dom", Var "g"))
                val bDomh = In (Var "B") (App (Const "Dom", Var "h"))
                val rgB = App (App (Const "Restrict", Var "g"), Var "B")
                val rhB = App (App (Const "Restrict", Var "h"), Var "B")
                val gB = App (App (Const "ValOf", Var "g"), Var "B")
                val hB = App (App (Const "ValOf", Var "h"), Var "B")
                val gRgB = App (App (Const "ValOf", Var "G"), rgB)
                val eqR = Eq rgB rhB
                val eqgG = Eq gB gRgB
                val eqhG = Eq hB gRgB
              in
                Lam ("hyp", And (And (Impl bDomg eqgG)
                                     (Impl (And bDomh eqR) eqhG))
                                (And (And bDomg bDomh) eqR),
                  let
                    val hgG = App (Fst (Fst (Var "hyp")), Fst (Fst (Snd (Var "hyp"))))
                    val hhG = App (Snd (Fst (Var "hyp")),
                                   Pair (Snd (Fst (Snd (Var "hyp"))), Snd (Snd (Var "hyp"))))
                    val hGh = App (App (App (equalityProof "pst_eq_sym", hB), gRgB), hhG)
                    val hgh = App (App (App (App (App (equalityProof "pst_eq_trans", gB), gRgB), hB), hgG), hGh)
                  in
                    Pair (hgG, hgh)
                  end)
              end))))
  }

  (* 228. Steps 2 and 3 of Transfinite Recursion on On: Global Recursion Equation (MKTD3-theory mirror of Entry thm_transfinite_recursion_equation):
          forall G F g A.
            ((A in Dom(g) /\ Restrict(F, A) = Restrict(g, A)) ->
             ValOf(g, A) = ValOf(G, Restrict(F, A))) ->
            (((ValOf(F, A) = ValOf(g, A)) /\
              (A in Dom(g) /\ Restrict(F, A) = Restrict(g, A))) ->
             ValOf(F, A) = ValOf(G, Restrict(F, A)))
          Proved via pst_eq_trans without assuming any tautological transitivity premise. *)
  val thm_228_transfinite_recursion_equation_step : TheoremRecord = {
    id = 228,
    name = "thm_transfinite_recursion_equation_step",
    statement =
      Forall "G" TClass (
        Forall "F" TClass (
          Forall "g" TClass (
            Forall "A" TClass (
              let
                val aDomg = In (Var "A") (App (Const "Dom", Var "g"))
                val rFA = App (App (Const "Restrict", Var "F"), Var "A")
                val rgA = App (App (Const "Restrict", Var "g"), Var "A")
                val fA = App (App (Const "ValOf", Var "F"), Var "A")
                val gA = App (App (Const "ValOf", Var "g"), Var "A")
                val gRFA = App (App (Const "ValOf", Var "G"), rFA)
                val eqR = Eq rFA rgA
                val eqFG = Eq fA gA
                val eqGG = Eq gA gRFA
                val eqConcl = Eq fA gRFA
              in
                Impl (Impl (And aDomg eqR) eqGG)
                     (Impl (And eqFG (And aDomg eqR)) eqConcl)
              end)))),
    proofProgram =
      Lam ("G", TClass,
        Lam ("F", TClass,
          Lam ("g", TClass,
            Lam ("A", TClass,
              let
                val aDomg = In (Var "A") (App (Const "Dom", Var "g"))
                val rFA = App (App (Const "Restrict", Var "F"), Var "A")
                val rgA = App (App (Const "Restrict", Var "g"), Var "A")
                val fA = App (App (Const "ValOf", Var "F"), Var "A")
                val gA = App (App (Const "ValOf", Var "g"), Var "A")
                val gRFA = App (App (Const "ValOf", Var "G"), rFA)
                val eqR = Eq rFA rgA
                val eqFG = Eq fA gA
                val eqGG = Eq gA gRFA
              in
                Lam ("hLaw", Impl (And aDomg eqR) eqGG,
                  Lam ("w", And eqFG (And aDomg eqR),
                    App (App (App (App (App (equalityProof "pst_eq_trans", fA), gA), gRFA),
                              Fst (Var "w")),
                         App (Var "hLaw", Snd (Var "w")))))
              end))))
  }

  (* 229. Step 4 of Transfinite Recursion on On: Uniqueness (MKTD3-theory mirror of Entry thm_transfinite_recursion_uniqueness):
          forall G F H A.
            (((A in On -> ValOf(F, A) = ValOf(G, Restrict(F, A))) /\
              ((A in On /\ Restrict(F, A) = Restrict(H, A)) ->
               ValOf(H, A) = ValOf(G, Restrict(F, A)))) /\
             (A in On /\ Restrict(F, A) = Restrict(H, A))) ->
            (ValOf(F, A) = ValOf(G, Restrict(F, A)) /\
             ValOf(F, A) = ValOf(H, A))
          Proved via pst_eq_sym and pst_eq_trans. *)
  val thm_229_transfinite_recursion_uniqueness_step : TheoremRecord = {
    id = 229,
    name = "thm_transfinite_recursion_uniqueness_step",
    statement =
      Forall "G" TClass (
        Forall "F" TClass (
          Forall "H" TClass (
            Forall "A" TClass (
              let
                val aOn = In (Var "A") (Const "On")
                val rFA = App (App (Const "Restrict", Var "F"), Var "A")
                val rHA = App (App (Const "Restrict", Var "H"), Var "A")
                val fA = App (App (Const "ValOf", Var "F"), Var "A")
                val hA = App (App (Const "ValOf", Var "H"), Var "A")
                val gRFA = App (App (Const "ValOf", Var "G"), rFA)
                val eqR = Eq rFA rHA
                val eqFG = Eq fA gRFA
                val eqHG = Eq hA gRFA
                val eqFH = Eq fA hA
              in
                Impl (And (And (Impl aOn eqFG)
                               (Impl (And aOn eqR) eqHG))
                          (And aOn eqR))
                     (And eqFG eqFH)
              end)))),
    proofProgram =
      Lam ("G", TClass,
        Lam ("F", TClass,
          Lam ("H", TClass,
            Lam ("A", TClass,
              let
                val aOn = In (Var "A") (Const "On")
                val rFA = App (App (Const "Restrict", Var "F"), Var "A")
                val rHA = App (App (Const "Restrict", Var "H"), Var "A")
                val fA = App (App (Const "ValOf", Var "F"), Var "A")
                val hA = App (App (Const "ValOf", Var "H"), Var "A")
                val gRFA = App (App (Const "ValOf", Var "G"), rFA)
                val eqR = Eq rFA rHA
                val eqFG = Eq fA gRFA
                val eqHG = Eq hA gRFA
              in
                Lam ("hyp", And (And (Impl aOn eqFG)
                                     (Impl (And aOn eqR) eqHG))
                                (And aOn eqR),
                  let
                    val hFG = App (Fst (Fst (Var "hyp")), Fst (Snd (Var "hyp")))
                    val hHG = App (Snd (Fst (Var "hyp")), Snd (Var "hyp"))
                    val hGH = App (App (App (equalityProof "pst_eq_sym", hA), gRFA), hHG)
                    val hFH = App (App (App (App (App (equalityProof "pst_eq_trans", fA), gRFA), hA), hFG), hGH)
                  in
                    Pair (hFG, hFH)
                  end)
              end))))
  }

  (* 230. Application of Transfinite Recursion on On to the Von Neumann Hierarchy (MKTD3-theory mirror of Entry thm_von_neumann_hierarchy_by_transfinite_recursion):
          forall V A Ufam.
            (ValOf(V, A) = App(VonNeumannStepG, Restrict(V, A)) /\
             App(VonNeumannStepG, Restrict(V, A)) = Ufam) ->
            ValOf(V, A) = Ufam
          Proved directly via pst_eq_trans without any tautological implication hypothesis. *)
  val thm_230_von_neumann_hierarchy_by_transfinite_recursion_step : TheoremRecord = {
    id = 230,
    name = "thm_von_neumann_hierarchy_by_transfinite_recursion_step",
    statement =
      Forall "V" TClass (
        Forall "A" TClass (
          Forall "Ufam" TClass (
            let
              val vA = App (App (Const "ValOf", Var "V"), Var "A")
              val stepRVA = App (Const "VonNeumannStepG", App (App (Const "Restrict", Var "V"), Var "A"))
              val eq1 = Eq vA stepRVA
              val eq2 = Eq stepRVA (Var "Ufam")
              val eq3 = Eq vA (Var "Ufam")
            in
              Impl (And eq1 eq2) eq3
            end))),
    proofProgram =
      Lam ("V", TClass,
        Lam ("A", TClass,
          Lam ("Ufam", TClass,
            let
              val vA = App (App (Const "ValOf", Var "V"), Var "A")
              val stepRVA = App (Const "VonNeumannStepG", App (App (Const "Restrict", Var "V"), Var "A"))
              val eq1 = Eq vA stepRVA
              val eq2 = Eq stepRVA (Var "Ufam")
            in
              Lam ("h", And eq1 eq2,
                App (App (App (App (App (equalityProof "pst_eq_trans", vA), stepRVA), Var "Ufam"),
                          Fst (Var "h")),
                     Snd (Var "h")))
            end)))
  }

  (* 231. Dependent Sum (Sigma-Type) Family Class Model Bridge (Foundations ch. 130, Entry thm_sigma_model):
          forall F.
            ((Sigma (x:Class). Sigma (y:Class). OPair(x, y) in Sigma(F)) ->
             (Sigma (x:Class). Sigma (y:Class). (x in Dom(F) /\ y in ValOf(F, x)))) /\
            ((Sigma (x:Class). Sigma (y:Class). (x in Dom(F) /\ y in ValOf(F, x))) ->
             (Sigma (x:Class). Sigma (y:Class). OPair(x, y) in Sigma(F)))
          [WHY] M4 (#8137): the strong Sigma is intended here; the statement is about the
          dependent pair itself and the proof projects both witnesses (Fst).
          Constructs a dependent Sigma-type proof object in MKTD3-system directly from a
          class-membership proof OPair(x, y) in Sigma(F) (and vice versa) via definitional
          unfolding of thm_sigma_model. *)
  val thm_231_sigma_family_model_dependent_pair_bridge : TheoremRecord = {
    id = 231,
    name = "thm_sigma_family_model_dependent_pair_bridge",
    statement =
      Forall "F" TClass (
        let
          val domB = App (Const "Dom", Var "F")
          val sigB = App (Const "SigmaModel", Var "F")
          val classMemSigma =
            Sigma ("x", TClass,
              Sigma ("y", TClass,
                In (App (App (Const "DOPair", Var "x"), Var "y")) sigB))
          val depSumType =
            Sigma ("x", TClass,
              Sigma ("y", TClass,
                And (In (Var "x") domB)
                    (In (Var "y") (App (App (Const "ValOf", Var "F"), Var "x")))))
        in
          IffLarge classMemSigma depSumType
        end),
    proofProgram =
      Lam ("F", TClass,
        let
          val domB = App (Const "Dom", Var "F")
          val sigB = App (Const "SigmaModel", Var "F")
          val classMemSigma =
            Sigma ("x", TClass,
              Sigma ("y", TClass,
                In (App (App (Const "DOPair", Var "x"), Var "y")) sigB))
          val depSumType =
            Sigma ("x", TClass,
              Sigma ("y", TClass,
                And (In (Var "x") domB)
                    (In (Var "y") (App (App (Const "ValOf", Var "F"), Var "x")))))
        in
          Pair (
            Lam ("w", classMemSigma,
              Pair (Fst (Var "w"),
                    Pair (Fst (Snd (Var "w")), Snd (Snd (Var "w"))))),
            Lam ("w", depSumType,
              Pair (Fst (Var "w"),
                    Pair (Fst (Snd (Var "w")), Snd (Snd (Var "w"))))))
        end)
  }

  (* Pointwise section predicate bridge for the dependent-product model.
          [WHY] PiModel here is the historical pointwise predicate on sets,
          not MKTD1 def_dependent_product's pure function-graph carrier:

          forall F f x.
            (f in PiModel(F) /\ x in Dom(F)) ->
            exists (y:Class). (y = ValOf(f, x) /\ y in ValOf(F, x))
          [WHY] M4 (#8137): a proposition, so the weak existential; no proof projects y.
          Constructs a dependent existence/fiber proof in MKTD3-system directly from the
          class-membership proof f in PiModel(F) and x in Dom(F), interpreting f in PiModel(F)
          as sethood of f together with the dependent product section
          Pi (u:Class). (u in Dom(F) -> ValOf(f, u) in ValOf(F, u)). *)
  val thm_232_pi_family_model_dependent_product_bridge : TheoremRecord = {
    id = 232,
    name = "thm_pi_family_model_dependent_product_bridge",
    statement =
      Forall "F" TClass (
        Forall "f" TClass (
          Forall "x" TClass (
            let
              val piB = App (Const "PiModel", Var "F")
              val domB = App (Const "Dom", Var "F")
              val fx = App (App (Const "ValOf", Var "f"), Var "x")
              val bx = App (App (Const "ValOf", Var "F"), Var "x")
            in
              Impl (And (In (Var "f") piB) (In (Var "x") domB))
                   (Exists "y" TClass (And (Eq (Var "y") fx) (In (Var "y") bx)))
            end))),
    proofProgram =
      Lam ("F", TClass,
        Lam ("f", TClass,
          Lam ("x", TClass,
            let
              val piB = App (Const "PiModel", Var "F")
              val domB = App (Const "Dom", Var "F")
              val fx = App (App (Const "ValOf", Var "f"), Var "x")
              val secType =
                Pi ("u", TClass,
                  Impl (In (Var "u") domB)
                       (In (App (App (Const "ValOf", Var "f"), Var "u"))
                           (App (App (Const "ValOf", Var "F"), Var "u"))))
            in
              Lam ("h", And (In (Var "f") piB) (In (Var "x") domB),
                Let ("sec", secType,
                  Let ("member", And (IsSet (Var "f")) secType, Fst (Var "h"), Snd (Var "member")),
                  ExIntro ("y", TClass, And (Eq (Var "y") fx) (In (Var "y") (App (App (Const "ValOf", Var "F"), Var "x"))))
                    fx (Pair (Refl fx, App (App (Var "sec", Var "x"), Snd (Var "h"))))))
            end)))
  }

  (* 233. Reduced Object-Level 3-Argument Variable Substitution Laws in MKTD3-theory (Mirror of Entry def_reduced_var_subst & thm_reduced_var_subst_laws):
          forall t x v u.
            (((v = x /\ u in t) -> u in SubstVar(t, x, v)) /\
             (((v = x -> False) /\ u in v) -> u in SubstVar(t, x, v)))
          Proved by definitional conversion of SubstVar(t, x, v) in DependentEval.unfoldDefs. *)
  val thm_233_reduced_var_subst_hit_and_miss : TheoremRecord = {
    id = 233,
    name = "thm_reduced_var_subst_hit_and_miss",
    statement =
      Forall "t" TClass (
        Forall "x" TClass (
          Forall "v" TClass (
            Forall "u" TClass (
              let
                val sv = App (App (App (Const "SubstVar", Var "t"), Var "x"), Var "v")
                val uInSV = In (Var "u") sv
                val hitHyp = And (Eq (Var "v") (Var "x")) (In (Var "u") (Var "t"))
                val missHyp = And (Impl (Eq (Var "v") (Var "x")) (Const "False")) (In (Var "u") (Var "v"))
              in
                And (Impl hitHyp uInSV)
                    (Impl missHyp uInSV)
              end)))),
    proofProgram =
      Lam ("t", TClass,
        Lam ("x", TClass,
          Lam ("v", TClass,
            Lam ("u", TClass,
              let
                val hitHyp = And (Eq (Var "v") (Var "x")) (In (Var "u") (Var "t"))
                val missHyp = And (Impl (Eq (Var "v") (Var "x")) (Const "False")) (In (Var "u") (Var "v"))
              in
                Pair (
                  Lam ("hHit", hitHyp,
                    Lam ("C", TProp,
                      Lam ("inL", Impl hitHyp (Var "C"),
                        Lam ("_", Impl missHyp (Var "C"),
                          App (Var "inL", Var "hHit"))))),
                  Lam ("hMiss", missHyp,
                    Lam ("C", TProp,
                      Lam ("_", Impl hitHyp (Var "C"),
                        Lam ("inR", Impl missHyp (Var "C"),
                          App (Var "inR", Var "hMiss"))))))
              end))))
  }

  (* 234. Unary Intersection is a Subclass of Binary Intersection of Any Two Members:
          forall K A B.
            (A in K /\ B in K) -> Subset(Inter(K), BinInter(A, B))
          Proves constructively in MKTD3-system that the unary intersection Inter(K)
          is smaller (a subclass) than the binary intersection BinInter(A, B) whenever
          A and B belong to K. *)
  val thm_234_unary_inter_subset_bin_inter : TheoremRecord = {
    id = 234,
    name = "thm_unary_inter_subset_bin_inter",
    statement =
      Forall "K" TClass (
        Forall "A" TClass (
          Forall "B" TClass (
            Impl (And (In (Var "A") (Var "K")) (In (Var "B") (Var "K")))
                 (Subset (App (Const "Inter", Var "K"))
                         (App (App (Const "BinInter", Var "A"), Var "B")))))),
    proofProgram =
      Lam ("K", TClass,
        Lam ("A", TClass,
          Lam ("B", TClass,
            Lam ("hAB", And (In (Var "A") (Var "K")) (In (Var "B") (Var "K")),
              Lam ("z", TClass,
                Lam ("hzInterK", In (Var "z") (App (Const "Inter", Var "K")),
                  let
                    val allYinK =
                      Forall "y" TClass (Impl (In (Var "y") (Var "K")) (In (Var "z") (Var "y")))
                  in
                    Let ("hAll", allYinK,
                      Let ("guarded", And (IsSet (Var "z")) allYinK, Var "hzInterK", Snd (Var "guarded")),
                      Pair (App (App (Var "hAll", Var "A"), Fst (Var "hAB")),
                            App (App (Var "hAll", Var "B"), Snd (Var "hAB"))))
                  end))))))
  }

  (* 235. Diagonal Evaluation of Reduced Object-Level Variable Substitution:
          forall t x u.
            u in t -> u in SubstVar(t, x, x)
          Proves constructively in MKTD3-system using Refl(x) that substituting t
          instead of x in x itself evaluates directly to t. *)
  val thm_235_reduced_var_subst_diagonal_eval : TheoremRecord = {
    id = 235,
    name = "thm_reduced_var_subst_diagonal_eval",
    statement =
      Forall "t" TClass (
        Forall "x" TClass (
          Forall "u" TClass (
            Impl (In (Var "u") (Var "t"))
                 (In (Var "u") (App (App (App (Const "SubstVar", Var "t"), Var "x"), Var "x")))))),
    proofProgram =
      Lam ("t", TClass,
        Lam ("x", TClass,
          Lam ("u", TClass,
            let
              val hitDiag = And (Eq (Var "x") (Var "x")) (In (Var "u") (Var "t"))
              val missDiag = And (Impl (Eq (Var "x") (Var "x")) (Const "False")) (In (Var "u") (Var "x"))
            in
              Lam ("huT", In (Var "u") (Var "t"),
                Lam ("C", TProp,
                  Lam ("inL", Impl hitDiag (Var "C"),
                    Lam ("_", Impl missDiag (Var "C"),
                      App (Var "inL", Pair (Refl (Var "x"), Var "huT"))))))
            end)))
  }

  (* 236. Self-Substitution Preservation under Decidable Variable Equality:
          forall x v u.
            ((v = x \/ (v = x -> False)) /\ u in v) ->
            u in SubstVar(x, x, v)
          Proves constructively in MKTD3-system that substituting x instead of x in v
          preserves membership u in v across both hit and miss branches. *)
  val thm_236_reduced_var_subst_idempotent_self : TheoremRecord = {
    id = 236,
    name = "thm_reduced_var_subst_idempotent_self",
    statement =
      Forall "x" TClass (
        Forall "v" TClass (
          Forall "u" TClass (
            let
              val eqVX = Eq (Var "v") (Var "x")
              val neqVX = Impl eqVX (Const "False")
              val svXXV = App (App (App (Const "SubstVar", Var "x"), Var "x"), Var "v")
            in
              Impl (And (Or eqVX neqVX) (In (Var "u") (Var "v")))
                   (In (Var "u") svXXV)
            end))),
    proofProgram =
      Lam ("x", TClass,
        Lam ("v", TClass,
          Lam ("u", TClass,
            let
              val eqVX = Eq (Var "v") (Var "x")
              val neqVX = Impl eqVX (Const "False")
              val hitSelf = And eqVX (In (Var "u") (Var "x"))
              val missSelf = And neqVX (In (Var "u") (Var "v"))
              val svXXV = App (App (App (Const "SubstVar", Var "x"), Var "x"), Var "v")
              val uInSV = In (Var "u") svXXV
              val predV = Lam ("w", TClass, In (Var "u") (Var "w"))
            in
              Lam ("h", And (Or eqVX neqVX) (In (Var "u") (Var "v")),
                App (
                  App (
                    App (unfolded (Or eqVX neqVX) (Fst (Var "h")), uInSV),
                    Lam ("hEq", eqVX,
                      let
                        val uInX =
                          App (
                            App (
                              App (
                                App (
                                  App (equalityProof "pst_eq_subst", predV),
                                  Var "v"),
                                Var "x"),
                              Var "hEq"),
                            Snd (Var "h"))
                      in
                        Lam ("C", TProp,
                          Lam ("inL", Impl hitSelf (Var "C"),
                            Lam ("_", Impl missSelf (Var "C"),
                              App (Var "inL", Pair (Var "hEq", uInX)))))
                      end)),
                  Lam ("hNeq", neqVX,
                    Lam ("C", TProp,
                      Lam ("_", Impl hitSelf (Var "C"),
                        Lam ("inR", Impl missSelf (Var "C"),
                          App (Var "inR", Pair (Var "hNeq", Snd (Var "h")))))))))
            end)))
  }

  (* 237. Intensionality via Singleton Witness (thm_intensionality Bridge):
          forall x y.
            (x in {x} /\ (forall z. z in {x} -> z in {y}) /\ (forall z. z in {y} -> z = y)) ->
            x = y
          Proves constructively in MKTD3-system that if x belongs to its singleton {x},
          {x} is a subclass of {y}, and every element of {y} equals y, then x = y. *)
  val thm_237_intensionality_via_singleton_witness : TheoremRecord = {
    id = 237,
    name = "thm_intensionality_via_singleton_witness",
    statement =
      Forall "x" TClass (
        Forall "y" TClass (
          let
            val singX = App (Const "Singleton", Var "x")
            val singY = App (Const "Singleton", Var "y")
            val xInSingX = In (Var "x") singX
            val subSingXY = Forall "z" TClass (Impl (In (Var "z") singX) (In (Var "z") singY))
            val elimSingY = Forall "z" TClass (Impl (In (Var "z") singY) (Eq (Var "z") (Var "y")))
          in
            Impl (And xInSingX (And subSingXY elimSingY))
                 (Eq (Var "x") (Var "y"))
          end)),
    proofProgram =
      Lam ("x", TClass,
        Lam ("y", TClass,
          let
            val singX = App (Const "Singleton", Var "x")
            val singY = App (Const "Singleton", Var "y")
            val xInSingX = In (Var "x") singX
            val subSingXY = Forall "z" TClass (Impl (In (Var "z") singX) (In (Var "z") singY))
            val elimSingY = Forall "z" TClass (Impl (In (Var "z") singY) (Eq (Var "z") (Var "y")))
          in
            Lam ("h", And xInSingX (And subSingXY elimSingY),
              App (
                App (Snd (Snd (Var "h")), Var "x"),
                App (
                  App (Fst (Snd (Var "h")), Var "x"),
                  Fst (Var "h"))))
          end))
  }

  (* 238. Irreflexivity from Epsilon-Induction / Well-Foundedness Step:
          forall x.
            ((forall y. y in x -> (y in y -> False)) /\ x in x) -> False
          Proves constructively in MKTD3-system that the inductive hypothesis of
          epsilon-induction at x immediately refutes self-membership x in x. *)
  val thm_238_irreflexivity_from_well_founded_step : TheoremRecord = {
    id = 238,
    name = "thm_irreflexivity_from_well_founded_step",
    statement =
      Forall "x" TClass (
        let
          val ihAtX = Forall "y" TClass (Impl (In (Var "y") (Var "x")) (Impl (In (Var "y") (Var "y")) (Const "False")))
          val xInX = In (Var "x") (Var "x")
        in
          Impl (And ihAtX xInX) (Const "False")
        end),
    proofProgram =
      Lam ("x", TClass,
        let
          val ihAtX = Forall "y" TClass (Impl (In (Var "y") (Var "x")) (Impl (In (Var "y") (Var "y")) (Const "False")))
          val xInX = In (Var "x") (Var "x")
        in
          Lam ("h", And ihAtX xInX,
            App (
              App (
                App (Fst (Var "h"), Var "x"),
                Snd (Var "h")),
              Snd (Var "h")))
        end)
  }

  (* 239. Burali-Forti Proper Class Step for On:
          ((Set(On) -> On in On) /\ (On in On -> False)) -> (Set(On) -> False)
          Proves constructively in MKTD3-system that since any set ordinal belongs to On
          and On is an ordinal while membership is irreflexive, On cannot be a set. *)
  val thm_239_burali_forti_ordinal_proper_class_step : TheoremRecord = {
    id = 239,
    name = "thm_burali_forti_ordinal_proper_class_step",
    statement =
      let
        val setOn = IsSet (Const "On")
        val onInOn = In (Const "On") (Const "On")
      in
        Impl (And (Impl setOn onInOn) (Impl onInOn (Const "False")))
             (Impl setOn (Const "False"))
      end,
    proofProgram =
      let
        val setOn = IsSet (Const "On")
        val onInOn = In (Const "On") (Const "On")
      in
        Lam ("h", And (Impl setOn onInOn) (Impl onInOn (Const "False")),
          Lam ("hSetOn", setOn,
            App (Snd (Var "h"), App (Fst (Var "h"), Var "hSetOn"))))
      end
  }

end;
