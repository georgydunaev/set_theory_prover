(**
  set_theory_prover/tests/sml_slices/slice_m_mktd3_alpha.ML
  Regression for the external soundness report of 2026-11-28 (GitLab #8108, #8110), MKTD3.

  alphaEqEnv took the first renaming pair for x alone, ignoring that y may be bound again
  further in, so Pi A B (A -> B) and Pi P P (P -> P) were alpha-equal and a closed term of type
  False type-checked (full script: tests/soundness_report_2026_11_28/bug3_mktd3_false.ML).

  Run from the repository root:
    poly -q --maxheap 1500 --use tests/sml_slices/slice_m_mktd3_alpha.ML </dev/null
**)

val _ = OS.FileSys.chDir "program";
use "shared/libs/unicodedefs.ML"; use "shared/libs/system_names.ML"; use "mktd3/pedestal/dependent_syntax.ML"; use "mktd3/pedestal/dependent_substitution.ML"; use "mktd3/pedestal/dependent_reduction.ML"; use "mktd3/pedestal/dependent_definitions.ML"; use "mktd3/pedestal/dependent_eval.ML"; use "mktd3/pedestal/dependent_typechecker.ML";
use "mktd3/library/verified_theorems.ML";
val _ = OS.FileSys.chDir "..";

structure SliceM_Mktd3Alpha =
struct
  open DependentSyntax
  fun ae a b = DependentEval.alphaEq a b
  val T_bad  = Pi ("A", TProp, Pi ("B", TProp, Pi ("_", Var "A", Var "B")))
  val T_good = Pi ("P", TProp, Pi ("P", TProp, Pi ("_", Var "P", Var "P")))
  val I_ty = Pi ("Q", TProp, Pi ("_", Var "Q", Var "Q"))
  val I_pf = Lam ("Q", TProp, Lam ("q", Var "Q", Var "q"))
  val closed_false =
    Let ("ng", Pi ("f", T_good, Const "False"),
         Lam ("f", T_bad, App (App (App (Var "f", I_ty), Const "False"), I_pf)),
         App (Var "ng", Lam ("P1", TProp, Lam ("P2", TProp, Lam ("h", Var "P2", Var "h")))))
  val checks = [
    ("Pi A B (A -> B) is not alpha-equal to Pi P P (P -> P)", not (ae T_bad T_good)),
    ("the closed term of type False is rejected",
     ((DependentTypeChecker.check VerifiedTheorems.globalTheoremContext closed_false (Const "False"); false)
      handle _ => true)),
    ("Pi A (A -> A) is alpha-equal to Pi B (B -> B)",
     ae (Pi ("A", TProp, Pi ("_", Var "A", Var "A"))) (Pi ("B", TProp, Pi ("_", Var "B", Var "B")))),
    ("correct shadowing: Pi P P (P -> P) is alpha-equal to Pi A B (B -> B)",
     ae T_good (Pi ("A", TProp, Pi ("B", TProp, Pi ("_", Var "B", Var "B"))))),
    ("a free variable is not equal to a bound one", not (ae (Pi ("x", TProp, Var "z")) (Pi ("z", TProp, Var "z")))),
    ("free variables with the same name are equal", ae (Var "z") (Var "z"))
  ]
  fun run () =
    let
      val rs = List.map (fn (n, ok) => (if ok then () else print ("[FAIL] " ^ n ^ "\n"); ok)) checks
      val passed = List.length (List.filter (fn b => b) rs)
      val _ = print ("slice_m: " ^ Int.toString passed ^ "/" ^ Int.toString (List.length rs) ^ " passed\n")
    in
      passed = List.length rs
    end
end;

val _ = if SliceM_Mktd3Alpha.run () then ()
        else raise Fail "slice_m_mktd3_alpha: assertion failure";
