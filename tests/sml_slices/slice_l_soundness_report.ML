(**
  set_theory_prover/tests/sml_slices/slice_l_soundness_report.ML
  Regression for the external soundness report of 2026-11-28 (GitLab #8108, #8109), MKTD1.

  The report derived (F, [] |- Bot) in the sealed kernel with no unchecked assumption
  (full script: tests/soundness_report_2026_11_28/bug1_mktd1_bot.ML). Its two wrong steps:
    step 2  ForaR (x : Set) over a context [y = 0] that mentions the eigenvariable y;
    step 4  ForaL with the object VDec (0, Set), whose substitution was silently skipped;
  and the inhabitation of Void by ExisR with VDec (0, Void). Each must now be rejected; the
  correct uses of the same rules must still be accepted.

  Run from the repository root:
    poly -q --maxheap 2000 --use tests/sml_slices/slice_l_soundness_report.ML </dev/null
**)

val _ = OS.FileSys.chDir "program";
val _ = PolyML.use "newchecker/00_preamble.ML";
val _ = PolyML.use "newchecker/01_core_ast.ML";
val _ = PolyML.use "newchecker/02_globvars.ML";
val _ = PolyML.use "newchecker/03_printers.ML";
val _ = PolyML.use "newchecker/04_subst.ML";
val _ = PolyML.use "newchecker/05_rules.ML";
val _ = PolyML.use "newchecker/06_definitions.ML";
val _ = PolyML.use "newchecker/07_theorems.ML";
val _ = OS.FileSys.chDir "..";

structure SliceL_SoundnessReport =
struct
  open GlobVar
  fun attempt (f : unit -> Thm) : bool = (ignore (f ()); true) handle _ => false
  fun eqf (a, b) = EInject (HP (TpEq (a, b)))
  fun impf (a, b) = EInject (HP (TpImpl (a, b)))
  val emp = EInject (HC CpEmptySet)
  val c0 = Ctx_EQuote (XCtx [])
  val top = EInject (HP TpTop)
  val x = EVar vx
  val y = EVar vy

  val reject = [
    ("report step 2: ForaR (x : Set) with the eigenvariable y in the context [y = 0]",
     fn () => Thm.ForaR (Fm_EQuote (eqf (x, emp))) vy vx TSet (Thm.Ident Fau (eqf (y, emp)))),
    ("report step 4: ForaL instantiating x with VDec (0, Set) (substitution was skipped)",
     fn () => Thm.ForaL (Fm_EQuote (eqf (x, emp))) (EInject (HLO (VDec (emp, TSet)))) vx
                (Thm.Ident Fau (eqf (x, emp)))),
    ("report: ExisR with VDec (0, Void) inhabits Void",
     fn () => Thm.ExisR (Fm_EQuote top) (EInject (HLO (VDec (emp, hugf UVoid)))) vx (Thm.A13 c0))
  ]

  val accept = [
    ("ForaR (x : Class) with a fresh eigenvariable",
     fn () => Thm.ForaR (Fm_EQuote (impf (eqf (x, emp), eqf (x, emp)))) vx vx TClass
                (Thm.ImplR (Thm.Ident Fau (eqf (x, emp))))),
    ("ForaR (x : Set) with a fresh eigenvariable y",
     fn () => Thm.ForaR (Fm_EQuote (impf (eqf (x, emp), eqf (x, emp)))) vy vx TSet
                (Thm.ImplR (Thm.Ident Fau (eqf (y, emp))))),
    ("ForaL instantiating x with the class 0",
     fn () => Thm.ForaL (Fm_EQuote (eqf (x, emp))) (EInject (HLO (VClass emp))) vx
                (Thm.Ident Fau (eqf (emp, emp))))
  ]

  fun run () =
    let
      fun showR (name, f) =
        if attempt f then (print ("[FAIL] accepted: " ^ name ^ "\n"); false) else true
      fun showA (name, f) =
        if attempt f then true else (print ("[FAIL] rejected a correct use: " ^ name ^ "\n"); false)
      val rs = List.map showR reject @ List.map showA accept
      val passed = List.length (List.filter (fn b => b) rs)
      val _ = print ("slice_l: " ^ Int.toString passed ^ "/" ^ Int.toString (List.length rs) ^ " passed\n")
    in
      passed = List.length rs
    end
end;

val _ = if SliceL_SoundnessReport.run () then ()
        else raise Fail "slice_l_soundness_report: assertion failure";
