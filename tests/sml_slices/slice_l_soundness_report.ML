(**
  set_theory_prover/tests/sml_slices/slice_l_soundness_report.ML
  Regression for the external soundness report of 2026-11-28 (GitLab #8108, #8109), MKTD1A.

  The report derived (F, [] |- Bot) in the sealed pedestal with no unchecked assumption. Its two wrong steps:
    step 2  ForaR (x : Set) over a context [y = 0] that mentions the eigenvariable y;
    step 4  ForaL with an object of another sort, whose substitution was silently skipped.
  (Its objects VDec (t, A) are no longer in the language, #8242.) Each must be rejected; the
  correct uses of the same rules must still be accepted. Also (#8111): rank-0 substitution under
  an antiquotation refuses instead of silently doing nothing.

  Restriction R (#8161, 2026-12-05): an instance of a class-term variable must be a variable or a
  quotation of an object-level class term. Let, explicit substitution and eval in a rule's
  parameters must lie in the fragment L_R (#8260).

  Run from the repository root:
    poly -q --maxheap 2000 --use tests/sml_slices/slice_l_soundness_report.ML </dev/null
**)

val _ = OS.FileSys.chDir "program";
val _ = PolyML.use "mktd1/pedestal/00_preamble.ML";
val _ = PolyML.use "mktd1/pedestal/01_core_ast.ML";
val _ = PolyML.use "mktd1/pedestal/02_globvars.ML";
val _ = PolyML.use "mktd1/pedestal/03_printers.ML";
val _ = PolyML.use "mktd1/pedestal/04_subst.ML";
val _ = PolyML.use "mktd1/pedestal/05_rules.ML";
val _ = PolyML.use "mktd1/pedestal/06_definitions.ML";
val _ = PolyML.use "mktd1/pedestal/07_theorems.ML";
val _ = PolyML.use "mktd1/tactics/08_tactics.ML";
val _ = OS.FileSys.chDir "..";

structure SliceL_SoundnessReport =
struct
  open GlobVar
  fun attempt (f : unit -> Thm) : bool = (ignore (f ()); true) handle _ => false
  fun eqf (a, b) = EInject (HPEq (a, b))
  fun impf (a, b) = EInject (HP (TpImpl (a, b)))
  val emp = EInject (CHEmptySet)
  val c0 = Ctx_EQuote (XCtx [])
  val top = EInject (HP TpTop)
  val x = EVar vx
  val y = EVar vy
  (* restriction R (#8161): instances of a class-term variable (sort Class.Expression) *)
  fun cexpr u = EInject (HLO (VClass_Expression u))
  val holdsF = EInject (HP (TpHolds (EInject (HA (ApStmt (EInject (HI IpFau), c0, Fm_EQuote top))))))
  val reflective_class = EInject (HC (CpKappa (ClassBound vx holdsF)))
  fun ctxinst l = EInject (HLO (VSmall_Obj (EInject (HSO (SDpCtx (Ctx_EQuote (XCtx l)))))))

  (* restriction R on let, explicit substitution and eval (#8260): fragment L_R *)
  val base = Thm.Ident Fau top
  fun weak f = fn () => Thm.Weakening f base
  fun holds_slot u = EInject (HP (TpHolds (EInject (HA (ApStmt (EInject (HI IpFau), c0, u))))))
  val holds_x = holds_slot (Fm_EQuote (eqf (x, emp)))
  fun fmexpr u = EInject (HLO (VTruth_Expression u))
  val clval = EInject (HLO (VClass emp))

  val reject = [
    ("L_R: an antiquotation returning a formula code, Holds(F, [] |- [[y]])",
     weak (holds_slot (EAnti (EVar vy)))),
    ("L_R: the antiquotation of a quoted reflective formula, [[<Holds(F, [] |- T)>]]",
     weak (EAnti (Fm_EQuote holdsF))),
    ("L_R: let binding a syntax variable to a reflective code, let y = <Holds(F, [] |- T)> in [[y]]",
     weak (ELet (EAnti (EVar vy), fmexpr (Fm_EQuote holdsF), vy))),
    ("L_R: a computed antiquotation [[ [[y]] ]]",
     weak (EAnti (EAnti (EVar vy)))),
    ("L_R: explicit substitution crossing a quotation with x free, Holds(F, [] |- <x = 0>)(|0/x|)",
     weak (ESubst (holds_x, clval, vx))),
    ("report step 2: ForaR (x : Set) with the eigenvariable y in the context [y = 0]",
     fn () => Thm.ForaR (Fm_EQuote (eqf (x, emp))) vy vx TSet (Thm.Ident Fau (eqf (y, emp)))),
    ("report step 4: ForaL instantiating the class variable x with a context (another sort)",
     fn () => Thm.ForaL (Fm_EQuote (eqf (x, emp))) (ctxinst []) vx
                (Thm.Ident Fau (eqf (x, emp)))),
    ("restriction R: ExisR instantiating a class-term variable with <{x | Holds(F, [] |- T)}>",
     fn () => Thm.ExisR (Fm_EQuote top) (cexpr (EInject (HQuote reflective_class))) vx (A13 c0)),
    ("restriction R: ExisR instantiating a class-term variable with an antiquotation",
     fn () => Thm.ExisR (Fm_EQuote top) (cexpr (EAnti (EVar vy))) vx (A13 c0)),
    ("restriction R: ExisR instantiating a context variable with [<Holds(F, [] |- T)>]",
     fn () => Thm.ExisR (Fm_EQuote top) (ctxinst [Fm_EQuote holdsF]) vx (A13 c0))
  ]

  val accept = [
    ("L_R: the antiquotation of a variable", weak (EAnti (EVar vy))),
    ("L_R: let y = <0 = 0> in [[y]]", weak (ELet (EAnti (EVar vy), fmexpr (Fm_EQuote (eqf (emp, emp))), vy))),
    ("L_R: explicit substitution (x = 0)(|0/x|)", weak (ESubst (eqf (x, emp), clval, vx))),
    ("L_R: let crossing a quotation, let x = 0 in Holds(F, [] |- <x = 0>)", weak (ELet (holds_x, clval, vx))),
    ("ForaR (x : Class) with a fresh eigenvariable",
     fn () => Thm.ForaR (Fm_EQuote (impf (eqf (x, emp), eqf (x, emp)))) vx vx TClass
                (Thm.ImplR (Thm.Ident Fau (eqf (x, emp))))),
    ("ForaR (x : Set) with a fresh eigenvariable y",
     fn () => Thm.ForaR (Fm_EQuote (impf (eqf (x, emp), eqf (x, emp)))) vy vx TSet
                (Thm.ImplR (Thm.Ident Fau (eqf (y, emp))))),
    ("ForaL instantiating x with the class 0",
     fn () => Thm.ForaL (Fm_EQuote (eqf (x, emp))) (EInject (HLO (VClass emp))) vx
                (Thm.Ident Fau (eqf (emp, emp)))),
    ("restriction R: ExisR instantiating a class-term variable with the object-level <0>",
     fn () => Thm.ExisR (Fm_EQuote top) (cexpr (EInject (HQuote emp))) vx (A13 c0)),
    ("restriction R: ExisR instantiating a class-term variable with a variable",
     fn () => Thm.ExisR (Fm_EQuote top) (cexpr (EVar vy)) vx (A13 c0)),
    ("restriction R: ExisR instantiating a context variable with [<T>]",
     fn () => Thm.ExisR (Fm_EQuote top) (ctxinst [Fm_EQuote top]) vx (A13 c0))
  ]

  (* #8111: rank-0 substitution must refuse when the variable occurs under an antiquotation,
     instead of returning the expression unchanged (the substitution was silently dropped) *)
  val aq_x : Class.Expression = EAnti (EVar vx)
  val aq_y : Class.Expression = EAnti (EVar vy)
  fun subst_x_by_empty f = Truth_Expression_subst (EInject (HLO (VClass emp))) Nat.zero vx f
  val subst_cases = [
    ("#8111: substituting x in (x = [[x]]) is refused", not (Option.isSome (subst_x_by_empty (eqf (x, aq_x))))),
    (* #8206: the code y may mention x, so leaving [[y]] unchanged would drop the substitution. Only a
       reserved eigenvariable name occurs in no code (#8237). *)
    ("#8206: substituting x in (x = [[y]]) is refused", not (Option.isSome (subst_x_by_empty (eqf (x, aq_y))))),
    ("#8237: substituting an eigenvariable z in (z = [[y]]) works",
     let val z = zero_name (s_eigen_prefix ^ "z")
     in case Truth_Expression_subst (EInject (HLO (VClass emp))) Nat.zero z (eqf (EVar z, aq_y)) of
          SOME g => Truth.Expression.eq g (eqf (emp, aq_y)) | NONE => false end)
  ]

  fun run () =
    let
      fun showR (name, f) =
        if attempt f then (print ("[FAIL] accepted: " ^ name ^ "\n"); false) else true
      fun showA (name, f) =
        if attempt f then true else (print ("[FAIL] rejected a correct use: " ^ name ^ "\n"); false)
      fun showS (name, ok) = (if ok then () else print ("[FAIL] " ^ name ^ "\n"); ok)
      val rs = List.map showR reject @ List.map showA accept @ List.map showS subst_cases
      val passed = List.length (List.filter (fn b => b) rs)
      val _ = print ("slice_l: " ^ Int.toString passed ^ "/" ^ Int.toString (List.length rs) ^ " passed\n")
    in
      passed = List.length rs
    end
end;

val _ = if SliceL_SoundnessReport.run () then ()
        else raise Fail "slice_l_soundness_report: assertion failure";
