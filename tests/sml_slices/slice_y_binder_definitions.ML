(* Defined binders (D11 option 2): registration checks of
   PedestalDefinitions.new_*_binder_definition and the pedestal rule Thm.BinderDef. *)
val _ = OS.FileSys.chDir "program";
val _ = List.app PolyML.use (List.map (fn name => (if name = "08_tactics" then "mktd1/tactics/" else "mktd1/pedestal/") ^ name ^ ".ML")
  ["00_preamble", "01_core_ast", "02_globvars", "03_printers",
   "04_subst", "05_rules", "06_definitions", "07_theorems"]);
val _ = OS.FileSys.chDir "..";
structure SliceY =
struct
  open GlobVar
  fun rejected f = (f (); false) handle _ => true
  fun accepted f = not (rejected f)
  fun hp p = EInject (HP p)
  fun tv v = TyVariable_id (v, TClass)
  fun lo c = EInject (HLO (VClass c))
  fun bnd v f = Fm_TyBound_id (TyBound_id (tv v, f))
  val P = EVar vP
  fun Pat t = ESubst (P, lo t, vx)
  fun eq a b = EInject (HPEq (a, b))
  fun stmt f = EInject (HA (ApStmt (Fau, Ctx_EQuote (XCtx []), Fm_EQuote f)))

  (* at most one:  B x.P <-> forall x y ((P /\ P[y/x]) --> x = y) *)
  val amo_rhs = Fora (tv vx) (Fora (tv vy)
                  (hp (TpImpl (hp (TpConj [P, Pat (EVar vy)]), eq (EVar vx) (EVar vy)))))
  val _ = PedestalDefinitions.new_formula_binder_definition
            {name = "SliceAtMostOne", symbol = "SliceAtMostOne", var = vx, body_var = vP, aux_bound = [vy], rhs = amo_rhs}
  (* a class binder:  C x.P = {x | P} *)
  val _ = PedestalDefinitions.new_class_binder_definition
            {name = "SliceCollect", symbol = "SliceCollect", var = vx, body_var = vP, aux_bound = [],
             rhs = EInject (HC (CpKappa (bnd vx P)))}

  fun mem a b = hp (TpIn (EVar a, EVar b))
  val th1 = Thm.BinderDef "SliceAtMostOne" vx (mem vx va) [vy]
  val want1 = stmt (hp (TpIff (hp (TpBinder ("SliceAtMostOne", bnd vx (mem vx va))),
                 Fora (tv vx) (Fora (tv vy)
                   (hp (TpImpl (hp (TpConj [mem vx va, mem vy va]), eq (EVar vx) (EVar vy))))))))
  val th2 = Thm.BinderDef "SliceAtMostOne" vz (mem vz va) [vX]
  val want2 = stmt (hp (TpIff (hp (TpBinder ("SliceAtMostOne", bnd vz (mem vz va))),
                 Fora (tv vz) (Fora (tv vX)
                   (hp (TpImpl (hp (TpConj [mem vz va, mem vX va]), eq (EVar vz) (EVar vX))))))))
  val th3 = Thm.BinderDef "SliceCollect" vx (mem vx va) []
  val want3 = stmt (eq (EInject (HC (CpBinder ("SliceCollect", bnd vx (mem vx va)))))
                       (EInject (HC (CpKappa (bnd vx (mem vx va))))))

  fun reg name rhs = PedestalDefinitions.new_formula_binder_definition
                       {name = name, symbol = name, var = vx, body_var = vP, aux_bound = [vy], rhs = rhs}
  val results = [
    ("instance at x, body x in a", Thm.Stmt_Expression th1 = want1),
    ("instance renamed to z and X", Thm.Stmt_Expression th2 = want2),
    ("class binder instance", Thm.Stmt_Expression th3 = want3),
    ("derive replays BinderDef", accepted (fn () => ignore (Thm.derive (Thm.prf th1)))),
    ("slow_check replays BinderDef", accepted (fn () => ignore (Thm.slow_check (Thm.prf th3)))),
    ("refuse capture of a free variable of the body",
       rejected (fn () => Thm.BinderDef "SliceAtMostOne" vx (mem vx vy) [vy])),
    ("refuse bound and auxiliary variables that coincide",
       rejected (fn () => Thm.BinderDef "SliceAtMostOne" vx (mem vx va) [vx])),
    ("refuse the internal body variable as a variable",
       rejected (fn () => Thm.BinderDef "SliceAtMostOne" vx (mem vx va) [vP])),
    ("refuse an unregistered binder in the body",
       rejected (fn () => Thm.BinderDef "SliceAtMostOne" vx (hp (TpBinder ("Nope", bnd vy (mem vy vx)))) [vy])),
    ("refuse an unregistered binder name",
       rejected (fn () => Thm.BinderDef "Nope" vx (mem vx va) [vy])),
    ("refuse an invalid BinderDef proof of an unregistered binder",
       rejected (fn () => ignore (Thm.derive (BinderDef_prf "Nope" vx (mem vx va) [vy])))),
    ("refuse a second definition of a name", rejected (fn () => reg "SliceAtMostOne" amo_rhs)),
    ("refuse a second definition of a symbol",
       rejected (fn () => PedestalDefinitions.new_formula_binder_definition
         {name = "SliceOther", symbol = "SliceAtMostOne", var = vx, body_var = vP, aux_bound = [vy], rhs = amo_rhs})),
    ("refuse a free variable in the right-hand side",
       rejected (fn () => reg "SliceBadFree" (Fora (tv vx) (hp (TpConj [P, mem vx va]))))),
    ("refuse the body outside a binder of x", rejected (fn () => reg "SliceBadOutside" P)),
    ("refuse a binder of the body variable",
       rejected (fn () => reg "SliceBadBindP" (Fora (tv vP) (Fora (tv vx) P)))),
    ("refuse a substitution for another variable",
       rejected (fn () => reg "SliceBadSubst" (Fora (tv vy) (ESubst (P, lo (EVar vy), vy))))),
    ("refuse a recursive definition",
       rejected (fn () => reg "SliceRec" (Fora (tv vx) (hp (TpBinder ("SliceRec", bnd vy P)))))),
    ("refuse an unlisted auxiliary variable",
       rejected (fn () => reg "SliceBadAux" (Fora (tv vx) (Fora (tv vz) P))))
  ]
  val _ = List.app (fn (name, ok) => if ok then () else print ("[FAIL] " ^ name ^ "\n")) results
  val passed = List.length (List.filter #2 results)
  val _ = print ("slice_y: " ^ Int.toString passed ^ "/" ^ Int.toString (List.length results) ^ " passed\n")
  val _ = if passed = List.length results then () else raise Fail "binder definition regressions"
end;
