(**
  set_theory_prover/tests/sml_slices/slice_n_audit_2026_11_28.ML
  Second soundness audit (2026-11-28, after the external report #8108): proofs of False of the same
  kinds as the reported bugs, each of which the MKTD1A pedestal must reject.
    - eigenvariable occurring in the context, for every kind of type (the #8109 bug was a
      freeness check that depended on the type);
    - eigenvariable of ExisL free in the conclusion;
    - an instance of the wrong sort (a formula object for a class variable);
    - name capture in substitution (z := y in exists y (y in z)): refused, not renamed;
    - Credo with a non-empty context;
    - a definition instantiated with colliding variable names (a bound variable captured by a
      parameter would make it false).
  Run from the repository root:
    poly -q --maxheap 2000 --use tests/sml_slices/slice_n_audit_2026_11_28.ML </dev/null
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

structure SliceN_Audit =
struct
  open GlobVar
  fun attempt (f : unit -> Thm) : bool = (ignore (f ()); true) handle _ => false
  fun eqf (a, b) = EInject (HPEq (a, b))
  fun inf (a, b) = EInject (HP (TpIn (a, b)))
  fun lv v = v
  val emp = EInject (CHEmptySet)
  val c0 = Ctx_EQuote (XCtx [])
  val hy = fn () => Thm.Ident Fau (eqf (EVar vy, emp))

  val reject =
    List.map (fn (tn, ty) =>
        ("ForaR with the eigenvariable in the context, type " ^ tn,
         fn () => Thm.ForaR (Fm_EQuote (eqf (EVar vx, emp))) vy vx ty (hy ())))
      [("Class", TClass), ("Set", TSet), ("Truth", TTruth), ("Fm", TTruth_Expression),
       ("Variable", TVariable), ("Void", hugf UVoid)]
    @ [("ExisL with the eigenvariable free in the conclusion",
        fn () => Thm.ExisL (Fm_EQuote (eqf (EVar vx, emp))) vy vx TClass (hy ())),
       ("ForaL instantiating a class variable with a formula object",
        fn () => Thm.ForaL (Fm_EQuote (eqf (EVar vx, emp))) (EInject (HLO (VTruth (EInject (HP TpTop))))) vx
                   (Thm.Ident Fau (eqf (EVar vx, emp)))),
       ("Credo with a non-empty context",
        fn () => Thm.Credo (Thm.Weakening (eqf (emp, emp)) (Thm.Omnis (A13 c0)))),
       ("def_subclass instantiated with colliding names [X, Y, X]",
        fn () => Thm.PedestalDefByName "def_subclass" [lv vX, lv vY, lv vX]),
       ("def_subclass instantiated with equal parameters [X, X, a]",
        fn () => Thm.PedestalDefByName "def_subclass" [lv vX, lv vX, lv va])]

  (* capture: substituting y for z in (exists y (y in z)) must be refused, not capture y *)
  val capture_refused =
    not (Option.isSome
      (Truth_Expression_subst (EInject (HLO (VClass (EVar vy)))) Nat.zero vz
         (Exis (TyVariable_id (vy, TClass)) (inf (EVar vy, EVar vz)))))

  val accept = [
    ("Credo (Omnis s) gives s", fn () => Thm.Credo (Thm.Omnis (A13 c0))),
    ("def_subclass with distinct names [X, Y, a]", fn () => Thm.PedestalDefByName "def_subclass" [lv vX, lv vY, lv va])
  ]

  fun run () =
    let
      fun showR (name, f) = if attempt f then (print ("[FAIL] accepted: " ^ name ^ "\n"); false) else true
      fun showA (name, f) = if attempt f then true else (print ("[FAIL] rejected a correct use: " ^ name ^ "\n"); false)
      val cap = (if capture_refused then () else print "[FAIL] capture: z := y in exists y (y in z) accepted\n"; capture_refused)
      val rs = List.map showR reject @ List.map showA accept @ [cap]
      val passed = List.length (List.filter (fn b => b) rs)
      val _ = print ("slice_n: " ^ Int.toString passed ^ "/" ^ Int.toString (List.length rs) ^ " passed\n")
    in
      passed = List.length rs
    end
end;

val _ = if SliceN_Audit.run () then () else raise Fail "slice_n_audit_2026_11_28: assertion failure";
