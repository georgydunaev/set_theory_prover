(* Goal 1 (#8114): the kernel's classification of rules into the core (MK + global choice +
   Tarski) and its extensions (docs/extensions.txt), Thm.rule_extension and Thm.extensions_used. *)
val _ = OS.FileSys.chDir "program";
val _ = List.app PolyML.use (List.map (fn name => "newchecker/" ^ name ^ ".ML")
  ["00_preamble", "01_core_ast", "02_globvars", "03_printers",
   "04_subst", "05_rules", "06_definitions", "07_theorems"]);
val _ = OS.FileSys.chDir "..";
structure SliceZ =
struct
  open GlobVar
  val ctx0 = Ctx_EQuote (XCtx [])
  fun hp p = EInject (HP p)
  fun mem a b = hp (TpIn (EVar a, EVar b))
  fun exts th = Thm.extensions_used (Thm.prf th)
  val refl = "Reflection rules Omnis and Credo"
  val cond = "Conditionals"
  val theo = "Theories as part of the language, and Holds"
  val verum = Thm.A13 ctx0
  val reflected = Thm.Omnis verum
  val nestedReflected = Thm.ImplR (Thm.Weakening (hp TpTop) reflected)
  val ifax = Thm.IfTrueAx (mem vx va) (EVar vA) (EVar vB)
  val checks = [
    ("A13 is core", exts verum = []),
    ("TarskiAx is core", exts (Thm.TarskiAx ()) = []),
    ("UnionSetAx is core", exts (Thm.UnionSetAx ()) = []),
    ("ComprAx is core", exts (Thm.ComprAx (ClassBound vx (mem vx va))) = []),
    ("rule_extension of a core axiom is NONE", Thm.rule_extension (Thm.prf (Thm.TarskiAx ())) = NONE),
    ("IfTrueAx is the extension Conditionals", exts ifax = [cond]),
    ("IfDef (D12, the definition of the class conditional) is core",
       exts (Thm.IfDef (mem vx va) (EVar vA) (EVar vB) vz) = []),
    ("IfDef refuses a member variable that is free in the condition",
       (ignore (Thm.IfDef (mem vz va) (EVar vA) (EVar vB) vz); false) handle _ => true),
    ("Omnis is a reflection rule", exts (Thm.Omnis verum) = [refl]),
    (* [WHY] #8195 permits plain T-derivations, while reflection cannot be
       imported into T. Check both the positive case and the guard. *)
    ("InT accepts a plain derivation and records its extension",
       exts (Thm.InT verum) = [theo]),
    ("InT rejects a reflected derivation",
       (ignore (Thm.InT reflected); false) handle _ => true),
    ("InT rejects reflection below a logical rule",
       (ignore (Thm.InT nestedReflected); false) handle _ => true),
    ("extensions of sub-proofs are collected, outermost first", exts (Thm.Omnis ifax) = [refl, cond]),
    ("each extension is listed once", exts (Thm.Omnis (Thm.Omnis ifax)) = [refl, cond]),
    ("CardLessOrderAx, not yet derived, is not core",
       exts (Thm.CardLessOrderAx (LVariable_id vA) (LVariable_id vB)) = ["Cardinal order axiom"])
  ]
  val passed = List.length (List.filter #2 checks)
  val _ = List.app (fn (n, ok) => if ok then () else print ("slice_z FAILED: " ^ n ^ "\n")) checks
  val _ = print ("slice_z: " ^ Int.toString passed ^ "/" ^ Int.toString (List.length checks) ^ " passed\n")
end;
