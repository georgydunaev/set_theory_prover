(* Goal 1 (#8114): the pedestal's classification of rules into the core (MK + global choice +
   Tarski with checked definitions and let/substitution) and the new principles beyond it
   (docs/reference/extensions.txt), Thm.rule_principle and Thm.principles_used. *)
val _ = OS.FileSys.chDir "program";
val _ = List.app PolyML.use (List.map (fn name => (if name = "08_tactics" then "mktd1/tactics/" else "mktd1/pedestal/") ^ name ^ ".ML")
  ["00_preamble", "01_core_ast", "02_globvars", "03_printers",
   "04_subst", "05_rules", "06_definitions", "07_theorems", "08_tactics"]);
val _ = OS.FileSys.chDir "..";
structure SliceZ =
struct
  open GlobVar
  val ctx0 = Ctx_EQuote (XCtx [])
  fun hp p = EInject (HP p)
  fun mem a b = hp (TpIn (EVar a, EVar b))
  fun exts th = Thm.principles_used (Thm.prf th)
  val refl = "Reflection rules Omnis and Credo"
  val theo = "Theories as part of the language, and Holds"
  val verum = A13 ctx0
  val reflected = Thm.Omnis verum
  val nestedReflected = Thm.ImplR (Thm.Weakening (hp TpTop) reflected)
  fun refuses reason f = (f (); false) handle excErr msg => msg = "InT: " ^ reason
  fun refusesTransfer reason th =
    let val p = InT_prf (Thm.prf th)
    in refuses reason (fn () => ignore (Thm.InT th)) andalso
       refuses reason (fn () => ignore (Thm.derive p)) andalso
       refuses reason (fn () => ignore (Thm.slow_check p))
    end
  fun replays th =
    Thm.Stmt_Expression (Thm.slow_check (Thm.prf th)) = Thm.Stmt_Expression th
  val held = hp (TpHolds (Thm.Stmt_Expression verum))
  val identity = Thm.InT (Thm.Ident Fau held)
  val detour = Thm.Credo reflected
  val checks = [
    ("A13 is core", exts verum = []),
    ("TarskiAx is core", exts (Thm.TarskiAx ()) = []),
    ("ComprIff is core", exts (ComprIff (ClassBound vx (mem vx va))) = []),
    ("rule_principle of a core axiom is NONE", Thm.rule_principle (Thm.prf (Thm.TarskiAx ())) = NONE),
    ("IfDef (D12, the definition of the class conditional) is core",
       exts (Thm.IfDef (mem vx va) (EVar vA) (EVar vB) vz) = []),
    ("IfDef refuses a member variable that is free in the condition",
       (ignore (Thm.IfDef (mem vz va) (EVar vA) (EVar vB) vz); false) handle _ => true),
    ("Omnis is a reflection rule", exts (Thm.Omnis verum) = [refl]),
    (* [WHY] #8195 permits plain T-derivations, while reflection cannot be
       imported into T. Check both the positive case and the guard. *)
    ("InT accepts a plain derivation and records its principle",
       exts (Thm.InT verum) = [theo]),
    ("InT rejects a reflected derivation",
       refusesTransfer "this proof uses Omnis" reflected),
    ("InT rejects reflection below a logical rule",
       refusesTransfer "this proof uses Omnis" nestedReflected),
    ("Credo after Omnis returns the original judgement but fails transfer",
       Thm.Stmt_Expression detour = Thm.Stmt_Expression verum andalso
       refusesTransfer "this proof uses Credo" detour),
    ("InT preserves a nonempty context and an internal F judgement",
       Thm.Stmt_Expression identity = Thm.Stmt_Expression (Thm.Ident Tau held) andalso replays identity),
    ("InT accepts the checked conditional rule",
       replays (Thm.InT (Thm.IfDef (mem vx va) (EVar vA) (EVar vB) vz))),
    ("SigmaAx (let/substitution) is core", exts (Thm.SigmaAx (mem vx va) (EVar vb) vx) = []),
    ("each principle is listed once", exts (Thm.Omnis (Thm.Omnis verum)) = [refl])
  ]
  val passed = List.length (List.filter #2 checks)
  val _ = List.app (fn (n, ok) => if ok then () else print ("slice_z FAILED: " ^ n ^ "\n")) checks
  val _ = print ("slice_z: " ^ Int.toString passed ^ "/" ^ Int.toString (List.length checks) ^ " passed\n")
  val _ = if passed = List.length checks then () else raise Fail "core marking regression"
end;
