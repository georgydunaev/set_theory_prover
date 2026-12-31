(* Goal 5: the principles beyond the core, two or three at a time (docs/reference/models/mktd1_model.tex, "Pairs of principles").
   What has a meaning in the model is accepted and reports its principles; what would let a formula speak about its own truth is refused, by the
   rule and by the check of a proof term. Each refusal is recognised by a part of its message, so that no other error counts as one. *)
val _ = OS.FileSys.chDir "program";
val _ = List.app PolyML.use (List.map (fn name => (if name = "08_tactics" then "mktd1/tactics/" else "mktd1/pedestal/") ^ name ^ ".ML")
  ["00_preamble", "01_core_ast", "02_globvars", "03_printers",
   "04_subst", "05_rules", "06_definitions", "07_theorems", "08_tactics"]);
val _ = OS.FileSys.chDir "..";
structure SliceAV =
struct
  open GlobVar
  val empty = Ctx_EQuote (XCtx [])
  fun hp p = EInject (HP p)
  fun mem s t : Truth.Expression.t = hp (TpIn (s, t))
  val x = CEVar vx
  val y = CEVar vy
  val a = CEVar va
  fun chosen v phi = CEpsClass (ClassBound v phi)
  fun code e = EInject (HC (CpEnc (EInject (HLO (VTruth_Expression (Fm_EQuote e))))))
  val epsilon = "Class epsilon"
  val refl = "Reflection rules Omnis and Credo"
  val theo = "Theories as part of the language, and Holds"
  val coding = "Coding of syntax by classes"

  fun statement th = Thm.Stmt_Expression th
  fun replays th = statement (Thm.slow_check (Thm.prf th)) = statement th
  fun uses names th =
    let val used = Thm.principles_used (Thm.prf th)
    in List.length used = List.length names andalso List.all (fn n => List.exists (fn m => m = n) used) names end
  fun refused text f = (ignore (f ()); false) handle e =>
    (String.isSubstring text (exnMessage e) orelse (print ("another message: " ^ exnMessage e ^ "\n"); false))
  fun fine f = f () handle e => (print ("refused: " ^ exnMessage e ^ "\n"); false)

  (* class epsilon at the formula "x is no member of a" *)
  val far = hp (TpNeg (mem x a))
  val choice = EpsClassAx (ClassBound vx far)
  val holdsTop = FHolds (statement (A13 empty))

  (* the closed axiom instantiated by hand at a formula, without the tactic, as a proof term *)
  fun forged axiom phi =
    case statement axiom of
      EInject (HA (ApStmt (_, _, EInject (HQuote (EInject (HP (TpFora (Fm_TyBound_id (TyBound_id (TyVariable_id (v, _), body)))))))))) =>
        Prf_id (PForaL_prf (Fm_EQuote body, EInject (HLO (VTruth_Expression (Fm_EQuote phi))), v, Prf_id (PIdent_prf (Fau, FTop))))
    | _ => raise Fail "forged: the axiom has another form"
  fun refusedAt text axiom phi =
    refused text (fn () => Thm.check (forged axiom phi)) andalso refused text (fn () => Thm.slow_check (forged axiom phi))

  val checks = [
    ("class epsilon and theories: the axiom belongs to T",
       fine (fn () => let val th = Thm.InT choice in uses [epsilon, theo] th andalso replays th end)),
    ("class epsilon and reflection: Omnis, then Credo gives the statement back",
       fine (fn () => let val inT = Thm.InT choice
                          val held = Thm.Omnis inT
                          val back = Thm.Credo held
                      in statement back = statement inT andalso uses [epsilon, theo, refl] back andalso replays back end)),
    ("the same after Omnis twice",
       fine (fn () => replays (Thm.Credo (Thm.Credo (Thm.Omnis (Thm.Omnis choice)))))),
    ("a reflected choice does not enter T", refused "InT: this proof uses Omnis" (fn () => Thm.InT (Thm.Omnis choice))),
    ("class epsilon and comprehension: {x | x is no member of (eps y. x in y)}",
       fine (fn () => replays (ComprIff (ClassBound vx (hp (TpNeg (mem x (chosen vy (mem x y))))))))),
    ("comprehension inside class epsilon: eps x. (x in {y | y is no member of y})",
       fine (fn () => replays (EpsClassAx (ClassBound vx (mem x (CKappa (ClassBound vy (hp (TpNeg (mem y y)))))))))),
    ("class epsilon and coding: the equation for eps x. phi",
       fine (fn () => let val th = Thm.EncAx "class_epsilon" "" [vx] in uses [coding] th andalso replays th end)),
    ("the equation is no statement of T", refused "InT: " (fn () => Thm.InT (Thm.EncAx "class_epsilon" "" [vx]))),
    ("no choice by a formula with Holds", refused "not in Fm_0+" (fn () => EpsClassAx (ClassBound vx holdsTop)) andalso
       refusedAt "restriction R" (Thm.EpsClassAx_closed vx) holdsTop),
    ("no choice by a formula with Enc", refusedAt "restriction R" (Thm.EpsClassAx_closed vx) (mem x (code far))),
    ("no class of the x with Holds, also inside class epsilon",
       refusedAt "restriction R" (Thm.ComprElimAx_closed vx) (mem x (chosen vy holdsTop)) andalso
       refusedAt "restriction R" (Thm.ComprIntroAx_closed vx) (mem x (chosen vy holdsTop))),
    (* [WHY] The hand-made proof has the wrong context. With an object-level formula it gets past the guard and is refused for that only, so
       the refusals above come from the guard. *)
    ("the same hand-made proof with an object-level formula passes the guard",
       refusedAt "the context does not contain the instance" (Thm.EpsClassAx_closed vx) far),
    ("no explicit substitution of a chosen class into a coded formula",
       refused "must be object-level" (fn () => Thm.SigmaAx (mem (code far) a) (chosen vy (mem y y)) vx))
  ]
  val passed = List.length (List.filter #2 checks)
  val _ = List.app (fn (n, ok) => if ok then () else print ("slice_av FAILED: " ^ n ^ "\n")) checks
  val _ = print ("slice_av: " ^ Int.toString passed ^ "/" ^ Int.toString (List.length checks) ^ " passed\n")
  val _ = if passed = List.length checks then () else raise Fail "principles together: regression"
end;
