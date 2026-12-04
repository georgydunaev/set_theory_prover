(* #8125: the left rules And1L, And2L and ImplL were named by no gate slice and called by no
   library proof (docs/EVIDENCE_REGISTER.txt). One correct use and one misuse of each. *)
val _ = OS.FileSys.chDir "program";
val _ = List.app PolyML.use (List.map (fn name => "newchecker/" ^ name ^ ".ML")
  ["00_preamble", "01_core_ast", "02_globvars", "03_printers",
   "04_subst", "05_rules", "06_definitions", "07_theorems"]);
val _ = OS.FileSys.chDir "..";
structure SliceAO =
struct
  open GlobVar
  fun rejected f = (f (); false) handle _ => true
  fun accepted f = not (rejected f)
  fun cx gl = Ctx_EQuote (XCtx gl)
  fun mem a b = EInject (HP (TpIn (EVar a, EVar b)))
  fun ctx_of th =
    case Thm.Stmt_Expression th of
        EInject (HA (ApStmt (_, EInject (Ctx_t2Expre_tmp (XCtx l)), _))) => l
      | _ => raise Fail "ctx_of"
  val p = mem va vb
  val q = mem vb vc
  val th_p = Thm.Ident Fau p                       (* [p] |- p *)
  val th_q = Thm.Ident Fau q                       (* [q] |- q *)
  val th_pq_p = Thm.InCtx (cx [q]) th_p            (* [p, q] |- p *)
  val th_empty = Thm.ImplR th_p                    (* [] |- p --> p *)
  (* [p /\ q] |- p *)
  val th_and1 = Thm.And1L (Fm_EQuote q) th_p
  (* [p /\ q] |- q *)
  val th_and2 = Thm.And2L (Fm_EQuote p) th_q
  (* [q --> p, q] |- p, from [q] |- q and [p, q] |- p *)
  val th_impl = Thm.ImplL th_q th_pq_p
  val checks = [
    ("And1L replaces the first hypothesis A by A /\\ B", ctx_of th_and1 = [And p q]),
    ("And1L refuses an empty context", rejected (fn () => Thm.And1L (Fm_EQuote q) th_empty)),
    ("And2L replaces the first hypothesis B by A /\\ B", ctx_of th_and2 = [And p q]),
    ("And2L refuses an empty context", rejected (fn () => Thm.And2L (Fm_EQuote p) th_empty)),
    ("ImplL combines l |- A and B, l |- C into A --> B, l |- C", ctx_of th_impl = [Impl q p, q]),
    ("ImplL refuses premises with different side contexts", rejected (fn () => Thm.ImplL th_q th_p)),
    ("the checker re-derives the three proofs",
       accepted (fn () => (Thm.slow_check (Thm.prf th_and1); Thm.slow_check (Thm.prf th_and2);
                           Thm.slow_check (Thm.prf th_impl))))
  ]
  val passed = List.length (List.filter #2 checks)
  val _ = List.app (fn (n, ok) => if ok then () else print ("slice_ao FAILED: " ^ n ^ "\n")) checks
  val _ = print ("slice_ao: " ^ Int.toString passed ^ "/" ^ Int.toString (List.length checks) ^ " passed\n")
end;
