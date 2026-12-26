(* The rules of the connectives of lists, ConjL, ConjR, DisjL and DisjR, and the left rules.
   #8125: the left rules And1L, And2L and ImplL were named by no gate slice and called by no
   library proof (docs/generated/EVIDENCE_REGISTER.txt). One correct use and one misuse of each. *)
val _ = OS.FileSys.chDir "program";
val _ = List.app PolyML.use (List.map (fn name => (if name = "08_tactics" then "mktd1/tactics/" else "mktd1/pedestal/") ^ name ^ ".ML")
  ["00_preamble", "01_core_ast", "02_globvars", "03_printers",
   "04_subst", "05_rules", "06_definitions", "07_theorems"]);
val _ = OS.FileSys.chDir "..";
structure SliceAO =
struct
  open GlobVar
  fun rejected f = (f (); false) handle _ => true
  fun accepted f = not (rejected f)
  fun cx gl = Ctx_EQuote (XCtx_of_formulas gl)
  fun mem a b = EInject (HP (TpIn (EVar a, EVar b)))
  fun ctx_of th =
    case Thm.Stmt_Expression th of
        EInject (HA (ApStmt (_, EInject (HX (XCtx l)), _))) => List.map Fm_Unquote l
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
    ("the proof checker re-derives the proofs",
       accepted (fn () => (Thm.slow_check (Thm.prf th_and1); Thm.slow_check (Thm.prf th_and2);
                           Thm.slow_check (Thm.prf th_impl))))
  ]
  (* conjunctions and disjunctions of lists: 0, 1, 2 and 3 members, and refused steps *)
  val r = mem va vc
  val th_r = Thm.Ident Fau r
  fun codes fs = List.map Fm_EQuote fs
  fun succedent th =
    case Thm.Stmt_Expression th of
        EInject (HA (ApStmt (_, _, f))) => Fm_Unquote f
      | _ => raise Fail "succedent"
  fun says th (hyps, f) = ctx_of th = hyps andalso succedent th = f
                          andalso Thm.derive (Thm.prf th) = Thm.Stmt_Expression th
  (* [p, q, r] |- each member *)
  val three = [Thm.InCtx (cx [q, r]) th_p, Thm.Weak (cx [p]) (Thm.InCtx (cx [r]) th_q), Thm.Weak (cx [p, q]) th_r]
  val or3 = Disj [p, q, r]
  fun into before_p after_p th = Thm.DisjR (codes before_p) (codes after_p) th
  val in_tau = Thm.InT th_empty                    (* a theorem of T *)
  val lists = [
    ("ConjR with no premises proves the empty conjunction", says (Thm.ConjR []) ([], Conj [])),
    ("ConjR with one premise", says (Thm.ConjR [th_p]) ([p], Conj [p])),
    ("ConjR with three premises", says (Thm.ConjR three) ([p, q, r], Conj [p, q, r])),
    ("AndR is ConjR with two premises", says (Thm.AndR th_p th_p) ([p], Conj [p, p])),
    ("ConjR refuses premises with different contexts", rejected (fn () => Thm.ConjR [th_p, th_q])),
    ("ConjR refuses a third premise with another context", rejected (fn () => Thm.ConjR [th_p, th_p, th_q])),
    ("ConjR refuses premises of two theories", rejected (fn () => Thm.ConjR [in_tau, th_empty])),
    ("ConjL at the middle member", says (Thm.ConjL (codes [p]) (codes [r]) th_q) ([Conj [p, q, r]], q)),
    ("ConjL at the only member", says (Thm.ConjL [] [] th_q) ([Conj [q]], q)),
    ("ConjL refuses an empty context", rejected (fn () => Thm.ConjL (codes [p]) [] th_empty)),
    ("DisjL with no premises: the empty disjunction gives Bot", says (Thm.DisjL []) ([Disj []], Bot)),
    ("DisjL with one premise", says (Thm.DisjL [th_p]) ([Disj [p]], p)),
    ("DisjL with three premises", says (Thm.DisjL [into [] [q, r] th_p, into [p] [r] th_q, into [p, q] [] th_r]) ([or3], or3)),
    ("DisjL refuses premises with different conclusions", rejected (fn () => Thm.DisjL [into [] [q, r] th_p, into [p] [r] th_q, th_r])),
    ("DisjL refuses premises with different side contexts", rejected (fn () => Thm.DisjL [th_p, th_pq_p])),
    ("DisjL refuses a premise without a hypothesis", rejected (fn () => Thm.DisjL [th_empty])),
    ("DisjR at the middle member", says (into [p] [r] th_q) ([q], or3)),
    ("lists of different nesting are different formulas",
       Conj [p, q, r] <> Conj [p, Conj [q, r]] andalso Conj [p] <> p andalso Conj [] <> Top andalso Conj [p, q] <> Conj [q, p]),
    ("substitution reaches every member",
       Truth_Expression_subst (EInject (HLO (VClass (EVar vb)))) Nat.zero va or3 = SOME (Disj [mem vb vb, q, mem vb vc])),
    ("substitution below a binder that would capture is refused",
       Truth_Expression_subst (EInject (HLO (VClass (EVar vb)))) Nat.zero va (Fora (TyVariable_id (vb, TClass)) or3) = NONE)
  ]
  val checks = checks @ lists
  val _ = List.app (fn (n, ok) => if ok then () else print ("slice_ao FAILED: " ^ n ^ "\n")) checks
  val _ = if List.all #2 checks then print "slice_ao: OK\n" else ()
end;
