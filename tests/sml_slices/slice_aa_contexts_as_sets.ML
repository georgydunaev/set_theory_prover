(* D6 (operator 2026-12-03, ticket #8130): contexts are sets.  Left rules find their principal
   formula anywhere in the context; rules with two premises compare contexts up to order and
   repetition; the eigenvariable condition of ExisL covers every other formula of the context. *)
val _ = OS.FileSys.chDir "program";
val _ = List.app PolyML.use (List.map (fn name => (if name = "08_tactics" then "mktd1/tactics/" else "mktd1/kernel/") ^ name ^ ".ML")
  ["00_preamble", "01_core_ast", "02_globvars", "03_printers",
   "04_subst", "05_rules", "06_definitions", "07_theorems"]);
val _ = OS.FileSys.chDir "..";
structure SliceAA =
struct
  open GlobVar
  fun rejected f = (f (); false) handle _ => true
  fun accepted f = not (rejected f)
  fun cx gl = Ctx_EQuote (XCtx_of_formulas gl)
  fun lo t = EInject (HLO (VClass t))
  fun mem a b = EInject (HP (TpIn (EVar a, EVar b)))
  fun ctx_of th =
    case Thm.Stmt_Expression th of
        EInject (HA (ApStmt (_, EInject (HX (XCtx l)), _))) => List.map Fm_Unquote l
      | _ => raise Fail "ctx_of"
  val p = mem va vb
  val q = mem vb vc
  val fa_b = Fora (TyVariable_id (vx, TClass)) (mem vx vb)
  val ex_b = Exis (TyVariable_id (vx, TClass)) (mem vx vb)
  (* [q, a in b] |- a in b *)
  val th_q_p = Thm.Weak (cx [q]) (Thm.Ident Fau p)
  val th_fl = Thm.ForaL (Fm_EQuote (mem vx vb)) (lo (EVar va)) vx th_q_p
  (* [q, y in b] |- q *)
  val th_q_yb = Thm.InCtx (cx [mem vy vb]) (Thm.Ident Fau q)
  val th_el = Thm.ExisL (Fm_EQuote (mem vx vb)) vy vx TClass th_q_yb
  (* [q, y in c, y in b] |- q *)
  val th_bad_eigen = Thm.InCtx (cx [mem vy vc, mem vy vb]) (Thm.Ident Fau q)
  (* [p, q] |- p   and   [q, p] |- p --> p *)
  val th1 = Thm.InCtx (cx [q]) (Thm.Ident Fau p)
  val th_pp = Thm.ImplR (Thm.Ident Fau p)
  val th2 = Thm.Weak (cx [q, p]) th_pp
  val th2_short = Thm.Weak (cx [q]) th_pp
  val th1_dup = Thm.Weak (cx [p]) th1
  val checks = [
    ("ForaL finds the instance in the second position",
       ctx_of th_fl = [q, fa_b]),
    ("ForaL refuses when the instance is missing",
       rejected (fn () => Thm.ForaL (Fm_EQuote (mem vx vc)) (lo (EVar va)) vx th_q_p)),
    ("ExisL finds the instance in the second position",
       ctx_of th_el = [q, ex_b]),
    ("ExisL refuses an eigenvariable free in another formula of the context",
       rejected (fn () => Thm.ExisL (Fm_EQuote (mem vx vb)) vy vx TClass th_bad_eigen)),
    ("MP accepts contexts in a different order", accepted (fn () => Thm.MP th1 th2)),
    ("MP accepts repeated formulas", accepted (fn () => Thm.MP th1_dup th2)),
    ("MP refuses contexts with different formulas", rejected (fn () => Thm.MP th1 th2_short)),
    ("AndR accepts contexts in a different order", accepted (fn () => Thm.AndR th1 th2)),
    ("AndR refuses contexts with different formulas", rejected (fn () => Thm.AndR th1 th2_short)),
    ("the checker re-derives a proof that uses reordered contexts",
       accepted (fn () => Thm.slow_check (Thm.prf (Thm.MP th1 th2))))
  ]
  val passed = List.length (List.filter #2 checks)
  val _ = List.app (fn (n, ok) => if ok then () else print ("slice_aa FAILED: " ^ n ^ "\n")) checks
  val _ = print ("slice_aa: " ^ Int.toString passed ^ "/" ^ Int.toString (List.length checks) ^ " passed\n")
end;
