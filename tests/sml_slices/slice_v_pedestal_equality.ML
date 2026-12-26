(* Mutable display/syntax hooks must not control pedestal proof equality. *)
val _ = OS.FileSys.chDir "program";
val _ = List.app PolyML.use (List.map (fn name => (if name = "08_tactics" then "mktd1/tactics/" else "mktd1/pedestal/") ^ name ^ ".ML")
  ["00_preamble", "01_core_ast", "02_globvars", "03_printers",
   "04_subst", "05_rules", "06_definitions", "07_theorems", "08_tactics"]);
val _ = OS.FileSys.chDir "..";
structure SliceV =
struct
  fun rejected f = (f (); false) handle _ => true
  val top = A13 (Ctx_EQuote (XCtx []))
  val top_hyp = Thm.Ident Fau Top
  val bot_hyp = Thm.Ident Fau Bot
  val top_id = Thm.ImplR top_hyp
  val bot_id = Thm.ImplR bot_hyp
  val original_truth_eq = !Truth.Expression.eq_ref
  val original_code_eq = !Truth.Expression.Expression.eq_ref
  val _ = Truth.Expression.eq_ref := (fn _ => fn _ => true)
  val _ = Truth.Expression.Expression.eq_ref := (fn _ => fn _ => true)
  val negative = [
    ("MP cannot prove false through a mutable comparator", rejected (fn () => ignore (Thm.MP top bot_id))),
    ("cut cannot discharge a different hypothesis", rejected (fn () => ignore (Thm.Cut top bot_hyp))),
    ("context comparison is immutable", rejected (fn () => ignore (Thm.AndR top_hyp bot_hyp))),
    ("OrL requires matching conclusions", rejected (fn () => ignore (Thm.OrL top_hyp bot_hyp))),
    ("derive rejects invalid MP proof", rejected (fn () => ignore (Thm.derive (MP_prf (Thm.prf top) (Thm.prf bot_id))))),
    ("slow replay rejects invalid cut proof", rejected (fn () => ignore (Thm.slow_check (Cut_prf (Thm.prf top) (Thm.prf bot_hyp)))))
  ]
  val _ = Truth.Expression.eq_ref := (fn _ => fn _ => false)
  val _ = Truth.Expression.Expression.eq_ref := (fn _ => fn _ => false)
  fun accepted f = not (rejected f)
  val positive = [
    ("valid MP ignores a false comparator", accepted (fn () => ignore (Thm.MP top top_id))),
    ("valid cut ignores a false comparator", accepted (fn () => ignore (Thm.Cut top top_hyp))),
    ("valid context comparison ignores a false comparator", accepted (fn () => ignore (Thm.AndR top_hyp top_hyp)))
  ]
  val _ = Truth.Expression.eq_ref := original_truth_eq
  val _ = Truth.Expression.Expression.eq_ref := original_code_eq
  val results = negative @ positive
  val _ = List.app (fn (name, ok) => if ok then () else print ("[FAIL] " ^ name ^ "\n")) results
  val passed = List.length (List.filter #2 results)
  val _ = print ("slice_v: " ^ Int.toString passed ^ "/" ^ Int.toString (List.length results) ^ " passed\n")
  val _ = if passed = List.length results then () else raise Fail "pedestal equality regressions"
end;
