(* A theorem is checked again, by the pipeline and by the slow checker; the formula of a theorem. *)
use "mktd1/library/def_generators.ML";

(* the proof of th proves its statement, for the pipeline and for the slow checker *)
fun proved_twice (th : Thm) : bool =
  let fun proved_by check = Thm.Stmt_Expression (check (Thm.prf th)) = Thm.Stmt_Expression th
  in proved_by (#1 o Thm.checkPipeline) andalso proved_by Thm.slow_check end

fun verified_twice message th = if proved_twice th then () else raise Fail message

fun verify_meta_or_incompleteness_opt_prf (SOME th : Thm option) : unit =
      verified_twice "Meta/Incompleteness entry proof verification failed" th
  | verify_meta_or_incompleteness_opt_prf NONE =
      raise Fail "Missing SOME (...) proof on Section 4/5 entry";

val def_to_elim = DefGen.SequentSteps.def_to_elim;

fun thm_to_entry_fm (th: Thm) () : Truth.Expression =
  case Thm.Stmt_Expression th of
    EInject (HA (ApStmt (_, _, f))) => Fm_Unquote f
  | _ => raise (excErr "thm_to_entry_fm: unexpected statement shape");
