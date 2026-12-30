(* tests/pedestal_in_t_refusals.ML -- InT refuses every proof that uses Omnis, however the use is hidden: such a
   proof belongs to F, not to T (07_theorems.ML, InT_guard).  Run by tests/test_pedestal_ml.py, after the pedestal
   files 00-08.  Expected: only lines @@ok. *)
local open ThmWithPrf in
fun ok s = print ("@@ok " ^ s ^ "\n")
fun fail s = print ("@@FAIL " ^ s ^ "\n")
fun accepted name f = (ignore (f ()); ok name) handle e => fail (name ^ ": " ^ exnMessage e)
(* the proof must be accepted without InT; otherwise the refusal would show nothing *)
fun refused name (make : unit -> Thm) =
  let
    val th = make ()
    val part = "uses Omnis"
    fun by how f =
      (ignore (f ()); fail (name ^ ", " ^ how ^ ": accepted"))
      handle e => if String.isSubstring part (exnMessage e) then ok (name ^ ", " ^ how ^ ": refused")
                  else fail (name ^ ", " ^ how ^ ": other error " ^ exnMessage e)
  in
    (if principles_used (prf th) = ["Reflection rules Omnis and Credo"] then ok (name ^ ": reported")
     else fail (name ^ ": the principle is not reported"));
    by "InT" (fn () => InT th);
    by "derive" (fn () => derive (Prf_id (PInT_prf (prf th))));
    by "check" (fn () => check (Prf_id (PInT_prf (prf th))))
  end
  handle e => fail (name ^ ": the proof itself is refused: " ^ exnMessage e)

val c0 = Ctx_EQuote (XCtx [])
fun direct () = Omnis (A13 c0)

val _ = refused "the rule" direct
val _ = refused "under a conjunction" (fn () => AndR (A13 c0) (direct ()))
val _ = refused "a premise of a proof alias"
          (fn () => alias "pair" (fn [a, b] => AndR a b | _ => raise Fail "pair") [A13 c0, direct ()])
val _ = refused "inside the rule of a proof alias"
          (fn () => alias "pair_with" (fn [a] => AndR a (direct ()) | _ => raise Fail "pair_with") [A13 c0])
val _ = refused "a named theorem" (fn () => name_theorem "thm_test_hidden" (direct ()))
val _ = refused "a named theorem that cites a named theorem"
          (fn () => name_theorem "thm_test_hidden_deeper" (AndR (A13 c0) (named_theorem "thm_test_hidden")))
val _ = accepted "the same statement with a proof" (fn () => InT (ImplR (Ident Fau Top)))
end;
