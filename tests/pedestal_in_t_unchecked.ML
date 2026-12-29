(* tests/pedestal_in_t_unchecked.ML -- InT refuses every proof that depends on an unchecked general
   definition, however the dependency is hidden: these definitions belong to F, not to T (07_theorems.ML,
   InT_guard).  Run by tests/test_pedestal_ml.py, after the pedestal files 00-08.  Expected: only lines @@ok. *)
local open ThmWithPrf in
fun ok s = print ("@@ok " ^ s ^ "\n")
fun fail s = print ("@@FAIL " ^ s ^ "\n")
fun accepted name f = (ignore (f ()); ok name) handle e => fail (name ^ ": " ^ exnMessage e)
(* the proof must be accepted without InT; otherwise the refusal would show nothing *)
fun refused name (make : unit -> Thm) =
  let
    val th = make ()
    val part = "cites unchecked postulate axm_meta_conecessitation"
    fun by how f =
      (ignore (f ()); fail (name ^ ", " ^ how ^ ": accepted"))
      handle e => if String.isSubstring part (exnMessage e) then ok (name ^ ", " ^ how ^ ": refused")
                  else fail (name ^ ", " ^ how ^ ": other error " ^ exnMessage e)
  in
    (if unchecked_assumptions (prf th) = ["axm_meta_conecessitation"] then ok (name ^ ": reported")
     else fail (name ^ ": the unchecked assumption is not reported"));
    by "InT" (fn () => InT th);
    by "derive" (fn () => derive (Prf_id (PInT_prf (prf th))));
    by "check" (fn () => check (Prf_id (PInT_prf (prf th))))
  end
  handle e => fail (name ^ ": the proof itself is refused: " ^ exnMessage e)

(* A postulate with one of the names that the pedestal allows; the body is a plain implication. *)
val c0 = Ctx_EQuote (XCtx [])
val body = Impl Top Top
val cert = PedestalDefinitions.new_general_definition
             {name = "axm_meta_conecessitation", bound_vars = [], body = fn _ => body}
val renamed = PedestalDefinitions.register_alias "def_renamed" cert
val renamed_twice = PedestalDefinitions.register_alias "def_renamed_twice" renamed
fun direct () = PedestalDef cert []

val _ = refused "the definition" direct
val _ = refused "an alias of an alias" (fn () => PedestalDef renamed_twice [])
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
