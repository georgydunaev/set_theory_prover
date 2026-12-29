(* tests/pedestal_release_proof.ML -- release_proof deletes the proof of a named theorem after the check of InT (07_theorems.ML, GitHub #111).
   Run by tests/test_pedestal_ml.py, after the pedestal files 00-08.  Expected: only lines @@ok. *)
local open ThmWithPrf in
fun ok s = print ("@@ok " ^ s ^ "\n")
fun fail s = print ("@@FAIL " ^ s ^ "\n")
fun accepted name f = (ignore (f ()); ok name) handle e => fail (name ^ ": " ^ exnMessage e)
fun refused part name f =
  (ignore (f ()); fail (name ^ ": accepted"))
  handle e => if String.isSubstring part (exnMessage e) then ok (name ^ ": refused") else fail (name ^ ": other error " ^ exnMessage e)
val c0 = Ctx_EQuote (XCtx [])
val cert = PedestalDefinitions.new_general_definition {name = "axm_meta_conecessitation", bound_vars = [], body = fn _ => Impl Top Top}
val good = name_theorem "thm_test_released" (A13 c0)
val bad = name_theorem "thm_test_of_F" (PedestalDef cert [])

val _ = accepted "release" (fn () => release_proof "thm_test_released")
val _ = accepted "release again" (fn () => release_proof "thm_test_released")
val _ = accepted "a citation in T" (fn () => InT (AndR good good))
val _ = accepted "a citation is checked" (fn () => check (prf (AndR good good)))
val released = "was checked and released"
val _ = refused released "the proof" (fn () => named_theorem "thm_test_released")
val _ = refused released "the axioms used" (fn () => axioms_used (prf good))
val _ = refused released "the unchecked assumptions" (fn () => unchecked_assumptions (prf good))
val _ = refused "already names another statement" "another statement with this name"
          (fn () => name_theorem "thm_test_released" (PedestalDef cert []))
val _ = refused "cites unchecked postulate" "release of a proof that is not in T" (fn () => release_proof "thm_test_of_F")
val _ = accepted "its proof is still there" (fn () => named_theorem "thm_test_of_F")
val _ = refused "no theorem is named" "release of an unknown name" (fn () => release_proof "thm_test_unknown")
end;
