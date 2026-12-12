(* tests/kernel_closed_axioms.ML -- PLAN_9 step 6 (#8239): the propositional axioms are closed
   statements over Fm; their instances come from ForaL (08_tactics.ML).  Run from program/ after
   libs/node_memo.ML and the kernel files 00-08.  Expected: only lines @@ok. *)
local open ThmWithPrf in
fun ok s = print ("@@ok " ^ s ^ "\n")
fun fail s = print ("@@FAIL " ^ s ^ "\n")
val c0 = Ctx_EQuote (XCtx [])
val a : Truth.Expression = EAnti (EVar GlobVar.valpha)
val b : Truth.Expression = EAnti (EVar GlobVar.vbeta)
val c : Truth.Expression = EAnti (EVar GlobVar.vgamma)
val xin = EInject (HP (TpIn (CEVar vx, CEVar vx)))
fun states name th f =
  if Thm.Stmt_Expression th = EInject (HA (ApStmt (Fau, c0, Fm_EQuote f))) andalso Thm.derive (Thm.prf th) = Thm.Stmt_Expression th
  then ok name else fail (name ^ ": " ^ Stmt.Expression.dStr dStr_init (Thm.Stmt_Expression th))
fun check name th f = states name (th ()) f handle e => fail (name ^ ": " ^ exnMessage e)
val _ = check "A1 at object formulas" (fn () => A1 c0 xin Top) (xin --> (Top --> xin))
val _ = check "A1 at its own letters" (fn () => A1 c0 a b) (a --> (b --> a))
val _ = check "A1 at exchanged letters" (fn () => A1 c0 b a) (b --> (a --> b))
val _ = check "A2 at compound letters" (fn () => A2 c0 (b --> c) (a --> c) (a --> b))
          (((b --> c) --> ((a --> c) --> (a --> b))) --> (((b --> c) --> (a --> c)) --> ((b --> c) --> (a --> b))))
val _ = check "A8 at object formulas" (fn () => A8 c0 xin Bot Top)
          ((xin --> Top) --> ((Bot --> Top) --> ((xin \/ Bot) --> Top)))
val _ = check "IffIntro at exchanged letters" (fn () => IffIntro b a) ((b --> a) --> ((a --> b) --> (b <-> a)))
val _ = check "A13" (fn () => A13 c0) Top
(* a formula that reads a code or a statement is no instance *)
fun refused name th = (ignore (th ()); fail (name ^ ": accepted"))
                      handle e => if String.isSubstring "Fm_0+" (exnMessage e) then ok (name ^ ": refused")
                                  else fail (name ^ ": other error " ^ exnMessage e)
val _ = refused "A1 at eval" (fn () => A1 c0 (EEval (EVar vx)) Top)
val _ = refused "A12 at Holds"
          (fn () => A12 c0 (EInject (HP (TpHolds (EInject (HA (ApStmt (Wau, c0, Fm_EQuote Top))))))))
end;
