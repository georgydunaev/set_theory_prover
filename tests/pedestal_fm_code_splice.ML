(* tests/pedestal_fm_code_splice.ML -- PLAN_9 steps 2-4 (#8235-#8237): formula variables of sort
   Fm instead of schema letters.  Run from program/ after the pedestal files 00-07:
     (for f in 00_preamble 01_core_ast 02_globvars 03_printers 04_subst 05_rules \
       06_definitions 07_theorems; do echo "val _ = PolyML.use \"mktd1/pedestal/$f.ML\";"; done; \
      echo 'val _ = PolyML.use "../tests/pedestal_fm_code_splice.ML";') | poly -q --maxheap 3300
   Expected: only lines @@ok. *)
local open ThmWithPrf in
fun ok s = print ("@@ok " ^ s ^ "\n")
fun fail s = print ("@@FAIL " ^ s ^ "\n")
fun stmt th = Stmt.Expression.dStr dStr_init (Stmt_Expression th)
val vp = zero_name "phi"
val vq = zero_name "psi"
val ap : Truth.Expression = EAnti (EVar vp)
val body = Impl ap ap
val xin = EInject (HP (TpIn (CEVar vx, CEVar vx)))
fun code f = EInject (HLO (VTruth_Expression (Fm_EQuote f)))
(* 1. |- forall (phi : Fm). [[phi]] -> [[phi]] *)
val t2 = ForaR (Fm_EQuote body) vp vp TTruth_Expression (ImplR (Ident Fau ap))
val _ = ok ("ForaR over Fm: " ^ stmt t2)
(* 2. ForaL splices <x in x>: |- (x in x) -> (x in x) *)
val _ = (ok ("ForaL splice: " ^ stmt (Cut t2 (ForaL (Fm_EQuote body) (code xin) vp (Ident Fau (Impl xin xin))))))
        handle e => fail ("ForaL splice: " ^ exnMessage e)
(* 3. a code of Fm_0+ is accepted: <[[psi]] -> [[psi]]>; a code with another reflective node, or
   with [[psi]] bound inside the code, is refused (#8239) *)
val aq : Truth.Expression = EAnti (EVar vq)
fun instance f = Cut t2 (ForaL (Fm_EQuote body) (code f) vp (Ident Fau (Impl f f)))
val _ = ok ("schematic code: " ^ stmt (instance (Impl aq aq))) handle e => fail ("schematic code: " ^ exnMessage e)
fun refused name f = (ignore (instance f); fail (name ^ ": accepted"))
                     handle e => if String.isSubstring "reflective" (exnMessage e) then ok (name ^ ": refused")
                                 else fail (name ^ ": other error " ^ exnMessage e)
val _ = refused "code with Holds"
          (EInject (HP (TpHolds (EInject (HA (ApStmt (Fau, Ctx_EQuote (XCtx []), Fm_EQuote Top)))))))
val _ = refused "code with a computed antiquotation" (Neg (EAnti (EAnti (EVar vq))))
val _ = refused "code forall (psi : Fm). [[psi]]" (Fora (TyVariable_id (vq, TTruth_Expression)) aq)
val _ = refused "code forall (psi : Class). [[psi]]" (Fora (TyVariable_id (vq, TClass)) aq)
val _ = refused "code forall (psi : Fm). x in [[psi]]"
          (Fora (TyVariable_id (vq, TTruth_Expression)) (EInject (HP (TpIn (CEVar vx, EAnti (EVar vq))))))
(* 3a. the code variable psi may not be captured: forall (psi : s). [[phi]] at <[[psi]] -> [[psi]]> *)
fun subst_under ty = Truth_Expression_subst (code (Impl aq aq)) Nat.zero vp (Fora (TyVariable_id (vq, ty)) ap)
val _ = (case subst_under TTruth_Expression of NONE => ok "capture of a code variable refused"
                                             | SOME _ => fail "capture of a code variable accepted")
val _ = (case subst_under TClass of NONE => ok "capture under a class binder of that name refused"
                                  | SOME _ => fail "capture under a class binder of that name accepted")
(* 3b. the same for the argument of IFV *)
val ifv = EInject (HP (TpIFV (EVar vx, EInject (HLT (VTruth (EVar vp))))))
fun ifv_under v = Truth_Expression_subst (code (Impl aq aq)) Nat.zero vp (Fora (TyVariable_id (v, TTruth_Expression)) ifv)
val _ = (case ifv_under vq of NONE => ok "capture in an IFV argument refused" | SOME _ => fail "capture in an IFV argument accepted")
val _ = (case ifv_under (zero_name "chi") of SOME _ => ok "IFV argument" | NONE => fail "IFV argument refused")
(* 3c. [[_a]] is admitted in a code, the object variable _a is not *)
val ea = eigen_name "a"
val aea : Truth.Expression = EAnti (EVar ea)
val _ = (ignore (instance (Impl aea aea)); ok "eigenvariable as a code variable") handle e => fail ("eigenvariable as a code variable: " ^ exnMessage e)
val _ = (ignore (instance (Impl aea (EInject (HP (TpIn (CEVar ea, CEVar ea)))))); fail "eigenvariable as an object variable accepted")
        handle _ => ok "eigenvariable as an object variable refused"
(* 4. capture is the meaning of [[.]]: forall x. [[phi]] at <x in x> is forall x. (x in x) *)
val allx = Fora (TyVariable_id (vx, TClass)) ap
val target = Fora (TyVariable_id (vx, TClass)) xin
val _ = (case Truth_Expression_subst (code xin) Nat.zero vp allx of
           SOME r => if Truth.Expression.eq r target then ok "capturing splice" else fail "capturing splice: wrong result"
         | NONE => fail "capturing splice refused")
        handle e => fail ("capturing splice: " ^ exnMessage e)
end;
(* 5. class-term splice: (forall x. x in [[k]]) at <x> is forall x. x in x *)
local open ThmWithPrf in
val vk = zero_name "k"
val ink = Fora (TyVariable_id (vx, TClass)) (EInject (HP (TpIn (CEVar vx, EAnti (EVar vk)))))
val inx = Fora (TyVariable_id (vx, TClass)) (EInject (HP (TpIn (CEVar vx, CEVar vx))))
val _ = (case Truth_Expression_subst (EInject (HLO (VClass_Expression (EInject (HQuote (CEVar vx)))))) Nat.zero vk ink of
           SOME r => if Truth.Expression.eq r inx then print "@@ok class-term splice\n" else print "@@FAIL class-term splice: wrong result\n"
         | NONE => print "@@FAIL class-term splice refused\n")
        handle e => print ("@@FAIL class-term splice: " ^ exnMessage e ^ "\n")
end;
(* 6. normal form (#8235): <[[psi]]> is psi, [[<f>]] is f, and the slot of [[psi]] is psi *)
local open ThmWithPrf in
val vq6 = zero_name "psi"
val xin6 = EInject (HP (TpIn (CEVar vx, CEVar vx)))
val _ = if Truth.Expression.Expression.eq (mk_quote (EAnti (EVar vq6))) (EVar vq6)
           andalso Truth.Expression.eq (mk_anti (mk_quote xin6)) xin6
           andalso Truth.Expression.eq (mk_anti (EVar vq6)) (EAnti (EVar vq6))
        then print "@@ok normal form\n" else print "@@FAIL normal form\n"
end;
(* 7-9. eigenvariable names (#8237): [[phi]] does not depend on _y, but may depend on user y *)
local open ThmWithPrf in
val vp7 = zero_name "phi"
val ap7 : Truth.Expression = EAnti (EVar vp7)
val body7 = Impl ap7 ap7
val ey = eigen_name "y"
val pr7 = ImplR (Ident Fau ap7)
val _ = (ok ("ForaR over _y beside [[phi]]: " ^ Stmt.Expression.dStr dStr_init (Stmt_Expression (ForaR (Fm_EQuote body7) ey ey TClass pr7))))
        handle e => fail ("ForaR over _y: " ^ exnMessage e)
(* without hypotheses the step over a user name is sound; with the hypothesis [[phi]] it is not *)
val _ = (ignore (ForaR (Fm_EQuote body7) (zero_name "y") (zero_name "y") TClass pr7); ok "ForaR over user y, no hypotheses")
        handle e => fail ("ForaR over user y, no hypotheses: " ^ exnMessage e)
val _ = (ignore (ForaR (Fm_EQuote ap7) (zero_name "y") (zero_name "y") TClass (Ident Fau ap7)); fail "ForaR over user y, hypothesis [[phi]] accepted")
        handle _ => ok "ForaR over user y, hypothesis [[phi]] refused"
(* SOUNDNESS (#8239): the side formula [[phi]] of a sequent may contain a user variable. Only the
   eigenvariable condition can refuse these two steps: the main formula does not contain phi. *)
val uy = zero_name "y"
fun weak7 g = Weak (Ctx_EQuote (XCtx (List.map Fm_EQuote g))) (A13 (Ctx_EQuote (XCtx [])))
fun side name th = (ignore (th ()); fail (name ^ " accepted"))
  handle e => if String.isSubstring "free variable chosen" (exnMessage e) then ok (name ^ " refused") else fail (name ^ ": " ^ exnMessage e)
val _ = side "ForaR over user y, side formula [[phi]]" (fn () => ForaR (Fm_EQuote Top) uy uy TClass (weak7 [ap7]))
val _ = side "ExisL over user y, side formula [[phi]]" (fn () => ExisL (Fm_EQuote Top) uy uy TClass (weak7 [Top, ap7]))
val _ = (ignore (ForaR (Fm_EQuote Top) ey ey TClass (weak7 [ap7])); ok "ForaR over _y, side formula [[phi]]")
        handle e => fail ("ForaR over _y, side formula [[phi]]: " ^ exnMessage e)
val xey = EInject (HP (TpIn (CEVar ey, CEVar ey)))
val _ = (ForaL (Fm_EQuote body7) (EInject (HLO (VTruth_Expression (Fm_EQuote xey)))) vp7 (Ident Fau (Impl xey xey)); fail "code with _y accepted")
        handle e => if String.isSubstring "eigenvariable" (exnMessage e) then ok "code with _y refused"
                     else fail ("code with _y: other error " ^ exnMessage e)
end;
