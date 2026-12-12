(* tests/kernel_fm_code_splice.ML -- PLAN_9 steps 2-4 (#8235-#8237): formula variables of sort
   Fm instead of schema letters.  Run from program/ after the kernel files 00-07:
     (for f in 00_preamble 01_core_ast 02_globvars 03_printers 04_subst 05_rules \
       06_definitions 07_theorems; do echo "val _ = PolyML.use \"newchecker/$f.ML\";"; done; \
      echo 'val _ = PolyML.use "../tests/kernel_fm_code_splice.ML";') | poly -q --maxheap 3300
   Expected: nine lines @@ok and no @@FAIL. *)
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
val t2 = ForaR (Fm_EQuote body) vp vp TTruth_Expression (ImplR (Ident Wau ap))
val _ = ok ("ForaR over Fm: " ^ stmt t2)
(* 2. ForaL splices <x in x>: |- (x in x) -> (x in x) *)
val _ = (ok ("ForaL splice: " ^ stmt (Cut t2 (ForaL (Fm_EQuote body) (code xin) vp (Ident Wau (Impl xin xin))))))
        handle e => fail ("ForaL splice: " ^ exnMessage e)
(* 3. a reflective code <[[psi]] -> [[psi]]> is refused (restriction R, quasi-quotation) *)
val aq : Truth.Expression = EAnti (EVar vq)
val _ = (ForaL (Fm_EQuote body) (code (Impl aq aq)) vp (Ident Wau (Impl (Impl aq aq) (Impl aq aq))); fail "reflective code accepted")
        handle _ => ok "reflective code refused"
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
val pr7 = ImplR (Ident Wau ap7)
val _ = (ok ("ForaR over _y beside [[phi]]: " ^ Stmt.Expression.dStr dStr_init (Stmt_Expression (ForaR (Fm_EQuote body7) ey ey TClass pr7))))
        handle e => fail ("ForaR over _y: " ^ exnMessage e)
val _ = (ForaR (Fm_EQuote body7) (zero_name "y") (zero_name "y") TClass pr7; fail "ForaR over user y beside [[phi]] accepted")
        handle _ => ok "ForaR over user y beside [[phi]] refused"
val xey = EInject (HP (TpIn (CEVar ey, CEVar ey)))
val _ = (ForaL (Fm_EQuote body7) (EInject (HLO (VTruth_Expression (Fm_EQuote xey)))) vp7 (Ident Wau (Impl xey xey)); fail "code with _y accepted")
        handle e => if String.isSubstring "eigenvariable" (exnMessage e) then ok "code with _y refused"
                     else fail ("code with _y: other error " ^ exnMessage e)
end;
