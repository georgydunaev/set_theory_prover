(* tests/kernel_fm_code_splice.ML -- PLAN_9 steps 2-4 (#8235-#8237): formula variables of sort
   Fm instead of schema letters.  Run from program/ after the kernel files 00-07:
     (for f in 00_preamble 01_core_ast 02_globvars 03_printers 04_subst 05_rules \
       06_definitions 07_theorems; do echo "val _ = PolyML.use \"newchecker/$f.ML\";"; done; \
      echo 'val _ = PolyML.use "../tests/kernel_fm_code_splice.ML";') | poly -q --maxheap 3300
   Expected: five lines @@ok and no @@FAIL. *)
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
(* 3. a reflective code <[[psi]]> is refused (restriction R, quasi-quotation) *)
val _ = (ForaL (Fm_EQuote body) (code (EAnti (EVar vq))) vp (Ident Wau (Impl xin xin)); fail "reflective code accepted")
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
