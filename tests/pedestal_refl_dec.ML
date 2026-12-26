(* tests/pedestal_refl_dec.ML -- PLAN_9 section 2.6 (#8238): ReflDec decides IFV, CtxIFV and FFI on
   literal codes; IFV and FFI take part in free variables and substitution.  Run from program/
   after the pedestal files 00-07:
     (echo "val _ = PolyML.use \"shared/libs/node_memo.ML\";"; for f in 00_preamble 01_core_ast 02_globvars 03_printers 04_subst 05_rules \
       06_definitions 07_theorems; do echo "val _ = PolyML.use \"mktd1/pedestal/$f.ML\";"; done; \
      echo 'val _ = PolyML.use "../tests/pedestal_refl_dec.ML";') | poly -q --maxheap 3300
   Expected: 28 lines @@ok and no @@FAIL. *)
local open ThmWithPrf in
fun ok s = print ("@@ok " ^ s ^ "\n")
fun fail s = print ("@@FAIL " ^ s ^ "\n")
val (x, y) = (zero_name "x", zero_name "y")
val (phi, k) = (zero_name "phi", zero_name "k")
val (cx, cy) = (CEVar x, CEVar y)
fun fora ty v f = Fora (TyVariable_id (v, ty)) f
fun mem (a, b) : Truth.Expression = EInject (HP (TpIn (a, b)))
val kappa_x = EInject (HC (CpKappa (ClassBound x (mem (cx, cy)))))   (* {x | x in y} *)

(* literal arguments *)
fun name_of (IVariable_t ne) : Variable.Expression = EInject (IVariable_Expre (HQuote ne))
fun fm f : Large.Term.Expression = EInject (HLT (VTruth (EInject (HQuote f))))
fun cl t : Large.Term.Expression = EInject (HLT (VClass (EInject (HQuote t))))
fun ctx slots : Large.Obj.Expression =
  EInject (HLO (VSmall_Obj (EInject (HSO (SDpCtx (EInject (HX (XCtx slots))))))))
fun ifv (v, e) : Truth.Expression = EInject (HP (TpIFV (name_of v, e)))
fun ctx_ifv (v, fs) : Truth.Expression = EInject (HP (TpCtxIFV (name_of v, ctx (List.map Fm_EQuote fs))))
(* ffi (t, v, e): t is free for v in e *)
fun ffi (t, v, e) : Truth.Expression = EInject (HP (TpFFI (e, cl t, name_of v)))

fun concludes f th =
  Stmt.Expression.eq (ThmWithPrf.Stmt_Expression th)
    (EInject (HA (ApStmt (Fau, EInject (HX (XCtx [])), Fm_EQuote f))))
fun yes s p =
  (if concludes p (ReflDec p) then ok s else fail (s ^ ": wrong conclusion"))
  handle e => fail (s ^ ": " ^ exnMessage e)
fun no s p =
  (if concludes (Neg p) (ReflDec p) then ok s else fail (s ^ ": wrong conclusion"))
  handle e => fail (s ^ ": " ^ exnMessage e)
(* refused by the rule itself, not by another error *)
fun refused s p =
  (ReflDec p; fail (s ^ " accepted"))
  handle e => if String.isSubstring "ReflDec: " (exnMessage e) then ok (s ^ " refused")
              else fail (s ^ ": other error " ^ exnMessage e)

(* 1-9. occurrence *)
val _ = yes "x free in <x in y>" (ifv (x, fm (mem (cx, cy))))
val _ = no "x not free in <y in y>" (ifv (x, fm (mem (cy, cy))))
val _ = no "x not free in <forall x. x in y>" (ifv (x, fm (fora TClass x (mem (cx, cy)))))
val _ = yes "y free in <forall x. x in y>" (ifv (y, fm (fora TClass x (mem (cx, cy)))))
val _ = no "x not free in <{x | x in y}>" (ifv (x, cl kappa_x))
val _ = yes "y free in <{x | x in y}>" (ifv (y, cl kappa_x))
val _ = yes "x free in a context" (ctx_ifv (x, [Top, mem (cx, cy)]))
val _ = no "x not free in a context" (ctx_ifv (x, [Top, mem (cy, cy)]))
val _ = no "x not free in the empty context" (ctx_ifv (x, []))
(* 10-14. "t is free for v" *)
val all_y = fora TClass y (mem (cx, cy))
val _ = yes "x free for x in <forall y. x in y>" (ffi (cx, x, fm all_y))
val _ = no "y captured at x in <forall y. x in y>" (ffi (cy, x, fm all_y))
val _ = yes "y free for x when x does not occur" (ffi (cy, x, fm (fora TClass y (mem (cy, cy)))))
val _ = no "x captured at y in <{x | x in y}>" (ffi (cx, y, cl kappa_x))
val _ = yes "y free for y in <{x | x in y}>" (ffi (cy, y, cl kappa_x))
(* 15-22. arguments that are not literal, not object-level or not decided *)
val phi_code : Truth.Expression.Expression = EVar phi
val _ = refused "formula variable" (ifv (x, EInject (HLT (VTruth phi_code))))
val _ = refused "splice" (ifv (x, fm (Impl (EAnti phi_code) Top)))
val _ = refused "computed code" (ifv (x, EInject (HLT (VTruth (EAnti (EVar k))))))
val _ = refused "variable name that is a variable" (EInject (HP (TpIFV (EVar k, fm Top))))
val _ = refused "context with a formula variable" (EInject (HP (TpCtxIFV (name_of x, ctx [phi_code]))))
val _ = refused "reflective code" (ifv (x, fm (ifv (x, fm Top))))
val _ = refused "binder of type Fm" (ifv (x, fm (fora TTruth_Expression x (mem (cx, cy)))))
val _ = refused "another formula" (mem (cx, cy))

(* 23-28. the arguments of IFV take part in freeness and substitution *)
val open_ifv : Truth.Expression = EInject (HP (TpIFV (name_of x, EInject (HLT (VTruth phi_code)))))
fun code f = EInject (HLO (VTruth_Expression (Fm_EQuote f)))
val ground = ifv (x, fm (mem (cx, cy)))
val _ = (ForaR (Fm_EQuote open_ifv) phi phi TTruth_Expression (Ident Fau open_ifv);
         fail "ForaR over phi free in the hypothesis IFV(x, phi) accepted")
        handle _ => ok "ForaR over phi free in the hypothesis IFV(x, phi) refused"
val _ = (case Truth_Expression_subst (code (mem (cx, cy))) Nat.zero phi open_ifv of
           SOME r => if Truth.Expression.eq r ground then ok "code enters IFV" else fail "code enters IFV: wrong result"
         | NONE => fail "code enters IFV: refused")
        handle e => fail ("code enters IFV: " ^ exnMessage e)
val _ = (ForaL (Fm_EQuote open_ifv) (code (mem (cx, cy))) phi (Ident Fau ground);
         ok "ForaL on forall (phi : Fm). IFV(x, phi)")
        handle e => fail ("ForaL on IFV: " ^ exnMessage e)
val _ = (ForaL (Fm_EQuote open_ifv) (code (mem (cx, cy))) phi (Ident Fau open_ifv);
         fail "ForaL that leaves phi in IFV(x, phi) accepted")
        handle _ => ok "ForaL that leaves phi in IFV(x, phi) refused"
val bound_ifv = fora TTruth_Expression phi open_ifv
val _ = (case Truth_Expression_subst (code Top) Nat.zero phi bound_ifv of
           SOME r => if Truth.Expression.eq r bound_ifv then ok "bound phi is kept" else fail "bound phi changed"
         | NONE => fail "bound phi: refused")
        handle e => fail ("bound phi: " ^ exnMessage e)
val _ = (case Truth_Expression_subst (EInject (HLO (VTruth_Expression (EVar k)))) Nat.zero phi
                (fora TTruth_Expression k open_ifv) of
           SOME _ => fail "captured code variable accepted"
         | NONE => ok "captured code variable refused")
        handle e => fail ("captured code variable: " ^ exnMessage e)
end;
