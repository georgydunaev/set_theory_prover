(* tests/pedestal_theory_variable.ML -- PLAN_9 step 9 (#8239): variables of sort Theory.
   Run by tests/test_pedestal_ml.py, after the pedestal files 00-08.  Expected: only lines @@ok. *)
local open ThmWithPrf in
fun ok s = print ("@@ok " ^ s ^ "\n")
fun fail s = print ("@@FAIL " ^ s ^ "\n")
fun accepted name th = (ignore (th ()); ok name) handle e => fail (name ^ ": " ^ exnMessage e)
fun refusedWith part name th =
  (ignore (th ()); fail (name ^ ": accepted"))
  handle e => if String.isSubstring part (exnMessage e) then ok (name ^ ": refused")
              else fail (name ^ ": other error " ^ exnMessage e)
val vW = zero_name "W"
val vV = zero_name "V"
val vz = zero_name "z"
val vphi = zero_name "phi"
val Wv : Theory.Expression = EVar vW
val Vv : Theory.Expression = EVar vV
fun holds th u = EInject (HP (TpHolds (EInject (HA (ApStmt (th, Ctx_EQuote (XCtx []), Fm_EQuote u))))))
fun theory th = EInject (HLO (VTheory th))
fun body th = Impl (holds th Top) (holds th Top)
fun same f g = Truth.Expression.eq f g

(* ---- 1. the quantifier rules ---- *)
val all = ForaR (Fm_EQuote (body Wv)) vW vW TTheory (ImplR (Ident Fau (holds Wv Top)))
val _ = ok "ForaR over Theory"
fun inst th = Cut all (ForaL (Fm_EQuote (body Wv)) (theory th) vW (Ident Fau (body th)))
val _ = accepted "ForaL W := Tau" (fn () => inst Tau)
val _ = accepted "ForaL W := Fau" (fn () => inst Fau)
val _ = accepted "ForaL W := V" (fn () => inst Vv)
val _ = accepted "ForaL W := W" (fn () => inst Wv)
val _ = accepted "ExisR W := Tau"
          (fn () => ExisR (Fm_EQuote (body Wv)) (theory Tau) vW (ImplR (Ident Fau (holds Tau Top))))
val _ = accepted "ExisL over Theory"
          (fn () => ExisL (Fm_EQuote (holds Wv Top)) vV vW TTheory
                      (ExisR (Fm_EQuote (holds Wv Top)) (theory Vv) vW (Ident Fau (holds Vv Top))))

(* ---- 2. the theory of a sequent is an occurrence of its variable ---- *)
val _ = refusedWith "free" "ForaR over W in a sequent of W"
          (fn () => ForaR (Fm_EQuote (body Wv)) vW vW TTheory (ImplR (Ident Wv (holds Wv Top))))
val _ = accepted "ForaR over V in a sequent of W"
          (fn () => ForaR (Fm_EQuote (body Vv)) vV vV TTheory (ImplR (Ident Wv (holds Vv Top))))
val _ = refusedWith "free" "ExisL with the eigenvariable W in a sequent of W"
          (fn () => ExisL (Fm_EQuote (holds Wv Top)) vW vW TTheory
                      (ExisR (Fm_EQuote (holds Wv Top)) (theory Wv) vW (Ident Wv (holds Wv Top))))
val _ = refusedWith "free" "ForaR over W with W in a hypothesis"
          (fn () => ForaR (Fm_EQuote (holds Wv Top)) vW vW TTheory (Ident Fau (holds Wv Top)))

(* ---- 3. instances: a variable, T or F, nothing else ---- *)
val _ = refusedWith "theory variable" "an antiquotation as a theory"
          (fn () => inst (EAnti (EVar vV)))

(* ---- 4. substitution ---- *)
fun sub va v f = Truth_Expression_subst va Nat.zero v f
fun gives name va v f g =
  (case sub va v f of
     SOME r => if same r g then ok name else fail (name ^ ": wrong result")
   | NONE => fail (name ^ ": refused"))
  handle e => fail (name ^ ": " ^ exnMessage e)
fun none name va v f =
  (case sub va v f of NONE => ok (name ^ ": refused") | SOME _ => fail (name ^ ": accepted"))
  handle e => fail (name ^ ": " ^ exnMessage e)
val _ = gives "Holds (W, .) at Tau" (theory Tau) vW (holds Wv Top) (holds Tau Top)
val _ = gives "Holds (V, .) does not change" (theory Tau) vW (holds Vv Top) (holds Vv Top)
fun under ty f = Fora (TyVariable_id (vV, ty)) f
val _ = none "W := V under forall (V : Theory)" (theory Vv) vW (under TTheory (holds Wv Top))
val _ = none "W := V under forall (V : Class)" (theory Vv) vW (under TClass (holds Wv Top))
val _ = gives "W := Tau under forall (V : Theory)" (theory Tau) vW
          (under TTheory (holds Wv Top)) (under TTheory (holds Tau Top))
val _ = none "a class term for W" (EInject (HLO (VClass (CEVar vz)))) vW (holds Wv Top)
val _ = none "a code for W" (EInject (HLO (VTruth_Expression (Fm_EQuote Top)))) vW (holds Wv Top)
val _ = none "W inside the quoted formula of Holds" (theory Tau) vW (holds Fau (holds Wv Top))

(* ---- 5. a body of Fm_0+ takes no reflective class term ---- *)
val xin = EInject (HP (TpIn (CEVar vz, CEVar vz)))
val ap : Truth.Expression = EAnti (EVar vphi)
fun at B t = ForaL (Fm_EQuote B) (EInject (HLO (VClass t))) vz (Ident Fau B)
val _ = refusedWith "reflective class term" "z in z -> [[phi]] at a class term that evaluates a code"
          (fn () => at (Impl xin ap) (EAnti (EAnti (EVar vphi))))
end;
