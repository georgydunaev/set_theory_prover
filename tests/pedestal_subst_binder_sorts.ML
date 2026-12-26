(* tests/pedestal_subst_binder_sorts.ML -- substitution under a binder of another sort and freeness
   in class antiquotations (04_subst.ML; #8206).
   Run from program/ after the pedestal files 00-07:
     (echo "val _ = PolyML.use \"shared/libs/node_memo.ML\";"; for f in 00_preamble 01_core_ast 02_globvars 03_printers 04_subst 05_rules \
       06_definitions 07_theorems; do echo "val _ = PolyML.use \"mktd1/pedestal/$f.ML\";"; done; \
      echo 'val _ = PolyML.use "../tests/pedestal_subst_binder_sorts.ML";') | poly -q --maxheap 3300
   Expected: only lines @@ok and no @@FAIL. *)
local open ThmWithPrf in
fun ok s = print ("@@ok " ^ s ^ "\n")
fun fail s = print ("@@FAIL " ^ s ^ "\n")
fun refused name (f : unit -> 'a) = (ignore (f ()); fail (name ^ ": accepted")) handle _ => ok (name ^ ": refused")
fun code f = EInject (HLO (VTruth_Expression (Fm_EQuote f)))
fun class_code c = EInject (HLO (VClass_Expression (EInject (HQuote c))))
fun forall (v, ty) body = Fora (TyVariable_id (v, ty)) body
fun mem a b : Truth.Expression = EInject (HP (TpIn (a, b)))
val Q = Fm_EQuote
val vy = zero_name "y"
val c0 = Ctx_EQuote (XCtx [])
val emp : Class.Expression = EInject CHEmptySet
(* one name, used as a class variable, a formula variable and a class-term variable *)
val f = eigen_name "phi"
val z = eigen_name "z"
val g = eigen_name "psi"
val p : Truth.Expression = EAnti (EVar f)
val A = forall (f, TClass) p                  (* forall f : Class. [[f]] : the formula variable f is free *)
val B = forall (f, TTruth_Expression) A

(* 1. the substitution for f : Fm under the binder f : Class must be done or refused,
   not dropped *)
val _ = (case Truth_Expression_subst (code Bot) Nat.zero f A of
             NONE => ok "formula code under a class binder of the same name"
           | SOME r => if Truth.Expression.eq r A then fail "formula code under a class binder: dropped"
                       else ok "formula code under a class binder of the same name")
(* 2. the same for class-term codes *)
val inA = forall (f, TClass) (mem (CEVar vx) (EAnti (EVar f)))
val _ = (case Truth_Expression_subst (class_code (CEVar vy)) Nat.zero f inA of
             NONE => ok "class-term code under a class binder of the same name"
           | SOME r => if Truth.Expression.eq r inA then fail "class-term code under a class binder: dropped"
                       else ok "class-term code under a class binder of the same name")
(* 3. a binder of the same name and sort does shadow the variable *)
val _ = (case Truth_Expression_subst (code Bot) Nat.zero f (forall (f, TTruth_Expression) p) of
             SOME r => if Truth.Expression.eq r (forall (f, TTruth_Expression) p) then ok "shadowed formula variable"
                       else fail "shadowed formula variable: changed"
           | NONE => fail "shadowed formula variable: refused")
(* 4. from case 1, [[f]] |- forall f : Fm. forall f : Class. [[f]], though f is free in the context *)
fun s2 () = ForaR (Q p) z f TClass (Ident Fau p)
fun s3 () = ForaR (Q A) g f TTruth_Expression (s2 ())
val _ = refused "generalisation over a formula variable free in the context" s3
(* 5. from case 4, |- Bot *)
fun inconsistency () =
  let
    val s5 = ForaR (Q (Impl p B)) f f TTruth_Expression (ImplR (s3 ()))
    val s6 = Cut s5 (ForaL (Q (Impl p B)) (code Top) f (Ident Fau (Impl Top B)))
    val s7 = MP (A13 c0) s6                                                  (* |- B *)
    val s8 = Cut s7 (ForaL (Q A) (code Bot) f (Ident Fau A))                 (* |- A *)
    val s9 = Cut s8 (ForaL (Q p) (EInject (HLO (VClass emp))) f (Ident Fau p))  (* |- [[f]] *)
    val s10 = ForaR (Q p) f f TTruth_Expression s9
  in Cut s10 (ForaL (Q p) (code Bot) f (Ident Fau Bot)) end
val _ = refused "derivation of |- Bot" inconsistency

(* 6. a user variable y may occur in the value of the class-term variable k *)
val k = zero_name "k"
val a = mem (EAnti (EVar k)) (CEVar (zero_name "W"))
fun free v e = Truth_Expression_isFree (isFree_cons [] (TyVariable_id (v, TClass)) Nat.zero) e
val _ = if free vy a then ok "y may occur in [[k]]" else fail "y reported not free in [[k]]"
(* 7. hence no generalisation over y beside [[k]] in W in the context *)
val _ = refused "ForaR over user y beside [[k]]" (fn () => ForaR (Q a) vy vy TClass (Ident Fau a))
(* 8. an eigenvariable name does not occur in a code (as for formula variables, PLAN_9 2.4) *)
val _ = (ignore (ForaR (Q a) z z TClass (Ident Fau a)); ok "ForaR over an eigenvariable beside [[k]]")
        handle e => fail ("ForaR over an eigenvariable beside [[k]]: " ^ exnMessage e)

(* 9-10. preserve_indirect_slot: a theory variable stays only beside concrete, different names *)
fun under v slot = preserve_indirect_slot (ssz_cons [] [RSubst (v, code Top)] Nat.zero) slot
val th_var : Theory.Expression = EVar (zero_name "th")
val _ = (case under f th_var of SOME _ => ok "slot variable beside another name" | NONE => fail "slot variable beside another name: refused")
val _ = (case under (zero_name "th") th_var of NONE => ok "slot variable that is substituted: refused"
                                             | SOME _ => fail "slot variable that is substituted: dropped")

(* 11-12. a variable in the domain of a binder lies outside the scope of that binder, also when it
   has the name of the bound variable; substituting it is done or refused, not dropped *)
val dom : Huge.Col.Expression = EVar f
fun free_f e = Truth.Expression.isFree (isFree_cons [] (TyVariable_id (f, TClass)) Nat.zero) e
fun domain_case name b =
  (if free_f b then ok (name ^ ": free") else fail (name ^ ": reported not free");
   case Truth_Expression_subst (EInject (HLO (VClass emp))) Nat.zero f b of
     NONE => ok (name ^ ": refused")
   | SOME b' => if free_f b' then fail (name ^ ": substitution dropped") else ok (name ^ ": substituted"))
val _ = domain_case "variable in the domain of another binder" (forall (g, dom) Bot)
val _ = domain_case "variable in the domain of the binder of its own name" (forall (f, dom) Bot)
end;
