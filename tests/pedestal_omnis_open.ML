(* tests/pedestal_omnis_open.ML -- PLAN_9 step 9 (#8239): Omnis and Credo on open statements.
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
val vx = zero_name "x"
val vA = zero_name "A"
val vv = zero_name "v"
val vphi = zero_name "phi"
val Wv : Theory.Expression = EVar vW
val ap : Truth.Expression = EAnti (EVar vphi)
val inx = EInject (HP (TpIn (CEVar vx, CEVar vx)))
fun stmt th ctx u = EInject (HA (ApStmt (th, Ctx_EQuote (XCtx (List.map Fm_EQuote ctx)), Fm_EQuote u)))
fun holds th u = EInject (HP (TpHolds (stmt th [] u)))
fun all v ty f = Fora (TyVariable_id (v, ty)) f
(* the guard on a statement alone, without a derivation of it *)
fun codes s = PedestalDefinitions.free_codes_stmt s
fun admits name n s =
  (if List.length (codes s) = n then ok name else fail (name ^ ": wrong number of code variables"))
  handle e => fail (name ^ ": " ^ exnMessage e)
fun refuses part name s = refusedWith part name (fn () => codes s)

(* ---- 1. Omnis ---- *)
val _ = accepted "Omnis on a closed statement" (fn () => Omnis (ImplR (Ident Fau Top)))
val _ = accepted "Omnis on a free object variable" (fn () => Omnis (ImplR (Ident Fau inx)))
val _ = accepted "Omnis on a free formula variable" (fn () => Omnis (ImplR (Ident Fau ap)))
val _ = accepted "Omnis on a theory variable" (fn () => Omnis (ImplR (Ident Wv Top)))
val _ = accepted "forall W. Holds (W, |- T -> T)"
          (fn () => ForaR (Fm_EQuote (holds Wv (Impl Top Top))) vW vW TTheory (Omnis (ImplR (Ident Wv Top))))
val _ = accepted "forall phi. Holds (F, [phi] |- phi)"
          (fn () => ForaR (Fm_EQuote (EInject (HP (TpHolds (stmt Fau [ap] ap))))) vphi vphi TTruth_Expression
                      (Omnis (Ident Fau ap)))
val slotted = EInject (HP (TpHolds (stmt Fau [ap] ap)))
fun gives name va f g =
  (case Truth_Expression_subst va Nat.zero vphi f of
     SOME r => if Truth.Expression.eq r g then ok name else fail (name ^ ": wrong result")
   | NONE => fail (name ^ ": refused"))
  handle e => fail (name ^ ": " ^ exnMessage e)
fun none name va f =
  (case Truth_Expression_subst va Nat.zero vphi f of
     NONE => ok (name ^ ": refused") | SOME _ => fail (name ^ ": accepted"))
  handle e => fail (name ^ ": " ^ exnMessage e)
fun code c = EInject (HLO (VTruth_Expression c))
val _ = gives "phi := <x in x> in the slots of Holds" (code (Fm_EQuote inx)) slotted
          (EInject (HP (TpHolds (stmt Fau [inx] inx))))
val _ = gives "a code in Holds below a binder of x" (code (Fm_EQuote inx)) (all vx TClass slotted)
          (all vx TClass (EInject (HP (TpHolds (stmt Fau [inx] inx)))))
val _ = none "phi := psi below a binder of psi" (code (EVar (zero_name "psi")))
          (all (zero_name "psi") TTruth_Expression slotted)
val _ = none "phi := psi below a binder of psi at Class" (code (EVar (zero_name "psi")))
          (all (zero_name "psi") TClass slotted)
val _ = none "phi := a code with Holds" (code (Fm_EQuote (holds Tau Top))) slotted
val _ = none "a class term for phi in Holds" (EInject (HLO (VClass (CEVar vx)))) slotted
(* a limit of the substitution, not of Omnis: it does not enter a compound quotation *)
val _ = refusedWith "bounded by a quantifier" "forall phi. Holds (F, |- phi -> phi)"
          (fn () => ForaR (Fm_EQuote (holds Fau (Impl ap ap))) vphi vphi TTruth_Expression (Omnis (ImplR (Ident Fau ap))))
val open_name : Truth.Expression = EInject (HP (TpIn (CEVar vx, EInject (HC (CpKappa
      (Fm_TyBound_id (TyBound_id (TyVariable_id (IVariable_t (EVar vv), TClass), Top))))))))
val _ = refusedWith "sort Variable" "Omnis on a free variable of sort Variable"
          (fn () => Omnis (ImplR (Ident Fau open_name)))
val open_type = all vx (EVar vA) Top
val _ = refusedWith "sort Type" "Omnis on a free variable of sort Type"
          (fn () => Omnis (ImplR (Ident Fau open_type)))

(* ---- 2. Credo ---- *)
fun credo s = Credo (Ident Fau s)
val _ = accepted "Credo after Omnis, theory F, open" (fn () => Credo (Omnis (ImplR (Ident Fau ap))))
val _ = accepted "Credo after Omnis, theory T, closed"
          (fn () => Credo (Omnis (ImplR (Ident Tau inx))))
val _ = refusedWith "free code variables" "Credo, theory T, free formula variable"
          (fn () => Credo (Omnis (ImplR (Ident Tau ap))))
val _ = refusedWith "free code variables" "Credo, theory variable"
          (fn () => Credo (Omnis (ImplR (Ident Wv Top))))
val _ = refusedWith "uses Credo" "InT after Credo" (fn () => InT (Credo (Omnis (ImplR (Ident Fau Top)))))

(* ---- 3. the derivation checker applies the same conditions ---- *)
fun pOmnis p = Prf_id (POmnis_prf p)
fun pCredo p = Prf_id (PCredo_prf p)
fun pIdImpl a = Prf_id (PImplR_prf (Prf_id (PIdent_prf a)))
fun rechecks name p = accepted name (fn () => derive p)
val _ = rechecks "checker: Credo, theory T, closed" (pCredo (pOmnis (pIdImpl (Tau, inx))))
val _ = refusedWith "free code variables" "checker: Credo, theory T, free formula variable"
          (fn () => derive (pCredo (pOmnis (pIdImpl (Tau, ap)))))
val _ = refusedWith "sort Variable" "checker: Omnis, free variable of sort Variable"
          (fn () => derive (pOmnis (pIdImpl (Fau, open_name))))

(* ---- 4. the traversal ---- *)
val _ = admits "no code variable" 0 (stmt Fau [inx] inx)
val _ = admits "phi and W" 2 (stmt Wv [ap] ap)
val _ = admits "a bound formula variable is not free" 0 (stmt Tau [] (all vphi TTruth_Expression ap))
val _ = admits "a bound theory variable is not free" 0 (stmt Tau [] (all vW TTheory (holds Wv Top)))
val _ = admits "a code variable inside Holds" 1 (stmt Tau [] (holds Fau ap))
val _ = admits "a bound variable of sort Type" 0 (stmt Tau [] (all vA TType open_type))
val _ = admits "a bound variable of sort Variable" 0 (stmt Tau [] (all vv TVariable open_name))
val _ = refuses "two sorts" "phi as a formula variable and as an object"
          (stmt Tau [ap] (EInject (HP (TpIn (CEVar vphi, CEVar vx)))))
val _ = refuses "two sorts" "one name in a theory place and as a formula variable"
          (stmt (EVar vphi) [] ap)
val _ = refuses "another sort" "a formula variable bound at Class" (stmt Tau [] (all vphi TClass ap))
val _ = refuses "syntax variable" "a theory variable as an object"
          (stmt Tau [] (all vx TTheory inx))
val _ = refuses "not checked" "eval" (stmt Tau [] (EEval (EVar vphi)))
val _ = refuses "not checked" "eval of a class term"
          (stmt Tau [] (EInject (HP (TpIn (CEVar vx, EEval (EVar vphi))))))
val _ = refuses "computed theory" "a computed theory" (stmt (EAnti (EVar vW)) [] Top)
val _ = refuses "computed context" "a computed context"
          (EInject (HA (ApStmt (Tau, EAnti (EVar vphi), Fm_EQuote Top))))

(* ---- 5. facts used in lemma "Instances of a plain derivation" ---- *)
val av : Class.Expression = EAnti (EVar vv)
val vz = zero_name "z"
fun captured z = Exis (TyVariable_id (z, TClass)) (EInject (HP (TpIn (CEVar z, CEVar vx))))
fun at_code z = ForaL (Fm_EQuote (captured z)) (EInject (HLO (VClass av))) vx
                  (Ident Fau (Exis (TyVariable_id (z, TClass)) (EInject (HP (TpIn (CEVar z, av))))))
val _ = accepted "a class code beside a reserved name" (fn () => at_code (zero_name (s_eigen_prefix ^ "z")))
val _ = refusedWith "bounded by a quantifier" "a class code is not captured by a user name" (fn () => at_code vz)
end;
