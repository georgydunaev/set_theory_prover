(* tests/kernel_closed_axioms.ML -- PLAN_9 steps 6 and 7 (#8239): the propositional axioms are closed
   statements over Fm, the class axioms over Class; their instances come from ForaL (08_tactics.ML).  Run from program/ after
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

(* ---- the axioms whose only parameters are classes ---- *)
val (vX, vY, vZ, vW, vA, vB, vz) = (GlobVar.vX, GlobVar.vY, GlobVar.vZ, GlobVar.vW, GlobVar.vA, GlobVar.vB, GlobVar.vz)
fun lv v = LVariable_id v
fun all vs f = List.foldr (fn (v, g) => Fora (TyVariable_id (v, TClass)) g) f vs
fun left x y z = Impl (Eq (EVar x) (EVar y)) (all [z] (Iff (In (EVar z) (EVar x)) (In (EVar z) (EVar y))))
fun right x y w = Impl (Eq (EVar x) (EVar y)) (all [w] (Iff (In (EVar x) (EVar w)) (In (EVar y) (EVar w))))
val _ = check "axm_left_in_sound" (fn () => Thm.LeftInSoundAx_closed) (all [vX, vY] (left vX vY vz))
val _ = check "axm_right_in_sound" (fn () => Thm.RightInSoundAx_closed) (all [vX, vY] (right vX vY vW))
val _ = check "LeftInSoundAx, other names" (fn () => LeftInSoundAx (lv vA) (lv vB) (lv vW)) (all [vA, vB] (left vA vB vW))
val _ = check "LeftInSoundAx, names exchanged" (fn () => LeftInSoundAx (lv vY) (lv vz) (lv vX)) (all [vY, vz] (left vY vz vX))
val _ = check "RightInSoundAx, names exchanged" (fn () => RightInSoundAx (lv vW) (lv vX) (lv vY)) (all [vW, vX] (right vW vX vY))
val _ = check "HeredityAx, names exchanged" (fn () => HeredityAx (lv vB) (lv vA))
          (all [vB, vA] (Impl (And (Sub (EVar vB) (EVar vA)) (Set (EVar vA))) (Set (EVar vB))))
val _ = check "PairSetAx, names exchanged" (fn () => PairSetAx (lv vB) (lv vA))
          (all [vB, vA] (Impl (And (Set (EVar vB)) (Set (EVar vA))) (Set (EInject (CHUPair (EVar vB, EVar vA))))))
val _ = check "SizeLimAx" (fn () => SizeLimAx (lv vY))
          (all [vY] (Iff (In (EVar vY) Sets) (EInject (HPLess (CCard (EVar vY), CCard Sets)))))
val _ = check "PowSetAx at a compound class" (fn () => PowSetAx (Power (EVar vX)))
          (Impl (Set (Power (EVar vX))) (Set (Power (Power (EVar vX)))))
val _ = check "EpsIndAx at V" (fn () => EpsIndAx Sets) (Impl (Sub (Power Sets) Sets) (Sub Sets Sets))
fun raises name th = (ignore (th ()); fail (name ^ ": accepted")) handle _ => ok (name ^ ": refused")
val _ = raises "LeftInSoundAx with a repeated name" (fn () => LeftInSoundAx (lv vX) (lv vY) (lv vX))
val _ = raises "HeredityAx with a repeated name" (fn () => HeredityAx (lv vX) (lv vX))
(* X := z would be captured by "forall z"; X := A is the control *)
fun outer_at v =
  case Thm.Stmt_Expression Thm.LeftInSoundAx_closed of
    EInject (HA (ApStmt (_, _, EInject (HQuote (EInject (HP (TpFora (Fm_TyBound_id (TyBound_id (TyVariable_id (x, _), B)))))))))) =>
      Truth_Expression_subst (EInject (HLO (VClass (EVar v)))) Nat.zero x B
  | _ => NONE
val _ = if outer_at vz = NONE then ok "capture of z in axm_left_in_sound" else fail "capture of z accepted"
val _ = if outer_at vA <> NONE then ok "A for X in axm_left_in_sound" else fail "A for X refused"
end;
