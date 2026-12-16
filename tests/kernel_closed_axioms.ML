(* tests/kernel_closed_axioms.ML -- PLAN_9 steps 6 and 7 (#8239): the propositional axioms are closed
   statements over Fm, the class axioms over Class; their instances come from ForaL (08_tactics.ML).  Run from program/ after
   shared/libs/node_memo.ML and the kernel files 00-08.  Expected: only lines @@ok. *)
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
          (fn () => A12 c0 (EInject (HP (TpHolds (EInject (HA (ApStmt (Fau, c0, Fm_EQuote Top))))))))

(* ---- the axioms whose only parameters are classes ---- *)
val (vX, vY, vZ, vW, vA, vB, vz) = (GlobVar.vX, GlobVar.vY, GlobVar.vZ, GlobVar.vW, GlobVar.vA, GlobVar.vB, GlobVar.vz)
fun lv v = v
fun all vs f = List.foldr (fn (v, g) => Fora (TyVariable_id (v, TClass)) g) f vs
fun left x y z = Impl (Eq (EVar x) (EVar y)) (all [z] (Iff (In (EVar z) (EVar x)) (In (EVar z) (EVar y))))
fun right x y w = Impl (Eq (EVar x) (EVar y)) (all [w] (Iff (In (EVar x) (EVar w)) (In (EVar y) (EVar w))))
fun small x = EInject (HPLess (CCard (EVar x), CCard Sets))
val _ = check "axm_equal_elements" (fn () => Thm.EqElemAx_closed)
          (all [vX, vY, vW] (Impl (Eq (EVar vX) (EVar vY)) (Impl (In (EVar vX) (EVar vW)) (In (EVar vY) (EVar vW)))))
val _ = check "axm_size_limitation_elim" (fn () => Thm.SizeLimElimAx_closed) (all [vX] (Impl (In (EVar vX) Sets) (small vX)))
val _ = check "axm_size_limitation_intro" (fn () => Thm.SizeLimIntroAx_closed) (all [vX] (Impl (small vX) (In (EVar vX) Sets)))
val _ = check "thm_left_in_sound" (fn () => LeftInSound_closed) (all [vX, vY] (left vX vY vz))
val _ = check "thm_right_in_sound" (fn () => RightInSound_closed) (all [vX, vY] (right vX vY vW))
val _ = check "LeftInSound, other names" (fn () => LeftInSound (lv vA) (lv vB) (lv vW)) (all [vA, vB] (left vA vB vW))
val _ = check "LeftInSound, names exchanged" (fn () => LeftInSound (lv vY) (lv vz) (lv vX)) (all [vY, vz] (left vY vz vX))
val _ = check "RightInSound, names exchanged" (fn () => RightInSound (lv vW) (lv vX) (lv vY)) (all [vW, vX] (right vW vX vY))
val _ = check "HeredityAx, names exchanged" (fn () => HeredityAx (lv vB) (lv vA))
          (all [vB, vA] (Impl (And (Sub (EVar vB) (EVar vA)) (Set (EVar vA))) (Set (EVar vB))))
val _ = check "PairSetAx, names exchanged" (fn () => PairSetAx (lv vB) (lv vA))
          (all [vB, vA] (Impl (And (Set (EVar vB)) (Set (EVar vA))) (Set (EInject (CHUPair (EVar vB, EVar vA))))))
val _ = check "SizeLimIff" (fn () => SizeLimIff (lv vY))
          (all [vY] (Iff (In (EVar vY) Sets) (EInject (HPLess (CCard (EVar vY), CCard Sets)))))
val _ = check "PowSetAx at a compound class" (fn () => PowSetAx (Power (EVar vX)))
          (Impl (Set (Power (EVar vX))) (Set (Power (Power (EVar vX)))))
val _ = check "EpsIndAx at V" (fn () => EpsIndAx Sets) (Impl (Sub (Power Sets) Sets) (Sub Sets Sets))
fun raises name th = (ignore (th ()); fail (name ^ ": accepted")) handle _ => ok (name ^ ": refused")
val _ = raises "LeftInSound with a repeated name" (fn () => LeftInSound (lv vX) (lv vY) (lv vX))
val _ = raises "HeredityAx with a repeated name" (fn () => HeredityAx (lv vX) (lv vX))
(* X := z would be captured by "forall z"; X := A is the control *)
fun outer_at v =
  case Thm.Stmt_Expression LeftInSound_closed of
    EInject (HA (ApStmt (_, _, EInject (HQuote (EInject (HP (TpFora (Fm_TyBound_id (TyBound_id (TyVariable_id (x, _), B)))))))))) =>
      Truth_Expression_subst (EInject (HLO (VClass (EVar v)))) Nat.zero x B
  | _ => NONE
val _ = if outer_at vz = NONE then ok "capture of z in thm_left_in_sound" else fail "capture of z accepted"
val _ = if outer_at vA <> NONE then ok "A for X in thm_left_in_sound" else fail "A for X refused"

(* ---- the axioms with a formula below a class binder: forall (phi : Fm). B ---- *)
val (vx, vy, vphi) = (GlobVar.vx, GlobVar.vy, GlobVar.vphi)
val p : Truth.Expression = EAnti (EVar vphi)
fun ex v f = Exis (TyVariable_id (v, TClass)) f
fun fm f = Fora (TyVariable_id (vphi, TTruth_Expression)) f
fun compr v f = Iff (In (EVar v) (CKappa (ClassBound v f))) (And (Set (EVar v)) f)
fun choice v f = Impl (ex v (And (Set (EVar v)) f)) (In (CEps (ClassBound v f)) (CKappa (ClassBound v f)))
fun class_choice v f = Impl (ex v f) (ESubst (f, EInject (HLO (VClass (CEpsClass (ClassBound v f)))), v))
val _ = check "axm_comprehension_elim" (fn () => Thm.ComprElimAx_closed vx)
          (fm (all [vx] (Impl (In (EVar vx) (CKappa (ClassBound vx p))) p)))
val _ = check "axm_comprehension_intro" (fn () => Thm.ComprIntroAx_closed vx)
          (fm (all [vx] (Impl (Set (EVar vx)) (Impl p (In (EVar vx) (CKappa (ClassBound vx p)))))))
val _ = check "thm_class_comprehension" (fn () => ComprIff_closed vx) (fm (all [vx] (compr vx p)))
val _ = check "thm_class_comprehension, name y" (fn () => ComprIff_closed vy) (fm (all [vy] (compr vy p)))
val _ = check "axm_global_choice" (fn () => Thm.EpsChoiceAx_closed vx) (fm (choice vx p))
val _ = check "axm_class_epsilon" (fn () => Thm.EpsClassAx_closed vx) (fm (class_choice vx p))
(* bodies: the bound variable is captured on purpose; another free variable; a binder of the same name *)
val bodies = [("x in x", xin), ("x in Y", In (EVar vx) (EVar vY)), ("exists x. x in Y", ex vx (In (EVar vx) (EVar vY))),
              ("forall y. y in x", all [vy] (In (EVar vy) (EVar vx)))]
val _ = List.app (fn (n, f) =>
  (check ("ComprIff at " ^ n) (fn () => ComprIff (ClassBound vx f)) (compr vx f);
   check ("EpsChoiceAx at " ^ n) (fn () => EpsChoiceAx (ClassBound vx f)) (choice vx f);
   check ("EpsClassAx at " ^ n) (fn () => EpsClassAx (ClassBound vx f)) (class_choice vx f))) bodies
(* a body of Fm_0+ *)
val _ = check "EpsChoiceAx at [[alpha]] and x in x" (fn () => EpsChoiceAx (ClassBound vx (And a xin))) (choice vx (And a xin))
(* a body outside Fm_0+ is refused: by the tactic, and by the kernel on a ForaL step *)
val holds = EInject (HP (TpHolds (EInject (HA (ApStmt (Fau, c0, Fm_EQuote Top))))))
fun name_of (IVariable_t ne) : Variable.Expression = EInject (IVariable_Expre (HQuote ne))
val top_quote = EInject (HLT (VTruth (Fm_EQuote Top)))
val reflective =
  [("Holds", holds), ("eval", EEval (EVar vx)), ("IFV", EInject (HP (TpIFV (name_of vx, top_quote)))),
   ("FFI", EInject (HP (TpFFI (top_quote, EInject (HLT (VClass (EInject (HQuote (EVar vY))))), name_of vx)))),
   ("a bound code variable", Fora (TyVariable_id (GlobVar.valpha, TTruth_Expression)) a)]
fun kernel_refuses name ax f =
  case Thm.Stmt_Expression ax of
    EInject (HA (ApStmt (_, _, EInject (HQuote (EInject (HP (TpFora (Fm_TyBound_id (TyBound_id (TyVariable_id (v, _), B)))))))))) =>
      let val code = EInject (HLO (VTruth_Expression (Fm_EQuote f)))
          fun raw () = Thm.ForaL (Fm_EQuote B) code v (Thm.Ident Fau (valOf (Truth_Expression_subst code Nat.zero v B)))
      in (ignore (raw ()); fail (name ^ ": accepted by ForaL"))
         handle e => if String.isSubstring "restriction R" (exnMessage e) then ok (name ^ ": refused by ForaL")
                     else fail (name ^ ": other error " ^ exnMessage e)
      end
  | _ => fail (name ^ ": shape")
val _ = List.app (fn (n, f) =>
  (raises ("ComprIff at " ^ n) (fn () => ComprIff (ClassBound vx f)); kernel_refuses ("ComprElimAx at " ^ n) (Thm.ComprElimAx_closed vx) f;
   kernel_refuses ("ComprIntroAx at " ^ n) (Thm.ComprIntroAx_closed vx) f;
   raises ("EpsChoiceAx at " ^ n) (fn () => EpsChoiceAx (ClassBound vx f)); kernel_refuses ("EpsChoiceAx at " ^ n) (Thm.EpsChoiceAx_closed vx) f;
   raises ("EpsClassAx at " ^ n) (fn () => EpsClassAx (ClassBound vx f)); kernel_refuses ("EpsClassAx at " ^ n) (Thm.EpsClassAx_closed vx) f)) reflective
(* the bound name must differ from the formula variable: {phi | [[phi]]} would capture it *)
val _ = raises "ComprIff_closed at the name phi" (fn () => ComprIff_closed vphi)
val _ = raises "EpsChoiceAx_closed at the name phi" (fn () => Thm.EpsChoiceAx_closed vphi)
val _ = raises "EpsClassAx_closed at the name phi" (fn () => Thm.EpsClassAx_closed vphi)
val _ = List.app (fn (n, p) => raises ("checking a proof term " ^ n ^ " at the name phi") (fn () => Thm.check (p vphi)))
          [("ComprElimAx", ComprElimAx_prf), ("ComprIntroAx", ComprIntroAx_prf)]

(* ---- ZetaAx: forall (phi : Fm) (t : Class), (let x = t in [[phi]]) <-> exists x, ((x = t) /\ [[phi]]) ---- *)
val (vt, empty) = (GlobVar.vt, EInject (HC (CpSymbol ("EmptySet", false, []))))
fun zeta f t x = Iff (ELet (f, EInject (HLO (VClass t)), x)) (ex x (And (Eq (EVar x) t) f))
val _ = check "axm_zeta" (fn () => Thm.ZetaAx_closed vx vt) (fm (all [vt] (zeta p (EVar vt) vx)))
val _ = check "axm_zeta, names y and x" (fn () => Thm.ZetaAx_closed vy vx) (fm (all [vx] (zeta p (EVar vx) vy)))
val _ = check "ZetaAx at x in Y, t = Y" (fn () => ZetaAx (In (EVar vx) (EVar vY)) (EVar vY) vx) (zeta (In (EVar vx) (EVar vY)) (EVar vY) vx)
val _ = check "ZetaAx, t free in the body" (fn () => ZetaAx (In (EVar vx) (EVar vt)) (EVar vY) vx) (zeta (In (EVar vx) (EVar vt)) (EVar vY) vx)
val _ = check "ZetaAx, the value is the variable t" (fn () => ZetaAx (In (EVar vx) (EVar vt)) (EVar vt) vx) (zeta (In (EVar vx) (EVar vt)) (EVar vt) vx)
val _ = raises "ZetaAx: x free in its value" (fn () => ZetaAx xin (EVar vx) vx)
val _ = List.app (fn (n, f) =>
  (raises ("ZetaAx at " ^ n) (fn () => ZetaAx f (EVar vY) vx); kernel_refuses ("ZetaAx at " ^ n) (Thm.ZetaAx_closed vx vt) f)) reflective
val _ = raises "ZetaAx_closed, x = t" (fn () => Thm.ZetaAx_closed vx vx)
val _ = raises "ZetaAx_closed, x = phi" (fn () => Thm.ZetaAx_closed vphi vt)
val _ = raises "ZetaAx_closed, t = phi" (fn () => Thm.ZetaAx_closed vx vphi)

(* ---- class instances of Class_0+ in an object-level body (#8239) ---- *)
fun epsOf v = EInject (HC (CpEps (Fm_TyBound_id (TyBound_id (TyVariable_id (vx, TClass), EAnti (EVar v))))))
fun lo t = EInject (HLO (VClass t))
fun at B t = Thm.ForaL (Fm_EQuote B) (lo t) vz (Thm.Ident Fau (In t (EVar vY)))
fun refusedWith part name th =
  (ignore (th ()); fail (name ^ ": accepted"))
  handle e => if String.isSubstring part (exnMessage e) then ok (name ^ ": refused")
              else fail (name ^ ": other error " ^ exnMessage e)
val _ = (ignore (at (In (EVar vz) (EVar vY)) (epsOf vphi)); ok "eps x. [[phi]] in an object-level body")
        handle e => fail ("eps x. [[phi]] in an object-level body: " ^ exnMessage e)
val _ = refusedWith "reflective class term" "a code variable with a reserved name"
          (fn () => at (In (EVar vz) (EVar vY)) (epsOf (eigen_name "1")))
val _ = refusedWith "reflective class term" "a class term that evaluates a code"
          (fn () => at (In (EVar vz) (EVar vY)) (EEval (EVar vx)))
val _ = refusedWith "bounded by a quantifier" "eps x. [[phi]] under a binder of an object variable"
          (fn () => at (all [vW] (In (EVar vz) (EVar vW))) (epsOf vphi))
val _ = refusedWith "bounded by a quantifier" "eps x. [[phi]] under a binder named phi"
          (fn () => at (all [vphi] (In (EVar vz) (EVar vphi))) (epsOf vphi))

(* ---- the identity instance [x/x] in a formula with a code (#8239): [[phi]][x/x] is [[phi]] ---- *)
val _ = refusedWith "bounded by a quantifier" "ForaL phi := phi at [[phi]], phi as a class variable"
          (fn () => Thm.ForaL (Fm_EQuote p) (lo (EVar vphi)) vphi (Thm.Ident Fau p))
val _ = check "ForaL x := x at [[phi]]" (fn () => Thm.ImplR (Thm.ForaL (Fm_EQuote p) (lo (EVar vx)) vx (Thm.Ident Fau p)))
          (Impl (all [vx] p) p)
val _ = check "ExisR x := x at [[phi]]" (fn () => Thm.ImplR (Thm.ExisR (Fm_EQuote p) (lo (EVar vx)) vx (Thm.Ident Fau p)))
          (Impl p (ex vx p))
val _ = refusedWith "bounded by a quantifier" "ForaL x := y at [[phi]]"
          (fn () => Thm.ForaL (Fm_EQuote p) (lo (EVar vY)) vx (Thm.Ident Fau p))
val _ = refusedWith "free variable chosen" "ForaR with an eigenvariable that a hypothesis [[phi]] may contain"
          (fn () => Thm.ForaR (Fm_EQuote p) vx vx TClass (Thm.Ident Fau p))
val _ = refusedWith "free variable chosen" "ExisL with an eigenvariable that the conclusion [[phi]] may contain"
          (fn () => Thm.ExisL (Fm_EQuote p) vx vx TClass (Thm.Ident Fau p))
fun weak g th = Thm.Weak (Ctx_EQuote (XCtx (List.map Fm_EQuote g))) th
val refl = Eq (EVar vx) (EVar vx)
val _ = refusedWith "free variable chosen" "ForaR x with the side formula [[phi]]"
          (fn () => Thm.ForaR (Fm_EQuote Top) vx vx TClass (weak [p] (A13 c0)))
val _ = refusedWith "free variable chosen" "ExisL x with the side formula [[phi]]"
          (fn () => Thm.ExisL (Fm_EQuote refl) vx vx TClass (weak [refl, p] (A13 c0)))
val _ = (ignore (Thm.ForaR (Fm_EQuote Top) (eigen_name "1") vx TClass (weak [p] (A13 c0))); ok "ForaR with a reserved name and the side formula [[phi]]")
        handle e => fail ("ForaR with a reserved name and the side formula [[phi]]: " ^ exnMessage e)
val _ = check "ComprIff at [[phi]]" (fn () => ComprIff (ClassBound vx p)) (compr vx p)
val _ = check "ZetaAx at [[phi]], t = eps x. [[phi]]" (fn () => ZetaAx p (epsOf vphi) vx) (zeta p (epsOf vphi) vx)

(* ---- EncAx (PLAN 10 step 1, #8262): one closed axiom of F per former; replay; not in T ---- *)
val _ = List.app (fn former =>
  let val th = Thm.EncAx former
      val name = "axm_enc_" ^ former
  in
    (case Thm.Stmt_Expression th of
       EInject (HA (ApStmt (th0, ctx, _))) =>
         if th0 = Fau andalso ctx = c0 andalso Thm.derive (Thm.prf th) = Thm.Stmt_Expression th
         then ok name else fail (name ^ ": not a closed statement of F, or the replay differs")
     | _ => fail (name ^ ": not a statement"));
    raises (name ^ " moved into T by InT") (fn () => Thm.InT th)
  end handle e => fail ("axm_enc_" ^ former ^ ": " ^ exnMessage e)) enc_formers
val _ = raises "EncAx at an unknown former" (fn () => Thm.EncAx "exists")
end;
