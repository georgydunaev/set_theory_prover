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

(* ---- EncAx (PLAN 10 step 1, #8262): one closed axiom of F per former; replay; not in T; no rule rewrites, renames
   or substitutes inside the argument of Enc (mktd1_model.tex, "The coding function") ---- *)
fun encoded (former, name, vars) =
  let val label = "axm_enc_" ^ former ^ " " ^ name
      val th = Thm.EncAx former name vars
      val st = Thm.Stmt_Expression th
  in
    (case st of
       EInject (HA (ApStmt (th0, ctx, EInject (HQuote f)))) =>
         if th0 = Fau andalso ctx = c0 andalso Thm.derive (Thm.prf th) = st andalso Thm.syntacticVerifyPass (Thm.prf th)
            andalso (KernelDefinitions.lr_fm f; true)
         then ok label else fail (label ^ ": not a closed statement of F, or the replay differs")
     | _ => fail (label ^ ": not a statement"));
    raises (label ^ " moved into T by InT") (fn () => Thm.InT th);
    raises (label ^ " in Holds by Omnis") (fn () => Thm.Omnis th)
  end handle e => fail ("axm_enc_" ^ former ^ ": " ^ exnMessage e)
val plain = List.map (fn f => (f, "", [])) ["bot", "top", "neg", "impl", "and", "or", "iff", "in", "class_conditional", "formula_conditional"]
val with_variable = List.map (fn f => (f, "", [vx]))
  ["variable", "formula_variable", "forall", "exists", "comprehension", "set_epsilon", "class_epsilon"]
val with_name = [("operator", "def_power_class", []), ("operator", "def_empty_set", []), ("predicate", "def_subclass", []),
                 ("class_binder", "def_description", [vx]), ("formula_binder", "def_exists_unique", [vx])]
val with_value = List.concat (List.map (fn f => [(f, "class", [vx]), (f, "formula", [vx])])
  ["class_substitution", "formula_substitution", "class_let", "formula_let"])
val instances = plain @ with_variable @ with_name @ with_value
val _ = List.app encoded instances
val _ = if List.all (fn f => List.exists (fn (g, _, _) => f = g) instances) enc_formers
        then ok "every former of enc_formers is tested" else fail "a former of enc_formers has no test"

(* the statements, written out *)
val eF = fn f => CEnc (EInject (HLO (VTruth_Expression (mk_quote f))))
val eC = fn t => CEnc (EInject (HLO (VClass_Expression (mk_quote t))))
fun num 0 = CEmptySet | num k = ord_succ_of (num (k - 1))
val pairK = COPairKuratowski
fun bits s = List.foldr (fn (b, r) => pairK (num b, r)) CEmptySet s
val (va, vb) = (GlobVar.valpha, GlobVar.vbeta)
fun over ty vs f = List.foldr (fn (v, g) => Fora (TyVariable_id (v, ty)) g) f vs
val code_x = pairK (num 8, bits [0,1,1,1,1,0,0,0])          (* "x" is the character 120 *)
val _ = check "Enc(<x>) written out" (fn () => Thm.EncAx "variable" "" [vx]) (Eq (eC (EVar vx)) code_x)
val _ = check "Enc(<forall x. alpha>) written out" (fn () => Thm.EncAx "forall" "" [vx])
          (over TTruth_Expression [va] (Eq (eF (all [vx] a)) (pairK (num 10, pairK (eC (EVar vx), eF a)))))
fun rhs (former, name, vars) =
  case Thm.Stmt_Expression (Thm.EncAx former name vars) of
    EInject (HA (ApStmt (_, _, EInject (HQuote f)))) =>
      let fun body (EInject (HP (TpFora (Fm_TyBound_id (TyBound_id (_, g)))))) = body g
            | body g = #2 (valOf (eqParts g))
      in body f end
  | _ => raise Fail "statement"

(* condition 4: distinct tags, names and arguments *)
fun tag_of i = case rhs i of EInject h => #1 (valOf (destCH2 "opairK" h)) | _ => raise Fail "code"
val tags = List.map (fn f => tag_of (valOf (List.find (fn (g, _, _) => f = g) instances))) enc_formers
val _ = if tags = List.tabulate (List.length enc_formers, num) then ok "the tags are 0, 1, 2, ..." else fail "the tags"
fun apart name i j = if rhs i <> rhs j then ok name else fail (name ^ ": the same code")
val _ = apart "x and y" ("variable", "", [vx]) ("variable", "", [vy])
val _ = apart "x as a class variable and as a formula variable" ("variable", "", [vx]) ("formula_variable", "", [vx])
val _ = apart "x and xx" ("variable", "", [vx]) ("variable", "", [vari "xx"])
val _ = apart "forall x and forall y" ("forall", "", [vx]) ("forall", "", [vy])
val _ = apart "two operators of one argument" ("operator", "def_power_class", []) ("operator", "def_unary_union", [])

(* malformed arguments, by the rule and by the replay of a proof term *)
val computed_name = IVariable_t (EVar vx)
val _ = List.app (fn (n, former, name, vars) =>
  (raises ("EncAx, " ^ n) (fn () => Thm.EncAx former name vars);
   raises ("proof term of EncAx, " ^ n) (fn () => Thm.check (EncAx_prf former name vars))))
  [("an unknown former", "exist", "", []), ("Holds", "holds", "", []), ("a missing variable", "forall", "", []),
   ("two variables", "forall", "", [vx, vy]), ("a variable too many", "neg", "", [vx]), ("a name too many", "neg", "x", []),
   ("a variable named like the letter alpha", "forall", "", [va]), ("a let variable named like beta", "formula_let", "class", [vb]),
   ("a computed variable name", "variable", "", [computed_name]), ("a computed bound name", "exists", "", [computed_name]),
   ("an unknown symbol", "operator", "def_no_such", []), ("a predicate as an operator", "operator", "def_subclass", []),
   ("an operator as a predicate", "predicate", "def_power_class", []), ("an unknown binder", "class_binder", "def_no_such", [vx]),
   ("a formula binder as a class binder", "class_binder", "def_exists_unique", [vx]),
   ("a class binder as a formula binder", "formula_binder", "def_description", [vx]),
   ("a value of another sort", "class_let", "theory", [vx])]

(* condition 1, renaming: the codes of forall x. T and forall y. T differ, and no step identifies the quotations *)
fun code_of v = eF (all [v] Top)
val hyp_x = Eq (code_of vx) (code_of vx)
val hyp_y = Eq (code_of vx) (code_of vy)
val _ = raises "MP up to a renaming inside a quotation"
          (fn () => Thm.MP (Thm.Ident Fau hyp_y) (Thm.Weak (Ctx_EQuote (XCtx [Fm_EQuote hyp_y])) (Thm.ImplR (Thm.Ident Fau hyp_x))))
val _ = raises "AndR with contexts that differ by a renaming inside a quotation"
          (fn () => Thm.AndR (Thm.Ident Fau hyp_x) (Thm.Weak (Ctx_EQuote (XCtx [Fm_EQuote hyp_y])) (A13 c0)))
val _ = raises "Cut up to a renaming inside a quotation" (fn () => Thm.Cut (Thm.Ident Fau hyp_x) (Thm.Ident Fau hyp_y))
(* Enc(<x>) = code generalised over x and instantiated at y would give Enc(<y>) the code of x *)
val enc_x = Eq (eC (EVar vx)) code_x
val _ = raises "ForaR over the name of a coded variable"
          (fn () => Thm.ForaR (Fm_EQuote enc_x) vx vx TClass (Thm.EncAx "variable" "" [vx]))
val _ = raises "ForaR with another eigenvariable"
          (fn () => Thm.ForaR (Fm_EQuote (Eq (eC (EVar vy)) code_x)) vx vy TClass (Thm.EncAx "variable" "" [vx]))
val _ = raises "ForaL at the name of a coded variable" (fn () => Thm.ForaL (Fm_EQuote enc_x) (lo (EVar vy)) vx (Thm.Ident Fau (Eq (eC (EVar vy)) code_x)))
val _ = raises "ForaL at the name of a coded variable, the quotation kept"
          (fn () => Thm.ForaL (Fm_EQuote enc_x) (lo (EVar vy)) vx (Thm.Ident Fau enc_x))
val _ = raises "ExisR at the name of a coded variable" (fn () => Thm.ExisR (Fm_EQuote enc_x) (lo (EVar vy)) vx (Thm.Ident Fau (Eq (eC (EVar vy)) code_x)))

(* condition 2, rewriting: x := {} in Enc(<x in x>), by substitution, comprehension, sigma, let and the conditional *)
val enc_xx = eF xin
val _ = raises "SigmaAx at a formula with Enc" (fn () => Thm.SigmaAx (Eq enc_xx enc_xx) empty vx)
val _ = raises "SigmaClassAx at Enc" (fn () => Thm.SigmaClassAx enc_xx empty vx)
val _ = raises "ZetaClassAx at Enc" (fn () => Thm.ZetaClassAx enc_xx empty vx vz)
val _ = raises "ZetaAx at a formula with Enc" (fn () => ZetaAx (Eq enc_xx enc_xx) (EVar vY) vx)
val _ = raises "comprehension at a formula with Enc" (fn () => ComprIff (ClassBound vx (Eq enc_xx enc_xx)))
val _ = raises "IfDef at Enc" (fn () => Thm.IfDef Top enc_xx empty vz)
val _ = raises "BinderDef at a formula with Enc" (fn () => Thm.BinderDef "def_description" vx (Eq enc_xx enc_xx) [vy])
val _ = raises "ForaL into Enc(<x in x>)"
          (fn () => Thm.ForaL (Fm_EQuote (In enc_xx (EVar vY))) (lo empty) vx (Thm.Ident Fau (In (eF (In empty empty)) (EVar vY))))
val _ = raises "a definition whose right side has Enc"
          (fn () => KernelDefinitions.new_class_definition
             {name = "def_test_enc", params = [], extra_bound = [],
              lhs = fn _ => EInject (HC (CpSymbol ("TestEnc", false, []))), rhs = fn _ => fn _ => eF Top})

(* condition 3, capture: the splice below the binder captures x, as cod reads the tree; the kernel refuses every
   instance of a letter inside Enc, so no ForaL instance disagrees *)
val spliced = Truth_Expression_subst (EInject (HLO (VTruth_Expression (Fm_EQuote xin)))) Nat.zero va (all [vx] a)
val _ = if spliced = SOME (all [vx] xin) then ok "the splice below forall x captures x" else fail "the splice below forall x"
fun body_at (former, name, vars) =
  case Thm.Stmt_Expression (Thm.EncAx former name vars) of
    EInject (HA (ApStmt (_, _, EInject (HQuote (EInject (HP (TpFora (Fm_TyBound_id (TyBound_id (_, g)))))))))) => g
  | _ => raise Fail "no letter"
val _ = List.app (fn (former, vars, f) =>
  let val B = body_at (former, "", vars)
      val code = EInject (HLO (VTruth_Expression (Fm_EQuote f)))
  in if Truth_Expression_subst code Nat.zero va B = NONE then ok (former ^ ": the instance is refused")
     else fail (former ^ ": substitution enters Enc; compare it with cod")
  end) [("neg", [], xin), ("forall", [vx], xin), ("exists", [vx], Top), ("comprehension", [vx], xin)]

(* the same steps without Enc, or without the renaming, are accepted: the attacks above are well formed *)
val _ = List.app (fn (name, th) => (ignore (th ()); ok ("accepted: " ^ name)) handle e => fail (name ^ ": " ^ exnMessage e))
  [("MP at the same quotation",
      fn () => Thm.MP (Thm.Ident Fau hyp_x) (Thm.Weak (Ctx_EQuote (XCtx [Fm_EQuote hyp_x])) (Thm.ImplR (Thm.Ident Fau hyp_x)))),
   ("AndR at the same quotation",
      fn () => Thm.AndR (Thm.Ident Fau hyp_x) (Thm.Weak (Ctx_EQuote (XCtx [Fm_EQuote hyp_x])) (A13 c0))),
   ("Cut at the same quotation", fn () => Thm.Cut (Thm.Ident Fau hyp_x) (Thm.Ident Fau hyp_x)),
   ("ForaL", fn () => Thm.ForaL (Fm_EQuote (Eq (EVar vx) code_x)) (lo (EVar vy)) vx (Thm.Ident Fau (Eq (EVar vy) code_x))),
   ("ExisR", fn () => Thm.ExisR (Fm_EQuote (Eq (EVar vx) code_x)) (lo (EVar vy)) vx (Thm.Ident Fau (Eq (EVar vy) code_x))),
   ("SigmaAx", fn () => Thm.SigmaAx xin empty vx),
   ("SigmaClassAx", fn () => Thm.SigmaClassAx (EVar vx) empty vx),
   ("ZetaClassAx", fn () => Thm.ZetaClassAx (EVar vx) empty vx vz),
   ("ZetaAx", fn () => ZetaAx xin (EVar vY) vx),
   ("comprehension", fn () => ComprIff (ClassBound vx xin)),
   ("IfDef", fn () => Thm.IfDef Top (EVar vY) empty vz),
   ("BinderDef", fn () => Thm.BinderDef "def_description" vx xin [vy])]
end;
