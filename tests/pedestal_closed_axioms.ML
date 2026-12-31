(* tests/pedestal_closed_axioms.ML -- PLAN_9 steps 6 and 7 (#8239): the propositional axioms are closed
   statements over Fm, the class axioms over Class; their instances come from ForaL (08_tactics.ML).  Run from program/ after
   shared/libs/node_memo.ML and the pedestal files 00-08.  Expected: only lines @@ok. *)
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
val _ = refused "A1 at a computed antiquotation" (fn () => A1 c0 (EAnti (EAnti (EVar vx))) Top)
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
(* a body outside Fm_0+ is refused: by the tactic, and by the pedestal on a ForaL step *)
val holds = EInject (HP (TpHolds (EInject (HA (ApStmt (Fau, c0, Fm_EQuote Top))))))
fun name_of (IVariable_t ne) : Variable.Expression = EInject (IVariable_Expre (HQuote ne))
val top_quote = EInject (HLT (VTruth (Fm_EQuote Top)))
val reflective =
  [("Holds", holds), ("a computed antiquotation", EAnti (EAnti (EVar vx))), ("IFV", EInject (HP (TpIFV (name_of vx, top_quote)))),
   ("FFI", EInject (HP (TpFFI (top_quote, EInject (HLT (VClass (EInject (HQuote (EVar vY))))), name_of vx)))),
   ("a bound code variable", Fora (TyVariable_id (GlobVar.valpha, TTruth_Expression)) a)]
fun pedestal_refuses name ax f =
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
  (raises ("ComprIff at " ^ n) (fn () => ComprIff (ClassBound vx f)); pedestal_refuses ("ComprElimAx at " ^ n) (Thm.ComprElimAx_closed vx) f;
   pedestal_refuses ("ComprIntroAx at " ^ n) (Thm.ComprIntroAx_closed vx) f;
   raises ("EpsChoiceAx at " ^ n) (fn () => EpsChoiceAx (ClassBound vx f)); pedestal_refuses ("EpsChoiceAx at " ^ n) (Thm.EpsChoiceAx_closed vx) f;
   raises ("EpsClassAx at " ^ n) (fn () => EpsClassAx (ClassBound vx f)); pedestal_refuses ("EpsClassAx at " ^ n) (Thm.EpsClassAx_closed vx) f)) reflective
(* the bound name must differ from the formula variable: {phi | [[phi]]} would capture it *)
val _ = raises "ComprIff_closed at the name phi" (fn () => ComprIff_closed vphi)
val _ = raises "EpsChoiceAx_closed at the name phi" (fn () => Thm.EpsChoiceAx_closed vphi)
val _ = raises "EpsClassAx_closed at the name phi" (fn () => Thm.EpsClassAx_closed vphi)
val _ = List.app (fn (n, p) => raises ("checking a proof term " ^ n ^ " at the name phi") (fn () => Thm.check (p vphi)))
          [("ComprElimAx", fn x => Axiom_prf "axm_comprehension_elim" [x]), ("ComprIntroAx", fn x => Axiom_prf "axm_comprehension_intro" [x])]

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
  (raises ("ZetaAx at " ^ n) (fn () => ZetaAx f (EVar vY) vx); pedestal_refuses ("ZetaAx at " ^ n) (Thm.ZetaAx_closed vx vt) f)) reflective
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
          (fn () => at (In (EVar vz) (EVar vY)) (EAnti (EAnti (EVar vx))))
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

(* ---- EncAx (PLAN 10 step 1, #8262): one closed axiom of F per former; replay; not in T; no rule rewrites or renames
   inside the argument of Enc, and a substitution enters it only at a code variable (mktd1_model.tex, "The coding function") ---- *)
fun encoded (former, name, vars) =
  let val label = "axm_enc_" ^ former ^ " " ^ name
      val th = Thm.EncAx former name vars
      val st = Thm.Stmt_Expression th
  in
    (case st of
       EInject (HA (ApStmt (th0, ctx, EInject (HQuote f)))) =>
         if th0 = Fau andalso ctx = c0 andalso Thm.derive (Thm.prf th) = st andalso Thm.syntacticVerifyPass (Thm.prf th)
            andalso (PedestalDefinitions.lr_fm f; true)
         then ok label else fail (label ^ ": not a closed statement of F, or the replay differs")
     | _ => fail (label ^ ": not a statement"));
    raises (label ^ " moved into T by InT") (fn () => Thm.InT th);
    raises (label ^ " in Holds by Omnis") (fn () => Thm.Omnis th)
  end handle e => fail ("axm_enc_" ^ former ^ ": " ^ exnMessage e)
val plain = List.map (fn f => (f, "", [])) ["bot", "top", "neg", "impl", "and_empty", "or_empty", "iff", "in", "class_conditional", "formula_conditional"]
val with_members = List.concat (List.map (fn f => List.map (fn n => (f, n, [])) ["1", "2", "3", "12"]) ["and", "or"])
val with_variable = List.map (fn f => (f, "", [vx]))
  ["variable", "formula_variable", "forall", "exists", "comprehension", "set_epsilon", "class_epsilon"]
val with_name = [("operator", "def_power_class", []), ("operator", "def_empty_set", []), ("predicate", "def_subclass", []),
                 ("class_binder", "def_description_binder", [vx]), ("formula_binder", "def_exists_unique_binder", [vx])]
val with_value = List.concat (List.map (fn f => [(f, "class", [vx]), (f, "formula", [vx])])
  ["class_substitution", "formula_substitution", "class_let", "formula_let"])
val instances = plain @ with_members @ with_variable @ with_name @ with_value
val _ = List.app encoded instances
val _ = if List.all (fn f => List.exists (fn (g, _, _) => f = g) instances) enc_formers
        then ok "every former of enc_formers is tested" else fail "a former of enc_formers has no test"

(* the statements, written out *)
val eF = fn f => CEnc (EInject (HLO (VTruth_Expression (mk_quote f))))
val eC = fn t => CEnc (EInject (HLO (VClass_Expression (mk_quote t))))
fun num k = EInject (HC (CpSymbol ("set" ^ Int.toString k, false, [])))
fun pairD (a, b) = EInject (CHOPair (a, b))
fun bitsF digits n = EInject (HC (CpSymbol ("Bits" ^ digits, false, [lo n])))
val (va, vb) = (GlobVar.valpha, GlobVar.vbeta)
fun over ty vs f = List.foldr (fn (v, g) => Fora (TyVariable_id (v, ty)) g) f vs
val code_x = pairD (num 8, bitsF "0111" (bitsF "1000" CEmptySet))          (* "x" is the character 120 *)
val _ = check "Enc(<x>) written out" (fn () => Thm.EncAx "variable" "" [vx]) (Eq (eC (EVar vx)) code_x)
val _ = check "Enc(<forall x. alpha>) written out" (fn () => Thm.EncAx "forall" "" [vx])
          (over TTruth_Expression [va] (Eq (eF (all [vx] a)) (pairD (num 10, pairD (eC (EVar vx), eF a)))))
fun rhs (former, name, vars) =
  case Thm.Stmt_Expression (Thm.EncAx former name vars) of
    EInject (HA (ApStmt (_, _, EInject (HQuote f)))) =>
      let fun body (EInject (HP (TpFora (Fm_TyBound_id (TyBound_id (_, g)))))) = body g
            | body g = #2 (valOf (eqParts g))
      in body f end
  | _ => raise Fail "statement"

(* condition 4: distinct tags, names and arguments *)
fun tag_of i = case rhs i of EInject h => #1 (valOf (destCHOPair h)) | _ => raise Fail "code"
val tags = List.map (fn f => tag_of (valOf (List.find (fn (g, _, _) => f = g) instances))) enc_formers
val _ = if tags = List.tabulate (List.length enc_formers, num) then ok "the tags are set0, set1, set2, ..." else fail "the tags"
(* a tag without a definition could be defined later as any class *)
fun numeral_value 0 = CEmptySet | numeral_value k = ord_succ_of (num (k - 1))
val _ = List.app (fn k =>
  check ("def_set" ^ Int.toString k) (fn () => Thm.PedestalDef (PedestalDefinitions.lookup_cert ("def_set" ^ Int.toString k)) [])
        (Eq (num k) (numeral_value k))) (List.tabulate (List.length enc_formers, fn k => k))
(* the bits in front of a list: one bit is a pair, two and four bits are composed of the functions for fewer bits *)
fun digits count k = String.concat (List.tabulate (count, fn i => Int.toString ((k div (List.nth ([1,2,4,8], count - 1 - i))) mod 2)))
fun front count k n = EInject (HC (CpSymbol ((if count = 1 then "Bit" else "Bits") ^ digits count k, false, [lo n])))
val _ = List.app (fn (count, prefix, right) =>
  List.app (fn k =>
    let val n = EVar GlobVar.vn
        val name = prefix ^ digits count k
    in check name (fn () => Thm.PedestalDef (PedestalDefinitions.lookup_cert name) [GlobVar.vn])
         (over TClass [GlobVar.vn] (Eq (front count k n) (right k n))) end)
    (List.tabulate (if count = 1 then 2 else if count = 2 then 4 else 16, fn k => k)))
  [(1, "def_bit_", fn k => fn n => pairD (num k, n)),
   (2, "def_bits_", fn k => fn n => front 1 (k div 2) (front 1 (k mod 2) n)),
   (4, "def_bits_", fn k => fn n => front 2 (k div 4) (front 2 (k mod 4) n))]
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
   ("a formula binder as a class binder", "class_binder", "def_exists_unique_binder", [vx]),
   ("a class binder as a formula binder", "formula_binder", "def_description_binder", [vx]),
   ("a value of another sort", "class_let", "theory", [vx]), ("a conjunction without the number of its members", "and", "", []),
   ("no members as a number", "and", "0", []), ("a number with a zero in front", "or", "02", []), ("a negative number", "and", "~1", []),
   ("a number with a letter behind it", "or", "2x", []), ("a number for the empty conjunction", "and_empty", "0", []),
   ("a variable for a conjunction", "and", "2", [vx])]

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
val _ = raises "BinderDef at a formula with Enc" (fn () => Thm.BinderDef "def_description_binder" vx (Eq enc_xx enc_xx) [vy])
val _ = raises "ForaL into Enc(<x in x>)"
          (fn () => Thm.ForaL (Fm_EQuote (In enc_xx (EVar vY))) (lo empty) vx (Thm.Ident Fau (In (eF (In empty empty)) (EVar vY))))
val _ = raises "a definition whose right side has Enc"
          (fn () => PedestalDefinitions.new_class_definition
             {name = "def_test_enc", params = [], extra_bound = [],
              lhs = fn _ => EInject (HC (CpSymbol ("TestEnc", false, []))), rhs = fn _ => fn _ => eF Top})

(* condition 3, capture (#8526): the splice below the binder captures x, as cod reads the tree *)
val spliced = Truth_Expression_subst (EInject (HLO (VTruth_Expression (Fm_EQuote xin)))) Nat.zero va (all [vx] a)
val _ = if spliced = SOME (all [vx] xin) then ok "the splice below forall x captures x" else fail "the splice below forall x"

(* The coding function of the model article, written here a second time: the code of a tree, Enc(v) at a code variable v. *)
fun digits_of m = String.concat (List.map (fn d => Int.toString ((m div d) mod 2)) [8,4,2,1])
fun nameCode s = List.foldr (fn (c, r) => bitsF (digits_of (ord c div 16)) (bitsF (digits_of (ord c mod 16)) r)) CEmptySet (String.explode s)
fun nameOf (IVariable_t (EInject (IName_Expre (HS s)))) = nameCode s | nameOf _ = raise Fail "cod: name"
fun row k x = pairD (num k, x)
fun list ts = List.foldr pairD CEmptySet ts
fun codC (t : Class.Expression) =
  case t of
    EAnti (EVar v) => eC (EAnti (EVar v))
  | EVar v => row 8 (nameOf v)
  | EInject (HC (CpKappa b)) => row 12 (scope b)
  | EInject (HC (CpEps b)) => row 13 (scope b)
  | EInject (HC (CpEpsClass b)) => row 14 (scope b)
  | EInject (HC (CpSymbol (s, _, l))) => row 15 (pairD (nameCode s, list (List.map codV l)))
  | EInject (HC (CpBinder (s, b))) => row 17 (pairD (nameCode s, scope b))
  | EIf (f, t, u) => row 19 (pairD (codF f, pairD (codC t, codC u)))
  | ESubst (t, e, x) => row 21 (pairD (codC (EVar x), pairD (codV e, codC t)))
  | ELet (t, e, x) => row 23 (pairD (codC (EVar x), pairD (codV e, codC t)))
  | _ => raise Fail "cod: class term"
and codF (f : Truth.Expression) =
  let fun two k (f, g) = row k (pairD (codF f, codF g)) in
  case f of
    EAnti (EVar v) => eF (EAnti (EVar v))
  | EVar v => row 9 (nameOf v)
  | EInject (HP TpBot) => row 0 CEmptySet
  | EInject (HP TpTop) => row 1 CEmptySet
  | EInject (HP (TpNeg f)) => row 2 (codF f)
  | EInject (HP (TpImpl p)) => two 3 p
  | EInject (HP (TpConj [])) => row 25 CEmptySet
  | EInject (HP (TpConj (f :: l))) => two 4 (f, EInject (HP (TpConj l)))
  | EInject (HP (TpDisj [])) => row 26 CEmptySet
  | EInject (HP (TpDisj (f :: l))) => two 5 (f, EInject (HP (TpDisj l)))
  | EInject (HP (TpIff p)) => two 6 p
  | EInject (HP (TpIn (t, u))) => row 7 (pairD (codC t, codC u))
  | EInject (HP (TpFora b)) => row 10 (scope b)
  | EInject (HP (TpExis b)) => row 11 (scope b)
  | EInject (HP (TpSymbol (s, _, l))) => row 16 (pairD (nameCode s, list (List.map codV l)))
  | EInject (HP (TpBinder (s, b))) => row 18 (pairD (nameCode s, scope b))
  | EIf (f, g, h) => row 20 (pairD (codF f, pairD (codF g, codF h)))
  | ESubst (f, e, x) => row 22 (pairD (codC (EVar x), pairD (codV e, codF f)))
  | ELet (f, e, x) => row 24 (pairD (codC (EVar x), pairD (codV e, codF f)))
  | _ => raise Fail "cod: formula"
  end
and scope (Fm_TyBound_id (TyBound_id (TyVariable_id (x, _), f))) = pairD (codC (EVar x), codF f)
and codV (EInject (HLO (VClass t))) = codC t
  | codV (EInject (HLO (VTruth f))) = codF f
  | codV _ = raise Fail "cod: value"
(* a class term made of pairs, numerals and codes, with cod(e) for each Enc(<e>) *)
fun evaluated (t : Class.Expression) =
  case t of
    EInject (HC (CpEnc (EInject (HLO (VTruth_Expression c))))) => codF (mk_anti c)
  | EInject (HC (CpEnc (EInject (HLO (VClass_Expression c))))) => codC (mk_anti c)
  | EInject (HC (CpSymbol (s, b, l))) =>
      EInject (HC (CpSymbol (s, b, List.map (fn EInject (HLO (VClass u)) => EInject (HLO (VClass (evaluated u))) | e => e) l)))
  | _ => t
fun quotes_f f = EInject (HLO (VTruth_Expression (mk_quote f)))
fun quotes_c t = EInject (HLO (VClass_Expression (mk_quote t)))
val vk = GlobVar.vphi
(* codes that contain the bound name x free, bound, or not at all, a code variable, a symbol, a let *)
val formulas = [xin, Bot, all [vx] xin, all [vy] (In (EVar vy) (EVar vx)), Neg (EAnti (EVar vk)), all [vy] (EAnti (EVar vk)),
                Sub (EVar vx) empty, ELet (xin, lo empty, vx), Conj [], Disj [], Conj [xin], Disj [Bot, xin, Conj [Top, EAnti (EVar vk)]]]
val terms = [EVar vx, empty, CKappa (ClassBound vx xin), CKappa (ClassBound vy (In (EVar vx) (EVar vy)))]
(* every former at every such code in each letter: the pedestal's ForaL step gives an equation of cod *)
fun statement_of th =
  case Thm.Stmt_Expression th of EInject (HA (ApStmt (_, _, EInject (HQuote f)))) => f | _ => raise Fail "statement"
fun one_step th choose =
  case statement_of th of
    EInject (HP (TpFora (Fm_TyBound_id (TyBound_id (TyVariable_id (v, ty), g))))) =>
      let val code = if ty = TTruth_Expression then quotes_f (List.nth (formulas, choose mod List.length formulas))
                     else quotes_c (List.nth (terms, choose mod List.length terms))
      in case Truth_Expression_subst code Nat.zero v g of
           SOME h => SOME (Thm.Cut th (Thm.ForaL (Fm_EQuote g) code v (Thm.Ident Fau h)))
         | NONE => raise Fail "the substitution is refused"
      end
  | _ => NONE
fun all_steps th k = case one_step th k of SOME th' => all_steps th' (k + 1) | NONE => th
val _ = List.app (fn (i as (former, name, vars)) =>
  let
    fun holds k =
      let val th = all_steps (Thm.EncAx former name vars) k
          val (l, r) = valOf (eqParts (statement_of th))
      in evaluated l = evaluated r andalso Thm.derive (Thm.prf th) = Thm.Stmt_Expression th end
  in if List.all holds (List.tabulate (List.length formulas, fn k => k))
     then ok ("instances of axm_enc_" ^ former ^ " " ^ name ^ " are rows of cod")
     else fail ("an instance of axm_enc_" ^ former ^ " " ^ name ^ " is no row of cod")
  end handle e => fail ("instances of axm_enc_" ^ former ^ " " ^ name ^ ": " ^ exnMessage e)) instances
val _ = List.app (fn (name, f, g) => if codF f <> codF g then ok name else fail (name ^ ": the same code"))
  [("the code sees the order of the members", Conj [Bot, Top], Conj [Top, Bot]),
   ("the code sees the number of members", Conj [Bot], Conj [Bot, Bot]),
   ("the code sees the nesting of lists", Conj [Bot, Top], Conj [Bot, Conj [Top]]),
   ("the code of one member is not the member", Conj [Bot], Bot),
   ("conjunction and disjunction of no formulas", Conj [], Disj [])]
(* the comparison sees a difference: Enc(<forall x. x in x>) against the row of forall y. x in x *)
val _ = if evaluated (eF (all [vx] xin)) = evaluated (pairD (num 10, pairD (eC (EVar vy), eF xin)))
        then fail "cod does not see the bound name" else ok "cod sees the bound name"
val _ = check "Enc(<~F>) = <2, Enc(<F>)>" (fn () => valOf (one_step (Thm.EncAx "neg" "" []) 1)) (Eq (eF (Neg Bot)) (pairD (num 2, eF Bot)))

(* what the substitution function itself refuses inside Enc, and what it leaves unchanged *)
fun into name v e t expected =
  let val B = In t (EVar vY)
      val got = Truth_Expression_subst e Nat.zero v B
  in if got = Option.map (fn u => In u (EVar vY)) expected then ok ("Enc: " ^ name) else fail ("Enc: " ^ name) end
val nested = all [vy] (Neg a)
val _ = into "a class term for the class variable x of the tree" vx (lo empty) enc_xx NONE
val _ = into "a class term for the bound x of the tree" vx (lo empty) (eF (all [vx] a)) NONE
val _ = into "a class term for x, x not in the tree" vx (lo empty) (eF nested) (SOME (eF nested))
val _ = into "a formula code for a name that is a variable of the tree" vx (quotes_f Bot) enc_xx NONE
val _ = into "a class term for the code variable alpha" va (lo empty) (eF nested) NONE
val _ = into "a class code for the formula variable alpha" va (quotes_c empty) (eF nested) NONE
val _ = into "a class code for Enc(alpha), alpha : Fm" va (quotes_c empty) (eF a) NONE
val _ = into "a formula code with alpha in the scope of a binder of that name" va (quotes_f Bot) (eF (all [va] a)) NONE
val _ = into "a code variable captured inside the tree" va (quotes_f (EAnti (EVar vy))) (eF nested) NONE
val _ = into "a formula that reads a statement" va (quotes_f holds) (eF nested) NONE
val _ = into "beta for alpha, not captured" va (quotes_f b) (eF nested) (SOME (eF (all [vy] (Neg b))))
fun below v f = Fora (TyVariable_id (v, TTruth_Expression)) f
val _ = if Truth_Expression_subst (quotes_f b) Nat.zero va (below vb (Eq (eF a) (eF a))) = NONE
        then ok "Enc: a code variable captured outside Enc" else fail "Enc: a code variable captured outside Enc"
val _ = if Truth_Expression_subst (quotes_f b) Nat.zero va (all [vb] (Eq (eF nested) (eF nested))) = NONE
        then ok "Enc: a code variable below a class binder of its name" else fail "Enc: a code variable below a class binder of its name"
(* freeness: a code variable of the tree is free, an object variable that is no name of the tree is not *)
fun free v ty t = Class.Expression.isFree (isFree_cons [] (TyVariable_id (v, ty)) Nat.zero) t
val _ = if free va TTruth_Expression (eF nested) andalso free va TTruth_Expression (eF a) andalso free vx TClass enc_xx
           andalso free vy TClass (eF nested) andalso not (free vx TClass (eF nested)) andalso not (free vb TTruth_Expression (eF nested))
        then ok "the variables of Enc" else fail "the variables of Enc"
val _ = raises "ForaR over alpha with Enc(alpha) in the context"
          (fn () => Thm.ForaR (Fm_EQuote (Eq (eF a) empty)) va va TTruth_Expression (Thm.Ident Fau (Eq (eF a) empty)))
val _ = raises "ForaL: a formula with Holds as an instance inside Enc"
          (fn () => Thm.ForaL (Fm_EQuote (In (eF (Neg a)) (EVar vY))) (quotes_f holds) va (Thm.Ident Fau (In (eF (Neg holds)) (EVar vY))))

(* the same steps without Enc, or without the renaming, are accepted: the refused steps above are well formed *)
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
   ("BinderDef", fn () => Thm.BinderDef "def_description_binder" vx xin [vy])]
end;
