(* The table of the axioms of the MKTD1A pedestal (program/mktd1/pedestal/axiom_table.ML, plan 5): one test for each row, and what
   the rule Axiom refuses. The statements are written here once more, so that a changed row is seen. *)
val _ = OS.FileSys.chDir "program";
val _ = List.app PolyML.use (List.map (fn name => "mktd1/pedestal/" ^ name ^ ".ML")
  ["00_preamble", "01_core_ast", "02_globvars", "03_printers",
   "04_subst", "05_rules", "06_definitions", "07_theorems"]);
val _ = OS.FileSys.chDir "..";
structure SliceAT =
struct
  open GlobVar
  infixr 3 ==>  fun p ==> q = EInject (HP (TpImpl (p, q)))
  fun iff p q = EInject (HP (TpIff (p, q)))
  fun conj ps = EInject (HP (TpConj ps))
  fun disj ps = EInject (HP (TpDisj ps))
  fun neg p = EInject (HP (TpNeg p))
  fun term c = EInject (HLO (VClass c))
  fun every ty vs p = List.foldr (fn (v, q) => EInject (HP (TpFora (Fm_TyBound_id (TyBound_id (TyVariable_id (v, ty), q)))))) p vs
  val formulas = every TTruth_Expression
  val classes = every TClass
  fun some v p = EInject (HP (TpExis (Fm_TyBound_id (TyBound_id (TyVariable_id (v, TClass), p)))))
  fun mem a b = EInject (HP (TpIn (a, b)))
  fun isSet a = EInject (HPSet a)
  fun below v p = Fm_TyBound_id (TyBound_id (TyVariable_id (v, TClass), p))
  fun thatAre v p = EInject (HC (CpKappa (below v p)))
  fun symbol s args = EInject (HC (CpSymbol (s, false, List.map term args)))
  val (a, b, c, phi) = (EAnti (EVar valpha), EAnti (EVar vbeta), EAnti (EVar vgamma), EAnti (EVar vphi))
  val (A, B, X, Y, W, x, u, t) = (EVar vA, EVar vB, EVar vX, EVar vY, EVar vW, EVar vx, EVar vu, EVar vt)
  val (V, bot, top) = (Sets, EInject (HP TpBot), EInject (HP TpTop))
  val ab = formulas [valpha, vbeta]
  val abc = formulas [valpha, vbeta, vgamma]
  val ofPhi = formulas [vphi]
  val beyondClassEpsilon = SOME "Class epsilon"

  (* name, extension, names of the bound variables, statement *)
  val expected = [
    ("axm_discourse_non_empty", NONE, [], some vK top),
    ("axm_prop_weakening", NONE, [], ab (a ==> b ==> a)),
    ("axm_prop_frege", NONE, [], abc ((a ==> b ==> c) ==> (a ==> b) ==> a ==> c)),
    ("axm_prop_conj_left", NONE, [], ab (conj [a, b] ==> a)),
    ("axm_prop_conj_right", NONE, [], ab (conj [a, b] ==> b)),
    ("axm_prop_conj_intro", NONE, [], ab (a ==> b ==> conj [a, b])),
    ("axm_prop_disj_left", NONE, [], ab (a ==> disj [a, b])),
    ("axm_prop_disj_right", NONE, [], ab (b ==> disj [a, b])),
    ("axm_prop_disj_elim", NONE, [], abc ((a ==> c) ==> (b ==> c) ==> disj [a, b] ==> c)),
    ("axm_prop_neg_elim", NONE, [], formulas [valpha] (neg a ==> a ==> bot)),
    ("axm_prop_neg_intro", NONE, [], ab ((a ==> b) ==> (a ==> neg b) ==> neg a)),
    ("axm_prop_ex_falso", NONE, [], formulas [valpha] (bot ==> a)),
    ("axm_prop_excluded_middle", NONE, [], formulas [valpha] (disj [a, neg a])),
    ("axm_prop_verum", NONE, [], top),
    ("axm_prop_iff_forward", NONE, [], ab (iff a b ==> a ==> b)),
    ("axm_prop_iff_backward", NONE, [], ab (iff a b ==> b ==> a)),
    ("axm_prop_iff_intro", NONE, [], ab ((a ==> b) ==> (b ==> a) ==> iff a b)),
    ("axm_comprehension_elim", NONE, [vx], ofPhi (classes [vx] (mem x (thatAre vx phi) ==> phi))),
    ("axm_comprehension_intro", NONE, [vx], ofPhi (classes [vx] (isSet x ==> phi ==> mem x (thatAre vx phi)))),
    ("axm_regularity", NONE, [], classes [vX] (Sub (Power X) X ==> Sub V X)),
    ("axm_exponent", NONE, [], classes [vX] (isSet X ==> isSet (Power X))),
    ("axm_equal_elements", NONE, [], classes [vX, vY, vW] (EInject (HPEq (X, Y)) ==> mem X W ==> mem Y W)),
    ("axm_heredity", NONE, [], classes [vA, vB] (conj [Sub A B, isSet B] ==> isSet A)),
    ("axm_size_limitation_elim", NONE, [], classes [vX] (mem X V ==> EInject (HPLess (CCard X, CCard V)))),
    ("axm_size_limitation_intro", NONE, [], classes [vX] (EInject (HPLess (CCard X, CCard V)) ==> mem X V)),
    ("axm_pair_set", NONE, [], classes [vA, vB] (conj [isSet A, isSet B] ==> isSet (EInject (CHUPair (A, B))))),
    ("axm_omega_is_set", NONE, [], isSet (EInject CHOmega)),
    ("axm_tarski_universes", NONE, [], classes [vx] (isSet x ==> some vu (conj [EInject (HPUniverse u), mem x u]))),
    ("axm_global_choice", NONE, [vx], ofPhi (some vx (conj [isSet x, phi]) ==> mem (CEps (below vx phi)) (thatAre vx phi))),
    ("axm_class_epsilon", beyondClassEpsilon, [vx], ofPhi (some vx phi ==> ESubst (phi, term (CEpsClass (below vx phi)), vx))),
    ("axm_zeta", NONE, [vx, vt], ofPhi (classes [vt] (iff (ELet (phi, term t, vx)) (some vx (conj [EInject (HPEq (x, t)), phi])))))
  ]

  fun statement f = EInject (HA (ApStmt (Fau, Ctx_EQuote (XCtx []), Fm_EQuote f)))
  fun refused text f = (ignore (f ()); false) handle e => String.isSubstring text (exnMessage e)
  fun refusedEverywhere text name vars =
    let val p = Axiom_prf name vars
    in refused text (fn () => Thm.Axiom name vars) andalso refused text (fn () => Thm.check p)
       andalso refused text (fn () => Thm.slow_check p) andalso refused text (fn () => Thm.checkPipeline p) end

  (* the statement by each way to a theorem, the footprint, the extension, the transfer to T, and a wrong number of names *)
  fun row (name, extension, vars, f) =
    let
      val th = Thm.Axiom name vars and p = Axiom_prf name vars
      fun proves th = Thm.Stmt_Expression th = statement f
      fun t s ok = (name ^ ": " ^ s, ok)
    in
      [t "the statement of the rule" (proves th), t "the statement of the replay" (Thm.derive p = statement f),
       t "the checkers" (proves (Thm.slow_check p) andalso proves (#1 (Thm.checkPipeline p))),
       t "the footprint" (Thm.axioms_used p = [name] andalso Thm.defs_used p = []),
       t "the extension" (Thm.rule_principle p = extension),
       t "it belongs to T" ((ignore (Thm.InT th); true) handle _ => false),
       t "one name more" (refusedEverywhere "names of bound variables" name (vz :: vars))]
      @ (if List.null vars then [] else
         [t "no name" (refusedEverywhere "names of bound variables" name []),
          t "the name phi" (refusedEverywhere "formula variable" name (vphi :: List.tl vars))])
    end

  val checks =
    List.concat (List.map row expected) @
    [("every row of the table is tested, in its order", List.map #name AxiomTable.rows = List.map #1 expected),
     ("no two rows have the same rule", let fun distinct [] = true | distinct (r :: rs) = not (List.exists (fn s => s = r) rs) andalso distinct rs
                                        in distinct (List.map #rule AxiomTable.rows) end),
     ("a name without a row", refusedEverywhere "no axiom is named" "axm_falsum" []),
     ("a definition is no axiom", refusedEverywhere "no axiom is named" "def_subclass" []),
     ("axm_zeta: equal names", refusedEverywhere "must be distinct" "axm_zeta" [vx, vx]),
     ("axm_zeta: the value is named phi", refusedEverywhere "must be distinct" "axm_zeta" [vx, vphi]),
     ("rule_name of an axiom", Thm.rule_name (Axiom_prf "axm_tarski_universes" []) = "PTarskiAx_prf")]
  val passed = List.length (List.filter #2 checks)
  val _ = List.app (fn (n, ok) => if ok then () else print ("slice_at FAILED: " ^ n ^ "\n")) checks
  val _ = print ("slice_at: " ^ Int.toString passed ^ "/" ^ Int.toString (List.length checks) ^ " passed\n")
  val _ = if passed = List.length checks then () else raise Fail "axiom table regression"
end;
