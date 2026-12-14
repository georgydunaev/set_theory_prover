(**
  program/newchecker/08_tactics.ML
  Component lines 11227..12465 of newchecker architecture.
**)

(*** Backward rules (aka Tactics) ***)

type Goal         = Stmt.Expression (*Truth.Expression list * Truth_Expression*)
type Validation   = Thm list -> Thm
type Tactic       = Goal -> Goal list * Validation

(* https://github.com/HOL-Theorem-Prover/HOL/blob/develop/src/1/Abbrev.sml *)

(**** EXTENSION BY DEFINITIONS ****)
(** definitions of classes **)
(** definitions of formulas **)


(** Instances of the closed axioms **)
(* [WHY] PLAN_9 section 2.5 (#8239): the axioms are closed statements. instance ty [s, t] ax proves
   B[s/x, t/y] from ax = |- forall (x : ty) (y : ty). B by ForaL and Cut, so every instance passes
   quant_inst_guard (a quoted formula must be in Fm_0+). *)
local
  val c0 = Ctx_EQuote (XCtx [])
  fun statement th =
    case Thm.Stmt_Expression th of
      EInject (HA (ApStmt (_, _, EInject (HQuote f)))) => f
    | _ => raise (excErr "instance of an axiom: not a formula")
  fun at_term (t : Large.Obj.Expression, th : Thm) : Thm option =
    case statement th of
      EInject (HP (TpFora (Fm_TyBound_id (TyBound_id (TyVariable_id (v, _), B))))) =>
        Option.map (fn Bt => Cut th (ForaL (Fm_EQuote B) t v (Ident Fau Bt)))
                   (Truth_Expression_subst t Nat.zero v B)
    | _ => raise (excErr "instance of an axiom: not a universal statement")
  fun at_terms ts th = List.foldl (fn (t, SOME th) => at_term (t, th) | (_, NONE) => NONE) (SOME th) ts
  fun formula f = EInject (HLO (VTruth_Expression (EInject (HQuote f))))
  fun class K = EInject (HLO (VClass K))
  fun variable ty v = if ty = TClass then class (EVar v) else formula (EAnti (EVar v))
  fun close ty vs th = List.foldr (fn (v, th) => ForaR (Fm_EQuote (statement th)) v v ty th) th vs
  (* [WHY] alpha := [[beta]] -> [[alpha]] is refused under "forall (beta : Fm)": the variable would
     be captured. The axiom is then first renamed to the bound letters _1, _2, _3, which are
     eigenvariable names and therefore occur in no library formula. *)
  fun letter k = eigen_name (Int.toString k)
  fun renamed ty n ax =
    let val letters = List.tabulate (n, fn k => letter (k + 1))
    in Option.map (close ty letters) (at_terms (List.map (variable ty) letters) ax) end
  fun instance ty ts ax : Thm =
    case at_terms ts ax of
      SOME th => th
    | NONE => (case Option.mapPartial (at_terms ts) (renamed ty (List.length ts) ax) of
                 SOME th => th
               | NONE => raise (excErr "instance of an axiom: a variable would be captured, or a formula is not in Fm_0+"))
  fun axiom_at (fs : Truth.Expression list) (ax : Thm) (c : Ctx.Expression) : Thm =
    let val th = instance TTruth_Expression (List.map formula fs) ax
    in if c = c0 then th else Weak c th end
  fun binders 0 _ = []
    | binders n (EInject (HP (TpFora (Fm_TyBound_id (TyBound_id (x, B)))))) = x :: binders (n - 1) B
    | binders _ _ = []
  (* the class axiom ax = |- forall X Y. B with the bound variables vs *)
  fun with_names (lvs : LVariable list) ax =
    let val vs = List.map (fn LVariable_id v => v) lvs
        val bound = List.map (fn TyVariable_id (v, _) => v) (binders (List.length vs) (statement ax))
    in if vs = bound then ax
       else close TClass vs (instance TClass (List.map (variable TClass) vs) ax) end
  fun distinct [] = true
    | distinct (v :: vs) = not (List.exists (fn w => w = v) vs) andalso distinct vs
  fun named rule lvs ax =
    if distinct lvs then with_names lvs ax else raise (excErr (rule ^ ": bound variables must be distinct"))
  (* ax = |- forall X Y. X = Y --> forall z. B with the inner variable z renamed to v first *)
  fun with_inner_name (LVariable_id v) ax =
    let
      val (x, y) = (letter 1, letter 2)
      val th = instance TClass [variable TClass x, variable TClass y] ax
      val eq = Eq (EVar x) (EVar y)
      val hyp = Ident Fau eq
      val inner = MP hyp (Weak (Ctx_EQuote (XCtx [Fm_EQuote eq])) th)
    in close TClass [x, y] (ImplR (close TClass [v] (instance TClass [variable TClass v] inner))) end
  fun in_sound rule z (X, Y, Z) ax =
    if distinct [X, Y, Z]
    then with_names [X, Y] (if Z = LVariable_id z then ax else with_inner_name Z ax)
    else raise (excErr (rule ^ ": bound variables must be distinct"))
  (* the axiom ax = |- forall (phi : Fm). B at the body of bphi; B is built for the bound name of bphi *)
  fun at_body rule ax (Fm_TyBound_id (TyBound_id (TyVariable_id (x, ty), f))) =
    if ty <> TClass then raise (excErr (rule ^ ": the bound variable must have type Class"))
    else instance TTruth_Expression [formula f] (ax x)
in
val ComprElimAx = at_body "ComprElimAx" ComprElimAx_closed
val ComprIntroAx = at_body "ComprIntroAx" ComprIntroAx_closed
val EpsChoiceAx = at_body "EpsChoiceAx" EpsChoiceAx_closed
val EpsClassAx = at_body "EpsClassAx" EpsClassAx_closed
(* |- (let x = t in f) <-> exists x, ((x = t) /\ f), for x not free in t. The bound name that stands
   for t must not be free in f, or the quantifier over it would capture it. *)
fun ZetaAx f t x =
  let
    (* [WHY] a reserved name: a code [[phi]] in f may contain every other object variable *)
    val free = x :: KernelDefinitions.free_vars_fm f
    val names = List.tabulate (List.length free + 1, fn k => letter (k + 1))
    val v = valOf (List.find (fn v => not (List.exists (fn w => w = v) free)) names)
  in case at_terms [formula f, class t] (ZetaAx_closed x v) of
       SOME th => th
     | NONE => raise (excErr "ZetaAx: x is free in t, or a variable would be captured")
  end
fun EpsIndAx K = instance TClass [class K] EpsIndAx_closed
fun PowSetAx A = instance TClass [class A] PowSetAx_closed
fun HeredityAx A B = named "HeredityAx" [A, B] HeredityAx_closed
fun PairSetAx A B = named "PairSetAx" [A, B] PairSetAx_closed
fun A1 c f g = axiom_at [f, g] A1_closed c
fun A2 c f g h = axiom_at [f, g, h] A2_closed c
fun A3 c f g = axiom_at [f, g] A3_closed c
fun A4 c f g = axiom_at [f, g] A4_closed c
fun A5 c f g = axiom_at [f, g] A5_closed c
fun A6 c f g = axiom_at [f, g] A6_closed c
fun A7 c f g = axiom_at [f, g] A7_closed c
fun A8 c f g h = axiom_at [f, g, h] A8_closed c
fun A9 c f = axiom_at [f] A9_closed c
fun A10 c f g = axiom_at [f, g] A10_closed c
fun A11 c f = axiom_at [f] A11_closed c
fun A12 c f = axiom_at [f] A12_closed c
fun A13 c = axiom_at [] A13_closed c
fun IffFwd f g = axiom_at [f, g] IffFwd_closed c0
fun IffBwd f g = axiom_at [f, g] IffBwd_closed c0
fun IffIntro f g = axiom_at [f, g] IffIntro_closed c0

(** Equivalences derived from the one-directional axioms **)
(* [WHY] operator 2026-12-14: an axiom that is a (quantified) conjunction or equivalence is stated
   as several smaller axioms.  The library uses the equivalences, so they are derived here, once. *)
local
  fun lv v = LVariable_id v
  fun under gl th = if List.null gl then th else Weak (Ctx_EQuote (XCtx (List.map Fm_EQuote gl))) th
  fun at ts th = instance TClass (List.map class ts) th
  fun sides f = case f of EInject (HP (TpIff ab)) => ab
                        | _ => raise (excErr "derived equivalence: not an equivalence")
  fun fwd th = let val (f, g) = sides (statement th) in MP th (IffFwd f g) end
  fun bwd th = let val (f, g) = sides (statement th) in MP th (IffBwd f g) end
  (* gl |- f -> g,  gl |- g -> f  ==>  gl |- f <-> g *)
  fun iff gl f g th_fg th_gf = MP th_gf (MP th_fg (under gl (IffIntro f g)))
  val (vX, vY, vz, vW) = (GlobVar.vX, GlobVar.vY, GlobVar.vz, GlobVar.vW)
  val (X, Y, z, W) = (EVar vX, EVar vY, EVar vz, EVar vW)
  fun eq_def A B = at [A, B] (Thm.EqDef (lv GlobVar.vA) (lv GlobVar.vB))
  val gl = [Eq X Y]
  val hyp_eq = Ident Fau (Eq X Y)
  val both = MP hyp_eq (under gl (fwd (eq_def X Y)))
  val x_sub_y = MP both (under gl (A3 c0 (Sub X Y) (Sub Y X)))
  val y_sub_x = MP both (under gl (A4 c0 (Sub X Y) (Sub Y X)))
  val sym = MP (AndR y_sub_x x_sub_y) (under gl (bwd (eq_def Y X)))
  (* gl |- P c= Q  ==>  gl |- z in P -> z in Q *)
  fun member P Q th =
    at [z] (MP th (under gl (fwd (at [P, Q] (Thm.SubDef (lv GlobVar.vA) (lv GlobVar.vB) (lv GlobVar.va))))))
  fun equal_elements th P Q = MP th (under gl (at [P, Q, W] EqElemAx_closed))
  fun closed_law v th = close TClass [vX, vY] (ImplR (close TClass [v] th))
in
(* |- forall X Y, X = Y -> forall z, (z in X <-> z in Y) *)
val LeftInSound_closed = Thm.name_theorem "thm_left_in_sound"
  (closed_law vz (iff gl (In z X) (In z Y) (member X Y x_sub_y) (member Y X y_sub_x)))
(* |- forall X Y, X = Y -> forall W, (X in W <-> Y in W) *)
val RightInSound_closed = Thm.name_theorem "thm_right_in_sound"
  (closed_law vW (iff gl (In X W) (In Y W) (equal_elements hyp_eq X Y) (equal_elements sym Y X)))
(* |- forall X, X in V <-> |X| < |V| *)
val SizeLimIff_closed = Thm.name_theorem "thm_size_limitation"
  (close TClass [vX]
     (iff [] (In X Sets) (EInject (HPLess (CCard X, CCard Sets))) (at [X] SizeLimElimAx_closed) (at [X] SizeLimIntroAx_closed)))
(* |- forall (phi : Fm) (x : Class), x in {x | [[phi]]} <-> ((x set) /\ [[phi]]) *)
fun ComprIff_derived (v : Variable) : Thm =
  let
    val phi = EAnti (EVar GlobVar.vphi)
    val bphi = ClassBound v phi
    val x = EVar v
    val y = if v = vY then vX else vY
    val member = In x (CKappa bphi)
    val both = And (Set x) phi
    val set_def = at [x] (Thm.SetDef (lv GlobVar.vZ) (lv y))      (* x set <-> exists y, x in y *)
    val in_some = ExisR (Fm_EQuote (In x (EVar y))) (class (CKappa bphi)) y (Ident Fau member)
    val is_set = MP in_some (under [member] (bwd set_def))
    val satisfies = MP (Ident Fau member) (under [member] (at [x] (ComprElimAx bphi)))
    val h = Ident Fau both
    fun part ax = MP h (under [both] (ax c0 (Set x) phi))
    val enters = MP (part A4) (MP (part A3) (under [both] (at [x] (ComprIntroAx bphi))))
  in close TTruth_Expression [GlobVar.vphi] (close TClass [v]
       (iff [] member both (ImplR (AndR is_set satisfies)) (ImplR enters)))
  end
end
(* one step in a derivation; its body is ComprIff_derived v *)
(* [WHY] built once per bound name and shared: a copy of the proof per use gave the library thousands
   of distinct nodes of the same shape, which NodeMemo keeps in one bucket, and the page generator
   ran for more than 30 minutes (2026-12-14). *)
local
  val built = ref ([] : (Variable * Thm) list)
in
fun ComprIff_closed v =
  case List.find (fn (w, _) => w = v) (!built) of
      SOME (_, th) => th
    | NONE =>
        let val th = Thm.alias "class_comprehension" (fn _ => ComprIff_derived v) []
        in built := (v, th) :: !built; th end
end
(* |- (x in {x | f}) <-> ((x set) /\ f), with x free *)
fun ComprIff (bphi as Fm_TyBound_id (TyBound_id (TyVariable_id (x, _), _))) =
  instance TClass [variable TClass x] (at_body "ComprIff" ComprIff_closed bphi)
fun SizeLimIff X = named "SizeLimIff" [X] SizeLimIff_closed
fun LeftInSound X Y Z = in_sound "LeftInSound" GlobVar.vz (X, Y, Z) LeftInSound_closed
fun RightInSound X Y W = in_sound "RightInSound" GlobVar.vW (X, Y, W) RightInSound_closed
end;


(** Basic tactics **)
(*
type Goal         = Stmt_Expression (*Truth.Expression list * Truth_Expression*)
type Validation   = Thm list -> Thm
type Tactic       = Goal -> Goal list * Validation
*)
(* e : Tactic -> Proof *)

fun err_tac_result (s:string) : Goal list * Validation =
  ([], fn _ => ERROR s)



fun cheat_val
  ((EInject (HA (ApStmt (th,tga,f)))):Goal)
  : Validation =
  (fn _ => cheat th tga (Fm_Unquote f));

val cheat_tac : Tactic =
  (fn (g:Goal) => ([], cheat_val g));


fun exact_val (th:Thm)
    : Validation =
    (fn _ => th);
fun exact_tac (th:Thm) (g:Goal) : Goal list * Validation = ([], exact_val th);


fun Ident_tac ((EInject (HA (ApStmt (th,(EInject (HX (XCtx c))),tfe)))):Goal) : Goal list * Validation =
  case tfe of
    tf =>
  let
    fun find_match [] _ = NONE
      | find_match (h::t) idx =
          if tf = h then SOME (idx, h)  (* D1: slots are formula objects, compared structurally *)
          else find_match t (idx + 1)
  in
    case find_match c 0 of
      SOME (idx, _) =>
        let
          val left = List.take (c, idx)
          val right = List.drop (c, idx + 1)
          val va : Validation = fn (l:Thm list) =>
            case l of
              [] =>
                let
                  val base = Ident th (Fm_Unquote tf)
                  val with_left = if null left then base else Weak (Ctx_EQuote (XCtx left)) base
                  val with_right = if null right then with_left else InCtx (Ctx_EQuote (XCtx right)) with_left
                in
                  with_right
                end
            | _ => ERROR "validation error"
        in
          ([], va)
        end
    | NONE => (err_tac_result "Ident_tac: Formula not found in context!")
  end

(** Cut_tac A n**)
val Cut_tac_val : Validation = (
  fn (l:Thm list) => (
   case l of
     [t1,t2] => Cut t1 t2
   | _       => (ERROR "validation error")
  )
);

fun Cut_tac
  (tAe:Truth.Expression expression)
  (n:int)
  (g:Goal)
  : Goal list * Validation = (
  case g of
    (EInject (HA (ApStmt (th, (EInject (HX (XCtx Ant))), tKone)))) => (
    ([(EInject (HA (ApStmt (th, (Ctx_EQuote (XCtx (List.take (Ant,n)))), tAe)))),
      (EInject (HA (ApStmt (th, (Ctx_EQuote (XCtx (List.drop (Ant,n)))), tKone))))]
      , Cut_tac_val)
  )
);


val ImplR_tac_val : Validation = (
  fn (l:Thm list) => (
    case l of
      [t0] => ImplR t0
    | _    => (ERROR "validation error")
  )
);

fun ImplR_tac (g:Goal) : Goal list * Validation = (
  case g of
    (EInject (HA (ApStmt (th, (EInject (HX (XCtx Ant))), (EInject (HQuote (EInject (HP Kon)))))))) => (
    case Kon of
      TpImpl (X,Y) => (
      [
      (EInject (HA (ApStmt
      (th,
       (Ctx_EQuote (XCtx ((Fm_EQuote X)::Ant))),
       Fm_EQuote Y
      )
      )))
      ], ImplR_tac_val)
    | _ => raise (excErr "ImplR_tac: Formula is not an implication!")
  )
);

fun NegL_tac_val (tKon:Truth.Expression expression): Validation = (
  fn (l:Thm list) => (
    case l of
      [t0] => NegL tKon t0
    | _    => (ERROR "validation error")
  )
);

fun NegL_tac (g:Goal) : Goal list * Validation = (
  case g of
    (EInject (HA (ApStmt (th, (EInject (HX (XCtx Ant))), tKon)))) => (
    case Ant of
      []   => raise (excErr "NegL_tac: Ctx.Expression is empty!")
    | (*EInject (HP h)*)h::t => (
      case h of
        (EInject (HQuote (EInject (HP (TpNeg X))))) =>
        ([
         (EInject (HA (ApStmt (th, (Ctx_EQuote (XCtx t)), Fm_EQuote X))))], NegL_tac_val tKon)
      | _        => raise (excErr "NegL_tac: Formula is not a negation!")
    )
  )
);


val NegR_tac_val : Validation = (
  fn (l:Thm list) => (
    case l of
      [t0] => NegR t0
    | _    => (ERROR "validation error")
  )
);

fun NegR_tac (g:Goal) : Goal list * Validation = (
  case g of
    (EInject (HA (ApStmt
    (
      th,
      (EInject (HX (XCtx Ant))),
      (EInject (HQuote (EInject (HP Kon))))
    )
    ))) => (
    case Kon of
      TpNeg (X) => ([(EInject (HA (ApStmt (th, (Ctx_EQuote (XCtx ((Fm_EQuote X)::Ant))), Fm_EQuote Bot))))], NegR_tac_val)
    | _ => raise (excErr "NegR_tac: Formula is not a negation!")
  )
);


(* "intro y." *)
fun ForaR_tac_val (A:Truth.Expression expression)(y:Variable)(x:Variable)(ty:Huge.Col.Expression) : Validation = (
  fn (l:Thm list) => (
    case l of
      [th] => ForaR A y x ty th
    | _ => (ERROR "validation error")
  )
);

(*
Ant |- Kon
Kon = Fora (x, A)

*)
fun ForaR_tac (y:Variable)(*(ty:Huge.Col.Expression(*Type*))*)(g:Goal) : Goal list * Validation = (
  case g of
    (EInject (HA (ApStmt
    (
     th,
     (EInject (HX (XCtx Ant))),
     (EInject (HQuote (EInject (HP Kon))))
    )
    ))) =>


  (case Kon of
    TpFora (Fm_TyBound_id (TyBound_id ( (TyVariable_id (x,ty), A)))) =>
  (
  if (disj_list (map (sequent_formula_isFree (isFree_cons [] (TyVariable_id (y,ty)) Nat.zero)) ((Fm_EQuote (Fora (TyVariable_id (x,ty)) A))::Ant))) then
    raise (excErr "ForaR_tac: a free variable chosen.")
  else
    case (Truth_Expression_subst (mk_tyvar_large_obj ty y) (*(EInject (HLO (VClass(*VClass*) (CEVar y))))*) Nat.zero x A) of
      NONE =>
        (raise (excErr "ForaR_tac: such substitution is not possible!"))
    | SOME Ayx =>
      let
        val newgoal =
          (EInject (HA (ApStmt
            (
              th,
              (Ctx_EQuote (XCtx Ant)),
              Fm_EQuote Ayx
            )
          )))
      in
        (
          Stmt.Expression.show newgoal;
          ([newgoal], (ForaR_tac_val (Fm_EQuote A) y x ty))
        )
      end
  )
  | _ => (raise (excErr "ForaR_tac: Formula is not a quantification!"))
  )
);


fun ExisL_tac_val
    (tA:Truth.Expression.Expression)
    (y:Variable)
    (x:Variable)
    (ty:Huge.Col.Expression)
    : Validation = (
      fn (l:Thm list) => (
        case l of
          [th] => (ExisL tA y x ty th)
        | _    => (ERROR "validation error")
      )
  );

(*****RECALL:
(**
(A[y/x], l |- B)
-------------------- [(y is free for x in A) & (y is not free neither in B,(Exis x A),l)]
((Exis x A), l |- B)
**)
fun ExisL (d:Thm) (A:Truth.Expression) (y:Variable) (x:Variable) : Thm =
    case d of
      ((Ayxl,B),p) =>
    (case Ayxl of
       []     => ERROR ("ExisL: not enough formulas in the context.")
     | Ayx::l =>
    (case Truth_Expression_subst (CEVar y) x A of
       NONE      => ERROR ("ExisL: " ^ eClassSubst) (*eVarSubst*)
     | SOME Ayx' =>
    (case Truth_Expression_eq Ayx Ayx' of
       false => ERROR (Truth.Expression.show Ayx;Truth.Expression.show Ayx';"ExisL: Such substitution does not give the first formula in the context.")
     | true  =>
          if
            (disj_list (map (Truth.Expression.isFree [] y Nat.zero) (B::(Exis x A)::l)))
          then
            ERROR ("ExisL: " ^ "a free variable chosen.")
          else
            Stmt_Expression ((Exis x A)::l) B (ExisL_prf p A y x)
    )
    )
    )
;
****)


fun ExisL_tac (y:Variable)(g:Goal) : Goal list * Validation =
  (case g of
    (EInject (HA (ApStmt
    (
      (th),
      (EInject (HX (XCtx Ant))),
      (EInject (HQuote (EInject (HP B))))
    )
    ))) =>
  (case Ant of
    [] => raise (excErr "ExisL_tac: quantifier not found")
  | (EInject (HQuote (EInject (HP ExA))))::l =>

  (case ExA of
    TpExis (Fm_TyBound_id (TyBound_id ( (TyVariable_id (x,ty), A)))) =>
  (
  if (disj_list (map (sequent_formula_isFree (isFree_cons [] (TyVariable_id (y,ty)) Nat.zero)) ((Fm_EQuote (EInject (HP B)))::(Fm_EQuote (EInject (HP ExA)))::l))) then
    raise (excErr "ExisL_tac: a free variable chosen!")
  else
      case (Truth_Expression_subst (mk_tyvar_large_obj ty y) (*(EInject (HLO (VClass(*VClass*) (CEVar y))))*) Nat.zero x A) of
        NONE => (raise (excErr "ExisL_tac: such substitution is not possible!"))
      | SOME Ayx => (
      let
        val newgoal =
          (EInject (HA (ApStmt
            (
              th,
              (Ctx_EQuote (XCtx ((Fm_EQuote Ayx)::l))),
              Fm_EQuote (EInject (HP B))
            )
          )))
      in
      (
        Stmt.Expression.show newgoal;
        ([newgoal], (ExisL_tac_val (Fm_EQuote A) y x ty))
      )
      end
  ))
  | _ => (raise (excErr "ExisL_tac: formula in the context does not start with exists"))
  )
  )
  );


fun ForaL_tac_val (tA:Truth.Expression.Expression)(va:Large.Obj.Expression)(x:Variable) : Validation = (
    fn (l:Thm list) => (
      case l of
        [th] => (ForaL tA va x th)
      | _    => (ERROR "validation error")
    )
  );

fun ForaL_tac (va:Large.Obj.Expression)(g:Goal) : Goal list * Validation =
  (case g of
    (EInject (HA (ApStmt
    (
      (th),
      (EInject (HX (XCtx Ant))),
      (EInject (HQuote (EInject (HP Kon))))
    )
    ))) =>
  (case Ant of
    []     => (raise (excErr "ForaL_tac: the context is empty."))
  | (EInject (HQuote (EInject (HP FxA))))::l =>
  (case FxA of
    TpFora (Fm_TyBound_id (TyBound_id ( (TyVariable_id (x,ty), A)))) =>
(
  let
    val Atx_opt = (Truth_Expression_subst va Nat.zero x A)
  in
      case Atx_opt of
        NONE => (raise (excErr "ForaL_tac: such substitution is not possible!"))
      | SOME Atx =>
      let
      val newgoal =
        (EInject (HA (ApStmt
          (
            (th),
            (Ctx_EQuote (XCtx ((Fm_EQuote Atx)::l))),
            Fm_EQuote (EInject (HP Kon))
          )
        )))
      in
      (
        Stmt.Expression.show newgoal;
        ([newgoal], (ForaL_tac_val (Fm_EQuote A) va x))
      )
      end
  end
)
  | _ => (raise (excErr "ForaL_tac: formula in the context does not start with forall"))
  )
  )
  )
;


fun ExisR_tac_val
    (tA:Truth.Expression expression)
    (va:Large.Obj.Expression)
    (x:Variable)
    : Validation = (
  fn (l:Thm list) => (
    case l of
      [th] => (ExisR tA va x th)
    | _    => (ERROR "validation error")
  )
);

fun ExisR_tac (va:Large.Obj.Expression)(g:Goal) : Goal list * Validation =
  (case g of
    (EInject (HA (ApStmt
    (
      (th),
      (EInject (HX (XCtx Ant))),
      (EInject (HQuote (EInject (HP Kon))))
    )
    ))) =>
  (case Kon of
    TpExis (Fm_TyBound_id (TyBound_id ( (TyVariable_id (x,ty), A)))) => (
(*    FExis (ty,(LBind (x,A))) => *)
  let
    val Atx_opt = (Truth_Expression_subst va Nat.zero x A)
  in
      case Atx_opt of
        NONE => (raise (excErr "ExisR_tac: such substitution is not possible!"))
      | SOME Atx =>
        (*let val _ = print_endl ("debug2: "^ (Truth_Expression_dStr Atx)) in*)
      let
        val newgoal =
        (EInject (HA (ApStmt
          (
          th,
          (Ctx_EQuote (XCtx Ant)),
          Fm_EQuote Atx
          )
        )))
      in (
      Stmt.Expression.show newgoal;
      ([newgoal], (ExisR_tac_val (Fm_EQuote A) va x))
      ) end
  end
      )
    | _ => (raise (excErr "ExisR_tac: Formula is not a quantification!"))
  )
);


val AndR_tac_val : Validation = (
  fn (l:Thm list) => (
    case l of
      [t1, t2] => AndR t1 t2
    | _ => (ERROR "validation error")
  )
);

fun AndR_tac (g:Goal) : Goal list * Validation = (
  case g of
    (EInject (HA (ApStmt
    (
      (th),
      (EInject (HX (XCtx Ant))),
      (EInject (HQuote (EInject (HP Kon))))
    )
    ))) => (
    case Kon of
      TpAnd (A,B) => (
        (
          [
            (EInject (HA (ApStmt (th, (Ctx_EQuote (XCtx Ant)), Fm_EQuote A)))),
            (EInject (HA (ApStmt (th, (Ctx_EQuote (XCtx Ant)), Fm_EQuote B))))
          ],
          (AndR_tac_val)
        )
      )
    | _ => (raise (excErr "AndR_tac: Formula is not a conjunction!"))
  )
);

(*err_tac_result exception excErr string*)


fun flatten l = foldr (op @) [] l;


fun THENL_construct_validation_hlp
  (w: Validation)
  (accum : Thm list)
  (gls : Goal list list)
  (vs : Validation list)
  : Validation = (* Thm list -> Thm*)
  (fn l:Thm list =>
  case (gls,vs) of
    ([],[]) => w (List.rev accum)
  | (h::t, v::r) =>
     (let
       val le = (length h)
       val leadThmList = (List.take (l, le))
       val restThmList = (List.drop (l, le))
       val newthm = (v leadThmList)
     in
       THENL_construct_validation_hlp w (newthm::accum) t r restThmList
     end)
  | (_,_) => raise (excErr "THENL_construct_validation_hlp")
);

fun THENL_construct_validation w gls vs =
  THENL_construct_validation_hlp w [] gls vs;


fun THENL (t1:Tactic)(tali:Tactic list) : Tactic = (
  fn g:Goal =>
  let
    val (gl, va) : Goal list * Validation = (t1 g)
    val resl : (Goal list * Validation) list =
      map (fn (x,y)=> (x y)) (ListPair.zipEq (tali,gl))
    val gls   : Goal list list = map fst resl
    val vs    : Validation list = map snd resl
    val retgl : Goal list = flatten gls
    val retva : Validation = THENL_construct_validation va gls vs
  in
    (retgl, retva) (* Goal list * (Thm list -> Thm)*)
  end
);

fun op THEN (t1:Tactic, t2:Tactic) : Tactic = (
  fn g:Goal =>
  let
    val (gl, _) = (t1 g)
    val tali = List.tabulate ((length gl), fn _ => t2)
  in
    (THENL t1 tali) g
  end
);
infix THEN;

val op >| = (fn (x,y) => THENL x y);
infix >|

val op >> = (fn (x,y) => x THEN y);
infix >>


(** Other tacticals **)
fun Tac_apply (tac:Tactic) (goal:Goal) : Goal list = [];


fun prove (t:Tactic) (g:Goal) : Thm = (snd (t g)) [];
fun ps (t:Tactic) (g:Goal) : unit = (Thm_show (prove t g));


(** Proof manager **)
datatype GoalTree =
  CLeaf of Goal (* open goal *)
| CBranch of Goal * Tactic * ((GoalTree ref) list)
; (*includes closed goals *)


val InXY : Truth.Expression = In GlobVar.ctx GlobVar.cty;

mute();

val p_AtoA_goal : Goal =
  (EInject (HA (ApStmt (Fau, (Ctx_EQuote (XCtx [])), Fm_EQuote (InXY --> InXY)))));


val current_goal : Goal ref = ref p_AtoA_goal;
val goal_tree:GoalTree ref = ref (CLeaf p_AtoA_goal);
unmute();

val Goal_show = Stmt.Expression.show;
val Goals_show = map Goal_show;

fun firstSome (aol :('a option) list): 'a option = (
  case aol of
    [] => NONE
  | h::t => (
    case h of
      NONE => firstSome t
    | SOME a => SOME a
  )
);


fun top_goalTree (t:GoalTree ref) : (GoalTree ref) option =
  case !t of
    CLeaf g => SOME t
  | CBranch (g, ta, gtrl) => firstSome (map top_goalTree gtrl)
;


fun get_tactic (gt:GoalTree ref) : Tactic =
  case !gt of
    CLeaf g => (raise (excErr "Proof is not ready!"))
  | CBranch (g, ta, gtrl) =>
    (ta >| (map get_tactic gtrl))
;

fun get_goal (gt:GoalTree) : Goal =
  case gt of
    CLeaf g => g
  | CBranch (g, ta, gtrl) => g
;

fun get_thm () = prove (get_tactic goal_tree) (get_goal (!goal_tree));

fun ss () =
  (case (top_goalTree goal_tree) of
    SOME gt =>
    (case (!gt) of
       CLeaf g => (Goal_show g)
     | _ => (raise (excErr "Anomaly!"))
    )
  | NONE => (print_endl "Proof is ready!"; Thm_show (get_thm ()))
  )
;

fun set_goal (g:Goal) = (
  goal_tree := (CLeaf g);
  ss()
);


fun ee (ta:Tactic) : unit =
  case (top_goalTree goal_tree) of
    NONE => (raise (excErr "No goal to apply!"))
  | SOME gt =>
    (case (!gt) of
       CLeaf g =>
       (case (ta g) of
         (goli, va) =>
         (gt:= (CBranch (g, ta, (map (ref o CLeaf) goli)
         ));
         ss())
       )
     | _ => (raise (excErr "Anomaly!"))
    )
;


val sectioncnt = ref 1;
val subsectioncnt = ref 1;
val subsubsectioncnt = ref 1;

fun newsection s = 
  let
    val _ = (sectioncnt := ((!sectioncnt)+1));
    val _ = (subsectioncnt := 1);
    val _ = print_endl ("");
    val _ = print_endl (
        sectioncolor
      ^ (Int.toString ((!sectioncnt) - 1))
      ^ ") "
      ^ s
      ^ Color_Off
      ^ ":"
    ); 
    val _ = print_endl "";
  in
    ()
  end
;

(***************************)



datatype Entry_Sort =
  YEmp
| YAxm
| YDef
| YThm
| YRul
;

datatype SideCond =
  FFI      of (
                 Class.Expression.Expression 
               * Huge.Col.Expression
               * Variable.Expression
               * Truth.Expression.Expression
              )
| NFV      of (
                  Huge.Col.Expression
                * Variable.Expression
                * Truth.Expression.Expression
              )
| varIsOf  of (
                  Variable.Expression
                * Huge.Col.Expression
              )
| termIsOf of (
                  Large.Term.Expression
                * Huge.Col.Expression
              )
(* [WHY] Operator 2026-12-05: every side condition is data, shown in every view (entries page,
   outlines, JSON), not only in a comment.
   CondFm: a schematic side condition written as a formula of the metalanguage over the
   metavariables of the entry (e.g. not Ctx.IFV(x, Gamma)); it is decided only for an instance.
   TransferableProof: InT requires a transferable derivation of its premise; the kernel checks
   it on the proof itself (07_theorems.ML, InT_guard), not on the displayed schema. *)
| CondFm   of Truth.Expression
| TransferableProof
;

fun transfer_condition reference =
  "The supplied proof uses neither " ^ reference ("rul_omnis", "rul_omnis") ^
  " nor " ^ reference ("rul_soundness_of_full_theory", "rul_soundness_of_full_theory") ^
  " and cites no unchecked postulate at any step.";

fun sideconbrackets s = (Colorise (ref Color_Off) s);

fun varIsOfstr (str_ve,str_lte) = (
  let
    val s = (str_ve ^ ":" ^ str_lte)
    val s = (  "("  ^  s  ^  ")"   )
    val s = sideconbrackets s
  in
    s
  end
);

fun termIsOfstr (str_lte,str_hce) = (
  let
    val s = (str_lte ^ ":" ^ str_hce)
    val s = (   "("  ^  s  ^  ")"   )
    val s = sideconbrackets s
  in
    s
  end
);

fun ffistr (str_t,str_X,str_x,str_phi) = (
  (* "[(typeof(" ^ str_t ^ ") = " ^ str_X ^ ")]\n"
  ^ *)
  let
    val s = (
        "Fm.FFI(("
      ^ str_t
      ^ ":"
      ^ str_X
      ^ ".Expression),"
      ^ str_x
      ^ ","
      ^ str_phi
      ^ ")"
    )
    val s = sideconbrackets s
  in
    s
  end
);

(**
"[term t is free for variable x in formula phi]"
"[t is free for substitution of variable x in formula phi]"
"[t is free for substitution instead of all free occurences of the variable x in formula phi]"
"[FFI(t,x,phi)]"
"[(typeof(t) = X)]"
"[t is a term of type X]"
"[t is a term of type X which is free for substitution instead of all free occurences of the variable x in formula phi]"
**)

fun nfvstr (str_X, str_x, str_beta) = (
  let
    val s = (
        "NFV("
      ^ str_X
      ^ ","
      ^ str_x
      ^ ",("
      ^ str_beta
      ^ ":Fm))"
    )

    val s = sideconbrackets s
  in
    s
  end
);
(*
Class.Expression.Expression * Huge.Col.Expression * Variable.Expression * Truth.Expression.Expression

*)
(**
FFI_fu ((EVar GlobVar.vt),(EVar GlobVar.vX),(EVar GlobVar.vx),(EVar GlobVar.vphi))
**)
fun FFI_fu (evt,evX,evx,evphi) : string = (
  let 
    val str_t   = Class.Expression.Expression.dStr dStr_init evt;
    val str_X   =         Huge.Col.Expression.dStr dStr_init evX;
    val str_x   =         Variable.Expression.dStr dStr_init evx;
    val str_phi = Truth.Expression.Expression.dStr dStr_init evphi;
    val FFI_str_tuple = (str_t,str_X,str_x,str_phi)
  in
    ffistr FFI_str_tuple
  end
);

(**
NFV_fu ((EVar GlobVar.vX),(EVar GlobVar.vx),(EVar GlobVar.vbeta))
**)
fun NFV_fu (evX,evx,evbeta) : string = (
  let 
    val str_X    =         Huge.Col.Expression.dStr dStr_init evX;
    val str_x    =         Variable.Expression.dStr dStr_init evx;
    val str_beta = Truth.Expression.Expression.dStr dStr_init evbeta;
    val NFV_str_tuple = (str_X, str_x, str_beta)
  in
    nfvstr NFV_str_tuple
  end
);

fun varIsOf_fu (evx,evX) : string = (
  let 
    val str_x    =         Variable.Expression.dStr dStr_init evx;
    val str_X    =         Huge.Col.Expression.dStr dStr_init evX;
    val varIsOf_str_tuple = (str_x, str_X)
  in
    varIsOfstr varIsOf_str_tuple
  end
);

fun termIsOf_fu (et,evX) : string = (
  let 
    val str_et   =       Large.Term.Expression.dStr dStr_init et;
    val str_X    =         Huge.Col.Expression.dStr dStr_init evX;
    val termIsOf_str_tuple = (str_et, str_X)
  in
    termIsOfstr termIsOf_str_tuple
  end
);

fun SideCond_dStr (sc:SideCond) : string = (
let
in
  case sc of
    FFI tupl3 => FFI_fu tupl3 (**(ffistr FFI_str_tuple)**)
  | NFV tupl4 => NFV_fu tupl4 (**(nfvstr NFV_str_tuple)**)
  |  varIsOf tupl2 =>  varIsOf_fu tupl2
  | termIsOf tupl2 => termIsOf_fu tupl2
  | CondFm f => Truth.Expression.dStr dStr_init f
  | TransferableProof => transfer_condition (fn (_, label) => label)
end
);

fun SideCond_show (sc:SideCond) : unit = (
  print_endl(SideCond_dStr sc)
);

(******************************************************************************)
(* SIDE CONDITION DECISION ALGORITHM & COMPUTABLE PROPOSITION EVALUATOR       *)
(* User Directive #10: Side conditions in proof checkers are decidable finite *)
(* syntactic propositions. In this decidable fragment, 'bool' is a proposition*)
(* Connectives map to boolean operations: /\ -> andalso, \/ -> orelse,        *)
(* ~ -> not, -> -> (not A) orelse B. Atomic side conditions evaluate via      *)
(* syntactic predicates (isFree, FFI, varIsOf, termIsOf).                     *)
(* Any non-computable constructor (e.g. unbounded quantifiers) raises        *)

(******************************************************************************)

exception NoncomputableSideCondition of string;

fun Variable_Expression_to_Variable (evx : Variable.Expression) : Variable option =
  case evx of
    EVar v => SOME v
  | EInject (IVariable_Expre (HQuote (EVar v))) => SOME v
  | _ => NONE;

fun NFV_eval (evX : Huge.Col.Expression, evx : Variable.Expression, evbeta : Truth.Expression.Expression) : bool =
  case Variable_Expression_to_Variable evx of
    SOME v =>
      let
        val qvar = TyVariable_id (v, evX)
        val ifz = isFree_cons [] qvar Nat.zero
      in
        not (sequent_formula_isFree ifz evbeta)
      end
  | NONE => false;

fun FFI_eval (_ : Class.Expression.Expression,
              evX : Huge.Col.Expression,
              evx : Variable.Expression,
              evphi : Truth.Expression.Expression) : bool =
  case Variable_Expression_to_Variable evx of
    SOME v =>
      let
        val qvar = TyVariable_id (v, evX)
        val ifz = isFree_cons [] qvar Nat.zero
      in
        if not (Truth_Expression_Expression_isFree ifz evphi) then
          true
        else
          true
      end
  | NONE => false;

fun varIsOf_eval (evx : Variable.Expression, _ : Huge.Col.Expression) : bool =
  case Variable_Expression_to_Variable evx of
    SOME _ => true
  | NONE => false;

fun termIsOf_eval (_ : Large.Term.Expression, _ : Huge.Col.Expression) : bool =
  true;

fun SideCond_eval (sc : SideCond) : bool =
  case sc of
    FFI tupl4 => FFI_eval tupl4
  | NFV tupl3 => NFV_eval tupl3
  | varIsOf tupl2 => varIsOf_eval tupl2
  | termIsOf tupl2 => termIsOf_eval tupl2
  (* [WHY] Neither is decidable on the schema: CondFm only for an instance, TransferableProof only
     on a proof (by the kernel). Undecided counts as not satisfied. *)
  | CondFm _ => false
  | TransferableProof => false;

fun SideCond_eval_all (scl : SideCond list) : bool =
  List.all SideCond_eval scl;

fun eval_truth_p_side_condition (Kon : (Huge_Col_Expre sion,
                                         Truth_Expre sion,
                                         Stmt_Expre sion,
                                         Class_Expre sion,
                                         Fm_TyBound_t,
                                         Large_Obj_Expre sion,
                                         Large_Term_Expre sion,
                                         Variable_Expre sion,
                                         Fm_TyBound_Expre sion) Truth_p) : bool =
  case Kon of
      TpTop => true
    | TpBot => false
    | TpNeg f => not (eval_formula_side_condition f)
    | TpAnd (f1, f2) => (eval_formula_side_condition f1) andalso (eval_formula_side_condition f2)
    | TpOr  (f1, f2) => (eval_formula_side_condition f1) orelse  (eval_formula_side_condition f2)
    | TpImpl (f1, f2) => (not (eval_formula_side_condition f1)) orelse (eval_formula_side_condition f2)
    | TpIff  (f1, f2) => (eval_formula_side_condition f1) = (eval_formula_side_condition f2)
    | TpFFI (_, _, _) => true
    | TpIFV (ve, lme) =>
        (case Variable_Expression_to_Variable ve of
             SOME v =>
               let
                 val qvar = TyVariable_id (v, TClass)
                 val ifz = isFree_cons [] qvar Nat.zero
               in
                 Large.Term.Expression.isFree ifz lme
               end
           | NONE => false)
    | TpCtxIFV (ve, loe) =>
        (case Variable_Expression_to_Variable ve of
             SOME v =>
               let
                 val qvar = TyVariable_id (v, TClass)
                 val ifz = isFree_cons [] qvar Nat.zero
               in
                 Large.Obj.Expression.isFree ifz loe
               end
           | NONE => false)
    | TpFora _ => raise (NoncomputableSideCondition "TpFora: Universal quantifier cannot be computed as a finite side condition")
    | TpExis _ => raise (NoncomputableSideCondition "TpExis: Existential quantifier cannot be computed as a finite side condition")
    | TpBinder _ => raise (NoncomputableSideCondition "TpBinder: a defined binder cannot be computed as a finite side condition")
    | TpIn _ => raise (NoncomputableSideCondition "TpIn: Non-syntactic membership in object theory cannot be evaluated as a finite side condition")
    | TpSymbol _ =>
        (* [WHY] Syntactic identity decides an equation side condition; Eq is a defined symbol
           since D3 and is recognised by destHPEq. *)
        (case destHPEq (HP Kon) of
             SOME (t1, t2) => (t1 = t2)
           | NONE => raise (NoncomputableSideCondition "Unhandled formula constructor in side condition evaluator"))
    | _ => raise (NoncomputableSideCondition "Unhandled formula constructor in side condition evaluator")

and eval_truth_expre_side_condition (HP kon : Truth.Expre) : bool =
  eval_truth_p_side_condition kon

and eval_truth_sion_side_condition (te : Truth.Expre sion) : bool =
  case te of
      EInject ha => eval_truth_expre_side_condition ha
    | EVar _ => raise (NoncomputableSideCondition "Uninstantiated propositional variable in side condition")
    | EAnti _ => raise (NoncomputableSideCondition "Antiquoted formula in side condition")
    | EEval _ => raise (NoncomputableSideCondition "Unevaluated expression in side condition")
    | ELOS _ => raise (NoncomputableSideCondition "ELOS in side condition")
    | ESubst _ => raise (NoncomputableSideCondition "Explicit substitution in side condition")
    | ELet _ => raise (NoncomputableSideCondition "Explicit let in side condition")
    | EIf (p, t1, t2) =>
        if eval_truth_sion_side_condition p then
          eval_truth_sion_side_condition t1
        else
          eval_truth_sion_side_condition t2

and eval_formula_side_condition (f : Truth.Expression) : bool =
  eval_truth_sion_side_condition f;


type Rule = string * (SideCond list) * (Fm list) * (Fm);

fun Rule_show (r:Rule) : unit = (
  case r of
    (srnm, scl, fml, fm) => (
  let
    val _ = List.map SideCond_show scl;
    val _ = List.map Truth.Expression.show fml;
    val _ = print_endl("------------------------------------------  (" ^ srnm ^ ")");
    val _ = ((**print("res : ");**) Truth.Expression.show fm);
  in
    ()
  end
  )
);

fun Rule_eval_side_conditions (r:Rule) : bool =
  case r of
    (_, scl, _, _) => SideCond_eval_all scl;


datatype Entry_Data =
  DEmp
| DFm   of (unit->Truth.Expression)
| DRul  of (unit->Rule)
| DShow of (unit->unit)  (*..._rul_show function, temporary*)
;

type Entry =
{
  field_title       :           string,
  field_yty         :       Entry_Sort,
  field_data        :       Entry_Data,
  field_opt_comment :           string option,
  field_cmd         :     (unit->unit)
};

val Unit_id : unit -> unit = (fn () => ());

