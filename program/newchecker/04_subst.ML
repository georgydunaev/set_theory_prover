(**
  program/newchecker/04_subst.ML
  Component lines 6384..8343 of newchecker architecture.
**)

(**** Parafernalia ****)
val conj_list : bool list -> bool =
 foldr (fn (x,y) => x andalso y) true
;

val disj_list : bool list -> bool =
 foldr (fn (x,y) => x orelse y) false
;

(*********************************)
(******** isFree function ********)
(*********************************)

fun isFree_cons x1 x2 x3 : isFree.state =
{
  field_bovar    = x1,
  field_x        = x2,
  field_aqtcnt   = x3
};
(*
val isFree_init : isFree.state = ifz_cons [] [] Nat.zero;
*)
(* Double check: *)
(* Polymorphic function: *)
fun TLBound_isFree (et:Huge.Col.Expression(*Type*))(*expected type*)
  (a_isFree : isFree.state -> ''a -> bool)
  (ifz:isFree.state)
(*
  (bovar : BoundVars)
  (x:TyVariable)
  (aqtcnt:Nat.t)
*)
  (B:(''a LBound))
  : bool
=
let
  val (bovar: BoundVars) = (#field_bovar ifz)
  val (x:TyVariable) = (#field_x ifz)
  val (aqtcnt:Nat.t) = (#field_aqtcnt ifz)
in
(
  case x of
        (*(namelvl (na,lvl,h), ty) =>*)
    TyVariable_id (w, ty) =>
  (
  case B of
(*    LBind (namelvl (v,no,h),f) => *)
(* "(LBind ,,,)" === "(LBound_id ((**AnyBind**) ... ))"  *)
    (LBound_id ((**AnyBind**)  ((LVariable_id v), f))) =>
(
      if ((Variable_eq w v) andalso (et = ty)) then
        false
      else
        (a_isFree
(*(isFree_cons ((namelvl (v,no,h),et)::bovar) x (aqtcnt:Nat.t))*)
(isFree_cons ((TyVariable_id (v,et))::bovar) x (aqtcnt:Nat.t))
         f) (**DOUBLE CHECK!: no instead of aqtcnt**)
    )
))
end;

fun LBound_isFree ifz = TLBound_isFree TClass ifz;

(*fstExpression_isFree*)
(**
type isFree.state =
{
  field_bovar : BoundVars,
  field_x:TyVariable_WEXPRESSION,
  field_aqtcnt:Nat_t
};
**)

fun sion_isFree
  (a_Expre_isFree : isFree.state -> ''a_expre -> bool)
  (ifz:isFree.state)
  (at:''a_expre sion)
  : bool =
let
  val (bovar: BoundVars) = (#field_bovar  ifz)
  val (x:TyVariable) = (#field_x      ifz)
  val (aqtcnt:Nat.t) = (#field_aqtcnt ifz)
  val TyVariable_id (w,ty) = x
in
  case at of
    EVar    (v:Variable) =>
         (* [EVar] at this level denotes a variable of the element type.
            [WHY] Only the NAME is compared (the comment used to say "name and type"):
            an EVar carries no type here, so a same-named variable of another type also
            counts as free.  This over-approximates freeness, which is the safe direction
            for capture and eigenvariable checks. *)
         (Variable_eq v w)
  | EInject (ha:''a_expre) =>
         (a_Expre_isFree ifz ha)
  | EAnti   (att) =>
         (* Nested quotation: free variables inside the antiquotation
            cannot be inspected with this rank-1 traversal.  Report a
            possible occurrence rather than crashing; this over-approximation
            is sound for capture/eigenvariable checks (TKT-004). *)
         true
  | EEval   (att) =>
         true
  | ELOS va =>
      (Large.Obj.Expression.isFree (ifz:isFree.state) va)
  | ESubst (ct, va, v) =>
      (* In [ESubst (ct, va, v)], [v] (at type TClass) is bound in [ct] and
         substituted with [va]. Therefore, [w] is free in the substitution if
         and only if [w] occurs free in [va], or [w] occurs free in [ct]
         without being shadowed by [v]. *)
      ((Large.Obj.Expression.isFree (ifz:isFree.state) va)
         orelse
       (if (Variable_eq w v) andalso (ty = TClass) then
          false
        else
          sion_isFree a_Expre_isFree ifz ct))
  | ELet (ct, va, v) =>
      (* In [ELet (ct, va, v)], [v] (at type TClass) is bound in [ct] and
         substituted with [va]. Therefore, [w] is free in the substitution if
         and only if [w] occurs free in [va], or [w] occurs free in [ct]
         without being shadowed by [v]. *)
      ((Large.Obj.Expression.isFree (ifz:isFree.state) va)
         orelse
       (if (Variable_eq w v) andalso (ty = TClass) then
          false
        else
          sion_isFree a_Expre_isFree ifz ct))
  | EIf (p, t1, t2) =>
      ((Truth.Expression.isFree ifz p)
         orelse
       (sion_isFree a_Expre_isFree ifz t1)
         orelse
       (sion_isFree a_Expre_isFree ifz t2))
end;

fun expre_isFree
  (a_expression_isFree:isFree.state->''a_expression->bool)(*new*)
  (ifz:isFree.state)
  (hec:''a_expression expre)
  : bool = (
  case (hec:''a_expression expre) of
    HQuote ( ei : ''a_expression) =>
      (a_expression_isFree ifz ei)
  | HSubst _ => true
      (*sion_isFree Variable.Expre.isFree ifz ei*)
(****
  | HVar    ( ev : Variable_Expre sion) =>
      ((sion_isFree Variable.Expre.isFree) ifz ev) 
  | HLazy   (eel : ''a_expression expre sion expre sion) =>
         (ERROR "expre_isFree: not yet implemented(1)")
(*
  | _ => (ERROR "expre_isFree: not yet implemented(2)")
*)
****)
);

fun Expression_isFree
  (a_expression_isFree:isFree.state->''a_expression-> bool)
  (ifz:isFree.state)
  (aee:''a_expression expression)
  : bool =
  let
    fun a_expression_expre ifz aeh =
      expre_isFree a_expression_isFree ifz aeh
  in
    (sion_isFree a_expression_expre ifz aee)
  end;

(* sndExpression_isFree*)
(**oldcode
fun Expression_isFree (a_isFree : isFree.state -> ''a -> bool) (ifz:isFree.state) (at:''a expression) : bool =
  case at of
    EVar (v:Variable) => (raise (excErr "not yet implemented(1)"))
  | EInject (a:''a) => (a_isFree ifz a)
  (*(raise (excErr "not yet implemented(2)"))*)
  | EAnti (att:''a expression expression) =>
         (ERROR "not yet implemented(3)")
  | _ => (ERROR "not yet implemented(4)")
;
**)

fun Stmt_Expre_isFree (ifz:isFree.state)
  (HA hs:Stmt.Expre) : bool =
  case (hs) of
    ApStmt (th, tc, tf) =>
    (
      (Theory.Expression.isFree (ifz:isFree.state) th)
        orelse
      (Ctx.Expression.isFree (ifz:isFree.state) tc)
        orelse
      (Truth.Expression.isFree (ifz:isFree.state) tf)
    )
;

Stmt.Expre.isFree_ref := Stmt_Expre_isFree;

fun Stmt_Expression_isFree (ifz:isFree.state) es =
  (sion_isFree Stmt.Expre.isFree) ifz es;

Stmt.Expression.isFree_ref := Stmt_Expression_isFree;

(* Free-variable analysis for proof certificates.  A proof is treated as
   containing the typed variable whenever one of its embedded formulas,
   contexts, statements, objects, or bound variables does.  Axiom
   constructors whose arguments are class expressions are inspected with
   [Class.Expression.isFree]; this keeps the traversal total instead of
   raising on proof-carrying data (TKT-004). *)
(* A proof stored inside an expression is a deferred/antiquoted proof and
   cannot be inspected at rank 1; report it conservatively as free (TKT-006). *)
fun Prf_Expre_isFree (_:isFree.state) (_:Prf_Expre sion) : bool = true;

fun Prf_isFree (ifz:isFree.state) (Prf_id p : Prf) : bool =
  let
    val TyVariable_id (w, _) = (#field_x ifz)
    fun isV (v:Variable) = Variable_eq v w
    fun isLV (LVariable_id v) = isV v
    fun recPrf p = Prf_isFree ifz p
  in
    case p of
      PCheat_prf s => Stmt.Expression.isFree ifz s
    | PWeakening_prf (A, p) =>
        (Truth.Expression.isFree ifz A) orelse recPrf p
    | PWeak_prf (c, p) =>
        (Ctx.Expression.isFree ifz c) orelse recPrf p
    | PInCtx_prf (c, p) =>
        (Ctx.Expression.isFree ifz c) orelse recPrf p
    | PA0_prf v => isV v
    | PA1_prf (c, f1, f2) =>
        (Ctx.Expression.isFree ifz c) orelse (Truth.Expression.isFree ifz f1) orelse (Truth.Expression.isFree ifz f2)
    | PA2_prf (c, f1, f2, f3) =>
        (Ctx.Expression.isFree ifz c) orelse (Truth.Expression.isFree ifz f1) orelse (Truth.Expression.isFree ifz f2) orelse (Truth.Expression.isFree ifz f3)
    | PA3_prf (c, f1, f2) =>
        (Ctx.Expression.isFree ifz c) orelse (Truth.Expression.isFree ifz f1) orelse (Truth.Expression.isFree ifz f2)
    | PA4_prf (c, f1, f2) =>
        (Ctx.Expression.isFree ifz c) orelse (Truth.Expression.isFree ifz f1) orelse (Truth.Expression.isFree ifz f2)
    | PA5_prf (c, f1, f2) =>
        (Ctx.Expression.isFree ifz c) orelse (Truth.Expression.isFree ifz f1) orelse (Truth.Expression.isFree ifz f2)
    | PA6_prf (c, f1, f2) =>
        (Ctx.Expression.isFree ifz c) orelse (Truth.Expression.isFree ifz f1) orelse (Truth.Expression.isFree ifz f2)
    | PA7_prf (c, f1, f2) =>
        (Ctx.Expression.isFree ifz c) orelse (Truth.Expression.isFree ifz f1) orelse (Truth.Expression.isFree ifz f2)
    | PA8_prf (c, f1, f2, f3) =>
        (Ctx.Expression.isFree ifz c) orelse (Truth.Expression.isFree ifz f1) orelse (Truth.Expression.isFree ifz f2) orelse (Truth.Expression.isFree ifz f3)
    | PA9_prf (c, f1) =>
        (Ctx.Expression.isFree ifz c) orelse (Truth.Expression.isFree ifz f1)
    | PA10_prf (c, f1, f2) =>
        (Ctx.Expression.isFree ifz c) orelse (Truth.Expression.isFree ifz f1) orelse (Truth.Expression.isFree ifz f2)
    | PA11_prf (c, f1) =>
        (Ctx.Expression.isFree ifz c) orelse (Truth.Expression.isFree ifz f1)
    | PA12_prf (c, f1) =>
        (Ctx.Expression.isFree ifz c) orelse (Truth.Expression.isFree ifz f1)
    | PA13_prf c =>
        (Ctx.Expression.isFree ifz c)
    | PS1_prf (th, c, f, va, v) =>
        (Theory.Expression.isFree ifz th)
          orelse (Ctx.Expression.isFree ifz c)
          orelse (Truth.Expression.isFree ifz f)
          orelse (Large.Obj.Expression.isFree ifz va)
          orelse isV v
    | PCredo_prf p => recPrf p
    | POmnis_prf p => recPrf p
    | PHenkin_prf p => recPrf p
    | PMP_prf (p1, p2) => recPrf p1 orelse recPrf p2
    | PIdent_prf (th, f) =>
        (Theory.Expression.isFree ifz th)
          orelse (Truth.Expression.isFree ifz f)
    | PCut_prf (p1, p2) => recPrf p1 orelse recPrf p2
    | PAnd1L_prf (f, p) =>
        (Truth.Expression.Expression.isFree ifz f) orelse recPrf p
    | PAnd2L_prf (f, p) =>
        (Truth.Expression.Expression.isFree ifz f) orelse recPrf p
    | PAndR_prf (p1, p2) => recPrf p1 orelse recPrf p2
    | POr1R_prf (f, p) =>
        (Truth.Expression.Expression.isFree ifz f) orelse recPrf p
    | POr2R_prf (f, p) =>
        (Truth.Expression.Expression.isFree ifz f) orelse recPrf p
    | POrL_prf (p1, p2) => recPrf p1 orelse recPrf p2
    | PImplL_prf (p1, p2) => recPrf p1 orelse recPrf p2
    | PImplR_prf p => recPrf p
    | PNegL_prf (f, p) =>
        (Truth.Expression.Expression.isFree ifz f) orelse recPrf p
    | PNegR_prf p => recPrf p
    | PForaL_prf (A, va, x, p) =>
        (Truth.Expression.Expression.isFree ifz A)
          orelse (Large.Obj.Expression.isFree ifz va)
          orelse isV x orelse recPrf p
    | PExisR_prf (A, va, x, p) =>
        (Truth.Expression.Expression.isFree ifz A)
          orelse (Large.Obj.Expression.isFree ifz va)
          orelse isV x orelse recPrf p
    | PForaR_prf (A, y, x, ty, p) =>
        (Truth.Expression.Expression.isFree ifz A)
          orelse (Huge.Col.Expression.isFree ifz ty)
          orelse isV y orelse isV x orelse recPrf p
    | PExisL_prf (A, y, x, ty, p) =>
        (Truth.Expression.Expression.isFree ifz A)
          orelse (Huge.Col.Expression.isFree ifz ty)
          orelse isV y orelse isV x orelse recPrf p
    | PComprAx_prf bphi =>
        TLBound_isFree TClass Truth.Expression.isFree ifz bphi
    | PEpsIndAx_prf K => Class.Expression.isFree ifz K
    | PPowSetAx_prf A => Class.Expression.isFree ifz A
    (** PREVIOUS (superseded by PKernelDef_prf of string * 'LVariable list per Fact 10):
    | PEqDef_prf (s, t) => isLV s orelse isLV t
    **)
    | PIffDef_prf (A, B) =>
        (Truth.Expression.isFree ifz A)
          orelse (Truth.Expression.isFree ifz B)
    (** PREVIOUS (superseded by PKernelDef_prf of string * 'LVariable list per Fact 10):
    | PSubDef_prf (A, B, x) =>
        isLV A orelse isLV B orelse isLV x
    | PSetDef_prf (B, x) => isLV B orelse isLV x
    | PPowDef_prf (v, K) =>
        isLV v orelse (Class.Expression.isFree ifz K)
    | PUnivClassDef_prf x => isLV x
    | PTransDef_prf (A, B) => isLV A orelse isLV B
    | PHereditaryDef_prf (A, B, X) => isLV A orelse isLV B orelse isLV X
    | PPowerfulDef_prf (U, B) => isLV U orelse isLV B
    | PPairfulDef_prf (U, A, B) => isLV U orelse isLV A orelse isLV B
    | PTightDef_prf (U, B) => isLV U orelse isLV B
    | PUniverseDef_prf U => isLV U
    | PSemiSingletonDef_prf (s, x, y) => isLV s orelse isLV x orelse isLV y
    | PSemiSingletonSubclassDef_prf (s, A) => isLV s orelse isLV A
    | PNatModelDef_prf (M, n) => isLV M orelse isLV n
    **)
    | PKernelDef_prf (_, lvs) => List.exists isLV lvs
    | PLeftInSoundAx_prf (X, Y, Z) => isLV X orelse isLV Y orelse isLV Z
    | PRightInSoundAx_prf (X, Y, W) => isLV X orelse isLV Y orelse isLV W
    | PHeredityAx_prf (A, B) => isLV A orelse isLV B
    | PSizeLimAx_prf X => isLV X
    | PCardLessOrderAx_prf (A, B) => isLV A orelse isLV B
    | PPairSetAx_prf (A, B) => isLV A orelse isLV B
    | POmegaSetAx_prf => false
    | PIfTrueAx_prf (phi, A, B) =>
        (Truth.Expression.isFree ifz phi)
          orelse (Class.Expression.isFree ifz A)
          orelse (Class.Expression.isFree ifz B)
    | PIfFalseAx_prf (phi, A, B) =>
        (Truth.Expression.isFree ifz phi)
          orelse (Class.Expression.isFree ifz A)
          orelse (Class.Expression.isFree ifz B)
    | PVUniverseAx_prf => false
    | PTarskiAx_prf => false
    | PUnionSetAx_prf => false
    | PSigmaAx_prf (phi, t, _) => (Truth.Expression.isFree ifz phi) orelse (Class.Expression.isFree ifz t)
    | PSigmaClassAx_prf (a, t, _) => (Class.Expression.isFree ifz a) orelse (Class.Expression.isFree ifz t)
    | PZetaAx_prf (phi, t, _) => (Truth.Expression.isFree ifz phi) orelse (Class.Expression.isFree ifz t)
    | PZetaClassAx_prf (a, t, _, _) => (Class.Expression.isFree ifz a) orelse (Class.Expression.isFree ifz t)
    | PUniqDef_prf (phi, _, _) => Truth.Expression.isFree ifz phi
    | PExisUniqDef_prf (phi, _) => Truth.Expression.isFree ifz phi
  end
;

fun Small_Obj_Expre_isFree (ifz:isFree.state) (HSO sva:Small.Obj.Expre) : bool =
let
  val (bovar: BoundVars) = (#field_bovar  ifz)
  val (x:TyVariable) = (#field_x      ifz)
  val (aqtcnt:Nat.t) = (#field_aqtcnt ifz)
in
  case sva of
    SDpUnit        _ => false
  | SDpBool        _ => false
  | SDpString      _ => false
  | SDpSmall_Col   _ => false
  | SDpCtx         c => (   Ctx.Expression.isFree (ifz:isFree.state) c )

  | SDpTheory     th => (Theory.Expression.isFree (ifz:isFree.state) th)
  | SDpPrf         p => Prf_Expre_isFree ifz p
  | SDpRestr       r => (Restr.Expression.isFree (ifz:isFree.state)  r )
  | SDpStmt        s => ( Stmt.Expression.isFree  (ifz:isFree.state) s )
  (*
  | SDpTruth        f => ( Truth.Expression.isFree (ifz:isFree.state) f  )
  *)
  | SDpExpression loe => (Large.Obj.Expression.isFree (ifz:isFree.state) loe)
  | SDpDec    (t,ty) => (Class.Expression.isFree (isFree_cons bovar x ((Nat.succ aqtcnt):Nat.t)) t)
  (** andalso (Large_Type_isFree bovar x ((Nat.succ aqtcnt):Nat.t) ty) **)
end
;

Small.Obj.Expre.isFree_ref := Small_Obj_Expre_isFree;


fun Small_Obj_Expression_isFree (ifz:isFree.state) es =
  (sion_isFree Small.Obj.Expre.isFree) ifz es;

Small.Obj.Expression.isFree_ref := Small_Obj_Expression_isFree;


fun Large_Obj_Expre_isFree (ifz:isFree.state) (HLO va:Large.Obj.Expre) : bool =
let
  val (bovar : BoundVars) = (#field_bovar ifz)
  val (x:TyVariable) = (#field_x ifz)
  val (aqtcnt:Nat.t) = (#field_aqtcnt ifz)
in
  case va of (* Value is a collection of all syntax and simultaneously a part of it. *)
    VFamily _ => false (* the only family expression (FE_Id) carries no variables *)
  | VClass t => Class.Expression.isFree (ifz:isFree.state) t
  (* Deprecated VTyVa match arm retired in-place (Issue #1):
  | VTyVa (ve, hce) =>
      (* A typed variable occurs exactly when both its name and its
         ascribed type coincide with the queried typed variable. *)
      (case x of
         TyVariable_id (w, ty) =>
           (Variable_eq ve w) andalso (hce = ty))
  *)
  | VSmall_Obj (soe:Small.Obj.Expression) => Small.Obj.Expression.isFree ifz soe
  | VDec (t,ty) => (Class.Expression.isFree (isFree_cons bovar x ((Nat.succ aqtcnt):Nat.t)) t)
  | VTruth f => Truth.Expression.isFree ifz f
  | VClass_Expression _ =>
      (* Rank-1 traversal cannot inspect the embedded class-expression
         level; conservatively report a possible occurrence. *)
      true
  (** andalso (Large_Type_isFree (isFree_cons bovar x ((Nat.succ aqtcnt):Nat.t)) ty) **)
end
;

Large.Obj.Expre.isFree_ref := Large_Obj_Expre_isFree;

fun Large_Obj_Expression_isFree (ifz:isFree.state) es =
  (sion_isFree Large.Obj.Expre.isFree) ifz es;

Large.Obj.Expression.isFree_ref := Large_Obj_Expression_isFree;

fun Constructors_isFree
(Col_isFree) (Huge_Col_isFree)
(ifz:isFree.state)
(py:('Col,'Huge_Col) Constructors)
: bool =
  case py of
 (** U_WIP is a temporary "work in progress"
  type for debug purposes only: **)
    U_WIP s       => false
  (** stored: **)
  | UVoid         => false
  | UUnit         => false
  | UBool         => false
  | UNat          => false
  | UChar         => false
  | UString       => false
  (*...*)
  | UCtx          => false
  | UPrf          => false
  | URestr        => false
  (* etc... *)
  (** non-stored: **)
  | UStmt         => false
  | UTheory       => false
  | UUn (n:Nat.t) => false

  | UList (co:'Col) => Col_isFree ifz co
  | UBinaryProduct ((co1,co2):'Col * 'Col) =>
    ((Col_isFree ifz co1) orelse (Col_isFree ifz co2))
  | UExpression (lco:'Huge_Col) =>
    (Huge_Col_isFree ifz lco)
  | UVariable => false
  | UTyVariable => false
  | Us_Variable (lco:'Huge_Col) =>
    (Huge_Col_isFree ifz lco)
  | UTruth => false
  | UName => false
  | UType => false
  | UTerm => false
  | ULOE => false
;
fun Small_Col_Expre_isFree (ifz:isFree.state) (HSI (SYpConstructor py):Small.Col.Expre) : bool =
  Constructors_isFree
    Small.Col.Expression.isFree
    Huge.Col.Expression.isFree
    ifz py
;
(*
  case py of
    SYpTruth       => false
  | SYpClass      => false
  | SYpCtx        => false
  | SYpTheory     => false
  | SYpPrf        => false
  | SYpRestr      => false
  | SYpStmt       => false
*)



Small.Col.Expre.isFree_ref := Small_Col_Expre_isFree;

fun Small_Col_Expression_isFree (ifz:isFree.state) es =
  (sion_isFree Small.Col.Expre.isFree) ifz es;

Small.Col.Expression.isFree_ref := Small_Col_Expression_isFree;



fun Huge_Col_Expre_isFree (ifz:isFree.state) (HHI ty:Huge.Col.Expre) : bool =
  case ty of
    OpSet       => false
  | OpClass     => false
  | OpFamily    => false
  | OpSmall sty => Small.Col.Expression.isFree (ifz:isFree.state) sty
  | OpConstructor _ => false
  | _ => false
;

Huge.Col.Expre.isFree_ref := Huge_Col_Expre_isFree;

fun Huge_Col_Expression_isFree (ifz:isFree.state) es =
  (sion_isFree Huge.Col.Expre.isFree) ifz es;

Huge.Col.Expression.isFree_ref := Huge_Col_Expression_isFree;

fun Theory_Expre_isFree (ifz:isFree.state) (HI pth:Theory.Expre) : bool =
  case pth of
    IpTau => false
  | IpFau => false
  | IpEau => false
  | IpWau => false
;

Theory.Expre.isFree_ref := Theory_Expre_isFree;

fun Theory_Expression_isFree
  (ifz:isFree.state)
  es
  : bool =
  (sion_isFree Theory.Expre.isFree) ifz es;

Theory.Expression.isFree_ref := Theory_Expression_isFree;


fun Fm_LBound_isFree
  (ifz:isFree.state)
  (Fm_LBound_id pelb: Fm_LBound_t)
  : bool = (
    LBound_isFree
    (*REJ4 Truth.Expression.Expression.isFree*)
    Truth.Expression.isFree
    (ifz:isFree.state)
    pelb
);

fun LPredicate_isFree
  (ifz:isFree.state)
  (LPredicate_id lr:LPredicate.t)
  : bool =
  case lr of
    LTpDef (a:Truth_Expre sion LBound_t) =>
      LBound_isFree Truth.Expression.isFree (ifz:isFree.state) a
  | LTpEmb (b:Huge_Col_Expre sion) =>
      Huge.Col.Expression.isFree (ifz:isFree.state) b
;
val LPrediacte_isFree = LPredicate_isFree; (* typo alias *)



fun Class_Expre_isFree
  (ifz:isFree.state)
  (HC htp:Class.Expre)
  : bool =
  let
    val (bovar:BoundVars)  = (#field_bovar  ifz)
    val (x:TyVariable) = (#field_x      ifz)
    val (aqtcnt:Nat.t) = (#field_aqtcnt ifz)
  in
    case htp of
      Cpc => false
(*  | CEps (v, f) => if Variable_eq x v then false else (Truth.Expression.isFree bovar x f) *)
(*  | CKappa B => LBoundTruth.Expression.isFree bovar x B *)
(**previous
    | CpKappa B => (LPredicate.isFree ifz B)
**)
(**REJECTED1
(**older**)
    | CpKappa (EInject (HQuote B)) => (Fm_LBound_isFree ifz B)
**)
    | CpKappa B => (Fm_LBound_isFree ifz B)
    | CpEps B   => (Fm_LBound_isFree ifz B)
    | CpIota B  => (Fm_LBound_isFree ifz B)
(**REJECTED2
(**newer**)
  | CpKappa_new (
  (EInject (HLB (AnyBind
    (
      (EInject
        (LVariable_Expre_id
          (*(HName ... )*)
          (tmp_Name_EXPRESSION v)     
        )
      )
    , 
      f
    )
  )))
  )
 => false (**TODO!**)
**)


(**LBound_isFree Truth.Expression.isFree (ifz:isFree.state) B**)
(*CLam
    | CpLam t   => LBound_isFree Class_Expression_isFree (ifz:isFree.state) t  (* avoid *)
*)
(*
    | CpNone => false
    | CpAny  => false
*)
    | CpEmptySet => false
    | CpSingleton t  => Class.Expression.isFree (ifz:isFree.state) t
    | CpDom t  => Class.Expression.isFree (ifz:isFree.state) t
    | CpPower t  => Class.Expression.isFree (ifz:isFree.state) t
    | CpImage (t1,t2) => (
             (Class.Expression.isFree (ifz:isFree.state) t1)
      orelse (Class.Expression.isFree (ifz:isFree.state) t2)       )
    | CpUPair (t1,t2) => (
             (Class.Expression.isFree (ifz:isFree.state) t1)
      orelse (Class.Expression.isFree (ifz:isFree.state) t2)       )
    | CpOPair (t1,t2) => (
             (Class.Expression.isFree (ifz:isFree.state) t1)
      orelse (Class.Expression.isFree (ifz:isFree.state) t2)       )
    | CpValOf (t1,t2) => (
             (Class.Expression.isFree (ifz:isFree.state) t1) 
      orelse (Class.Expression.isFree (ifz:isFree.state) t2)       )
    | CpBinUnion (t1,t2) => (
             (Class.Expression.isFree (ifz:isFree.state) t1) 
      orelse (Class.Expression.isFree (ifz:isFree.state) t2)       )
    | CpBinInter (t1,t2) => (
             (Class.Expression.isFree (ifz:isFree.state) t1) 
      orelse (Class.Expression.isFree (ifz:isFree.state) t2)       )
    | CpUnion t  => Class.Expression.isFree (ifz:isFree.state) t
    | CpInter t  => Class.Expression.isFree (ifz:isFree.state) t
    | CpCard t  => Class.Expression.isFree (ifz:isFree.state) t
    | CpSymbol (_, _, vals) => List.exists (fn v => Large.Obj.Expression.isFree ifz v) vals
    | CpSets     => false
    | CpOn       => false
    | CpOmega    => false
  (** QUOTATION: Encoding the syntactic entities **)
    | CpEnc va => (Large.Obj.Expression.isFree
  (isFree_cons bovar x aqtcnt) va
  )
    | CpFV lme => (Large.Term.Expression.isFree ifz lme)
    | CpCtxFV xe => (Ctx.Expression.isFree ifz xe)
  end;

(* Free variables of a class expression.  [EVar] denotes a class-typed
   variable, so both the name and the class type must agree.  Antiquoted and
   evaluated subexpressions are traversed one quotation level. *)
fun Class_Expression_isFree
  (ifz:isFree.state)
  (t:Class.Expression)
  : bool =
  let
    val TyVariable_id (w, ty) = (#field_x ifz)
  in
    case t of
      (* [WHY] SOUNDNESS (#8109, external report 2026-11-28): a variable of a class expression is
         a class variable whatever type the query carries (Set, Void, ... are types of classes).
         With "andalso ty = TClass" the eigenvariable check of ForaR/ExisL was blind for
         ty = TSet, and (F, [] |- Bot) was derivable. *)
      EVar v          => Variable_eq v w
    | EInject ht      => Class_Expre_isFree ifz ht
    | EAnti ct        => Expression_isFree Class_Expression_isFree ifz ct
    | EEval ct        => Expression_isFree Class_Expression_isFree ifz ct
    | ELOS va         => Large.Obj.Expression.isFree ifz va
    | ESubst (ct, va, v) =>
        (Large.Obj.Expression.isFree ifz va)
          orelse
        (if (Variable_eq w v) andalso (ty = TClass) then
           false
         else
           Class_Expression_isFree ifz ct)
    | ELet (ct, va, v) =>
        (Large.Obj.Expression.isFree ifz va)
          orelse
        (if (Variable_eq w v) andalso (ty = TClass) then
           false
         else
           Class_Expression_isFree ifz ct)
    | EIf (p, t1, t2) =>
        (Truth.Expression.isFree ifz p)
          orelse (Class_Expression_isFree ifz t1)
          orelse (Class_Expression_isFree ifz t2)
  end
;

Class.Expression.isFree_ref := Class_Expression_isFree;

Theory.Expre.isFree_ref := Theory_Expre_isFree;

fun Theory_Expression_isFree (ifz:isFree.state) es =
  (sion_isFree Theory.Expre.isFree) ifz es;

Theory.Expression.isFree_ref := Theory_Expression_isFree;

(*** OLDCODE
fun Class_Expression_isFree (ifz:isFree.state) (t:Class.Expression) : bool =
  let
    val (bovar : BoundVars) = (#field_bovar ifz)
    val (x:TyVariable) = (#field_x ifz)
    val (aqtcnt:Nat.t) = (#field_aqtcnt ifz)
  in
  case x of
    (name q1, q2) =>
    (
    case t of
      EVar v =>
      (
        let
          val iaqtcnt = (Nat.toInt aqtcnt)
          val iq3     = (Nat.toInt q3)
        in
          case q2 of
            OpClass  => (Variable_eq (name q1) v)
          | _ => false
        end
      )
    | EAnti ct =>
    Expression_isFree Class_Expression_isFree (ifz:isFree.state) ct
    | EInject ht =>
        Class_Expre_isFree (ifz:isFree.state) (HC ht:Class.Expre)
    | ELOS va  => Large_Obj_Expression_isFree (ifz:isFree.state) va
    )
  end
;
**)

fun TLPredicate_isFree ty
(ifz:isFree.state)(LPredicate_id hp:LPredicate.t):bool =
  case hp of
    LTpDef (B:Truth_Expre sion LBound_t) =>
      TLBound_isFree ty Truth.Expression.isFree (ifz:isFree.state) B
  | LTpEmb (lce:Huge_Col_Expre sion) =>(* BAD CASE TODO *)
     Huge.Col.Expression.isFree ifz lce
;


fun Fm_TyBound_isFree (ifz:isFree.state) (b_vty_B:Fm_TyBound_t) : bool =
  case b_vty_B of
    Fm_TyBound_id (TyBound_id (vty, f)) =>
      if vty = (#field_x ifz) then false
      else Truth.Expression.isFree ifz f
;
(*as in (TLPredicate_isFree ty (ifz:isFree.state) B)*)

fun Truth_Expre_isFree (ifz:isFree.state)(HP A:Truth.Expre): bool =
  case A of
    TpBot => false
  | TpTop => false
  | TpNeg f => Truth.Expression.isFree (ifz:isFree.state) f
  | TpImpl (f1, f2) => ((Truth.Expression.isFree (ifz:isFree.state) f1) orelse (Truth.Expression.isFree (ifz:isFree.state) f2))
  | TpIff  (f1, f2) => ((Truth.Expression.isFree (ifz:isFree.state) f1) orelse (Truth.Expression.isFree (ifz:isFree.state) f2))
  | TpAnd  (f1, f2) => ((Truth.Expression.isFree (ifz:isFree.state) f1) orelse (Truth.Expression.isFree (ifz:isFree.state) f2))
  | TpOr   (f1, f2) => ((Truth.Expression.isFree (ifz:isFree.state) f1) orelse (Truth.Expression.isFree (ifz:isFree.state) f2))
  | TpFora b_vty_B =>
    Fm_TyBound_isFree (ifz:isFree.state) b_vty_B
  | TpExis b_vty_B =>
    Fm_TyBound_isFree (ifz:isFree.state) b_vty_B
  | TpUniq b_vty_B =>
    Fm_TyBound_isFree (ifz:isFree.state) b_vty_B
  | TpExisUniq b_vty_B =>
    Fm_TyBound_isFree (ifz:isFree.state) b_vty_B
  | TpEq (t1,t2) => (
      (Class.Expression.isFree (ifz:isFree.state) t1)
        orelse
      (Class.Expression.isFree (ifz:isFree.state) t2)
    )
(*
  | TpExists t => (Class.Expression.isFree bovar x t)
  | TpUnique t => (Class.Expression.isFree bovar x t)
*)
(*  | CQuoteTruth_Expression t => Truth.Expression.isFree (Variable.meta x) t*)
  | TpHolds s => Stmt.Expression.isFree (ifz:isFree.state) s   (* maybe add one meta? maybe better not *)
    (*FHolds (eTh, eG, eF) =>
    (
      (Class.Expression.isFree bovar x eTh)
        orelse
      (Class.Expression.isFree bovar x eG)
        orelse
      (Class.Expression.isFree bovar x eF)
    )*)
  | TpIn (t1,t2) => (
      (Class.Expression.isFree (ifz:isFree.state) t1)
        orelse
      (Class.Expression.isFree (ifz:isFree.state) t2)
    )
(*****
  | TpIs (t,p) => (
      (Class.Expression.isFree (ifz:isFree.state) t)
        orelse
      (LPredicate.isFree (ifz:isFree.state) (p:LPredicate))
    )
*****)
  | TpSet  t => (Class.Expression.isFree ifz t)
  | TpProper  t => (Class.Expression.isFree ifz t)
  | TpUniverse  t => (Class.Expression.isFree ifz t)
  | TpTrans  t => (Class.Expression.isFree ifz t)
  | TpHereditary  t => (Class.Expression.isFree ifz t)
  | TpPowerful  t => (Class.Expression.isFree ifz t)
  | TpPairful  t => (Class.Expression.isFree ifz t)
  | TpTight  t => (Class.Expression.isFree ifz t)  
  | TpInd    t => (Class.Expression.isFree ifz t)
  | TpOrd    t => (Class.Expression.isFree ifz t)
  | TpCard   t => (Class.Expression.isFree ifz t)
  

  | TpSingleton t => (Class.Expression.isFree ifz t)
  | TpFlat t => (Class.Expression.isFree ifz t)
  | TpConcentrated t => (Class.Expression.isFree ifz t)
  | TpFamily t => (Class.Expression.isFree ifz t)
  | TpSetValued t => (Class.Expression.isFree ifz t)
  | TpInjective t => (Class.Expression.isFree ifz t)
  | TpClassFunc t => (Class.Expression.isFree ifz t)
  | TpFunc t => (Class.Expression.isFree ifz t)
  | TpSub (t1,t2) => (
      (Class.Expression.isFree (ifz:isFree.state) t1)
        orelse
      (Class.Expression.isFree (ifz:isFree.state) t2)
    )
  | TpLess (t1,t2) => (
      (Class.Expression.isFree (ifz:isFree.state) t1)
        orelse
      (Class.Expression.isFree (ifz:isFree.state) t2)
    )
  | TpLessEq (t1,t2) => (
      (Class.Expression.isFree (ifz:isFree.state) t1)
        orelse
      (Class.Expression.isFree (ifz:isFree.state) t2)
    )
  | TpCF      n => false
  | TpFFI (t1, t2, ve) =>
      ((Large.Term.Expression.isFree ifz t1)
        orelse
       (Large.Term.Expression.isFree ifz t2)
        orelse
       (Variable.Expression.isFree ifz ve))
  | TpIFV (ve, lme) =>
      ((Variable.Expression.isFree ifz ve)
        orelse
       (Large.Term.Expression.isFree ifz lme))
  | TpCtxIFV (ve, loe) =>
      ((Variable.Expression.isFree ifz ve)
        orelse
       (Large.Obj.Expression.isFree ifz loe))
  | TpSymbol (_, _, vals) =>
      List.exists (fn v => Large.Obj.Expression.isFree ifz v) vals
  | TpClosure _ => false (** Sic! closure of formula. CLosure of Class is also possible!
  closure works only on the level, so it must be either fixed or deleted!
  **)
(***************
  | TpVal va  => Large.Obj.Expression.isFree (ifz:isFree.state) va
***************)
(*DEPRECATED
  | TpShift fs => Shift.isFree Truth.Expression.isFree (ifz:isFree.state) fs
*)
;

Truth.Expre.isFree_ref := Truth_Expre_isFree;

fun Truth_Expression_isFree (ifz:isFree.state) es =
  (sion_isFree Truth.Expre.isFree) ifz es;

Truth.Expression.isFree_ref := Truth_Expression_isFree;

(* Wire the expression-of-expression level used by statements and by the
   propositional rules in proof certificates.  Without this assignment the
   generated module keeps its default ([false]), which silently loses free
   occurrences in [Stmt.Expression.isFree] and [Prf_isFree] (TKT-004). *)
fun Truth_Expression_Expression_isFree
      (ifz:isFree.state) (e:Truth.Expression.Expression) : bool =
  Expression_isFree Truth.Expression.isFree ifz e;

Truth.Expression.Expression.isFree_ref :=
  Truth_Expression_Expression_isFree;


(**** THE DUPLICATE IS ABOVE?
fun Truth_Expression_LBound_isFree ifz bvf =
(LBound_isFree Truth_Expression_isFree (ifz:isFree.state) bvf)
;

fun LPredicate_isFree (ifz:isFree.state) (p:LPredicate) : bool =
  case p of
    LTpDef (bvf : Truth.Expression LBound) =>
    (Truth.Expression.LBound_isFree (ifz:isFree.state) bvf)
  | LTpEmb (ty  : Huge.Col.Expre sion) =>
    (Huge.Col.Expression.isFree (ifz:isFree.state) ty)
;
****)


(* no need
fun Fm2Truth_Expression (f:Fm) : Truth.Expression =
  case f of
;
*)

fun
 Ctx_isFree (ifz:isFree.state) (Gamma:Ctx) : bool =
let
  val (bovar : BoundVars) = (#field_bovar ifz)
  val (x:TyVariable) = (#field_x ifz)
  val (aqtcnt:Nat.t) = (#field_aqtcnt ifz)
in
   case Gamma of
     XCtx l =>
       (disj_list (List.map (Truth.Expression.isFree (ifz:isFree.state)) l) )
end
;

Ctx.isFree_ref := Ctx_isFree;

fun Ctx_Expression_isFree (ifz:isFree.state) es =
  (sion_isFree Ctx.Expre.isFree) ifz es;

Ctx.Expression.isFree_ref := Ctx_Expression_isFree;



fun

(*   case x of
    (*CNotIn v => "#"^(SetVar_toString v)
  |*) RSubst (v',(*t*)va,lvl,h) => *)
 Restr_isFree (ifz:isFree.state) (r:Restr) : bool = (** It is not used. **)
let
  val (bovar : BoundVars) = (#field_bovar ifz)
  val (x:TyVariable) = (#field_x ifz)
  val (aqtcnt:Nat.t) = (#field_aqtcnt ifz)
  val vty = x
in
   case vty of
     TyVariable_id (nalvl, ty) => (
   case r of
     RSubst (wlvl,va) => Large_Obj_Expression_isFree (isFree_cons bovar vty aqtcnt) va  (*DOUBLE CHECK IT! *)
   )
end
;
(***!
fun       Ctx_Expression_isFree ifz t = Expression_isFree       Ctx_isFree ifz t
;
!***)

fun      Stmt_Expression_Expression_isFree ifz t = Expression_isFree      Stmt_Expression_isFree ifz t
;

fun     Restr_Expression_isFree ifz t = Expression_isFree     Restr_isFree ifz t
;

(* [WHY] A second, identical definition of Truth_Expression_Expression_isFree stood here and
   shadowed the wired one above (#8095); it was removed. *)


fun merge_contexts ((XCtx l1):Ctx) ((XCtx l2):Ctx) : Ctx * bool =
  if (l1 = l2) then ((XCtx l1), true) else ((XCtx []), false)

(** simultaneous substitution **)



fun A_bulk_isFree a_isFree (bovar:BoundVars) (bulk : TyVarList) (aqtcnt:Nat.t) (t : 'a) : bool =
let
(*
  val (bovar : BoundVars) = (#field_bovar ifz)
  val (x:TyVariable) = (#field_x ifz)
  val (aqtcnt:Nat.t) = (#field_aqtcnt ifz)
*)
in
  (disj_list (map (fn v => a_isFree (isFree_cons bovar v (aqtcnt:Nat.t)) t) bulk))
end
;
(* good but it was already generalised:
fun Class_Expression_bulk_isFree (bovar:BoundVars) (bulk : TyVarList) (aqtcnt:Nat.t) (t : Class_Expression) : bool =
  (disj_list (map (fn v => Class_Expression_isFree bovar v (aqtcnt:Nat.t) t) bulk))
;
*)
val Class_Expression_bulk_isFree = A_bulk_isFree Class.Expression.isFree;

(*
fun Class_Expression_bulk_isFree (acc : Variable liifz) (aqtcnt:Nat.t) (t:Class.Expression): bool =
  case bulk of
    [] => false
  | v::rest =>
  let val q = (List_in v bulk) in
  (if q then (Class_Expression_show (CEVar v);print " is in acc "; (List.map (Class_Expression_show o CV) bulk);()) else ());
  q orelse (Class_Expression_bulk_isFree rest t)
  end
*)

(* no need:
fun simSubst_clean (rl:Restr list) : Restr list =
  List.filter (fn p => case p of RSubst (v,t) => (t = (CEVar v))) rl
;
*)
(*
\209\131 \209\130\208\181\209\128\208\188\208\176 \208\188\208\189\208\190\208\179\208\190 \208\191\208\181\209\128\208\181\208\188\208\181\208\189\208\189\209\139\209\133, \209\131 \208\176\208\186\208\186\209\131\208\188\209\131\208\187\209\143\209\130\208\190\209\128\208\176 \209\130\208\190\208\182\208\181.
\208\181\209\129\208\187\208\184 \208\191\208\181\209\128\208\181\209\129\208\181\208\186\208\176\209\142\209\130\209\129\209\143 \208\187\208\184\209\129\209\130\209\139, \209\130\208\190 \208\191\208\190\208\180\209\129\209\130\208\176\208\189\208\190\208\178\208\186\208\176 \208\189\208\181\208\178\208\190\208\183\208\188\208\190\208\182\208\189\208\176.
*)
(**
!!!!
todo: simultaneous substitution may not be successful for classes!!!
Remark: consider situation with several substitution of the same variable!!! (might be forbidden)
**)
(**
"acc" is a list of previously bounded variables.
I cannot have classes containing them be inserted in formula.
**)
(*
           if (not (t = (CEVar v))) andalso (Class_Expression_bulk_isFree acc (aqtcnt:Nat.t) t) then
              (raise (excErr eBadSimSubst))
            else
              t

*)

(* DELDELDEL

type MTyVariable = TyVariable;  (*DEL    = TyVariable*)

fun MTyVariable_eq (a:MTyVariable) (b:MTyVariable) = (a=b);

*)
fun TyVariable_eq v1 v2 = (v1=v2);

(** Necessary, not just an optimistion:
When we dive into a scope of a bound variable need to use
a function cleans substitutions list from a substitution of a particular variable
because it should not be done inside of the scope of a variable.
(because of it has different meaning, since it is bound)
**)

fun clean_rl (w:TyVariable) : Restr list -> Restr list
  = List.filter (fn r => (case r of RSubst (vlvl,uval) =>
    not (TyVariable_eq (TyVariable_id (vlvl,typeof uval)) w))
  )
;


fun ssz_cons x1 x2 x3 : simSubst.state =
{
  field_acc      = x1,
  field_rl       = x2,
  field_aqtcnt   = x3
}

val ssz_init : simSubst.state = ssz_cons [] [] Nat.zero;
(*
{
  field_cur   = Nat.zero,
  field_bound = [],
  field_cnt   = 0  (*quotecnt*)
}
*)

(*
val cntLens : (dStr.state, int) lens = {
  field_get = fn p => #field_cnt p,
  field_set = fn new_cnt => fn p => {cur = #field_cur p, bound = #field_bound p, cnt = new_cnt}
}

val boundLens : (dStr.state, BoundVars) lens = {
  field_get = fn p => #field_bound p,
  field_set = fn new_bound => fn p => {cur = #field_cur p, bound = new_bound, cnt = #field_cnt p}
}


fun cntinc ifz = (#field_set cntLens) ((#field_cnt ifz)+1) ifz;
fun cntdec ifz = (#field_set cntLens) ((#field_cnt ifz)-1) ifz;


fun addbind ar(*(TyVariable_id (v,ty))*) ifz = (#field_set boundLens) ((ar::(#field_bound ifz))) ifz;
*)

(**
 polymorphic function
IMPUT:
A_simSubst a function of substitution of for a type 'a.

Argument acc stores previously bound variables.

**)
(**
fun Shift_simSubst
  (A_simSubst : simSubst.state -> ''a -> ''a option)
  (ssz:simSubst.state)
  (S:(''a Shift))
  : (''a Shift) option
= (
let
  val acc    = (#field_acc    ssz)
  val rl     = (#field_rl     ssz)
  val aqtcnt = (#field_aqtcnt ssz)
in
  case S of
    Quote     a =>
Option.map     Quote (A_simSubst
(ssz_cons (map TyVariable_meta acc) (map Restr_meta rl) (         aqtcnt))
 a)
  | Antiquote a =>
Option.map Antiquote (A_simSubst
(ssz_cons (              acc) (               rl) (Nat.succ aqtcnt))
 a)
end
  )
;
**)

(* use two setters? *)
fun LBound_state mtvv (ssz:simSubst.state) =
let
  val acc    = (#field_acc    ssz)
  val rl     = (#field_rl     ssz)
  val aqtcnt = (#field_aqtcnt ssz)
in
  ssz_cons (mtvv::acc) (clean_rl mtvv rl) (aqtcnt:Nat.t)
end;

(*(TyVarList) -> (Restr list) -> nat*)
fun TLBound_simSubst
  (et:Huge.Col.Expression(*Type*))
  (A_simSubst :  simSubst.state -> 'a -> 'a option)
  (ssz:simSubst.state)
  (B:'a LBound)
  : ('a LBound) option =
  case B of
    (LBound_id ((**AnyBind**) (LVariable_id vvm, ff))) =>
  let val mtvv = TyVariable_id (vvm,et) in
        (Option.map (LBind (LVariable_id vvm)) (A_simSubst (LBound_state mtvv ssz) ff))
  end
;

fun LBound_simSubst a_simSubst = TLBound_simSubst TClass a_simSubst;

(*
Conglomerate's functions.
*)

fun CongSpec_cons x0 x1 x2 x3 : ''a CongSpec =
{
  field_a        = x0,
  field_a_isFree = x1,
  field_conve    = x2,
  field_ko       = x3
}

(* BEFORE REDUCING*)

fun Value2VClass (dsz:dStr.state) (va:Large.Obj.Expression) : Class.Expression =
  case va of
    (EInject (HLO (VClass f))) => f
(**todo
  | VDec ((EInject (HL (CpEnc va))), (EInject (HY OpClass))) => Value2VClass (ifz:dStr.state) ((VSet va):Large.Obj.Expression)
**)
  | _ => raise(excErr (make_err (dsz:dStr.state) "Class" va) )
;


(* FOR SMALL PROP
fun Value2VTruth (dsz:dStr.state) (va:Large.Obj.Expression) : Truth.Expression =
  case va of
    VSet sva => Small_Obj_Expression2SDpTruth (dsz:dStr.state) (sva:Small_Obj_Expression)
  | VDec ((CEInject (CHEnc va)), OpSmallType SYpTruth) => Value2VTruth (dsz:dStr.state) ((VSet va):Large.Obj.Expression)
  | _ => raise(excErr (make_err (dsz:dStr.state) "Truth" va) )
;
*)
fun Value2VTruth (dsz:dStr.state) (va:Large.Obj.Expression) : Truth.Expression =
  case va of
    (EInject (HLO (VTruth f)))  => f
(*todo
  | VDec ((CEInject (CHEnc va)), OpTruth) => Value2VTruth (dsz:dStr.state) ((VSet va):Large.Obj.Expression)
*)
  | _ => raise(excErr (make_err (dsz:dStr.state) "Truth" va) )
;
(**)

(* right?
val Ctx_Expression_spec : Ctx.Expression CongSpec =
  CongSpec_cons OCtx Ctx_Expression_isFree (Value2VCtx_Expression dStr_init) (CEVar);
*)

val Class_Expression_spec : Class.Expression CongSpec =
  CongSpec_cons TClass Class.Expression.isFree (Value2VClass dStr_init) (EVar);

(*?
val OpTruth = OpSmallType SYpTruth;
*)

val Truth_Expression_spec : Truth.Expression CongSpec =
  CongSpec_cons TTruth Truth.Expression.isFree (Value2VTruth dStr_init) (EVar);


(**

Construction

val Ctx_Expression_spec : Ctx.Expression CongSpec =
  CongSpec_cons OCtx Ctx_Expression_isFree (Value2VCtx dStr_init) (CEVar);

**)

(*
val ClassVariable_simSubst =
  Variable_simSubst OpClass Class_Expression_isFree (Value2VClass dStr_init) (CEVar);
*)

fun
(** INPUT:
(acc : TyVarList)  --
(rl:Restr list) -- the list of substitutions, which are applied simultaneously.
(x:TyVariable) -- the variable to be substituted
If, accidently, rl has 2 substitutions of the same variable, then only the 1st one is working.
**)
(** todo: Is it possible to make
a registry of types, which can contain a_isFree, conve, and ko? Probably no. **)
Variable_simSubst
  (cs:''a CongSpec) (*(a:Huge.Col.Expression(*Type*)) a_isFree (conve:Value->''a) (ko:Variable->''a)*)
(*(acc : TyVarList) (rl:Restr list) (aqtcnt:Nat.t)*)
  (ssz:simSubst.state)
  (x:Variable)
  : ''a option =
let (*CongSpec*) (*Class_spec*)
  val a        = (#field_a         cs): Huge.Col.Expression(*Type*)
  val a_isFree = (#field_a_isFree  cs): isFree.state -> ''a -> bool
  val conve    = (#field_conve     cs): Large.Obj.Expression        -> ''a
  val ko       = (#field_ko        cs): Variable     -> ''a
in
let
  val acc    = (#field_acc    ssz)
  val rl     = (#field_rl     ssz)
  val aqtcnt = (#field_aqtcnt ssz)
in
  case (#field_rl ssz) of
    [] => SOME (ko x)  (*default result if none of the substitutions happened *)
  | he::ta =>
    let
      val defaultReturn = (Variable_simSubst cs (*a a_isFree conve ko*) (ssz_cons acc ta aqtcnt) x)
    in
    (
      case he of
        RSubst (v, va) => (  (* change "VClass t" into "va" *)
      case v of
        (* namelvl (vna, vlvl,h) => *)
        (IVariable_t (EInject (IName_Expre (HS vna)))) => (
      case x of
        (* namelvl (xna, xlvl,h) => *)
        (IVariable_t (EInject (IName_Expre (HS xna)))) => (        
      (* [WHY] SOUNDNESS (#8109): the variable matches but the object has another sort (e.g. a
         VDec object of type Set for a Class variable). Skipping it left the variable in place,
         so ForaL/ExisR "instantiated" without substituting. Refuse instead. *)
      if ((Variable_eq v x)) andalso not ((typeof va) = a) then NONE
      else if ((Variable_eq v x)) andalso ((typeof va) = a) then   (*andalso (lvl = Nat.zero) ? no... double check*)
      let
        val t = (conve va)
      in
        (
            (if (t = (ko v)) then
              SOME t  (*just an optimisation *)
            else(*(isFree_cons bovar v (aqtcnt:Nat.t)) *)
                (*(A_bulk_isFree a_isFree [] acc (aqtcnt:Nat.t) t) *)
              (if (A_bulk_isFree a_isFree [] acc (aqtcnt:Nat.t) t) then

                (** previously "(raise (excErr eBadSimSubst));" **)
                (* note: this is why the type of values maybe should not have variables itself *)
                NONE
              else
                SOME t)
            )
        )
      end
          (* USDpFUL OR NOT? "type of variables"
          else if (vlvl = Nat.succ xlvl) andalso
                  ((typeof va) = OpSmallType (SYpVari a)) andalso
                  (xna=vna)
               then
                 case va of
                   VSet (SDpVari newvar) => SOME (ko newvar)
                 | _                      => defaultReturn
          *)
      else
        defaultReturn)
      (* [WHY] #8095: x is not a concrete name (e.g. an antiquoted IVariable_t (EVar gv), as
         in DefClassConditional), so it may denote v after instantiation.  Previously ERROR;
         now the substitution is refused (NONE), never silently skipped. *)
      | _ => NONE
      )
      (* [WHY] #8095: v is not a concrete name; refuse for the same reason. *)
      | _ => NONE
      )
    )
    (* potential optimisation: (may not be useful)
    find independently & replace without such tail recursion
    *)
    end
end
end
;
(*
fun Expression_meta
  (A_meta : ''a -> ''a)
  (S:(''a expression))
  : (''a expression)
= (
let
  val ATT_meta = ExpressionTerm_meta (Term_meta A_meta)
in
  case S of
    EyVar v       => EyVar (Variable_meta v)
  | EQuote     a =>     EQuote (A_meta a) (** no optimisation here! it must be predictable **)
  | EAnti att => EAnti (ATT_meta att)
end
  )
;
*)
(*(acc : TyVarList) (rl:Restr list) (aqtcnt:Nat.t)*)
(*(X:Huge.Col.Expression(*Type*)) A_simSubst (conve:Large.Obj.Expression->''a) (ko:Variable->''a)*)
fun Expression_simSubst
  (cs:''a CongSpec)
  A_simSubst
  (ssz:simSubst.state)
  (at:''a expression)
  : (''a expression) option = (
let
  val a        = (#field_a         cs): Huge.Col.Expression(*Type*)
  val a_isFree = (#field_a_isFree  cs): isFree.state -> ''a -> bool
  val conve    = (#field_conve     cs): Large.Obj.Expression        -> ''a
  val ko       = (#field_ko        cs): Variable     -> ''a
in
let
  val acc    = (#field_acc    ssz)
  val rl     = (#field_rl     ssz)
  val aqtcnt = (#field_aqtcnt ssz)
  fun inner_may_occur att =
    List.exists
      (fn RSubst (v, va) =>
         (* inside the quotation layer, any quoted content counts as a possible occurrence;
            a variable directly under the antiquotation is compared by name *)
         sion_isFree (fn _ => fn _ => true)
           (isFree_cons acc (TyVariable_id (v, typeof va)) aqtcnt) att)
      rl
in
  case at of
    (* [EVar] here is a variable whose values are of the *outer* element
       type.  Substituting it would require a simultaneous-substitution
       function for that type, which is not available inside this generic
       traversal.  It is left untouched (TKT-006). *)
    EVar v         => SOME (EVar v)
  | EInject     a  => Option.map EInject (A_simSubst ssz a)
  (* [WHY] SOUNDNESS (#8111, external report 2026-11-28): substitution does not enter an
     antiquotation or evaluation (rank 1). Returning it unchanged silently dropped the
     substitution when the variable occurs inside, as at rank 1 before #8090. Refuse (NONE)
     when a substituted variable may occur inside; otherwise the unchanged node is exact. *)
  | EAnti      att => if inner_may_occur att then NONE else SOME (EAnti att)
  | EEval      att => if inner_may_occur att then NONE else SOME (EEval att)
  | ELOS        va  => Option.map ELOS (Large.Obj.Expression.simSubst ssz va)
  | ESubst (ct, va, v) =>
      (* [WHY] v is bound in ct: substitute in ct under LBound_state, as the class and
         formula versions do (before 2026-11-26 this generic case substituted for v in ct). *)
      Option.mymap2
        (fn c => fn obj => ESubst (c, obj, v))
        (Expression_simSubst cs A_simSubst (LBound_state (TyVariable_id (v, TClass)) ssz) ct)
        (Large.Obj.Expression.simSubst ssz va)
  | ELet (ct, va, v) =>
      (* [WHY] v is bound in ct: substitute in ct under LBound_state, as the class and
         formula versions do (before 2026-11-26 this generic case substituted for v in ct). *)
      Option.mymap2
        (fn c => fn obj => ELet (c, obj, v))
        (Expression_simSubst cs A_simSubst (LBound_state (TyVariable_id (v, TClass)) ssz) ct)
        (Large.Obj.Expression.simSubst ssz va)
  | EIf (p, t1, t2) =>
      Option.mymap3
        (fn q => fn a => fn b => EIf (q, a, b))
        (Truth.Expression.simSubst ssz p)
        (Expression_simSubst cs A_simSubst ssz t1)
        (Expression_simSubst cs A_simSubst ssz t2)
end
end
);
(*** AFTER RED
fun Small_Obj_Expression2VClass (dsz:dStr.state) (sva:Small_Obj_Expression) : Class.Expression =
  case sva of
    VClass f => f
  | VDec ((CEnc sva), OpClass) => Small_Obj_Expression2VClass (dsz:dStr.state) (sva:Small_Obj_Expression)
  | _ => raise(excErr (make_err (dsz:dStr.state) "Class" sva) )
;
(*{cur =(cur:Nat.t), bound = bound, cnt=0}(dsz:dStr.state)*)
fun Small_Obj_Expression2VTruth_Expression (dsz:dStr.state) (sva:Small_Obj_Expression) : Truth.Expression =
  case sva of
    VSet sva => Small_Obj_Expression2SDpTruth_Expression (dsz:dStr.state) (sva:Small_Obj_Expression)
  | VDec ((CEInject (CHEnc va)), OpSmallType SYpTruth_Expression) => Small_Obj_Expression2VTruth_Expression (dsz:dStr.state) (sva:Small_Obj_Expression)
  | _ => raise(excErr (make_err (dsz:dStr.state) "Truth_Expression" va) )
;
*)


val Class_Expression_Variable_simSubst =
  Variable_simSubst Class_Expression_spec;(*OpClass Class_Expression_isFree (Value2VClass dStr_init) (CEVar);*)

val  Truth_Expression_Variable_simSubst =
  Variable_simSubst Truth_Expression_spec;(*TTruth Truth.Expression.isFree (Value2VTruth_Expression dStr_init) (FVar);*)

(* and so on... *)




fun
(*  LBoundTruth_Expression_va1 (unary_f:Truth.Expression->BoundTruth_Expression) (acc : TyVarList) (rl:Restr list) (f:Truth.Expression) : LBoundTruth_Expression option=
    Option.map unary_f (Truth_Expression_simSubst acc rl f)
and*)
  va1_class (unary_f:Truth.Expression->Class.Expression) (ssz:simSubst.state) (f:Truth.Expression) : Class.Expression option =
    Option.map unary_f (Truth.Expression.simSubst (ssz:simSubst.state) f)
;

fun
  va1 (unary_f(*:Truth.Expression->Truth.Expression*)) (ssz:simSubst.state) (f:Truth.Expression) (*: Truth.Expression option*) =
    Option.map unary_f (Truth.Expression.simSubst (ssz:simSubst.state) f)
;

fun
  va2 binary_f (ssz:simSubst.state) f1 f2 =
    Option.mymap2 binary_f (Truth.Expression.simSubst (ssz:simSubst.state) f1) (Truth.Expression.simSubst (ssz:simSubst.state) f2)
;

(*
and
BoundTruth_Expression_simSubst : (TyVarList) -> (Restr list) -> Truth.Expression -> Truth.Expression option = (LBound_simSubst Truth_Expression_simSubst)
*)
(*
BoundTruth_Expression_simSubst (acc : TYPEDVARLIST) (rl:Restr list) (B:Truth.Expression LBound): (Truth.Expression LBound) option =
  case B of
    LBind (vv,ff) =>
        (Option.map (Bind vv) (Truth_Expression_simSubst (vv::acc) (clean_rl vv rl) ff))

*)

fun
 Stmt_Expression_simSubst (ssz:simSubst.state) (s:Stmt.Expression) : Stmt.Expression option =
  case s of
    (EInject (HA (ApStmt (th, tc, tf)))) => Option.map
    (fn x => (EInject (HA (ApStmt x))))
    (
      Option.mymap3 (fn e1 => fn e2 => fn e3 => (e1,e2,e3))
      (    Theory.Expression.simSubst  (ssz:simSubst.state) th )
      (       Ctx.Expression.simSubst  (ssz:simSubst.state) tc )
      (* [WHY] D1 (2026-12-03): the conclusion is now a plain formula, but substitution into the
         conclusion of a statement keeps the conservative rule it had as a quotation: it is refused
         (NONE) when a substituted variable occurs free in it, and is the identity otherwise.  So
         the change of representation accepts and rejects exactly the same derivations (a statement
         inside Holds is a code; slice_f test 6). *)
      (  Option.map (fn EInject (HQuote f') => f'
                      | _ => raise (excErr "Stmt_Expression_simSubst: unexpected shape"))
           (Truth.Expression.Expression.simSubst (ssz:simSubst.state) (EInject (HQuote tf))) )
    )
;

(*
It's better not to mix objects and terms together.
If it is not possible to store objects, then terms are stored.
It is not possible to store Truth.
Moreover the type is called 'Small_Obj_Expression' (maybe better to call it 'Syntax'?),
so it is more natural to store terms in it.
Also not all sets are stored, so it is not possible to fully implement SML-type 'Set'.
'stored' = 'fully implementable'
*)
fun
    Small_Obj_Expression_simSubst  (ssz:simSubst.state) (sva:Small.Obj.Expression) : Small.Obj.Expression option =
  case sva of
    EInject (HSO phsva) => Option.map (EInject o HSO) (
  case phsva of
    (*VVariable v => SOME (VVariable v) (* TODO! *)
  |*)
       SDpCtx       c => Option.map    SDpCtx     (   Ctx.Expression.simSubst  (ssz:simSubst.state) c )
  | SDpTheory      th => Option.map SDpTheory     (Theory.Expression.simSubst  (ssz:simSubst.state) th)
  |    SDpPrf       p =>
      if List.exists
           (fn RSubst (v, va) =>
              Prf_Expre_isFree
                (isFree_cons (#field_acc ssz) (TyVariable_id (v, typeof va)) (#field_aqtcnt ssz))
                p)
           (#field_rl ssz)
      then NONE
      else SOME (SDpPrf p)
  |  SDpRestr       r => Option.map  SDpRestr     ( Restr.Expression.simSubst  (ssz:simSubst.state) r )
  |   SDpStmt       s => Option.map   SDpStmt     (  Stmt.Expression.simSubst  (ssz:simSubst.state) s )
  (*
  |   SDpTruth       f => Option.map   SDpTruth     (  Truth.Expression.simSubst  (ssz:simSubst.state) f )
  *)
  | SDpExpression loe => Option.map    SDpExpression     (   Large.Obj.Expression.simSubst  (ssz:simSubst.state) loe )
  | SDpDec    (t,sty) =>
    Option.map SDpDec (
    Option.mymap2 (fn e1 => fn e2 => (e1,e2))
     (Class.Expression.simSubst  (ssz:simSubst.state) t  ) (*sic!*)
     (  Small.Col.Expression.simSubst  (ssz:simSubst.state) sty) (*not ".Term.si"!*)
    )
  )
  (* [WHY] #8095: non-EInject forms (EVar, EAnti, EEval, ELOS, ESubst, EIf) previously raised
     ERROR.  As in Huge_Col_Expression_simSubst: refuse (NONE) when a substituted variable may
     occur (sion_isFree over-approximates EAnti/EEval as occurring), else the expression is
     unchanged, which is exact. *)
  | _ =>
      if List.exists
           (fn RSubst (v, va) =>
              Small.Obj.Expression.isFree
                (isFree_cons (#field_acc ssz) (TyVariable_id (v, typeof va)) (#field_aqtcnt ssz))
                sva)
           (#field_rl ssz)
      then NONE
      else SOME sva
;

fun
    Large_Obj_Expression_simSubst  (ssz:simSubst.state) (va:Large.Obj.Expression) : Large.Obj.Expression option =
  case va of
    EInject (HLO phva) => Option.map (EInject o HLO)  (
  case phva of
    VClass    t => Option.map VClass (Class.Expression.simSubst  (ssz:simSubst.state) t  )
  | VSmall_Obj  sva => Option.map VSmall_Obj   ( Small.Obj.Expression.simSubst  (ssz:simSubst.state) sva) (*different*)
  | VTruth     f => Option.map VTruth  ( Truth.Expression.simSubst  (ssz:simSubst.state) f  )
  | VDec (t,ty) =>
    Option.map VDec (
    Option.mymap2 (fn e1 => fn e2 => (e1,e2))
     (Class.Expression.simSubst  (ssz:simSubst.state) t) (*sic!*)
     (Huge.Col.Expression.simSubst   (ssz:simSubst.state) ty) (*sic! just in case, types should not have free variables *)
    )
  )
  (* [WHY] #8095: same refusal rule as Small_Obj_Expression_simSubst above. *)
  | _ =>
      if List.exists
           (fn RSubst (v, va') =>
              Large.Obj.Expression.isFree
                (isFree_cons (#field_acc ssz) (TyVariable_id (v, typeof va')) (#field_aqtcnt ssz))
                va)
           (#field_rl ssz)
      then NONE
      else SOME va
;

(* [WHY] Substitution into small types is not implemented.  Returning the type unchanged
   (the earlier behaviour, marked "BUG!!! TODO!") silently ignored a substitution whose
   variable occurs in the type (e.g. a Type-variable A used as a quantifier type in 4.01).
   Now such a substitution is refused (NONE), as in Huge_Col_Expression_simSubst (#8091);
   a type without the variable is returned unchanged, which is exact. *)
fun Small_Col_Expression_simSubst
  (ssz:simSubst.state)
  (sty:Small.Col.Expression)
  : Small.Col.Expression option = (
  if List.exists
       (fn RSubst (v, va) =>
          Small.Col.Expression.isFree
            (isFree_cons (#field_acc ssz) (TyVariable_id (v, typeof va)) (#field_aqtcnt ssz))
            sty)
       (#field_rl ssz)
  then NONE
  else SOME sty
  (*
  case sty of
    TpTruth  => SOME TTruth
  | TpCtx    => SOME TCtx
  | TpTheory => SOME TTheory
  | TpPrf    => SOME TPrf
  | TpRestr  => SOME TRestr
  | TpStmt_Expression   => SOME TStmt_Expression
  | _ => NONE?
  *)
);

(* [WHY] An earlier stub of Huge_Col_Expression_simSubst (returning SOME ty unconditionally)
   stood here; nothing referenced it before the real definition below shadowed it, so it was
   removed (2026-11-24).  Dispatch goes through Huge.Col.Expression.simSubst_ref. *)

fun Theory_Expression_simSubst
  (ssz:simSubst.state)
  (th:Theory.Expression)
  : Theory.Expression option = (
  SOME (th
  (*todo
  case th of
    IpTau => IpTau
  | IpFau => IpFau
  | IpEau => IpEau
  | IpWau => IpWau
  *)
  )
);

(*Truth_Expression_LBound_simSubst*)
(** OLD (todo:delete) **)
fun Truth_Expression_LBound_simSubst
  (ssz:simSubst.state)
  bvf
  = (
    (LBound_simSubst Truth.Expression.simSubst) ssz bvf
);
(*
fun Fm_LBound_simSubst
  (ssz:simSubst.state)
  (Fm_LBound_id pelb:Fm_LBound_t)
  : Fm_LBound_t option = (
    Option.map Fm_LBound_id 
    (Truth_Expression_LBound_simSubst ssz pelb)
);
*)

(** NEW **)
fun Truth_Expression_Expression_LBound_simSubst
  (ssz:simSubst.state)
  bvf
  = (
    (LBound_simSubst Truth.Expression.Expression.simSubst) ssz bvf
);

fun Fm_LBound_simSubst
  (ssz:simSubst.state)
  (Fm_LBound_id pelb:Fm_LBound_t)
  : Fm_LBound_t option = (
    Option.map Fm_LBound_id 
    (
    (*REJ4 Truth_Expression_Expression_LBound_simSubst *)
    Truth_Expression_LBound_simSubst 
    ssz 
    pelb
    )
);


fun Class_Expression_simSubst
  (ssz:simSubst.state)
  (u:Class.Expression)
  : Class.Expression option = (
(*
    val isFree.state = (isFree_cons [] (y,ty) Nat.zero)
    val simSubst.state = (ssz_cons (VClass (CEVar y)) Nat.zero x)
*)
let
  val acc    = (#field_acc    ssz)
  val rl     = (#field_rl     ssz)
  val aqtcnt = (#field_aqtcnt ssz)
  fun class_may_occur e =
    List.exists
      (fn RSubst (v, va) =>
         Class_Expression_isFree (isFree_cons acc (TyVariable_id (v, typeof va)) aqtcnt) e)
      rl
in

  case u of
    EVar v   => Variable_simSubst Class_Expression_spec ssz v
  (* [WHY] SOUNDNESS (#8111, external report 2026-11-28): substitution does not enter an
     antiquotation or evaluation (rank 1). Returning it unchanged silently dropped the
     substitution when the variable occurs inside, as at rank 1 before #8090. Refuse (NONE)
     when a substituted variable may occur inside; otherwise the unchanged node is exact. *)
  | EAnti _ => if class_may_occur u then NONE else SOME u
  | EEval _ => if class_may_occur u then NONE else SOME u
  | ELOS        va => Option.map ELOS  (Large.Obj.Expression.simSubst   (ssz:simSubst.state) va)
  | EIf (p, t1, t2) =>
      Option.mymap3
        (fn q => fn a => fn b => EIf (q, a, b))
        (Truth.Expression.simSubst ssz p)
        (Class.Expression.simSubst ssz t1)
        (Class.Expression.simSubst ssz t2)
  | ESubst (ct, va, v) =>
      let
        val ssz' = LBound_state (TyVariable_id (v, TClass)) ssz
      in
        Option.mymap2
          (fn c => fn obj => ESubst (c, obj, v))
          (Class.Expression.simSubst ssz' ct)
          (Large.Obj.Expression.simSubst ssz va)
      end
  | ELet (ct, va, v) =>
      let
        val ssz' = LBound_state (TyVariable_id (v, TClass)) ssz
      in
        Option.mymap2
          (fn c => fn obj => ELet (c, obj, v))
          (Class.Expression.simSubst ssz' ct)
          (Large.Obj.Expression.simSubst ssz va)
      end
  | (EInject (HC hu)) => Option.map (EInject o HC) (
    case hu of
      Cpc       => SOME Cpc
(** previous
    | CpKappa B => Option.map CpKappa (LPredicate.simSubst (ssz:simSubst.state) B)
**)
(**REJECTED1
    | CpKappa (EInject (HQuote B)) => (
        Option.map (CpKappa o EInject o HQuote) (Fm_LBound_simSubst (ssz:simSubst.state) B)
      )
**)
    | CpKappa B => (
        Option.map (CpKappa (*o EInject o HQuote*)) (Fm_LBound_simSubst (ssz:simSubst.state) B)
      )
    | CpEps B => (
        Option.map CpEps (Fm_LBound_simSubst (ssz:simSubst.state) B)
      )
    | CpIota B => (
        Option.map CpIota (Fm_LBound_simSubst (ssz:simSubst.state) B)
      )

(*CLam
  | CLam   b => Option.map CLam   ((LBound_simSubst Class.Expression.simSubst) (ssz:simSubst.state) b) (* b - bound class*)
*)
  (**
 CKappa (vv,ff) =>
        (* (Class vv (valOf (Truth.Expression.simSubst (ssz:simSubst.state) ff))) *)
        (valOf (va1_class (Class vv) (vv::acc) (clean_rl vv rl (aqtcnt:Nat.t)) ff))
**)
(* Two cases:
Case1: x=w
  {w|phi}[t/x]
= {w|phi}[t/w]
= {w|phi} (nothing changed since w is not free in class {w|phi})
Case2:
what if w is free in t? This will work only if w is not free in phi, otherwise it will give error message.
{w|phi}[t/x] =  {w|phi[t/x]}


*)
(*  | CEps (vv,ff) =>
        (Eps vv (valOf (Truth_Expression_simSubst (ssz:simSubst.state) ff))) (*todo: option instead of raise/valOf*)
    | CNone => None
    | CAny  => Any
*)
(* it works, but it is not used
;

fun Restr_simSubst (ssz:simSubst.state) (r:Restr) : Restr =
  case r of
    RSubst (v, u) => RSubst (v, Class_Expression_simSubst (ssz:simSubst.state) u)
*)
    | CpEmptySet      => SOME CpEmptySet
    | CpSets          => SOME CpSets
    | CpOn            => SOME CpOn
    | CpOmega         => SOME CpOmega
    | CpSingleton       t => Option.map CpSingleton (Class.Expression.simSubst (ssz:simSubst.state) t)
    | CpDom       t => Option.map CpDom (Class.Expression.simSubst (ssz:simSubst.state) t)
    | CpPower       t => Option.map CpPower (Class.Expression.simSubst (ssz:simSubst.state) t)
    | CpImage (t1,t2) => Option.mymap2 (curry CpImage) (Class.Expression.simSubst ssz t1) (Class.Expression.simSubst ssz t2)
    | CpUPair (t1,t2) => Option.mymap2 (curry CpUPair) (Class.Expression.simSubst ssz t1) (Class.Expression.simSubst ssz t2)
    | CpOPair (t1,t2) => Option.mymap2 (curry CpOPair) (Class.Expression.simSubst ssz t1) (Class.Expression.simSubst ssz t2)
    | CpValOf (t1,t2) => Option.mymap2 (curry CpValOf) (Class.Expression.simSubst ssz t1) (Class.Expression.simSubst ssz t2)
    | CpBinUnion (t1,t2) => Option.mymap2 (curry CpBinUnion) (Class.Expression.simSubst ssz t1) (Class.Expression.simSubst ssz t2)
    | CpBinInter (t1,t2) => Option.mymap2 (curry CpBinInter) (Class.Expression.simSubst ssz t1) (Class.Expression.simSubst ssz t2)
    | CpUnion      t => Option.map CpUnion (Class.Expression.simSubst (ssz:simSubst.state) t)
    | CpInter      t => Option.map CpInter (Class.Expression.simSubst (ssz:simSubst.state) t)
    | CpCard       t => Option.map CpCard (Class.Expression.simSubst (ssz:simSubst.state) t)
    | CpSymbol (s, b, vals) =>
        let
          fun mapOpt [] = SOME []
            | mapOpt (v :: vs) =
                case (Large.Obj.Expression.simSubst ssz v, mapOpt vs) of
                    (SOME v', SOME vs') => SOME (v' :: vs')
                  | _ => NONE
        in
          Option.map (fn vals' => CpSymbol (s, b, vals')) (mapOpt vals)
        end
  (*Option_map2 Image ((Class_Expression_simSubst acc rl t1),(Class_Expression_simSubst (ssz:simSubst.state) t2))*)
    | CpEnc        sva => Option.map (CpEnc) (Large.Obj.Expression.simSubst (ssz_cons ((*map TyVariable_meta*) acc) ((*map Restr_meta*) rl) (aqtcnt:Nat.t)) sva)
    | CpFV         lme => Option.map CpFV (Large.Term.Expression.simSubst ssz lme)
    | CpCtxFV      xe  => Option.map CpCtxFV (Ctx.Expression.simSubst ssz xe)
(*
  | CpEmb        ty => Option.map CEmb (Large_Type_simSubst (ssz_cons (map TyVariable_meta acc) (map Restr_meta rl) (aqtcnt:Nat.t)) ty)
*)
(*DEPRECATED
  | CpShift      ts => Option.map CShift (Shift_simSubst Class_Expression_simSubst  (ssz:simSubst.state) ts)
*)
  )
end
);
(********)
(*
OpClass
*)
fun Huge_Col_Expression_simSubst
    (ssz:simSubst.state)
    (lce:Huge.Col.Expression)
    : Huge.Col.Expression option =
  (* [WHY] #8091: Handle EVar, EAnti, and OpSmall cleanly without raising ERROR.
     If any active substitution in #field_rl ssz targets a variable free in lce
     (including EAnti, where Huge.Col.Expression.isFree conservatively returns true),
     return NONE; otherwise preserve the type expression. *)
  if List.exists
       (fn RSubst (v, va) =>
          Huge.Col.Expression.isFree
            (isFree_cons (#field_acc ssz) (TyVariable_id (v, typeof va)) (#field_aqtcnt ssz))
            lce)
       (#field_rl ssz)
  then NONE
  else
    case lce of
        EInject (HHI (OpSmall sty)) =>
          Option.map (EInject o HHI o OpSmall) (Small.Col.Expression.simSubst ssz sty)
      | _ => SOME lce
;

(********)
fun Fm_TyBound_simSubst
    (ssz:simSubst.state)
    (b_vty_B:Fm_TyBound_t)
    : Fm_TyBound_t option = (
  case b_vty_B of
    Fm_TyBound_id (TyBound_id ((**AnyBind**) (vty, f))) => (
  case vty of 
    TyVariable_id (v,ty) => (
  let
    (* The binder shadows [v] (at type [ty]) inside [f], so it must be
       removed from the active substitution and recorded as bound.  This is
       essential for capture avoidance (TKT-003). *)
    val ssz' = LBound_state vty ssz
    val newfopt = Truth.Expression.simSubst ssz' f
  in
    case newfopt of
      SOME newf => SOME (
        Fm_TyBound_id (TyBound_id ((**AnyBind**) (vty, newf)))
      )
    | NONE => NONE
  end
  ))
);


(** REM
fun
  va1 (unary_f(*:Truth.Expression->Truth.Expression*)) (ssz:simSubst.state) (f:Truth.Expression) (*: Truth.Expression option*) =
    Option.map unary_f (Truth.Expression.simSubst (ssz:simSubst.state) f)
;
**)

fun
 Truth_Expression_simSubst (ssz:simSubst.state) (at:Truth.Expression) : Truth.Expression option =
  case at of
    EVar v => Variable_simSubst Truth_Expression_spec ssz v
  | ELOS va => Option.map ELOS (Large.Obj.Expression.simSubst ssz va)
  (* [WHY] SOUNDNESS (#8111, external report 2026-11-28): substitution does not enter an
     antiquotation or evaluation (rank 1). Returning it unchanged silently dropped the
     substitution when the variable occurs inside, as at rank 1 before #8090. Refuse (NONE)
     when a substituted variable may occur inside; otherwise the unchanged node is exact. *)
  | EAnti _ =>
      if List.exists
           (fn RSubst (v, va) =>
              Truth_Expression_isFree
                (isFree_cons (#field_acc ssz) (TyVariable_id (v, typeof va)) (#field_aqtcnt ssz)) at)
           (#field_rl ssz)
      then NONE else SOME at
  | EEval _ =>
      if List.exists
           (fn RSubst (v, va) =>
              Truth_Expression_isFree
                (isFree_cons (#field_acc ssz) (TyVariable_id (v, typeof va)) (#field_aqtcnt ssz)) at)
           (#field_rl ssz)
      then NONE else SOME at
  | ESubst (ct, va, v) =>
      let
        val ssz' = LBound_state (TyVariable_id (v, TClass)) ssz
      in
        Option.mymap2
          (fn c => fn obj => ESubst (c, obj, v))
          (Truth.Expression.simSubst ssz' ct)
          (Large.Obj.Expression.simSubst ssz va)
      end
  | ELet (ct, va, v) =>
      let
        val ssz' = LBound_state (TyVariable_id (v, TClass)) ssz
      in
        Option.mymap2
          (fn c => fn obj => ELet (c, obj, v))
          (Truth.Expression.simSubst ssz' ct)
          (Large.Obj.Expression.simSubst ssz va)
      end
  | EIf (p, t1, t2) =>
      Option.mymap3
        (fn q => fn a => fn b => EIf (q, a, b))
        (Truth.Expression.simSubst ssz p)
        (Truth.Expression.simSubst ssz t1)
        (Truth.Expression.simSubst ssz t2)
  | EInject (HP A) =>
(**
  | Val   va => Option.map  FVal (Large_Obj_Expression_simSubst   (ssz:simSubst.state) va)
(*DEPRECATED
  | FShift  fs => Option.map FShift (Shift_simSubst Truth_Expression_simSubst  (ssz:simSubst.state) fs)
*)
  | FAntiquote (ft:Truth.Expression expression) =>
      Option.map FAntiquote (Term_simSubst Truth_Expression_spec Truth_Expression_simSubst (ssz:simSubst.state) ft)
(*  | CShift ts  => Option.map CShift (Class_Expression_simSubst  (ssz:simSubst.state) ts)  *)
*)
  (Option.map (EInject o HP)) (
  case A of
    TpBot => SOME TpBot
  | TpTop => SOME TpTop
  (* DEL
  | CMetaTruth_Expression t => Option.map CMetaTruth_Expression (Class_Expression_simSubst (ssz:simSubst.state) t )
  *)
  | TpNeg         f => va1 TpNeg  (ssz:simSubst.state) f
  | TpImpl (f1, f2) => va2 (curry TpImpl) (ssz:simSubst.state) f1 f2
  | TpIff  (f1, f2) => va2 (curry TpIff ) (ssz:simSubst.state) f1 f2
  | TpAnd  (f1, f2) => va2 (curry TpAnd ) (ssz:simSubst.state) f1 f2
  | TpOr   (f1, f2) => va2 (curry TpOr  ) (ssz:simSubst.state) f1 f2
(**DEL
  | TpFora (ty,LPredicate_id (LTpDef B)) =>
      Option.map (fn q=>TpFora (ty,LPredicate_id (LTpDef q))) ((TLBound_simSubst ty Truth.Expression.simSubst) (ssz:simSubst.state) B)
  | TpExis (ty,LPredicate_id (LTpDef B)) =>
      Option.map (fn q=>TpExis (ty,LPredicate_id (LTpDef q))) ((TLBound_simSubst ty Truth.Expression.simSubst) (ssz:simSubst.state) B)
**)
  | TpFora b_vty_B =>
      (Option.map TpFora (Fm_TyBound_simSubst ssz b_vty_B))
  | TpExis b_vty_B =>
      (Option.map TpExis (Fm_TyBound_simSubst ssz b_vty_B))
  | TpUniq b_vty_B =>
      (Option.map TpUniq (Fm_TyBound_simSubst ssz b_vty_B))
      (**TODO!
      (Option.map TpUniq (Fm_TyBound_simSubst ssz b_vty_B))
      **)
  | TpExisUniq b_vty_B =>
      (Option.map TpExisUniq (Fm_TyBound_simSubst ssz b_vty_B))
(*
  | TpFora (v, f) => va1 (Fora v) (v::acc) (clean_rl v rl) (aqtcnt:Nat.t) f
  | TpExis (v, f) => va1 (Exis v) (v::acc) (clean_rl v rl) (aqtcnt:Nat.t) f
*)
(*
  | TpExists t => SOME (FExists (Class_Expression_simSubst (ssz:simSubst.state) t))
  | TpUnique t => SOME (TpUnique (Class_Expression_simSubst (ssz:simSubst.state) t))
*)
  | TpEq  (t1,t2) => Option.map_pair TpEq (
      (Class.Expression.simSubst (ssz:simSubst.state) t1),
      (Class.Expression.simSubst (ssz:simSubst.state) t2)
    )
  | TpIn  (t1,t2) => Option.map_pair TpIn (
      (Class.Expression.simSubst (ssz:simSubst.state) t1),
      (Class.Expression.simSubst (ssz:simSubst.state) t2)
    )
(*****
  | TpIs  (t ,p ) => Option.map_pair TpIs (
      (Class.Expression.simSubst (ssz:simSubst.state) t),
      (      LPredicate.simSubst (ssz:simSubst.state) p)
  )
*****)
  | TpSet       t => Option.map TpSet (Class.Expression.simSubst (ssz:simSubst.state) t)
  | TpProper       t => Option.map TpProper (Class.Expression.simSubst (ssz:simSubst.state) t)
  | TpUniverse  t => Option.map TpUniverse (Class.Expression.simSubst (ssz:simSubst.state) t)
  | TpTrans       t => Option.map TpTrans (Class.Expression.simSubst (ssz:simSubst.state) t)
  | TpHereditary       t => Option.map TpHereditary (Class.Expression.simSubst (ssz:simSubst.state) t)
  | TpPowerful       t => Option.map TpPowerful (Class.Expression.simSubst (ssz:simSubst.state) t)
  | TpPairful       t => Option.map TpPairful (Class.Expression.simSubst (ssz:simSubst.state) t)
  | TpTight       t => Option.map TpTight (Class.Expression.simSubst (ssz:simSubst.state) t)
  | TpInd       t => Option.map TpInd (Class.Expression.simSubst (ssz:simSubst.state) t)
  | TpOrd       t => Option.map TpOrd (Class.Expression.simSubst (ssz:simSubst.state) t)
  | TpCard       t => Option.map TpCard (Class.Expression.simSubst (ssz:simSubst.state) t)
  | TpSingleton      t => Option.map TpSingleton (Class.Expression.simSubst (ssz:simSubst.state) t )
  | TpFlat      t => Option.map TpFlat (Class.Expression.simSubst (ssz:simSubst.state) t )
  | TpConcentrated      t => Option.map TpConcentrated (Class.Expression.simSubst (ssz:simSubst.state) t )
  | TpFamily      t => Option.map TpFamily(Class.Expression.simSubst (ssz:simSubst.state) t )
  | TpSetValued      t => Option.map TpSetValued(Class.Expression.simSubst (ssz:simSubst.state) t )
  | TpInjective      t => Option.map TpInjective(Class.Expression.simSubst (ssz:simSubst.state) t )
  | TpClassFunc      t => Option.map TpClassFunc(Class.Expression.simSubst (ssz:simSubst.state) t )
  | TpFunc      t => Option.map TpFunc(Class.Expression.simSubst (ssz:simSubst.state) t )
  | TpSub (t1,t2) => (Option.map_pair TpSub ((Class.Expression.simSubst (ssz:simSubst.state) t1),(Class.Expression.simSubst (ssz:simSubst.state) t2)))
  | TpLess (t1,t2) => (Option.map_pair TpLess ((Class.Expression.simSubst (ssz:simSubst.state) t1),(Class.Expression.simSubst (ssz:simSubst.state) t2)))
  | TpLessEq (t1,t2) => (Option.map_pair TpLessEq ((Class.Expression.simSubst (ssz:simSubst.state) t1),(Class.Expression.simSubst (ssz:simSubst.state) t2)))

  (*del : *)
  | TpCF        n => SOME (TpCF n)
  | TpClosure   f => SOME (TpClosure f)
  | TpHolds     s => Option.map TpHolds (Stmt.Expression.simSubst ssz s)
  | TpFFI (t1, t2, ve) =>
      Option.mymap3
        (fn a => fn b => fn c => TpFFI (a, b, c))
        (Large.Term.Expression.simSubst ssz t1)
        (Large.Term.Expression.simSubst ssz t2)
        (Variable.Expression.simSubst ssz ve)
  | TpIFV (ve, lme) =>
      Option.map_pair TpIFV
        (Variable.Expression.simSubst ssz ve, Large.Term.Expression.simSubst ssz lme)
  | TpCtxIFV (ve, loe) =>
      Option.map_pair TpCtxIFV
        (Variable.Expression.simSubst ssz ve, Large.Obj.Expression.simSubst ssz loe)
  | TpSymbol (s, b, vals) =>
      let
        fun mapOpt [] = SOME []
          | mapOpt (v :: vs) =
              case (Large.Obj.Expression.simSubst ssz v, mapOpt vs) of
                  (SOME v', SOME vs') => SOME (v' :: vs')
                | _ => NONE
      in
        Option.map (fn vals' => TpSymbol (s, b, vals')) (mapOpt vals)
      end
  )
;



fun LPredicate_simSubst
  (ssz:simSubst.state)
  (LPredicate_id p:LPredicate)
  : LPredicate option =
  Option.map (LPredicate_id) (
  case p of
    LTpDef (bvf : Truth.Expression LBound) => Option.map LTpDef (Truth_Expression_LBound_simSubst ssz bvf)
  | LTpEmb (ty  : Huge.Col.Expre sion  ) => Option.map LTpEmb (      Huge.Col.Expression.simSubst ssz ty )
);
(* old
fun
 "Truth_Expression_simSubst (rl:Restr list) (A:Truth.Expression) : Truth.Expression option =
 Truth_Expression_simSubst_hlp [] rl A"
;

fun
 Truth_Expression_subst (t:Class.Expression) (x:Variable) (A:Truth.Expression) : Truth.Expression option =
 Truth_Expression_simSubst [] [RSubst (x,t)] A
;
*)


fun
  Truth_Expression_subst
  (va:Large.Obj.Expression)
  (lvl:Nat.t)
  (xm:Variable)
  (A:Truth.Expression)
  : Truth.Expression option =
  Truth.Expression.simSubst (ssz_cons [] [RSubst (xm,va)] Nat.zero) A  (* double check it , maybe  (aqtcnt:Nat.t) *)
;

fun
  Ctx_simSubst (ssz:simSubst.state) (gamma:Ctx) : Ctx option = (
    case gamma of
      XCtx l =>
        (Option.map XCtx
        (Option.sequenceOptions (List.map (Truth.Expression.simSubst  (ssz:simSubst.state)) l))
        )
  )
;

fun
  Restr_simSubst (ssz:simSubst.state) (r : Restr) : Restr option =
  case r of
    RSubst (v,uval) => (Option.map (fn e => RSubst e)) (
    Option.mymap2 (fn e1 => fn e2 => (e1,e2))
    (SOME v)
    (* (ClassVariable_simSubst  (ssz:simSubst.state) v) *)
    (Large.Obj.Expression.simSubst  (ssz:simSubst.state) uval)
    )
;

fun
  Ctx_Expression_simSubst  (ssz:simSubst.state) (tGamma:Ctx.Expression) : Ctx.Expression option =
    case tGamma of
      EInject (Ctx_t2Expre_tmp (XCtx l)) =>
        Option.map
          (fn l' => EInject (Ctx_t2Expre_tmp (XCtx l')))
          (Option.sequenceOptions
             (List.map (Truth.Expression.simSubst ssz) l))
    (* The transparent representation stores the context as an expression
       list.  It is not produced by the active kernel but is kept for
       compatibility; leave it untouched rather than corrupting it. *)
    | EInject (Ctx_Expre_id _) => SOME tGamma
    | _ => SOME tGamma
;

fun
  Restr_Expression_simSubst  (ssz:simSubst.state) (tR:Restr.Expression) : Restr.Expression option =
    SOME tR
;

fun
  Stmt_Expression_Expression_simSubst  (ssz:simSubst.state) (tS:Stmt.Expression.Expression) : Stmt.Expression.Expression option =
    SOME tS
;

fun
  Truth_Expression_Expression_simSubst  (ssz:simSubst.state) (ttp:Truth.Expression.Expression) : Truth.Expression.Expression option =
    (* Rank 1 stores its variable payload one level up; the rank-0
       substitution cannot manufacture a correctly typed replacement, and
       SML lacks the polymorphic recursion needed for a generic traversal.
       [WHY] #8090: If any active substitution in #field_rl ssz targets a
       variable that occurs free in ttp (including any EAnti/EEval antiquotation,
       for which Truth.Expression.Expression.isFree conservatively returns true),
       reject the substitution (NONE) rather than silently dropping it and
       allowing ForaR/ForaL to quantify or instantiate across quotation. *)
    if List.exists
         (fn RSubst (v, va) =>
            Truth.Expression.Expression.isFree
              (isFree_cons (#field_acc ssz) (TyVariable_id (v, typeof va)) (#field_aqtcnt ssz))
              ttp)
         (#field_rl ssz)
    then NONE
    else SOME ttp
;

(** Install the simultaneous-substitution implementations.  The generated
    type structures keep them in references so that the mutually recursive
    truth/class/context traversals can be defined without forward references.
    Without these assignments every [simSubst] silently degraded to the
    identity function, which made the ForaL/ExisR/ForaR/ExisL rules accept
    only formulae that needed no instantiation.  See TKT-002, TKT-003,
    TKT-005 and TKT-006. **)
val _ =    Class.Expression.simSubst_ref :=    Class_Expression_simSubst;
val _ =    Truth.Expression.simSubst_ref :=    Truth_Expression_simSubst;
val _ = Truth.Expression.Expression.simSubst_ref :=
          Truth_Expression_Expression_simSubst;
val _ =        Ctx.Expression.simSubst_ref :=        Ctx_Expression_simSubst;
val _ =      Theory.Expression.simSubst_ref :=      Theory_Expression_simSubst;
val _ =       Stmt.Expression.simSubst_ref :=       Stmt_Expression_simSubst;
val _ =  Large.Obj.Expression.simSubst_ref :=  Large_Obj_Expression_simSubst;
val _ =  Small.Obj.Expression.simSubst_ref :=  Small_Obj_Expression_simSubst;
val _ =  Small.Col.Expression.simSubst_ref :=  Small_Col_Expression_simSubst;
val _ =  Huge.Col.Expression.simSubst_ref  :=  Huge_Col_Expression_simSubst;
val _ =      Restr.Expression.simSubst_ref :=      Restr_Expression_simSubst;

(*** Avoid it! (PolyML is not good with such strings!)
fun apply_synonym_new s = (
  let
    (*
    val typ_Truth_Expression =
      EInject (HSI (OpSmall (SYpConstructor (UExpression TTruth)))) *)
    val typ_Truth_Expression = TTruth_Expression
    val str_Truth_Expression =
        Huge.Col.Expression.dStr
        dStr_init
        typ_Truth_Expression
  in
    if (str_Truth_Expression = s) then
      "Fm"
    else
      s
  end
);

val _ = (apply_synonym_ref := apply_synonym_new);
***)

