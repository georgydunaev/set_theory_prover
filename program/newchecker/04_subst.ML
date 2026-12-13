(**
  program/newchecker/04_subst.ML
  Component lines 6384..8343 of newchecker architecture.
**)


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
(* Double check: *)
(* Polymorphic function: *)
fun TLBound_isFree (et:Huge.Col.Expression)(*expected type*)
  (a_isFree : isFree.state -> ''a -> bool)
  (ifz:isFree.state)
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
    (LBound_id (  ((LVariable_id v), f))) =>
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
  (* [WHY] PLAN_9 (#8236): at rank 0, [[v]] at rho is Holds(rho(v), rho): it depends on v and on
     object variables, never on another code variable (sort Fm or ClassTerm). Needed by
     ForaR/ExisL with a code eigenvariable, whose body always contains antiquotations.
     PLAN_9 section 2.4 (#8237): nor on an object variable with a reserved eigenvariable name,
     because no code may contain one free (instance guard, 07_theorems.ML).
     PLAN_9 step 9 (#8239): nor on a theory variable: a tree of Fm_0 has no theory slot. *)
  | EAnti   (EVar v) =>
         if (aqtcnt = Nat.zero) andalso
            (ty = TTruth_Expression orelse ty = TClass_Expression orelse ty = TTheory)
         then Variable_eq v w
         else not ((aqtcnt = Nat.zero) andalso is_eigen_name w)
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
  (a_expression_isFree:isFree.state->''a_expression->bool)
  (ifz:isFree.state)
  (hec:''a_expression expre)
  : bool = (
  case (hec:''a_expression expre) of
    HQuote ( ei : ''a_expression) =>
      (a_expression_isFree ifz ei)
  | HSubst _ => true
      (*sion_isFree Variable.Expre.isFree ifz ei*)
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


fun Stmt_Expre_isFree (ifz:isFree.state)
  (HA hs:Stmt.Expre) : bool =
  case (hs) of
    ApStmt (th, tc, tf) =>
    (
      (Theory.Expression.isFree (ifz:isFree.state) th)
        orelse
      (Ctx.Expression.isFree (ifz:isFree.state) tc)
        orelse
      (Truth.Expression.Expression.isFree (ifz:isFree.state) tf)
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

(* [WHY] D4 (docs/plans/PLAN_4_BINDERS.md): one binder payload for every binder. The untyped
   Fm_LBound_isFree and Fm_LBound_simSubst are replaced by these typed versions, defined here so
   that the proof and class functions below can use them. *)
fun Fm_TyBound_isFree (ifz:isFree.state) (b_vty_B:Fm_TyBound_t) : bool =
  case b_vty_B of
    Fm_TyBound_id (TyBound_id (vty as TyVariable_id (_, ty), f)) =>
      Huge.Col.Expression.isFree ifz ty orelse
      (vty <> #field_x ifz andalso Truth.Expression.isFree ifz f)
;

fun Prf_isFree (ifz:isFree.state) (Prf_id p : Prf) : bool =
  let
    val TyVariable_id (w, _) = (#field_x ifz)
    fun isV (v:Variable) = Variable_eq v w
    fun isLV (LVariable_id v) = isV v
    fun recPrf p = Prf_isFree ifz p
  in
    case p of
      PWeakening_prf (A, p) =>
        (Truth.Expression.isFree ifz A) orelse recPrf p
    | PWeak_prf (c, p) =>
        (Ctx.Expression.isFree ifz c) orelse recPrf p
    | PInCtx_prf (c, p) =>
        (Ctx.Expression.isFree ifz c) orelse recPrf p
    | PA0_prf => false
    | PA1_prf => false
    | PA2_prf => false
    | PA3_prf => false
    | PA4_prf => false
    | PA5_prf => false
    | PA6_prf => false
    | PA7_prf => false
    | PA8_prf => false
    | PA9_prf => false
    | PA10_prf => false
    | PA11_prf => false
    | PA12_prf => false
    | PA13_prf => false
    | PCredo_prf p => recPrf p
    | POmnis_prf p => recPrf p
    | PInT_prf p => recPrf p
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
    | PComprAx_prf _ => false
    | PEpsChoiceAx_prf _ => false
    | PEpsClassAx_prf _ => false
    | PEpsIndAx_prf => false
    | PPowSetAx_prf => false
    | PIffFwd_prf => false
    | PIffBwd_prf => false
    | PIffIntro_prf => false
    | PKernelDef_prf (_, lvs) => List.exists isLV lvs
    | PLeftInSoundAx_prf => false
    | PRightInSoundAx_prf => false
    | PHeredityAx_prf => false
    | PSizeLimAx_prf => false
    | PPairSetAx_prf => false
    | POmegaSetAx_prf => false
    | PTarskiAx_prf => false
    | PThm_prf _ => false  (* a citation contains no expression *)
    | PAlias_prf (_, ps, b) => List.exists recPrf ps orelse recPrf b
    | PSlot_prf _ => false
    | PReflDec_prf p => Truth.Expression.isFree ifz p
    | PSigmaAx_prf (phi, t, _) => (Truth.Expression.isFree ifz phi) orelse (Class.Expression.isFree ifz t)
    | PSigmaClassAx_prf (a, t, _) => (Class.Expression.isFree ifz a) orelse (Class.Expression.isFree ifz t)
    | PZetaAx_prf _ => false
    | PZetaClassAx_prf (a, t, _, _) => (Class.Expression.isFree ifz a) orelse (Class.Expression.isFree ifz t)
    | PBinderDef_prf (_, _, phi, _) => Truth.Expression.isFree ifz phi
    | PIfDef_prf (phi, A, B, _) =>
        (Truth.Expression.isFree ifz phi)
          orelse (Class.Expression.isFree ifz A)
          orelse (Class.Expression.isFree ifz B)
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
  | VSmall_Obj (soe:Small.Obj.Expression) => Small.Obj.Expression.isFree ifz soe
  | VDec (t,ty) => (Class.Expression.isFree (isFree_cons bovar x ((Nat.succ aqtcnt):Nat.t)) t)
  | VTruth f => Truth.Expression.isFree ifz f
  | VClass_Expression _ =>
      (* Rank-1 traversal cannot inspect the embedded class-expression
         level; conservatively report a possible occurrence. *)
      true
  | VTruth_Expression _ => true (* the same over-approximation as VClass_Expression *)
  | VTheory th => Theory.Expression.isFree ifz th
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
  | UNat          => false
  | UChar         => false
  | UString       => false
  
  | UCtx          => false
  | UPrf          => false
  | URestr        => false
  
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
  | OpConstructor c =>
      Constructors_isFree Huge.Col.Expression.isFree Huge.Col.Expression.isFree ifz c
  | OpWoInPr => false
  | OpLOST => false
;

Huge.Col.Expre.isFree_ref := Huge_Col_Expre_isFree;

fun Huge_Col_Expression_isFree (ifz:isFree.state) es =
  (sion_isFree Huge.Col.Expre.isFree) ifz es;

Huge.Col.Expression.isFree_ref := Huge_Col_Expression_isFree;

fun Theory_Expre_isFree (ifz:isFree.state) (HI pth:Theory.Expre) : bool =
  case pth of
    IpTau => false
  | IpFau => false
;

Theory.Expre.isFree_ref := Theory_Expre_isFree;

fun Theory_Expression_isFree
  (ifz:isFree.state)
  es
  : bool =
  (sion_isFree Theory.Expre.isFree) ifz es;

Theory.Expression.isFree_ref := Theory_Expression_isFree;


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
(*  | CEps (v, f) => if Variable_eq x v then false else (Truth.Expression.isFree bovar x f) *)
(*  | CKappa B => LBoundTruth.Expression.isFree bovar x B *)
      CpKappa B => (Fm_TyBound_isFree ifz B)
    | CpEps B   => (Fm_TyBound_isFree ifz B)
    | CpEpsClass B => (Fm_TyBound_isFree ifz B)


(**LBound_isFree Truth.Expression.isFree (ifz:isFree.state) B**)
(*CLam
    | CpLam t   => LBound_isFree Class_Expression_isFree (ifz:isFree.state) t  (* avoid *)
*)
    | CpSymbol (_, _, vals) => List.exists (fn v => Large.Obj.Expression.isFree ifz v) vals
    | CpBinder (_, B) => Fm_TyBound_isFree ifz B
  (** QUOTATION: Encoding the syntactic entities **)
    | CpEnc va => (Large.Obj.Expression.isFree
  (isFree_cons bovar x aqtcnt) va
  )
    | CpFV lme => (Large.Term.Expression.isFree ifz lme)
    | CpCtxFV xe => (Ctx.Expression.isFree ifz xe)
  end;

(* Free variables of a class expression.  [EVar] denotes a class-typed
   variable, and only its name is compared.  Antiquoted and evaluated
   subexpressions are treated as in sion_isFree. *)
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
    (* [WHY] SOUNDNESS (#8206): the value of a code may contain any object variable, as in
       sion_isFree. Comparing only the name of k in [[k]] allowed ForaR over y with [[k]] in the
       context, and then y in W |- forall y. y in W. *)
    | EAnti _         => sion_isFree (fn _ => fn _ => true) ifz t
    | EEval _         => sion_isFree (fn _ => fn _ => true) ifz t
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


fun TLPredicate_isFree ty
(ifz:isFree.state)(LPredicate_id hp:LPredicate.t):bool =
  case hp of
    LTpDef (B:Truth_Expre sion LBound_t) =>
      TLBound_isFree ty Truth.Expression.isFree (ifz:isFree.state) B
  | LTpEmb (lce:Huge_Col_Expre sion) =>(* BAD CASE TODO *)
     Huge.Col.Expression.isFree ifz lce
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
(*  | CQuoteTruth_Expression t => Truth.Expression.isFree (Variable.meta x) t*)
  | TpHolds s => Stmt.Expression.isFree (ifz:isFree.state) s   (* maybe add one meta? maybe better not *)
  | TpIn (t1,t2) => (
      (Class.Expression.isFree (ifz:isFree.state) t1)
        orelse
      (Class.Expression.isFree (ifz:isFree.state) t2)
    )
  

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
  | TpBinder (_, B) => Fm_TyBound_isFree ifz B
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

(* [WHY] SOUNDNESS (#8239): a formula of a sequent is stored as its code, and the code of [[phi]] is
   the variable phi itself. As a code phi depends on no object variable, but the formula [[phi]]
   may contain every one: the eigenvariable conditions must look at the formula. With the test
   above, the context [[phi]] allowed the step from [[phi]] to forall x. [[phi]]. *)
fun sequent_formula_isFree (ifz:isFree.state) (e:Truth.Expression.Expression) : bool =
  Truth.Expression.isFree ifz (mk_anti e);

(* [WHY] SOUNDNESS (#8238): the arguments of FFI, IFV, CtxIFV and FV. Without these assignments
   they kept the generated default [false], so IFV(v, psi) had no free variable: ForaR could bind
   a psi that is free in a hypothesis IFV(v, psi), and ForaL left psi uninstantiated (simSubst
   below). Any argument that is not a variable, a formula code or a class code is reported as a
   possible occurrence. *)
fun Large_Term_Expression_isFree (ifz:isFree.state) (e:Large.Term.Expression) : bool =
  let val TyVariable_id (w, _) = #field_x ifz in
    case e of
      EVar v => Variable_eq v w
    | EInject (HLT (VTruth c)) => Truth.Expression.Expression.isFree ifz c
    | EInject (HLT (VClass c)) => Expression_isFree Class.Expression.isFree ifz c
    | _ => true
  end;

Large.Term.Expression.isFree_ref := Large_Term_Expression_isFree;

(* A literal variable name is a constant: it contains no variable occurrence. *)
fun Variable_Expression_isFree (ifz:isFree.state) (e:Variable.Expression) : bool =
  let val TyVariable_id (w, _) = #field_x ifz in
    case e of
      EVar v => Variable_eq v w
    | EInject (IVariable_Expre (HQuote (EInject (IName_Expre (HS _))))) => false
    | _ => true
  end;

Variable.Expression.isFree_ref := Variable_Expression_isFree;



fun
 Ctx_isFree (ifz:isFree.state) (Gamma:Ctx) : bool =
let
  val (bovar : BoundVars) = (#field_bovar ifz)
  val (x:TyVariable) = (#field_x ifz)
  val (aqtcnt:Nat.t) = (#field_aqtcnt ifz)
in
   case Gamma of
     XCtx l =>
       (* D1 (PLAN_7): the hypotheses are formula objects; a literal quotation is inspected inside *)
       (disj_list (List.map (Truth.Expression.Expression.isFree (ifz:isFree.state)) l) )
end
;

Ctx.isFree_ref := Ctx_isFree;

fun Ctx_Expression_isFree (ifz:isFree.state) es =
  (sion_isFree Ctx.Expre.isFree) ifz es;

Ctx.Expression.isFree_ref := Ctx_Expression_isFree;


fun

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

fun      Stmt_Expression_Expression_isFree ifz t = Expression_isFree      Stmt_Expression_isFree ifz t
;

fun     Restr_Expression_isFree ifz t = Expression_isFree     Restr_isFree ifz t
;

(* [WHY] A second, identical definition of Truth_Expression_Expression_isFree stood here and
   shadowed the wired one above (#8095); it was removed. *)


(* [WHY] D6 (operator 2026-12-03, docs/decisions.txt "model-differences"): a context is a set
   of formulas, as in the model; two contexts agree when every formula of one occurs in the other
   (structural equality, no alpha-renaming).  The list order and repetitions do not matter.
   Sound for classical sequents, which have exchange and contraction. *)
fun ctx_list_same_set (l1 : Truth.Expression.Expression list) (l2 : Truth.Expression.Expression list) : bool =
  List.all (fn x => List.exists (fn y => x = y) l2) l1 andalso
  List.all (fn y => List.exists (fn x => x = y) l1) l2;

(* the first context is kept, in its own order *)
fun merge_contexts ((XCtx l1):Ctx) ((XCtx l2):Ctx) : Ctx * bool =
  if ctx_list_same_set l1 l2 then ((XCtx l1), true) else ((XCtx []), false)

(** simultaneous substitution **)


fun A_bulk_isFree a_isFree (bovar:BoundVars) (bulk : TyVarList) (aqtcnt:Nat.t) (t : 'a) : bool =
let
in
  (disj_list (map (fn v => a_isFree (isFree_cons bovar v (aqtcnt:Nat.t)) t) bulk))
end
;
val Class_Expression_bulk_isFree = A_bulk_isFree Class.Expression.isFree;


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


(**
 polymorphic function
IMPUT:
A_simSubst a function of substitution of for a type 'a.

Argument acc stores previously bound variables.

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
  (et:Huge.Col.Expression)
  (A_simSubst :  simSubst.state -> 'a -> 'a option)
  (ssz:simSubst.state)
  (B:'a LBound)
  : ('a LBound) option =
  case B of
    (LBound_id ( (LVariable_id vvm, ff))) =>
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
  | _ => raise(excErr (make_err (dsz:dStr.state) "Class" va) )
;


fun Value2VTruth (dsz:dStr.state) (va:Large.Obj.Expression) : Truth.Expression =
  case va of
    (EInject (HLO (VTruth f)))  => f
  | _ => raise(excErr (make_err (dsz:dStr.state) "Truth" va) )
;
(**)


val Class_Expression_spec : Class.Expression CongSpec =
  CongSpec_cons TClass Class.Expression.isFree (Value2VClass dStr_init) (EVar);


val Truth_Expression_spec : Truth.Expression CongSpec =
  CongSpec_cons TTruth Truth.Expression.isFree (Value2VTruth dStr_init) (EVar);


fun
Variable_simSubst
  (cs:''a CongSpec) (*(a:Huge.Col.Expression(*Type*)) a_isFree (conve:Value->''a) (ko:Variable->''a)*)
(*(acc : TyVarList) (rl:Restr list) (aqtcnt:Nat.t)*)
  (ssz:simSubst.state)
  (x:Variable)
  : ''a option =
let  
  val a        = (#field_a         cs): Huge.Col.Expression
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

                (* note: this is why the type of values maybe should not have variables itself *)
                NONE
              else
                SOME t)
            )
        )
      end
      else
        defaultReturn)
      (* [WHY] #8095: x is not a concrete name (e.g. an antiquoted IVariable_t (EVar gv), as
         in def_class_conditional), so it may denote v after instantiation.  Previously ERROR;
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
(*(acc : TyVarList) (rl:Restr list) (aqtcnt:Nat.t)*)
(*(X:Huge.Col.Expression(*Type*)) A_simSubst (conve:Large.Obj.Expression->''a) (ko:Variable->''a)*)
fun Expression_simSubst
  (cs:''a CongSpec)
  A_simSubst
  (ssz:simSubst.state)
  (at:''a expression)
  : (''a expression) option = (
let
  val a        = (#field_a         cs): Huge.Col.Expression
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


val Class_Expression_Variable_simSubst =
  Variable_simSubst Class_Expression_spec;(*OpClass Class_Expression_isFree (Value2VClass dStr_init) (CEVar);*)

val  Truth_Expression_Variable_simSubst =
  Variable_simSubst Truth_Expression_spec;(*TTruth Truth.Expression.isFree (Value2VTruth_Expression dStr_init) (FVar);*)

(* and so on... *)


fun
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


fun
 Stmt_Expression_simSubst (ssz:simSubst.state) (s:Stmt.Expression) : Stmt.Expression option =
  case s of
    (EInject (HA (ApStmt (th, tc, tf)))) => Option.map
    (fn x => (EInject (HA (ApStmt x))))
    (
      Option.mymap3 (fn e1 => fn e2 => fn e3 => (e1,e2,e3))
      (    Theory.Expression.simSubst  (ssz:simSubst.state) th )
      (       Ctx.Expression.simSubst  (ssz:simSubst.state) tc )
      (* [WHY] D1 (operator 2026-12-05, docs/plans/PLAN_7_QUOTED_SEQUENT.md): every slot is a formula
         object, so substitution into a statement treats each hypothesis like the conclusion: it is
         refused (NONE) when a substituted variable occurs free in a quotation, and is the identity
         otherwise (a statement inside Holds is a code; slice_f test 6). *)
      (  Truth.Expression.Expression.simSubst (ssz:simSubst.state) tf )
    )
  (* Only literal sequents have an active substitution traversal here.
     Other statement expressions admit the identity substitution. *)
  | _ => if List.null (#field_rl ssz) then SOME s else NONE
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
  | VSmall_Obj  sva => Option.map VSmall_Obj   ( Small.Obj.Expression.simSubst  (ssz:simSubst.state) sva) 
  | VTruth     f => Option.map VTruth  ( Truth.Expression.simSubst  (ssz:simSubst.state) f  )
  | VTheory th => Option.map VTheory (Theory.Expression.simSubst ssz th)
  | VDec (t,ty) =>
    Option.map VDec (
    Option.mymap2 (fn e1 => fn e2 => (e1,e2))
     (Class.Expression.simSubst  (ssz:simSubst.state) t) (*sic!*)
     (Huge.Col.Expression.simSubst   (ssz:simSubst.state) ty) (*sic! just in case, types should not have free variables *)
    )
  (* a family or a code as an object: substitution into it is refused, as in the last case below *)
  | _ => if null (#field_rl ssz) then SOME phva else NONE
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
   variable occurs in the type (e.g. a Type-variable A used as a quantifier type in axm_meta_instantiation).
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
);

(* [WHY] An earlier stub of Huge_Col_Expression_simSubst (returning SOME ty unconditionally)
   stood here; nothing referenced it before the real definition below shadowed it, so it was
   removed (2026-11-24).  Dispatch goes through Huge.Col.Expression.simSubst_ref. *)

(* A theory or context slot can itself be an expression. Retaining a bare
   variable is exact when every substitution names a different concrete
   variable. Computed names can coincide after instantiation. *)
fun preserve_indirect_slot (ssz:simSubst.state) slot =
  case (#field_rl ssz, slot) of
    ([], _) => SOME slot
  | (rs, EVar (IVariable_t (EInject (IName_Expre (HS name))))) =>
      let fun distinct (RSubst (IVariable_t (EInject (IName_Expre (HS target))), _)) =
                name <> target
            | distinct _ = false
      in if List.all distinct rs then SOME slot else NONE end
  | _ => NONE;


fun Truth_Expression_LBound_simSubst
  (ssz:simSubst.state)
  bvf
  = (
    (LBound_simSubst Truth.Expression.simSubst) ssz bvf
);


fun Truth_Expression_Expression_LBound_simSubst
  (ssz:simSubst.state)
  bvf
  = (
    (LBound_simSubst Truth.Expression.Expression.simSubst) ssz bvf
);

fun Fm_TyBound_simSubst (ssz:simSubst.state)
    (Fm_TyBound_id (TyBound_id (vty as TyVariable_id (v, ty), f))) : Fm_TyBound_t option =
  (* The domain is in the enclosing scope. Only the body binds v. *)
  case Huge.Col.Expression.simSubst ssz ty of
    NONE => NONE
  | SOME ty' =>
      Option.map (fn f' => Fm_TyBound_id (TyBound_id (TyVariable_id (v, ty'), f')))
        (Truth.Expression.simSubst (LBound_state vty ssz) f);


(* [WHY] PLAN_9 step 3 (#8236): which quoted formulas and class terms may be spliced for a code
   variable (06_definitions.ML sets the tests; until then nothing is). A formula may
   contain [[v]] for the code variables v that the first argument admits (Fm_0+, #8239). *)
val fm_code_splice_ok_ref : ((Variable -> bool) -> Truth.Expression -> bool) ref =
  ref (fn _ => fn _ => false);
val class_code_splice_ok_ref : (Class.Expression -> bool) ref = ref (fn _ => false);

(* [WHY] SOUNDNESS (#8206): LBound_state has already removed the substitution for a variable bound
   with the same name and sort. If the variable of an active substitution is bound here, the binder
   has another sort and the substituted variable is still free, so the antiquotation cases refuse.
   Returning the term unchanged dropped the substitution, and |- Bot was derivable. *)
fun bound_here (ssz:simSubst.state) (v:Variable) : bool =
  List.exists (fn TyVariable_id (b, _) => Variable_eq b v) (#field_acc ssz);

(* [WHY] SOUNDNESS (#8239, mktd1_model.tex, lemma "Splicing a code"): the object variables of a
   spliced formula are captured on purpose, but its code variables denote their outer values, so
   the splice is refused where a binder of that name, of any sort, stands around it. *)
fun fm_code_enters (ssz:simSubst.state) (f:Truth.Expression) : bool =
  (!fm_code_splice_ok_ref) (fn v => not (bound_here ssz v)) f;

fun Class_Expression_simSubst
  (ssz:simSubst.state)
  (u:Class.Expression)
  : Class.Expression option = (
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
  (* [WHY] PLAN_9 (#8236): splice a class-term code, as Truth_Expression_simSubst does for
     formula codes: [[<t>]] = t (t object-level, its object variables captured), [[k]] = [[k']]. *)
  | EAnti (EVar k) =>
      (case List.find (fn RSubst (v, _) => Variable_eq v k) rl of
         SOME (RSubst (_, EInject (HLO (VClass_Expression c)))) =>
           if not (aqtcnt = Nat.zero) then NONE
           else if bound_here ssz k then NONE
           else
             (case c of
                EInject (HQuote t) => if (!class_code_splice_ok_ref) t then SOME t else NONE
              | EVar k' => if bound_here ssz k' then NONE else SOME (EAnti (EVar k'))
              | _ => NONE)
       | _ => if class_may_occur u then NONE else SOME u)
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
      CpKappa B => (
        Option.map (CpKappa (*o EInject o HQuote*)) (Fm_TyBound_simSubst (ssz:simSubst.state) B)
      )
    | CpEps B => (
        Option.map CpEps (Fm_TyBound_simSubst (ssz:simSubst.state) B)
      )
    | CpEpsClass B => (
        Option.map CpEpsClass (Fm_TyBound_simSubst (ssz:simSubst.state) B)
      )

(*CLam
  | CLam   b => Option.map CLam   ((LBound_simSubst Class.Expression.simSubst) (ssz:simSubst.state) b) (* b - bound class*)
*)
(* Two cases:
Case1: x=w
  {w|phi}[t/x]
= {w|phi}[t/w]
= {w|phi} (nothing changed since w is not free in class {w|phi})
Case2:
what if w is free in t? This will work only if w is not free in phi, otherwise it will give error message.
{w|phi}[t/x] =  {w|phi[t/x]}


*)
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
    | CpBinder (s, B) => Option.map (fn B' => CpBinder (s, B')) (Fm_TyBound_simSubst ssz B)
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



fun is_identity (phi:Variable) (v:Variable, va:Large.Obj.Expression) : bool =
  case va of
    EInject (HLO (VClass (EVar w))) => Variable_eq w v andalso not (Variable_eq v phi)
  | _ => false;

fun
 Truth_Expression_simSubst (ssz:simSubst.state) (at:Truth.Expression) : Truth.Expression option =
  case at of
    EVar v => Variable_simSubst Truth_Expression_spec ssz v
  | ELOS va => Option.map ELOS (Large.Obj.Expression.simSubst ssz va)
  (* [WHY] PLAN_9 step 3 (#8236): splice a formula code for a formula variable phi : Fm.
     [[phi]] at an assignment rho is Holds(rho(phi), rho), so [[<f>]] = f, and the object
     variables of f are captured by the binders around the antiquotation: that is the meaning,
     not a clash. A code variable inside a quotation denotes its outer value (quasi-quotation,
     #8194) and must not be captured, so the code is a variable not bound here, or the
     quotation of a formula of Fm_0+ (restriction R, #8161, #8239). Only at rank 0. *)
  | EAnti (EVar phi) =>
      (case List.find (fn RSubst (v, _) => Variable_eq v phi) (#field_rl ssz) of
         SOME (RSubst (_, EInject (HLO (VTruth_Expression c)))) =>
           if not ((#field_aqtcnt ssz) = Nat.zero) then NONE
           else if bound_here ssz phi then NONE
           else
             (case c of
                EInject (HQuote f) => if fm_code_enters ssz f then SOME f else NONE
              | EVar psi => if bound_here ssz psi then NONE else SOME (EAnti (EVar psi))
              | _ => NONE)
       | _ =>
           (* [WHY] (#8239) [[phi]] may contain every object variable x, but [[phi]][x/x] is
              [[phi]], exactly. Only here: where x is the name of a code (Holds, phi = x), the
              instance at type Class stays refused. *)
           if List.exists
                (fn RSubst (v, va) =>
                   not (is_identity phi (v, va)) andalso
                   Truth_Expression_isFree
                     (isFree_cons (#field_acc ssz) (TyVariable_id (v, typeof va)) (#field_aqtcnt ssz)) at)
                (#field_rl ssz)
           then NONE else SOME at)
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
  (Option.map (EInject o HP)) (
  case A of
    TpBot => SOME TpBot
  | TpTop => SOME TpTop
  | TpNeg         f => va1 TpNeg  (ssz:simSubst.state) f
  | TpImpl (f1, f2) => va2 (curry TpImpl) (ssz:simSubst.state) f1 f2
  | TpIff  (f1, f2) => va2 (curry TpIff ) (ssz:simSubst.state) f1 f2
  | TpAnd  (f1, f2) => va2 (curry TpAnd ) (ssz:simSubst.state) f1 f2
  | TpOr   (f1, f2) => va2 (curry TpOr  ) (ssz:simSubst.state) f1 f2
  | TpFora b_vty_B =>
      (Option.map TpFora (Fm_TyBound_simSubst ssz b_vty_B))
  | TpExis b_vty_B =>
      (Option.map TpExis (Fm_TyBound_simSubst ssz b_vty_B))
  | TpIn  (t1,t2) => Option.map_pair TpIn (
      (Class.Expression.simSubst (ssz:simSubst.state) t1),
      (Class.Expression.simSubst (ssz:simSubst.state) t2)
    )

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
  | TpBinder (s, B) => Option.map (fn B' => TpBinder (s, B')) (Fm_TyBound_simSubst ssz B)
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
        (Option.sequenceOptions (List.map (Truth.Expression.Expression.simSubst  (ssz:simSubst.state)) l))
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
      EInject (HX (XCtx l)) =>
        Option.map
          (fn l' => EInject (HX (XCtx l')))
          (Option.sequenceOptions
             (List.map (Truth.Expression.Expression.simSubst ssz) l))
    | _ => preserve_indirect_slot ssz tGamma
;

fun
  Restr_Expression_simSubst  (ssz:simSubst.state) (tR:Restr.Expression) : Restr.Expression option =
    (* [WHY] #8206: substitution is not implemented here, so an active one is refused, not dropped *)
    if null (#field_rl ssz) then SOME tR else NONE
;

fun
  Stmt_Expression_Expression_simSubst  (ssz:simSubst.state) (tS:Stmt.Expression.Expression) : Stmt.Expression.Expression option =
    (* [WHY] #8206: substitution is not implemented here, so an active one is refused, not dropped *)
    if null (#field_rl ssz) then SOME tS else NONE
;

(* The object that replaces the variable v here, if any. *)
fun active_subst (ssz:simSubst.state) (v:Variable) : Large.Obj.Expression option =
  if bound_here ssz v then NONE
  else Option.map (fn RSubst (_, va) => va)
         (List.find (fn RSubst (w, _) => Variable_eq w v) (#field_rl ssz));

(* a code that may replace a code variable here: a quotation, or a variable that is not captured *)
fun code_enters quote_enters (ssz:simSubst.state) c : bool =
  #field_aqtcnt ssz = Nat.zero andalso
  (case c of
     EInject (HQuote e) => quote_enters e
   | EVar k => not (bound_here ssz k)
   | _ => false);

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
    let
      fun other () =
        if List.exists
             (fn RSubst (v, va) =>
                Truth.Expression.Expression.isFree
                  (isFree_cons (#field_acc ssz) (TyVariable_id (v, typeof va)) (#field_aqtcnt ssz))
                  ttp)
             (#field_rl ssz)
        then NONE
        else SOME ttp
    in
      (* [WHY] (#8239) A slot of Holds that is the code variable phi denotes the value of phi, so
         the code replaces it, as in lemma "Splicing a code" (docs/models/mktd1_model.tex). A code
         has no object variable that a binder around Holds could capture. *)
      case ttp of
        EVar v =>
          (case active_subst ssz v of
             SOME (EInject (HLO (VTruth_Expression c))) =>
               if code_enters (fm_code_enters ssz) ssz c then SOME c else NONE
           | _ => other ())
      | _ => other ()
    end
;

(* PLAN_9 step 9 (#8239): a theory variable is replaced by T, by F, or by a theory variable that is
   not captured here. Every other replacement of a variable that stands in the slot is refused. *)
fun Theory_Expression_simSubst (ssz:simSubst.state) (th:Theory.Expression) : Theory.Expression option =
  case th of
    EInject (HI _) => SOME th
  | EVar v =>
      (case active_subst ssz v of
         SOME (EInject (HLO (VTheory (th' as EInject (HI _))))) => SOME th'
       | SOME (EInject (HLO (VTheory (th' as EVar w)))) => if bound_here ssz w then NONE else SOME th'
       | _ => preserve_indirect_slot ssz th)
  | _ => preserve_indirect_slot ssz th;

fun refuse_if_occurs
  (a_isFree : isFree.state -> 'a -> bool) (ssz:simSubst.state) (e:'a) : 'a option =
  if List.exists
       (fn RSubst (v, va) =>
          a_isFree
            (isFree_cons (#field_acc ssz) (TyVariable_id (v, typeof va)) (#field_aqtcnt ssz)) e)
       (#field_rl ssz)
  then NONE
  else SOME e;

(* [WHY] SOUNDNESS (#8238): the arguments of FFI, IFV, CtxIFV and FV kept the generated default,
   the identity, so a substitution into them was silently dropped. A code variable is replaced by
   the code; in every other case the substitution is refused (NONE) when a substituted variable
   may occur. *)
fun Large_Term_Expression_simSubst
  (ssz:simSubst.state) (e:Large.Term.Expression) : Large.Term.Expression option =
  let
    fun other () = refuse_if_occurs Large_Term_Expression_isFree ssz e
  in
    case e of
      EInject (HLT (VTruth (EVar v))) =>
        (case active_subst ssz v of
           SOME (EInject (HLO (VTruth_Expression c))) =>
             if code_enters (fm_code_enters ssz) ssz c then SOME (EInject (HLT (VTruth c))) else NONE
         | _ => other ())
    | EInject (HLT (VClass (EVar v))) =>
        (case active_subst ssz v of
           SOME (EInject (HLO (VClass_Expression c))) =>
             if code_enters (!class_code_splice_ok_ref) ssz c then SOME (EInject (HLT (VClass c))) else NONE
         | _ => other ())
    | _ => other ()
  end;

(* A variable of sort Variable is only renamed: the replacement object is VClass (EVar y). *)
fun Variable_Expression_simSubst
  (ssz:simSubst.state) (e:Variable.Expression) : Variable.Expression option =
  case e of
    EVar v =>
      (case active_subst ssz v of
         SOME (EInject (HLO (VClass (EVar y)))) =>
           if bound_here ssz y then NONE else SOME (EVar y)
       | _ => refuse_if_occurs Variable_Expression_isFree ssz e)
  | _ => refuse_if_occurs Variable_Expression_isFree ssz e;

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
val _ = Large.Term.Expression.simSubst_ref := Large_Term_Expression_simSubst;
val _ =   Variable.Expression.simSubst_ref :=   Variable_Expression_simSubst;


