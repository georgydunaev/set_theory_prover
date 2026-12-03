(**
  program/newchecker/05_rules.ML
  Component lines 8344..9649 of newchecker architecture.
**)

(**** AXIOMS & BASIC DEFINITIONS ****)

(**
Here Sequent calculus system LK restricted to
the consequents of length 1 is used.
https://en.wikipedia.org/wiki/Sequent_calculus
**)

(* variant1 *)
(* [WHY] The generated syntax modules expose mutable eq_ref hooks. Kernel
   equality must use immutable structural comparison: changing a presentation
   hook must never turn Top and Bot into equal premises (MP/Cut/OrL). *)
fun Ctx_eq (c1:Ctx) (c2:Ctx) : bool = (c1=c2);
fun Ctx_Expression_eq (c1:Ctx.Expression) (c2:Ctx.Expression) : bool = (c1=c2);
fun Truth_Expression_Expression_eq (c1:Truth.Expression.Expression) (c2:Truth.Expression.Expression) : bool = (c1=c2);

(* variant2 *)
fun Ctx_eq ((XCtx c1):Ctx) ((XCtx c2):Ctx) : bool =
  (List.length c1 = List.length c2) andalso
  conj_list (map (fn (x,y) => Truth_Expression_eq x y) (ListPair.zip (c1, c2)));

fun Ctx_Expression_eq (c1:Ctx.Expression) (c2:Ctx.Expression) : bool = (c1=c2);




(******************************************DERIVATION NOT OBSOLETE *)
(*** Direct rules: ***)

(** There are some experiments here: **)

(**
  L|-B
------ Weakening
A,L|-B
**)


(**
A in L
----- FromCtx
L|-A
**)

(** End of experiments. **)


(** Rule: cheat **)

fun AStmt_Expression (th, tGamma, tB)
  = (EInject (HA (ApStmt (th, tGamma, tB))));

fun Stmt_Expression th tGamma tB = (EInject (HA (ApStmt (th,tGamma,tB))));


fun cheat_Stmt_Expression wau l f = (Stmt_Expression wau l f);
fun Fm_EQuote pe = EInject (HQuote pe);
(* [WHY] D1: a quoted formula given to a rule as a proof-term argument (these are still
   quotations) becomes a plain formula: <phi> gives phi.  Any other shape is rejected, exactly as
   the rules rejected it before D1 (they matched only literal quotations). *)
fun Fm_Unquote (e : Truth.Expression.Expression) : Truth.Expression =
  case e of
      EInject (HQuote f) => f
    | _ => raise (excErr "Fm_Unquote: expected a quoted formula <phi>");

(** Rule: Weakening **)
fun Weakening_Stmt_Expression (A:Truth.Expression(* expression*)) ((EInject (HA (ApStmt (th, tGamma, tB)))):Stmt.Expression) : Stmt.Expression =
  case tGamma of
    EInject (Ctx_Expre_id C1) => (
(**
    EQuote gamma => (
      case gamma of
        (XCtx C1) =>
**)
        AStmt_Expression (th, EInject (
        Ctx_Expre_id ((*EInject*) (HL (LpCons (Fm_EQuote A,EInject C1))))
        (** XCtx (A::C1) **)
        ), tB)
    )
  (* Active kernel representation: the context is a list of formulas. *)
  | EInject (Ctx_t2Expre_tmp (XCtx l)) =>
      AStmt_Expression
        (th, EInject (Ctx_t2Expre_tmp (XCtx (A :: l))), tB)
  | _ => raise (excErr "Weakening_Stmt_Expression: malformed context")
;

(* fun Ctx2Ctx_Expression = *)
(* [WHY] Append of two formula-list expressions.  The previous body returned the EMPTY list
   whenever the first list was non-empty ("TODO!!!!").  It has no caller yet; it is the append
   that the list-expression representation of contexts (Ctx_Expre_id) needs for Weak/InCtx. *)
fun Truth_Expression_List_Expression_concat
(e1:Truth.Expression.Expre erpxE_List_Expre sion)
(e2:Truth.Expression.Expre erpxE_List_Expre sion)
: Truth.Expression.Expre erpxE_List_Expre sion
=
  case e1 of
    EInject (HL LpNil) => e2
  | EInject (HL (LpCons (fee, rest))) =>
      EInject (HL (LpCons (fee, Truth_Expression_List_Expression_concat rest e2)))
  | _ => raise (excErr "Truth_Expression_List_Expression_concat: not a concrete list")
;

(** Rule: Weak **)
fun Ctx_EQuote ctx = EInject (Ctx_t2Expre_tmp ctx);

fun Weak_Stmt_Expression
(ce:Ctx.Expression)
(*((AStmt_Expression (th, tGamma, tB)):Stmt.Expression)*)
(se:Stmt.Expression)
: Stmt.Expression =
  (
  case ce of
    (EInject (Ctx_t2Expre_tmp (XCtx l))) =>
  (
  case se of
    (EInject (HA (ApStmt (th, tGamma, tB)))) =>
  (
  case tGamma of
   (** GOOD, TODO LATER
   Einject (Ctx_Expre_id C1) => ...
   **)
   EInject (Ctx_t2Expre_tmp (XCtx C1)) => (
(**
    EQuote gamma => ()
      case gamma of
        XCtx C1 =>
**)
 (* todo: move operations on lists to expressions *)
    (AStmt_Expression
      (
        th,
        EInject (Ctx_t2Expre_tmp (XCtx (l @ C1))),
(*        EQuote (XCtx (l @ C1)),*)

        tB
      )
    )
    )
  | _ => raise (excErr "Weak_Stmt_Expression: malformed context")
  )
  | _ => raise (excErr "Weak_Stmt_Expression: malformed statement")
  )
  | _ => raise (excErr "Weak_Stmt_Expression: malformed added context")
  )
;

(** Rule: InCtx **)
fun InCtx_Stmt_Expression (EInject (Ctx_t2Expre_tmp (XCtx l)):Ctx.Expression) (EInject (HA (ApStmt (th, tGamma, tB))):Stmt.Expression) : Stmt.Expression =
  case tGamma of
    EInject (Ctx_t2Expre_tmp gamma) => (
      case gamma of
        XCtx C1 =>
  EInject (HA (ApStmt (th, EInject (Ctx_t2Expre_tmp (XCtx (C1 @ l))), tB))
    )
    )
  | _ => raise (excErr "InCtx: malformed statement context (expected active XCtx list)")
;

(** Rule: Identity **)
(**
----- Ident
A|-A
**)

fun Ident_Stmt_Expression
  (th:Theory.Expression)
  (tA:Truth.Expression(* expression*)) : Stmt.Expression =
(*
  case eeA of
    (EInject (HQuote tA)) =>
*)
    EInject (HA (ApStmt (th, Ctx_EQuote (XCtx [tA]), tA)));

(* The following rule is too general, but should I tolerate it? *)
(** Rule: Cut  **)
(**
 T1:(C1|-A) & T2:(A,C2|-B) ==> (Cut T1 T2):(C1,C2|-B)
**)
(**
 (C1|-A)       (A,C2|-B)
 ----------------------- Cut
      (C1,C2|-B)
**)

(**
TODO: add a check that Fau = Fau'
**)
fun Cut_Stmt_Expression
  (EInject (HA (ApStmt (Fau , tGamma1, tA))):Stmt.Expression)
  (EInject (HA (ApStmt (Fau', tGamma2, tB))):Stmt.Expression)
  : Stmt.Expression =
  if not (Theory_Expression_eq Fau Fau') then
    ERROR "Cut: premises belong to different theories!"
  else
  case (tGamma1, tGamma2) of
    (EInject (Ctx_t2Expre_tmp gamma1),
     EInject (Ctx_t2Expre_tmp gamma2)) => (
      case (gamma1, gamma2) of
        (XCtx C1, XCtx l2) =>
  let
    val (found, C2_rest) = List.partition (fn x => (tA = x)) l2
  in
    if List.null found then
      ERROR "Cut: formula A not found in assumptions of the second premise."
    else
      (EInject ( HA
      (ApStmt (Fau, Ctx_EQuote (XCtx (C1 @ C2_rest)), tB))
      ))
  end
  )
  | (_,_) => raise (excErr "Cut_Stmt_Expression: malformed context")
;

(*
fun ImplTerm (tA:Truth.Expression expression) (tB:Truth.Expression expression) : Truth.Expression expression =
  case (tA,tB) of
    (Fm_EQuote fA, EQuote fB) => EQuote (Impl fA fB)
  | (_,_) => raise (excErr "WIP: ImplTerm")
*)

(*EInject (Ctx_t2Expre_tmp !*)

fun liftNullary consta : Truth.Expression expression =
  EInject (HQuote consta);(*?*)

fun liftUnaryTerm oper (tA:Truth.Expression expression) : Truth.Expression expression =
  case tA of
    EInject (HQuote fA) => EInject (HQuote (oper fA))
  | _         => raise (excErr "liftUnaryTerm: expected HQuote truth expression")
;

fun liftBinaryTerm oper (tA:Truth.Expression expression) (tB:Truth.Expression expression) : Truth.Expression expression =
  case (tA,tB) of
    (EInject (HQuote fA), EInject (HQuote fB)) => EInject (HQuote (oper fA fB))
  | (_,_)                  => raise (excErr "liftBinaryTerm: expected pair of HQuote truth expressions")
;
(*
fun ImplTerm (tA:Truth.Expression expression) (tB:Truth.Expression expression) : Truth.Expression expression = liftBinaryTerm Impl;
*)
val  NegTerm = liftUnaryTerm Neg;

val ImplTerm = liftBinaryTerm Impl;
val   Or_Expression = liftBinaryTerm   Or;
val  AndTerm = liftBinaryTerm  And;

fun ForaTerm vty = liftUnaryTerm (Fora vty);
fun ExisTerm vty = liftUnaryTerm (Exis vty);

fun Truth_Expression_Expression_subst (va:Large.Obj.Expression) (lvl:Nat.t) (xm:Variable) x =
  case x of
    EInject (HQuote fA) =>  Option.map (EInject o HQuote) (Truth_Expression_subst va lvl xm fA)
  | _         => raise (excErr "Truth_Expression_Expression_subst: expected HQuote truth expression")
;

(** Rule: Implication Left **) (* kinda transitivity of implication *)
(**
(l |- A)      (B, l |- C)
------------------------- ImplL
((A -> B), l |- C)
**)
fun ImplL_Stmt_Expression
(*DEL
  ((ApStmt (Fau, tGamma1, tA)):Stmt.Expression)
  ((ApStmt (Fau, tGamma2, tC)):Stmt.Expression)
   : Stmt.Expression =
  case (tGamma1, tGamma2) of
    (EQuote gamma1, EQuote gamma2) => (
      case (gamma1, gamma2) of
)*)
  (EInject (HA (ApStmt (Fau , tGamma1, eeA))):Stmt.Expression)
  (EInject (HA (ApStmt (Fau', tGamma2, eeC))):Stmt.Expression)
  : Stmt.Expression = (EInject (HA (
  let val tA = eeA in
  (if not (Theory_Expression_eq Fau Fau') then
    ERROR "ImplL: premises belong to different theories!"
   else
  case (tGamma1, tGamma2) of
    (EInject (Ctx_t2Expre_tmp gamma1),
     EInject (Ctx_t2Expre_tmp gamma2)) => (
      case (gamma1, gamma2) of
        (XCtx Ant1, XCtx Ant2) =>
  (case Ant2 of
    [] => ERROR "ImplL: There are no assumptions in the Ctx.Expression of T2."
  | tB :: l =>
    if not (Ctx_eq (XCtx Ant1) (XCtx l)) then (
      Stmt.Expression.show (AStmt_Expression (Fau, Ctx_EQuote (XCtx Ant1), eeA));
      Stmt.Expression.show (AStmt_Expression (Fau, Ctx_EQuote (XCtx Ant2), eeC));
      ERROR "ImplL: contexts do not coincide."
    ) else
      (ApStmt (Fau, Ctx_EQuote (XCtx ((Impl tA tB)::l)), eeC))
  )
  ))
  end
  )))
;


(** Rule: Implication Right:**)
(**
(A, l |- B)
--------------- ImprR/Ded
(l |- (A -> B))
**)
fun ImplR_Stmt_Expression
  (EInject (HA (ApStmt (Fau, tGamma, tB))):Stmt.Expression)
  : Stmt.Expression = (EInject (HA (
  case tGamma of
    EInject (Ctx_t2Expre_tmp gamma) => (
      case gamma of
        XCtx Al => (
  case Al of
    [] => ERROR "ImplR: There are no assumptions in the Ctx."
  | tA :: l => (
  ApStmt (Fau, Ctx_EQuote (XCtx l),
  (Impl tA tB))))
)
  )))
;

(** Rule: Or Right:**)
(**
(l |- A)
--------------- OrR
(l |- A \/ B)
**)

fun Or1R_Stmt_Expression
  (f2:Truth.Expression.Expression)
  ((EInject (HA (ApStmt m))):Stmt.Expression): Stmt.Expression =
  (EInject (HA (ApStmt (
  case m of
    (wau,tg,f1) =>
    (wau,tg,(Or f1 (Fm_Unquote f2)))
  ))))
;

(**
(l |- B)
-------------
(l |- A \/ B)
**)

fun Or2R_Stmt_Expression
  (f1:Truth.Expression.Expression)
  ((EInject (HA (ApStmt m))):Stmt.Expression)
  : Stmt.Expression =
  (EInject (HA (ApStmt (
  case m of
    (wau,g,f2) =>
    (wau,g,(Or (Fm_Unquote f1) f2))
    (* G = (XCtx l) *)
  ))))
;
(** Or Left **)
(**
(A, l |- C)         (B, l |- C)
------------------------------- OrL
((A \/ B), l |- C)
**)

fun assert_same_theories funame wau1 wau2 =
  (if not((Theory_Expression_eq wau1 wau2)) then
    ERROR (funame^": Different theories!")
  else
    ()
  )


fun OrL_Stmt_Expression
  ((EInject (HA (ApStmt s1))):Stmt.Expression)
  ((EInject (HA (ApStmt s2))):Stmt.Expression)
  : Stmt.Expression =
  let
    (*val default_output = OrL_? s1 s2*)
  in
  (case s1 of
    (wau1, tg1, f1) =>
  (case s2 of
    (wau2, tg2, f2) =>
  (
  assert_same_theories "OrL" wau1 wau2;
  let val wau = wau1 in
(*
  (if not((Theory_Expression_eq wau1 wau2)) then
    ERROR "OrL: Different theories!"
  else
*)
(*DEL
  (case (tg1,tg2) of
    (EQuote g1, EQuote g2) =>
  (case g1 of
    (XCtx Ant1) =>
  (case g2 of
    (XCtx Ant2) =>

  case eeA of (EInject (HQuote tA)) =>
  case (tGamma1, tGamma2) of
    (EInject (Ctx_t2Expre_tmp gamma1),
     EInject (Ctx_t2Expre_tmp gamma2)) => (
      case (gamma1, gamma2) of
        (XCtx Ant1, XCtx Ant2) =>
*)
  (case (tg1,tg2) of
    (EInject hg1, EInject hg2) =>
  (case hg1 of
     (Ctx_t2Expre_tmp (XCtx Ant1)) =>
  (case hg2 of
     (Ctx_t2Expre_tmp (XCtx Ant2)) =>

  (case Ant1 of
    [] => ERROR "OrL: There are no assumptions in the Ctx."
  | vfA :: l1 =>(* TODO: prefixes to distinguish variable "A" from variable A here *)
  (case Ant2 of
    [] => ERROR "OrL: There are no assumptions in the Ctx."
  | vfB :: l2 =>
  (if not(((f1 = f2))) then
    ERROR "OrL: Different formulas!"
  else let val f = f1 in
  (if not(Ctx_eq (XCtx l1) (XCtx l2)) then
    ERROR "OrL: Different te contexts!"
  else let val l = l1 in
    Stmt_Expression wau (Ctx_EQuote (XCtx ((Or(*_Expression*) vfA vfB)::l))) f
  end)
  end)
  ))))
  | (_,_) => raise (excErr "OrL: malformed context (expected active XCtx lists)")
  )
  end
  )))
  end
;


(** And Left **)
(**
(A, l |- C)
------------------ (And1L B)
((A /\ B), l |- C)
**)
fun And1L_Stmt_Expression
  ((EInject (HQuote tB)):Truth.Expression.Expression)
  (s:Stmt.Expression)
  : Stmt.Expression =
  (case s of
    EInject (HA (ApStmt (wau, tGamma, tKon))) =>
      (case tGamma of
        EInject (Ctx_t2Expre_tmp (XCtx Ant)) =>
          (case Ant of
            [] => ERROR "And1L: There are no assumptions in the Ctx."
          | tA :: l =>
              Stmt_Expression wau
                (Ctx_EQuote (XCtx ((And tA tB) :: l))) tKon)
      | _ => ERROR "And1L: malformed context (expected active XCtx list)")
  | _ => ERROR "And1L: malformed statement")
;

(**
(B, l |- C)
------------------
((A /\ B), l |- C)
**)
fun And2L_Stmt_Expression
  ((EInject (HQuote tA)):Truth.Expression.Expression)
  (s:Stmt.Expression)
  : Stmt.Expression =
  (case s of
    EInject (HA (ApStmt (wau, tGamma, tKon))) =>
      (case tGamma of
        EInject (Ctx_t2Expre_tmp (XCtx Ant)) =>
          (case Ant of
            [] => ERROR "And2L: There are no assumptions in the Ctx."
          | tB :: l =>
              Stmt_Expression wau
                (Ctx_EQuote (XCtx ((And tA tB) :: l))) tKon)
      | _ => ERROR "And2L: malformed context (expected active XCtx list)")
  | _ => ERROR "And2L: malformed statement")
;


(** And Right **)
(**
(l |- A)           (l |- B)
---------------------------
(l |- (A /\ B))
**)

(** Implemented; see TKT-001.  Both premises must live in the same theory
    and have syntactically identical antecedents. **)
fun AndR_Stmt_Expression
  (s1:Stmt.Expression)
  (s2:Stmt.Expression)
  : Stmt.Expression =

  (case s1 of
    (EInject (HA (ApStmt ps1))) =>
  (case ps1 of
    (wau1, tGamma1, tKon1) =>
  (case tGamma1 of
    (EInject (Ctx_t2Expre_tmp (XCtx Ant1))) =>

  (case s2 of
    (EInject (HA (ApStmt ps2))) =>
  (case ps2 of
    (wau2, tGamma2, tKon2) =>
  (case tGamma2 of
    (EInject (Ctx_t2Expre_tmp (XCtx Ant2))) =>

  (
    assert_same_theories "AndR" wau1 wau2;
    if (Ant1=Ant2) then
      (Stmt_Expression wau1 (Ctx_EQuote (XCtx Ant1)) (And tKon1 tKon2))
    else
      (ERROR "AndR: different contexts!")
  )
  )))
  )))
;
(*    Stmt_Expression (Ant1 @ Ant2) (And Kon1 Kon2) *)
(***)

(** Neg Left **)
(**
(l |- A)
------------------
((Neg A), l |- B)
**)
fun NegL_Stmt_Expression
  (tf:Truth.Expression.Expression)
  (s1:Stmt.Expression)
  : Stmt.Expression = (
  (case s1 of
    (EInject (HA (ApStmt ps1))) =>
  (case ps1 of
    (wau1, tGamma1, tKon1) =>
  (case tGamma1 of
    (EInject (Ctx_t2Expre_tmp (XCtx Ant1))) =>
  (let val eA = tKon1 in
      Stmt_Expression wau1 (Ctx_EQuote (XCtx ((Neg(*Term*) eA)::Ant1))) (Fm_Unquote tf)
  end))))
);


(** Neg Right **)
(**
(A, l |- Bot)
--------------
(l |- (Neg A))
**)
fun NegR_Stmt_Expression
  (s1:Stmt.Expression)
  : Stmt.Expression =
  (case s1 of
    (EInject (HA (ApStmt ps1))) =>
  (case ps1 of
    (wau1, tGamma1, tKon1) =>
  (case tGamma1 of
    (EInject (Ctx_t2Expre_tmp (XCtx Ant1))) =>
  (let val eA = tKon1 in
  (case eA of
    EInject (HP (TpBot)) =>
    (case Ant1 of
      [] => ERROR "NegR: empty context!"
    | tA::l =>
      Stmt_Expression wau1 (Ctx_EQuote (XCtx l)) (Neg tA)
    )
  | _ => ERROR "NegR: not a contradiction!"
  ) end))))
  ;


(* todo: make these 4 rules process the boundness ??*)
(** Forall Left **)
(**
(A[t/x], l |- B)
-------------------- ForaL [(t is free for x in A)]
((Fora x A), l |- B)
**)
fun ForaL_Stmt_Expression
  (tAe:Truth.Expression.Expression)
  (va:Large.Obj.Expression)
  (x:Variable)
  (de:Stmt.Expression)
  : Stmt.Expression =

  (case de of
    (EInject (HA (ApStmt ps))) =>
  (case ps of
    (wau, tGamma, tBe) =>
  (case tGamma of
    (EInject (Ctx_t2Expre_tmp (XCtx Atxl))) =>
  (case tAe of
    (EInject (HQuote tA)) =>
  (case Atxl of
    [] => ERROR "ForaL: empty context!"
  | Atx::l =>
  (case (*Expression.*)Truth_Expression_subst va Nat.zero x tA of
    NONE => ERROR eClassSubst
  | SOME Atx' =>
  if not((*Expression.*)Truth_Expression_eq Atx Atx') then
    ERROR "ForaL: Such substitution does not give the first formula in the context."
  else
    (Stmt_Expression
     wau
     (Ctx_EQuote (XCtx ((Fora(*Term*) (TyVariable_id (x,typeof va)) tA)::l)))
     tBe
     (*ForaL_prf A t x p*)
    )
  )
  )

  ))))
;




(** Exists Right **)

(**
(l |- A[t/x])
------------------- [(t free for x in A)]
(l |- (Exis x A))
**)

fun ExisR_Stmt_Expression
  (tAe:Truth.Expression expression)
  (va:Large.Obj.Expression)
  (x:Variable)
  (de:Stmt.Expression)
  : Stmt.Expression =
  (case de of
    (EInject (HA (ApStmt ps))) =>
  (case ps of
    (wau, tGamma, tBe) =>
  (case tGamma of
    (EInject (Ctx_t2Expre_tmp (XCtx l))) =>
  (let val Atx = tBe in
  (case tAe of
    (EInject (HQuote tA)) =>
  (case (*_Expression*)Truth_Expression_subst va Nat.zero x tA of
    NONE => ERROR ("ExisR: " ^ eClassSubst)
  | SOME Atx' => (
  if not((*.Expression*)Truth_Expression_eq Atx Atx') then
    ERROR "ExisR: Such substitution does not give the derived formula."
  else
    Stmt_Expression wau (Ctx_EQuote (XCtx l)) (Exis(*Term*) (TyVariable_id (x,typeof va)) tA)
  )
  )

  ) end))))
;


(** Forall Right **)
(**
(l |- A[y/x])
------------------- [(y is free for x in A) & (y is not free in (Fora x A),l)]
(l |- (Fora x A))
**)
fun mk_tyvar_large_obj (ty:Huge.Col.Expression(*Type*)) (y:Variable) : Large.Obj.Expression =
  if ty = TTruth then
    (EInject (HLO (VTruth (EVar y))))
  else
    (EInject (HLO (VClass (CEVar y))))
;

fun ForaR_Stmt_Expression
  (tAe:Truth.Expression.Expression)
  (y:Variable)(x:Variable)
  (ty:Huge.Col.Expression(*Type*))
  (de:Stmt.Expression)
  : Stmt.Expression =
  (case de of
    (EInject (HA (ApStmt ps))) =>
  (case ps of
    (wau, tGamma, tAyxe) =>
  (case tGamma of
    (EInject (Ctx_t2Expre_tmp (XCtx l))) =>
  (let val Ayx = tAyxe in
  (case tAe of
    (EInject (HQuote tA)) =>
  let
    val rhs = (Fora (TyVariable_id (x,ty)) tA)
    val local_isFree_state = (isFree_cons [] (TyVariable_id  (y,ty)) Nat.zero)
(*
    val simSubst.state = (ssz_cons (VClass (CEVar y)) Nat.zero x)
*)
  in
  (if ((*_Expression*)Truth_Expression_isFree local_isFree_state rhs) orelse (disj_list (map ((*_Expression*)Truth_Expression_isFree local_isFree_state) l)) then
    ERROR ("ForaR: " ^ "a free variable chosen.")
  else
    (case (*_Expression*)Truth_Expression_subst (mk_tyvar_large_obj ty y) (*(EInject (HLO (VClass (CEVar y))))*) Nat.zero x tA of  (* \208\191\208\190 \209\129\209\131\209\130\208\184 \208\191\209\128\208\190\208\178\208\181\209\128\208\186\208\176, \209\135\209\130\208\190 \208\178\209\129\208\181 \208\178\209\133\208\190\208\182\208\180\208\181\208\189\208\184\209\143 \209\133 \209\129\208\178\208\190\208\177\208\190\208\180\208\189\209\139 \208\190\209\130 y  ; used to be VClass*)
      NONE => ERROR ("ForaR: " ^ eClassSubst) (*eVarSubst*)
    | SOME Ayx' => (
      if ((*.Expression*)Truth_Expression_eq Ayx Ayx') then
        Stmt_Expression wau (Ctx_EQuote (XCtx l)) rhs
      else
        ERROR "ForaR: Such substitution does not give the derived formula."
      )
    )
  )
  end

  ) end))))
;

(** Exists Left **)

(**
(A[y/x], l |- B)
-------------------- [(y is free for x in A) & (y is not free neither in B,(Exis x A),l)]
((Exis x A), l |- B)
**)

fun ExisL_Stmt_Expression
  (tAe:Truth.Expression.Expression)
  (y:Variable)
  (x:Variable)
  (ty:Huge.Col.Expression(*Type*))
  (de:Stmt.Expression)
  : Stmt.Expression =
  (case de of
    (EInject (HA (ApStmt ps))) =>
  (case ps of
    (wau, tGamma, tBe) =>
  (case tGamma of
    (EInject (Ctx_t2Expre_tmp (XCtx tAyxl))) =>
  (let val tB = tBe in
  (case tAe of
    (EInject (HQuote tA)) =>
    (case tAyxl of
       []     => ERROR ("ExisL: not enough formulas in the context.")
     | tAyx::l =>
    (case (*_Expression*)Truth_Expression_subst (mk_tyvar_large_obj ty y) (*(EInject (HLO (VClass(*VClass*) (CEVar y))))*) Nat.zero x tA of  (** double check it! *)
       NONE      => ERROR ("ExisL: " ^ eClassSubst) (*eVarSubst*)
     | SOME tAyx' =>
    (case (*.Expression*)Truth_Expression_eq tAyx tAyx' of
       false => ERROR ((*_Expression*)Truth.Expression.show tAyx;(*_Expression*)Truth.Expression.show tAyx';"ExisL: Such substitution does not give the first formula in the context.")
     | true  =>
          if
            (disj_list (map ((*_Expression*)Truth.Expression.isFree (isFree_cons [] (TyVariable_id (y,ty)) Nat.zero)) (tB::(Exis(*Term*) (TyVariable_id (x,ty)) tA)::l)))
          then
            ERROR ("ExisL: " ^ "a free variable chosen.")
          else
            Stmt_Expression wau (Ctx_EQuote (XCtx ((Exis(*Term*) (TyVariable_id (x,ty)) tA)::l))) tB
    )
    )
    )

) end))))
;
val Wau = EInject (HI IpWau);
val Fau = EInject (HI IpFau);
val Eau = EInject (HI IpEau);
val Tau = EInject (HI IpTau);
(** SubDef **)

fun SubDef_Stmt_Expression
  (LVariable_id A':LVariable)
  (LVariable_id B':LVariable)
  (LVariable_id x':LVariable)
  : Stmt.Expression = (
  if (x'=A') orelse (x'=B') then
      ERROR ("SubDef: " ^ "this bound variable can't be used.")
  else
      let
        val x = (CEVar x')
        val A = (CEVar A')
        val B = (CEVar B')
      in
        Stmt_Expression Fau (Ctx_EQuote (XCtx [])) ((Fora (TyVariable_id (A',TClass)) (Fora (TyVariable_id (B',TClass)) (Iff (Sub A B) (Fora (TyVariable_id (x',TClass)) (Impl (In x A) (In x B)))))))
      end
);


(** SetDef **)
fun SetDef_Stmt_Expression
  (LVariable_id B':LVariable)
  (LVariable_id x':LVariable)
  : Stmt.Expression = (
  if (x'=B') then
      ERROR ("SetDef: " ^ "this bound variable can't be used.")
      (* can be "x' should be not free in class B" *)
  else
      let
        val x = (CEVar x')
        val B = (CEVar B')
      in
        Stmt_Expression Fau (Ctx_EQuote (XCtx [])) ((Fora (TyVariable_id (B',TClass)) (Iff (Set B) (Exis (TyVariable_id (x',TClass)) (In B x)))))
      end
);

(**********
(** WSelect **)
(* works both as a selector & weakening if a formula A is not found in antecedent *)

fun removeFirstOcc (A:Truth.Expression) ((XCtx c):Ctx) : Ctx.Expression =
  case c of
    [] => []
  | h::t =>
  (if Truth_Expression_eq h A then
    (XCtx t)
  else
    (XCtx (h::(removeFirstOcc A t))))
;

fun CTX_WSelect (A:Truth.Expression) (c:Ctx) : Ctx.Expression =
  A::(removeFirstOcc A c)
;

fun WSelect (A:Truth.Expression) (th:Stmt.Expression) : Stmt.Expression =
  case th of
    ((Ant, Kon), p) =>
    Stmt_Expression (CTX_WSelect A Ant) Kon (WSelect_prf p A)
;

(** Double **)
(* doubles the first position *)
fun doubleFirstPos (c:Ctx) : Ctx.Expression =
  case c of
    [] => raise (excErr "There is nothing to double!")
  | h::t => h::h::t
;

(*fun Goal_Double (g:Goal) : Goal =
((doubleFirstPos Ant), Kon)*)

fun Double (c:Stmt.Expression) : Stmt.Expression =
  case c of
    ((Ant, Kon), p) =>
    Stmt_Expression (doubleFirstPos Ant) Kon (Double_prf p)
;

fun Double_val (l : Thm list) : Thm = (
  case l of
    [t0] => (Double t0)
  | _ => (ERROR "Reduct_tac: validation error")
);

(* double rule is useful for direct proofs
double tac is not very useful*)
fun Double_tac (g:Goal) : (Goal list) * Validation = (
  case g of
    (Ant, Kon) => (
    case Ant of
      h1::h2::l => (
      if Truth_Expression_eq h1 h2 then
        ([(h2::l, Kon)], Double_val)
      else
        raise (excErr "Double_tac: First two formulas are not equal!")
    )
  | _ => raise (excErr "Double_tac: Ctx.Expression must contain two formulas!")
  )
);

(* reduct rule is not very useful
reduct tac is useful for backwards proofs *)

fun Reduct (th:Thm) : Thm = (
  case th of
    ((Ant, Kon), p) => (
    case Ant of
      h1::h2::l => (
      if (Truth_Expression_eq h1 h2) then
        Stmt_Expression (h2::l) Kon (Reduct_prf p)
      else
        ERROR "Reduct: First two formulas are not equal!"
      )
    | _ => ERROR "Reduct: Ctx.Expression must have two formulas!"
  )
);

fun Reduct_tac_val (l:Thm list):Thm = (
  case l of
    [t0] => (Reduct t0)
  | _ => (ERROR "Reduct_tac: validation error")
);

fun Reduct_tac (g:Goal) : (Goal list) * Validation = (
  case g of
    (Ant, Kon) => (
    case Ant of
      h::l => ([(h::h::l, Kon)], Reduct_tac_val)
    | [] => raise (excErr "Reduct_tac: Context is empty!")
  )
);

*********)



(**
Other rules
**)

val Top = FTop;
(*
val Top = FRef (AU "Top" sTop) (ref (Bot-->Bot))
*)
(** Rule: A0 **)
fun A0_Stmt_Expression
  (x:Variable)
  : Stmt.Expression =
  Stmt_Expression
    Fau
    (Ctx_EQuote (XCtx []))
    ((Exis (TyVariable_id (x,TClass)) Top));

(** Propositional Hilbert Axioms A1..A13 **)
fun A1_Stmt_Expression (l:Ctx.Expression) (A:Truth.Expression) (B:Truth.Expression) : Stmt.Expression =
  Stmt_Expression Fau l ((A --> (B --> A)));
fun A2_Stmt_Expression (l:Ctx.Expression) (A:Truth.Expression) (B:Truth.Expression) (C:Truth.Expression) : Stmt.Expression =
  Stmt_Expression Fau l (((A --> (B --> C)) --> ((A --> B) --> (A --> C))));
fun A3_Stmt_Expression (l:Ctx.Expression) (A:Truth.Expression) (B:Truth.Expression) : Stmt.Expression =
  Stmt_Expression Fau l (((A /\ B) --> A));
fun A4_Stmt_Expression (l:Ctx.Expression) (A:Truth.Expression) (B:Truth.Expression) : Stmt.Expression =
  Stmt_Expression Fau l (((A /\ B) --> B));
fun A5_Stmt_Expression (l:Ctx.Expression) (A:Truth.Expression) (B:Truth.Expression) : Stmt.Expression =
  Stmt_Expression Fau l ((A --> (B --> (A /\ B))));
fun A6_Stmt_Expression (l:Ctx.Expression) (A:Truth.Expression) (B:Truth.Expression) : Stmt.Expression =
  Stmt_Expression Fau l ((A --> (A \/ B)));
fun A7_Stmt_Expression (l:Ctx.Expression) (A:Truth.Expression) (B:Truth.Expression) : Stmt.Expression =
  Stmt_Expression Fau l ((B --> (A \/ B)));
fun A8_Stmt_Expression (l:Ctx.Expression) (A:Truth.Expression) (B:Truth.Expression) (C:Truth.Expression) : Stmt.Expression =
  Stmt_Expression Fau l (((A --> C) --> ((B --> C) --> ((A \/ B) --> C))));
fun A9_Stmt_Expression (l:Ctx.Expression) (A:Truth.Expression) : Stmt.Expression =
  Stmt_Expression Fau l (((Neg A) --> (A --> Bot)));
fun A10_Stmt_Expression (l:Ctx.Expression) (A:Truth.Expression) (B:Truth.Expression) : Stmt.Expression =
  Stmt_Expression Fau l (((A --> B) --> ((A --> (Neg B)) --> (Neg A))));
fun A11_Stmt_Expression (l:Ctx.Expression) (A:Truth.Expression) : Stmt.Expression =
  Stmt_Expression Fau l ((Bot --> A));
fun A12_Stmt_Expression (l:Ctx.Expression) (A:Truth.Expression) : Stmt.Expression =
  Stmt_Expression Fau l ((A \/ (Neg A)));
fun A13_Stmt_Expression (l:Ctx.Expression) : Stmt.Expression =
  Stmt_Expression Fau l (Top);

(****  used to work
fun A1 (Gamma:Ctx)(A:Truth.Expression)(B:Truth.Expression) : Thm =
  Stmt_Expression Gamma (A-->(B-->A)) (A1_prf l A B);

fun A2 (l:Ctx)(A:Truth.Expression)(B:Truth.Expression)(C:Truth.Expression) : Thm =
  Stmt_Expression l ((A-->(B-->C))-->((A-->B)-->(A-->C))) (A2_prf l A B C);

fun ANegE (l:Ctx)(A:Truth.Expression) : Thm =
  Stmt_Expression l ((Neg A)-->(A-->Bot)) cheat_prf;

fun ANegI (l:Ctx)(A:Truth.Expression) : Thm =
  Stmt_Expression l ((A-->Bot)-->(Neg A)) cheat_prf;

fun NegI (l:Ctx)(d:Thm) : Thm =
  case d of
(*    CERROR s => ERROR s |*)
  ((l,(FImpl (A, Bot))),p) =>
    Stmt_Expression l (Neg A) cheat_prf
  | _ => ERROR "Not an imp to bot."
;

fun Gen (l:Ctx)(x:Huge.Col.Expression(*Type*) Variable) (phi:Truth.Expression) : Thm
  = Stmt_Expression l (Fora x phi) cheat_prf
;

fun B1(l:Ctx)(x:Huge.Col.Expression(*Type*) Variable)(A:Truth.Expression)(B:Truth.Expression):Thm =
  if (Truth.Expression.isFree bovar x A) orelse (disj_list (map (Truth.Expression.isFree [] x) l)) then
    ERROR ("Bernay's rule 1: "^(Variable_toString x)^" is a free variable in A:="^(!Truth_Expression_pp A))
  else
    Stmt_Expression l ((A-->B)-->(A-->(Fora x B))) cheat_prf
;

fun B2(l:Ctx)(x:Variable)(A:Truth.Expression)(B:Truth.Expression):Thm =
  if (Truth.Expression.isFree bovar x B) orelse (disj_list (map (Truth.Expression.isFree [] x) l)) then
    ERROR ("Bernay's rule 2: "^(Variable_toString x)^" is a free variable in B:="^(!Truth_Expression_pp B))
  else
    Stmt_Expression l ((A-->B)-->((Exis x A)-->B)) cheat_prf
;

fun A12 (l:Ctx)(x:Variable)(t:Class.Expression)(A:Truth.Expression):Thm =
  case (Truth_Expression_subst t x A) of
    SOME A' => Stmt_Expression l ((Fora x A)-->A') cheat_prf
  | NONE => ERROR eClassSubst
;

fun A13 (l:Ctx)(x:Variable)(t:Class.Expression)(A:Truth.Expression):Thm =
  case (Truth_Expression_subst t x A) of
   SOME A' => Stmt_Expression l (A'-->(Exis x A)) cheat_prf
  | NONE => ERROR eClassSubst
;
*****)
(*
fun A1 (A:Truth.Expression)(B:Truth.Expression) : Thm =
  Stmt_Expression (Impl A (Impl B A));

fun A2 (A:Truth.Expression)(B:Truth.Expression)(C:Truth.Expression) : Thm =
  Stmt_Expression (Impl (Impl A (Impl B C)) );
*)

(*
  (case tGamma of
    (EInject (Ctx_t2Expre_tmp (XCtx l))) =>
*)

(** Co-Necessitation holds in F **)
fun Credo_Stmt_Expression
  (GFPrA:Stmt.Expression)
  : Stmt.Expression =
  case GFPrA of
    (EInject (HA (ApStmt ps))) =>
  case ps of
    (th, (EInject (Ctx_t2Expre_tmp (XCtx l))), (EInject (HP FPrA))) =>
      (
      if (th = Fau) then
        (
        if (l = []) then
          case FPrA of
            TpHolds stm => stm
          | _ =>  ERROR "Credo: the rule is not applicable for this formula."
        else
          ERROR "Credo: the context is not empty."
        )
      else
        ERROR "Credo: the rule works only for a complete theory F."
      )
  | _ => ERROR "Credo: delayed proof is not yet implemented"
;

(** Rule InT (D7, operator 2026-12-03): (F, G |- phi) becomes (T, G |- phi).
    [WHY] T is the r.e., incomplete theory; F = Th(M) is its complete, non-r.e. extension. The
    axioms, definitions and logical rules belong to T; only Omnis and Credo (and the unchecked
    general definitions) are specific to F. The premise's proof is checked for that in
    07_theorems.ML (is_T_derivation); this function only rewrites the theory. **)
fun InT_Stmt_Expression
  (s:Stmt.Expression)
  : Stmt.Expression =
  case s of
    (EInject (HA (ApStmt (th, g, f)))) =>
      if Theory_Expression_eq th Fau then EInject (HA (ApStmt (Tau, g, f)))
      else ERROR "InT: the premise must be a statement of the theory F."
  | _ => ERROR "InT: the premise is not a concrete statement."
;

(** Necessitation **)
fun Omnis_Stmt_Expression
  (TGA:Stmt.Expression)
  : Stmt.Expression = (EInject (HA
      (ApStmt (Fau, (Ctx_EQuote (XCtx [])), ((FHolds TGA))))
      ))
;
(*
  case GA of
    (ApStmt (Fau, G, A)) =>
      (ApStmt (Fau, (XCtx []), FHolds (CEnc (VTheory_Expression Fau), CEnc (VCtx G), CEnc (VTruth_Expression A))))
;
*)
fun MP_Stmt_Expression
  (A:Stmt.Expression)
  (AtoB:Stmt.Expression)
  : Stmt.Expression =
  case A of
    (EInject (HA (ApStmt (th, (EInject (Ctx_t2Expre_tmp (XCtx l1))), eFA1)))) =>
  case AtoB of
    (EInject (HA (ApStmt (th1, (EInject (Ctx_t2Expre_tmp (XCtx l2))), eFAtoB)))) =>
  if th = th1 then
  (* [WHY] The antecedent may be any formula expression (also ESubst, ELet, EIf or a formula
     variable); before 2026-11-26 it had to be EInject (HP _) and other shapes raised Match.
     Soundness needs only that it equals the premise of the implication (checked below). *)
  case eFAtoB of
    (EInject (HP FAtoB)) =>
  case FAtoB of
    TpImpl (eFA2,B) =>
(*  (case eFA2 of
    TpImpl (eFA2,B) => ) *)
    let
      val ((XCtx l), are_equal) = merge_contexts (XCtx l1) (XCtx l2) (*it just checks that they are equal*)
    in
      if are_equal then
        if (Truth_Expression_eq eFA1 eFA2) then
          Stmt_Expression th (Ctx_EQuote (XCtx l)) B (*(MP_prf (proof A) (proof AtoB))*)
        else (
          print_endl ("qqqqq");
         Truth.Expression.show eFA1;(*(!Truth_Expression_pp FA1)*)
          print_endl ("wwwww");
         Truth.Expression.show eFA2;
          ERROR ("MP: antecedental formula"^" is different from "^".")
        )
      else (
        Stmt.Expression.show A;
        Stmt.Expression.show AtoB;
        ERROR("MP: contexts do not coincide.")
      )
    end
  | _ => ERROR("MP: not even an implication.")
  else ERROR("MP: different theories.")
;

(** Definition of equivalence:
|-(((A-->B)/\(B-->A))-->(A<->B))/\((A<->B)-->((A-->B)/\(B-->A)))
**)

fun IffDef_Stmt_Expression
  (A:Truth.Expression)
  (B:Truth.Expression)
  : Stmt.Expression = (
  Stmt_Expression Fau (Ctx_EQuote (XCtx []))
  (((((A-->B)/\(B-->A))-->(A<->B))/\((A<->B)-->((A-->B)/\(B-->A)))))
);


(**
|-(A-->B)      |-(B-->A)
------------------------IffI(inference rule is to be implemented)
|-(A<->B)
**)

(*
fun IffI (AtoB:Thm)(BtoA:Thm) : Thm =
  case AtoB of
    ((l1, FAtoB), p1) =>
  case FAtoB of
    FImpl (FA2,B) =>

  case AtoB of
    ((l2, FBtoA), p2) =>
  case FAtoB of
    FImpl (FA2,B) =>
    let
      val (l, flag) = merge_contexts l1 l2
    in
      if (Truth_Expression_eq FA1 FA2) andalso flag then
        Stmt_Expression l B (MP_prf (proof A) (proof AtoB))
      else
        ERROR "MP2"
    end
  | _ => ERROR "MP1"
;
*)

(* forall A: forall B: (A=B <-> ((A \226\138\134 B)/\(B \226\138\134 A)) ) *)
fun EqDef_Stmt_Expression
  (LVariable_id A': LVariable)
  (LVariable_id B': LVariable)
  : Stmt.Expression = (
  let
    val A = CEVar A'
    val B = CEVar B'
  in
    Stmt_Expression Fau (Ctx_EQuote (XCtx [])) ((Fora (TyVariable_id (A',TClass)) (Fora (TyVariable_id (B',TClass)) (Eq A B <-> ((Sub A B)/\(Sub B A)) ))))
  end
);



(*

3)  (W in {W|phi}) -> phi
    (W set)/\(phi) -> (W in {W|phi})

{W|phi}[x/W] := ? {W|phi}. Good.

2) {x|phi[x/W]} = {W|phi} (if x is not free in phi)

{x|phi}[x/W]
Class (Bind W phi)
Classz: LBoundTruth_Expression -> Truth_Expression
Forall: LBoundTruth_Expression -> Truth_Expression

(Bind W phi)[x/W] = (Bind W phi)[]
(Bind W phi)[x/Q] = (Bind W phi[x/Q])

1) ( (W in {W|phi}) <-> ((W set)/\(phi)) )


{x|phi[x/W]}={y|phi[y/W]} (if both x and y are not free in phi)
            ={W|phi[W/W]}
            ={W|phi}

((W in {x|phi[x/W]}) <-> ((W set)/\(phi)) )

*)
(* for pair:
phi ==  (W=A)\/(W=B)
(x=A)\/(x=B)
(Y=A)\/(Y=B)

(A=A)\/(A=B)
What prevents Y to be A???
*)
(*|-forall W: P
 -------------
 |- P[Y/W]
*)

(* forall Y: P[Y/W] *)

(* forall Y : (((W in {x|phi[x/W]}) <-> ((W set)/\(phi)) )[Y/W]) *)
(* forall Y : ((W in {x|phi[x/W]}) <-> ((Y set)/\(phi[Y/W])) ) *)
(*
fun ComprAx (phi:Truth.Expression)(Y':LVariable)(x':LVariable)(W':LVariable) : Thm =
  let
    val Y = CEVar Y';
    val x = CEVar x';
    val W = CEVar W';
    val phixW_opt = Truth.Expression.subst x W' phi
    val phiYW_opt = Truth.Expression.subst Y W' phi
    val phixW = case phixW_opt of SOME f => f | NONE => (raise (excErr "CComprAx: subst1"))
    val phiYW = case phiYW_opt of SOME f => f | NONE => (raise (excErr "CComprAx: subst2"))
    val _ = if (isFree [] Y' phi) then raise (excErr ("'Y' should not be free in 'phi'")) else ()
    val _ = if (isFree [] Y' phixW) then raise (excErr ("'Y' should not be free in 'phi[x/W]'")) else ()
    val f = (Fora Y' (Iff (In Y (Class x' phixW)) (And (Set Y) phiYW)))
  in
    Stmt_Expression [] f (ComprAx_prf phi Y' x' W')
  end
;
*)
(******
fun isWff ... = ... ;

No need for such function, since variable with the same name, but different type are avoided.

It is assumed, that the user knows what he wants.
***)


(** (W in {W|phi}) <-> ((W set)/\(phi)) **)
(*fun ComprAx_Stmt_Expression (W':LVariable)(phi:Truth.Expression) : Stmt.Expression =*)
fun ComprAx_Stmt_Expression
  (bphi:Truth.Expression(*REJ4.Expression*) LBound)
  : Stmt.Expression =
  case bphi of
  (**fun  LBind x y = ( LBound_id ((**AnyBind**) (x,y))); *)
    (LBound_id ((**AnyBind**) ((LVariable_id W'), ((*EInject*) ((*HQuote*) phi))))) =>
  let
    val W = CEVar W';
    val f = (Iff (In W (CKappa ((*EInject*) ((*HQuote*) (FmClassBound bphi))))) (And (Set W) phi))
  in
    Stmt_Expression Fau (Ctx_EQuote (XCtx [])) (f)
  end
;

(** ((phi) -> ((W set) ->(W in {W|phi})) **)


(** ({W|phi} subset V) **)
(** ((W in {W|phi}) -> phi) **)
(** (phi -> (V subset {W|phi}) **)
(*fun ComprAx' (W':LVariable)(phi:Truth.Expression) : Thm =
  let
    val W = CEVar W';
    val f = (Iff (In W (Class W' phi)) (And (Set W) phi))
  in
    Stmt_Expression (XCtx []) f (ComprAx_prf W' phi)
  end
;*)

(** Rule: EpsIndAx **)
fun EpsIndAx_Stmt_Expression (K:Class.Expression) : Stmt.Expression =
  Stmt_Expression Fau (Ctx_EQuote (XCtx [])) ((Impl (Sub (Power K) K) (Sub Sets K)))
;

(** Rule: PowSetAx **)
fun PowSetAx_Stmt_Expression (A:Class.Expression) : Stmt.Expression =
  Stmt_Expression Fau (Ctx_EQuote (XCtx [])) ((Impl (Set A) (Set (Power A))))
;

(** Rule: PowDef **)
fun PowDef_Stmt_Expression (LVariable_id v:LVariable)(K:Class.Expression) : Stmt.Expression =
(*   (Class_Expression_isFree bovar v K)  ->  ((v.K) constant expression)
sic! it may be enough, but is not computabely or even , since
((v.K) constant) <-> exists (z.(forall v.(z=K))) ??
 forall v : (K unique).

 We have lots of unspecified classes, just because (t exists) <-> T, by construction.


*)
  if (Class.Expression.isFree (isFree_cons [] (TyVariable_id (v,TClass)) Nat.zero) K) then
    ERROR "PowDef: variable should be fresh"
  else
    Stmt_Expression Fau (Ctx_EQuote (XCtx [])) ((Eq (Power K) (Class (LVariable_id v) (Sub (CEVar v) K))))
;

(** =========================================================================
    HOL4-Inspired Opaque Kernel Definition Store
    (`structure KernelDefinitions :> KERNEL_DEFINITIONS`)
    =========================================================================
    Prevents bloating the kernel AST (`Prf_p`) with a new constructor for
    every definition. All conservative definitions are validated through the
    opaque signature `KERNEL_DEFINITIONS`:
      1. Non-empty, fresh definition identifier (`name`).
      2. Pairwise distinct formal parameter variables (`params`) and inner
         bound variables (`extra_bound`).
      3. LHS Variable-Completeness: every formal parameter in `params` occurs
         free on the LHS, and no non-parameter variable occurs free on the LHS.
      4. RHS Closedness (`FV(RHS) <= params`): every free variable occurring
         on the RHS belongs to `params` (mechanically verified by recursive
         AST traversal `free_vars_truth` / `free_vars_class`).
      5. Non-Circularity / Acyclicity: the LHS symbol being defined does NOT
         occur anywhere inside the RHS.
    Only definitions certified by `KernelDefinitions` can be derived by
    `PKernelDef_prf (name, vars)` in `ThmWithPrf`.
**)

