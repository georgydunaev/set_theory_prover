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


(* [WHY] The generated syntax modules expose mutable eq_ref hooks. Kernel
   equality must use immutable structural comparison: changing a presentation
   hook must never turn Top and Bot into equal premises (MP/Cut/OrL). *)
fun Ctx_eq (c1:Ctx) (c2:Ctx) : bool = (c1=c2);
fun Ctx_Expression_eq (c1:Ctx.Expression) (c2:Ctx.Expression) : bool = (c1=c2);
fun Truth_Expression_Expression_eq (c1:Truth.Expression.Expression) (c2:Truth.Expression.Expression) : bool = (c1=c2);

(* D6: contexts are compared as sets (04_subst.ML, ctx_list_same_set). *)
fun Ctx_eq ((XCtx c1):Ctx) ((XCtx c2):Ctx) : bool = ctx_list_same_set c1 c2;

(* D6: the principal formula of a left rule may stand anywhere in the context.  Returns the
   formulas before the first formula satisfying p, that formula and the formulas after it. *)
fun ctx_split_first (p : Truth.Expression.Expression -> bool) (l : Truth.Expression.Expression list)
  : (Truth.Expression.Expression list * Truth.Expression.Expression * Truth.Expression.Expression list) option =
  let
    fun go (_, []) = NONE
      | go (pre, x :: post) = if p x then SOME (rev pre, x, post) else go (x :: pre, post)
  in
    go ([], l)
  end;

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

(* [WHY] D1 (operator 2026-12-05, docs/plans/PLAN_7_QUOTED_SEQUENT.md): every slot of a statement is a
   formula object (type Fm, stored @ Fm.Expression).  A rule reads a slot it must inspect with
   Fm_Unquote and passes the other slots on unchanged (AStmt_Expression).  Stmt_Expression takes a
   plain formula phi and stores <phi>.  Slots are in normal form (mk_quote, #8235): the slot of
   [[phi]] is the variable phi itself, and Fm_Unquote turns it back into [[phi]]. *)
val Fm_EQuote : Truth.Expression -> Truth.Expression.Expression = mk_quote;
val Fm_Unquote : Truth.Expression.Expression -> Truth.Expression = mk_anti;
fun Stmt_Expression th tGamma tB = (EInject (HA (ApStmt (th,tGamma,Fm_EQuote tB))));
fun XCtx_of_formulas (l : Truth.Expression list) : Ctx = XCtx (List.map Fm_EQuote l);


fun cheat_Stmt_Expression wau l f = (Stmt_Expression wau l f);

(** Rule: Weakening **)
fun Weakening_Stmt_Expression (A:Truth.Expression) ((EInject (HA (ApStmt (th, tGamma, tB)))):Stmt.Expression) : Stmt.Expression =
  case tGamma of
  (* The context is a list of formulas (the list-expression form Ctx_Expre_id was retired in D6). *)
    EInject (HX (XCtx l)) =>
      AStmt_Expression
        (th, EInject (HX (XCtx (Fm_EQuote A :: l))), tB)
  | _ => raise (excErr "Weakening_Stmt_Expression: malformed context")
;

(* RETIRED 2026-12-03 (D6): Truth_Expression_List_Expression_concat, the append for the
   list-expression form of contexts (Ctx_Expre_id); it had no caller. *)

(** Rule: Weak **)
fun Ctx_EQuote ctx = EInject (HX ctx);

fun Weak_Stmt_Expression
(ce:Ctx.Expression)
(se:Stmt.Expression)
: Stmt.Expression =
  (
  case ce of
    (EInject (HX (XCtx l))) =>
  (
  case se of
    (EInject (HA (ApStmt (th, tGamma, tB)))) =>
  (
  case tGamma of
   EInject (HX (XCtx C1)) => (
    (AStmt_Expression
      (
        th,
        EInject (HX (XCtx (l @ C1))),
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
fun InCtx_Stmt_Expression (EInject (HX (XCtx l)):Ctx.Expression) (EInject (HA (ApStmt (th, tGamma, tB))):Stmt.Expression) : Stmt.Expression =
  case tGamma of
    EInject (HX gamma) => (
      case gamma of
        XCtx C1 =>
  EInject (HA (ApStmt (th, EInject (HX (XCtx (C1 @ l))), tB))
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
  (tA:Truth.Expression) : Stmt.Expression =
    EInject (HA (ApStmt (th, Ctx_EQuote (XCtx [Fm_EQuote tA]), Fm_EQuote tA)));

(** Rule: Cut  **)
(**
 T1:(C1|-A) & T2:(A,C2|-B) ==> (Cut T1 T2):(C1,C2|-B)
**)
(**
 (C1|-A)       (A,C2|-B)
 ----------------------- Cut
      (C1,C2|-B)
**)

fun Cut_Stmt_Expression
  (EInject (HA (ApStmt (Fau , tGamma1, tA))):Stmt.Expression)
  (EInject (HA (ApStmt (Fau', tGamma2, tB))):Stmt.Expression)
  : Stmt.Expression =
  if not (Theory_Expression_eq Fau Fau') then
    ERROR "Cut: premises belong to different theories!"
  else
  case (tGamma1, tGamma2) of
    (EInject (HX gamma1),
     EInject (HX gamma2)) => (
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



fun liftNullary consta : Truth.Expression expression = mk_quote consta;

fun liftUnaryTerm oper (tA:Truth.Expression expression) : Truth.Expression expression =
  mk_quote (oper (mk_anti tA));

fun liftBinaryTerm oper (tA:Truth.Expression expression) (tB:Truth.Expression expression) : Truth.Expression expression =
  mk_quote (oper (mk_anti tA) (mk_anti tB));
val  NegTerm = liftUnaryTerm Neg;

val ImplTerm = liftBinaryTerm Impl;
val   Or_Expression = liftBinaryTerm   Or;
val  AndTerm = liftBinaryTerm  And;

fun ForaTerm vty = liftUnaryTerm (Fora vty);
fun ExisTerm vty = liftUnaryTerm (Exis vty);

fun Truth_Expression_Expression_subst (va:Large.Obj.Expression) (lvl:Nat.t) (xm:Variable) x =
  Option.map mk_quote (Truth_Expression_subst va lvl xm (mk_anti x));

(** Rule: Implication Left **) (* kinda transitivity of implication *)
(**
(l |- A)      (B, l |- C)
------------------------- ImplL
((A -> B), l |- C)
**)
fun ImplL_Stmt_Expression
  (EInject (HA (ApStmt (Fau , tGamma1, eeA))):Stmt.Expression)
  (EInject (HA (ApStmt (Fau', tGamma2, eeC))):Stmt.Expression)
  : Stmt.Expression = (EInject (HA (
  let val tA = eeA in
  (if not (Theory_Expression_eq Fau Fau') then
    ERROR "ImplL: premises belong to different theories!"
   else
  case (tGamma1, tGamma2) of
    (EInject (HX gamma1),
     EInject (HX gamma2)) => (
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
      (ApStmt (Fau, Ctx_EQuote (XCtx ((ImplTerm tA tB)::l)), eeC))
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
    EInject (HX gamma) => (
      case gamma of
        XCtx Al => (
  case Al of
    [] => ERROR "ImplR: There are no assumptions in the Ctx."
  | tA :: l => (
  ApStmt (Fau, Ctx_EQuote (XCtx l),
  (ImplTerm tA tB))))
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
    (wau,tg,(Or_Expression f1 f2))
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
    (wau,g,(Or_Expression f1 f2))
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
  in
  (case s1 of
    (wau1, tg1, f1) =>
  (case s2 of
    (wau2, tg2, f2) =>
  (
  assert_same_theories "OrL" wau1 wau2;
  let val wau = wau1 in
  (case (tg1,tg2) of
    (EInject hg1, EInject hg2) =>
  (case hg1 of
     (HX (XCtx Ant1)) =>
  (case hg2 of
     (HX (XCtx Ant2)) =>

  (case Ant1 of
    [] => ERROR "OrL: There are no assumptions in the Ctx."
  | vfA :: l1 =>
  (case Ant2 of
    [] => ERROR "OrL: There are no assumptions in the Ctx."
  | vfB :: l2 =>
  (if not(((f1 = f2))) then
    ERROR "OrL: Different formulas!"
  else let val f = f1 in
  (if not(Ctx_eq (XCtx l1) (XCtx l2)) then
    ERROR "OrL: Different te contexts!"
  else let val l = l1 in
    AStmt_Expression (wau, Ctx_EQuote (XCtx ((Or_Expression vfA vfB)::l)), f)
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
  (tBe:Truth.Expression.Expression)
  (s:Stmt.Expression)
  : Stmt.Expression =
  (case s of
    EInject (HA (ApStmt (wau, tGamma, tKon))) =>
      (case tGamma of
        EInject (HX (XCtx Ant)) =>
          (case Ant of
            [] => ERROR "And1L: There are no assumptions in the Ctx."
          | tA :: l =>
              AStmt_Expression (wau,
                Ctx_EQuote (XCtx (Fm_EQuote (And (Fm_Unquote tA) (Fm_Unquote tBe)) :: l)), tKon))
      | _ => ERROR "And1L: malformed context (expected active XCtx list)")
  | _ => ERROR "And1L: malformed statement")
;

(**
(B, l |- C)
------------------
((A /\ B), l |- C)
**)
fun And2L_Stmt_Expression
  (tAe:Truth.Expression.Expression)
  (s:Stmt.Expression)
  : Stmt.Expression =
  (case s of
    EInject (HA (ApStmt (wau, tGamma, tKon))) =>
      (case tGamma of
        EInject (HX (XCtx Ant)) =>
          (case Ant of
            [] => ERROR "And2L: There are no assumptions in the Ctx."
          | tB :: l =>
              AStmt_Expression (wau,
                Ctx_EQuote (XCtx (Fm_EQuote (And (Fm_Unquote tAe) (Fm_Unquote tB)) :: l)), tKon))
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
    (EInject (HX (XCtx Ant1))) =>

  (case s2 of
    (EInject (HA (ApStmt ps2))) =>
  (case ps2 of
    (wau2, tGamma2, tKon2) =>
  (case tGamma2 of
    (EInject (HX (XCtx Ant2))) =>

  (
    assert_same_theories "AndR" wau1 wau2;
    if Ctx_eq (XCtx Ant1) (XCtx Ant2) then
      (AStmt_Expression (wau1, Ctx_EQuote (XCtx Ant1), AndTerm tKon1 tKon2))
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
    (EInject (HX (XCtx Ant1))) =>
  (let val eA = tKon1 in
      AStmt_Expression (wau1, Ctx_EQuote (XCtx ((NegTerm eA)::Ant1)), tf)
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
    (EInject (HX (XCtx Ant1))) =>
  (let val eA = tKon1 in
  (case eA of
    EInject (HQuote (EInject (HP (TpBot)))) =>
    (case Ant1 of
      [] => ERROR "NegR: empty context!"
    | tA::l =>
      AStmt_Expression (wau1, Ctx_EQuote (XCtx l), NegTerm tA)
    )
  | _ => ERROR "NegR: not a contradiction!"
  ) end))))
  ;


(** Forall Left **)
(**
(G |- B), with A[t/x] in G
------------------------------- ForaL [(t is free for x in A)]
(G with A[t/x] replaced by (Fora x A) |- B)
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
    (EInject (HX (XCtx Atxl))) =>
  (case Fm_Unquote tAe of
    tA =>
  (case Truth_Expression_subst va Nat.zero x tA of
    NONE => ERROR eClassSubst
  | SOME Atx' =>
  (* D6: the instance A[t/x] may stand anywhere; its first occurrence is replaced in place *)
  (case ctx_split_first (fn f => Truth_Expression_Expression_eq f (Fm_EQuote Atx')) Atxl of
    NONE => ERROR "ForaL: the context does not contain the instance A[t/x]."
  | SOME (pre, _, post) =>
    (AStmt_Expression
     (wau,
      Ctx_EQuote (XCtx (pre @ Fm_EQuote (Fora (TyVariable_id (x,typeof va)) tA) :: post)),
      tBe)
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
    (EInject (HX (XCtx l))) =>
  (let val Atx = tBe in
  (case Fm_Unquote tAe of
    tA =>
  (case Truth_Expression_subst va Nat.zero x tA of
    NONE => ERROR ("ExisR: " ^ eClassSubst)
  | SOME Atx' => (
  if not(Truth_Expression_Expression_eq Atx (Fm_EQuote Atx')) then
    ERROR "ExisR: Such substitution does not give the derived formula."
  else
    Stmt_Expression wau (Ctx_EQuote (XCtx l)) (Exis (TyVariable_id (x,typeof va)) tA)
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
fun mk_tyvar_large_obj (ty:Huge.Col.Expression) (y:Variable) : Large.Obj.Expression =
  if ty = TTruth then
    (EInject (HLO (VTruth (EVar y))))
  (* [WHY] PLAN_9 (#8236): an eigenvariable of sort Fm or ClassTerm is a code variable; as
     VClass it had sort Class, so ForaR/ExisL refused every formula or class-term binder. *)
  else if ty = TTruth_Expression then
    (EInject (HLO (VTruth_Expression (EVar y))))
  else if ty = TClass_Expression then
    (EInject (HLO (VClass_Expression (EVar y))))
  else if ty = TTheory then
    (EInject (HLO (VTheory (EVar y))))
  else
    (EInject (HLO (VClass (CEVar y))))
;

fun ForaR_Stmt_Expression
  (tAe:Truth.Expression.Expression)
  (y:Variable)(x:Variable)
  (ty:Huge.Col.Expression)
  (de:Stmt.Expression)
  : Stmt.Expression =
  (case de of
    (EInject (HA (ApStmt ps))) =>
  (case ps of
    (wau, tGamma, tAyxe) =>
  (case tGamma of
    (EInject (HX (XCtx l))) =>
  (let val Ayx = tAyxe in
  (case Fm_Unquote tAe of
    tA =>
  let
    val rhs = (Fora (TyVariable_id (x,ty)) tA)
    val local_isFree_state = (isFree_cons [] (TyVariable_id  (y,ty)) Nat.zero)
  in
  (* [WHY] SOUNDNESS (PLAN_9 step 9, #8239): the theory of a sequent may be a theory variable, and
     then it is an occurrence like the ones in the context: from (W, C |- phi(W)) one may not
     conclude (W, C |- forall (W : Theory). phi(W)). *)
  (if Theory.Expression.isFree local_isFree_state wau orelse (Truth_Expression_isFree local_isFree_state rhs) orelse (disj_list (map (sequent_formula_isFree local_isFree_state) l)) then
    ERROR ("ForaR: " ^ "a free variable chosen.")
  else
    (case Truth_Expression_subst (mk_tyvar_large_obj ty y) (*(EInject (HLO (VClass (CEVar y))))*) Nat.zero x tA of  (* \208\191\208\190 \209\129\209\131\209\130\208\184 \208\191\209\128\208\190\208\178\208\181\209\128\208\186\208\176, \209\135\209\130\208\190 \208\178\209\129\208\181 \208\178\209\133\208\190\208\182\208\180\208\181\208\189\208\184\209\143 \209\133 \209\129\208\178\208\190\208\177\208\190\208\180\208\189\209\139 \208\190\209\130 y  ; used to be VClass*)
      NONE => ERROR ("ForaR: " ^ eClassSubst) 
    | SOME Ayx' => (
      if (Truth_Expression_Expression_eq Ayx (Fm_EQuote Ayx')) then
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
(G |- B), with A[y/x] in G
------------------------------- ExisL [(y is free for x in A), y not free in B, (Exis x A)
(G with A[y/x] replaced by (Exis x A) |- B)    or in any other formula of G]
**)

fun ExisL_Stmt_Expression
  (tAe:Truth.Expression.Expression)
  (y:Variable)
  (x:Variable)
  (ty:Huge.Col.Expression)
  (de:Stmt.Expression)
  : Stmt.Expression =
  (case de of
    (EInject (HA (ApStmt ps))) =>
  (case ps of
    (wau, tGamma, tBe) =>
  (case tGamma of
    (EInject (HX (XCtx tAyxl))) =>
  (let val tB = tBe in
  (case Fm_Unquote tAe of
    tA =>
    (case Truth_Expression_subst (mk_tyvar_large_obj ty y) (*(EInject (HLO (VClass(*VClass*) (CEVar y))))*) Nat.zero x tA of  (** double check it! *)
       NONE      => ERROR ("ExisL: " ^ eClassSubst) 
     | SOME tAyx' =>
    (* D6: the instance A[y/x] may stand anywhere; its first occurrence is replaced in place.
       The eigenvariable y must not be free in B, in the new formula, or in any other formula
       of the context (all of pre and post). *)
    (case ctx_split_first (fn f => Truth_Expression_Expression_eq f (Fm_EQuote tAyx')) tAyxl of
       NONE => ERROR ("ExisL: the context does not contain the instance A[y/x].")
     | SOME (pre, _, post) =>
          if
            (* the theory slot too: ForaR_Stmt_Expression *)
            Theory.Expression.isFree (isFree_cons [] (TyVariable_id (y,ty)) Nat.zero) wau orelse
            (disj_list (map (sequent_formula_isFree (isFree_cons [] (TyVariable_id (y,ty)) Nat.zero)) (tB::(Fm_EQuote (Exis (TyVariable_id (x,ty)) tA))::(pre @ post))))
          then
            ERROR ("ExisL: " ^ "a free variable chosen.")
          else
            AStmt_Expression (wau, Ctx_EQuote (XCtx (pre @ Fm_EQuote (Exis (TyVariable_id (x,ty)) tA) :: post)), tB)
    )
    )

) end))))
;
val Fau = EInject (HI IpFau);
val Tau = EInject (HI IpTau);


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


(**
Other rules
**)

val Top = FTop;
(* [WHY] PLAN_9 section 2.5 (#8239): each propositional axiom is one closed statement. Its letters
   alpha, beta, gamma are bound variables of sort Fm, so [[alpha]] ranges over the object-level
   formulas; instances are made by ForaL (08_tactics.ML). *)
fun closed_axiom (vs:Variable list) (f:Truth.Expression) : Stmt.Expression =
  Stmt_Expression Fau (Ctx_EQuote (XCtx []))
    (List.foldr (fn (v, g) => Fora (TyVariable_id (v, TTruth_Expression)) g) f vs);

(** The class domain is not empty **)
val A0_Stmt_Expression : Stmt.Expression =
  closed_axiom [] (Exis (TyVariable_id (GlobVar.vK, TClass)) Top);

local
  val A : Truth.Expression = EAnti (EVar GlobVar.valpha)
  val B : Truth.Expression = EAnti (EVar GlobVar.vbeta)
  val C : Truth.Expression = EAnti (EVar GlobVar.vgamma)
  val all1 = closed_axiom [GlobVar.valpha]
  val all2 = closed_axiom [GlobVar.valpha, GlobVar.vbeta]
  val all3 = closed_axiom [GlobVar.valpha, GlobVar.vbeta, GlobVar.vgamma]
in
(** Propositional Hilbert Axioms A1..A13 **)
val A1_Stmt_Expression = all2 (A --> (B --> A))
val A2_Stmt_Expression = all3 ((A --> (B --> C)) --> ((A --> B) --> (A --> C)))
val A3_Stmt_Expression = all2 ((A /\ B) --> A)
val A4_Stmt_Expression = all2 ((A /\ B) --> B)
val A5_Stmt_Expression = all2 (A --> (B --> (A /\ B)))
val A6_Stmt_Expression = all2 (A --> (A \/ B))
val A7_Stmt_Expression = all2 (B --> (A \/ B))
val A8_Stmt_Expression = all3 ((A --> C) --> ((B --> C) --> ((A \/ B) --> C)))
val A9_Stmt_Expression = all1 ((Neg A) --> (A --> Bot))
val A10_Stmt_Expression = all2 ((A --> B) --> ((A --> (Neg B)) --> (Neg A)))
val A11_Stmt_Expression = all1 (Bot --> A)
val A12_Stmt_Expression = all1 (A \/ (Neg A))
val A13_Stmt_Expression = closed_axiom [] Top
(** The biconditional by implication only (operator 2026-12-10); the equivalence
    (A<->B) <-> ((A-->B)/\(B-->A)) is the theorem thm_iff_conjunction, proved from these. **)
val IffFwd_Stmt_Expression = all2 ((A<->B)-->(A-->B))
val IffBwd_Stmt_Expression = all2 ((A<->B)-->(B-->A))
val IffIntro_Stmt_Expression = all2 ((A-->B)-->((B-->A)-->(A<->B)))
end;


(** Co-Necessitation holds in F **)
fun Credo_Stmt_Expression
  (GFPrA:Stmt.Expression)
  : Stmt.Expression =
  case GFPrA of
    (EInject (HA (ApStmt ps))) =>
  case ps of
    (th, (EInject (HX (XCtx l))), (EInject (HQuote (EInject (HP FPrA))))) =>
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
    07_theorems.ML (InT_guard); this function only rewrites the theory. **)
fun InT_Stmt_Expression
  (s:Stmt.Expression)
  : Stmt.Expression =
  case s of
    (EInject (HA (ApStmt (th, g, f)))) =>
      if Theory_Expression_eq th Fau then EInject (HA (ApStmt (Tau, g, f)))
      else ERROR "InT: the premise must be a statement of the theory F."
  | _ => ERROR "InT: the premise is not a concrete statement."
;


fun Omnis_Stmt_Expression
  (TGA:Stmt.Expression)
  : Stmt.Expression = (EInject (HA
      (ApStmt (Fau, (Ctx_EQuote (XCtx [])), Fm_EQuote (FHolds TGA)))
      ))
;
fun MP_Stmt_Expression
  (A:Stmt.Expression)
  (AtoB:Stmt.Expression)
  : Stmt.Expression =
  case A of
    (EInject (HA (ApStmt (th, (EInject (HX (XCtx l1))), eFA1)))) =>
  case AtoB of
    (EInject (HA (ApStmt (th1, (EInject (HX (XCtx l2))), eFAtoB)))) =>
  if th = th1 then
  (* [WHY] The antecedent may be any formula expression (also ESubst, ELet, EIf or a formula
     variable); before 2026-11-26 it had to be EInject (HP _) and other shapes raised Match.
     Soundness needs only that it equals the premise of the implication (checked below). *)
  case eFAtoB of
    (EInject (HQuote (EInject (HP FAtoB)))) =>
  case FAtoB of
    TpImpl (eFA2,B) =>
    let
      val ((XCtx l), are_equal) = merge_contexts (XCtx l1) (XCtx l2) (*it just checks that they are equal*)
    in
      if are_equal then
        if (Truth_Expression_Expression_eq eFA1 (Fm_EQuote eFA2)) then
          Stmt_Expression th (Ctx_EQuote (XCtx l)) B (*(MP_prf (proof A) (proof AtoB))*)
        else (
          print_endl ("qqqqq");
         Truth.Expression.Expression.show eFA1;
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


(*|-forall W: P
 -------------
 |- P[Y/W]
*)

(* forall Y: P[Y/W] *)

(* forall Y : (((W in {x|phi[x/W]}) <-> ((W set)/\(phi)) )[Y/W]) *)
(* forall Y : ((W in {x|phi[x/W]}) <-> ((Y set)/\(phi[Y/W])) ) *)
(******
fun isWff ... = ... ;

No need for such function, since variable with the same name, but different type are avoided.

It is assumed, that the user knows what he wants.
***)


(** Rules: class comprehension, one axiom for each direction
      ComprElimAx  (axm_comprehension_elim):  forall (phi : Fm) (x : Class), x in {x | [[phi]]} -> [[phi]]
      ComprIntroAx (axm_comprehension_intro): forall (phi : Fm) (x : Class), (x set) -> ([[phi]] -> x in {x | [[phi]]})
    The equivalence x in {x | f} <-> ((x set) /\ f) is derived (ComprIff, 08_tactics.ML): a member of
    a class is a set by def_is_set. **)
(* [WHY] PLAN_9 section 2.5 (#8239): the axioms with a formula below a class binder are closed
   statements: forall (phi : Fm). B, where B speaks of {x | [[phi]]}; the object variable x of an
   instance is captured by the binder, as intended. The bound name x stays an argument: the kernel
   has no rule that renames bound variables, so {y | f} is not reached from a statement about
   {x | ...}. The name phi itself would capture the code variable and is refused. *)
fun formula_below_binder (rule:string) (x:Variable) (body: Fm_TyBound_t -> Truth.Expression -> Truth.Expression) : Stmt.Expression =
  if x = GlobVar.vphi then ERROR (rule ^ ": the bound variable has the name of the formula variable") else
  let val phi = EAnti (EVar GlobVar.vphi)
  in closed_axiom [GlobVar.vphi] (body (ClassBound x phi) phi) end;

fun ComprElimAx_Stmt_Expression (x:Variable) : Stmt.Expression =
  formula_below_binder "ComprElimAx" x (fn bphi => fn phi =>
    Fora (TyVariable_id (x, TClass)) (Impl (In (CEVar x) (CKappa bphi)) phi));

fun ComprIntroAx_Stmt_Expression (x:Variable) : Stmt.Expression =
  formula_below_binder "ComprIntroAx" x (fn bphi => fn phi =>
    Fora (TyVariable_id (x, TClass)) (Impl (Set (CEVar x)) (Impl phi (In (CEVar x) (CKappa bphi)))));

(* [WHY] PLAN_9 section 2.5 (#8239): the axioms of this file and of 06_definitions.ML whose only
   parameters are classes are closed statements: forall (X : Class) ... . *)
fun closed_class_axiom (vs:Variable list) (f:Truth.Expression) : Stmt.Expression =
  Stmt_Expression Fau (Ctx_EQuote (XCtx []))
    (List.foldr (fn (v, g) => Fora (TyVariable_id (v, TClass)) g) f vs);

(** Rule: EpsIndAx (axm_regularity: forall X, (P(X) c= X) -> (V c= X)) **)
val EpsIndAx_Stmt_Expression : Stmt.Expression =
  let val X = CEVar GlobVar.vX
  in closed_class_axiom [GlobVar.vX] (Impl (Sub (Power X) X) (Sub Sets X)) end;

(** Rule: PowSetAx (axm_exponent: forall X, (X set) -> (P(X) set)) **)
val PowSetAx_Stmt_Expression : Stmt.Expression =
  let val X = CEVar GlobVar.vX
  in closed_class_axiom [GlobVar.vX] (Impl (Set X) (Set (Power X))) end;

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

