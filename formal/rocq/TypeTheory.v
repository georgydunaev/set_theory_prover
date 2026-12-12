(* A sketch of the structure of program/types/typetheory.ML as one sort-indexed inductive family.

   [WHY] In SML each sort and each metalevel is a separate datatype: a pattern functor X_p with up
   to 12 type parameters, tied by hand at every level (Truth_Expre, Prf / Prf_Expre,
   Large_Obj_Expre / Large_Term_Expre, Small_Obj_Expre / Small_Term_Expre), wrapped in sion/expre.
   Here:
   - the sort is an index (Tm : Sort -> Type), so one parameter replaces the 12;
   - "expre" is the sort former SExpr, so Fm = Truth_Expre sion expre sion is Tm (SExpr SFm) and
     the metalevel of a sort is the number of SExpr in it (lvl);
   - the "sion" constructors (EVar, EAnti, EEval, ESubst, ELet, EIf) exist once, for every sort;
   - families that SML instantiates once per metalevel (Prf_p, Large_Obj_p, Small_Obj_p) have
     constructors quantified over the level n (Large_Term = Large_Obj one level up);
   - there are no pattern functors (_p): every constructor is a constructor of Tm.
   Only a selection of the proof rules is written out; the rest follow the same pattern. *)

From Coq Require Import String List.
Import ListNotations.
Open Scope string_scope.

Definition Name := string.

Inductive Sort : Type :=
| SUnit | SBool | SNat | SStr | SVar
| SFm        (* Truth: formulas *)
| SCls       (* class terms *)
| SLO        (* large objects *)
| SSO        (* small objects *)
| SHuge      (* Huge_Col: large types *)
| SSmall     (* Small_Col: small types *)
| SStmt | SCtx | STheory | SPrf | SRestr
| SExpr (s : Sort).  (* expressions denoting codes of sort s: one metalevel up *)

Fixpoint up (n : nat) (s : Sort) : Sort :=
  match n with O => s | S m => SExpr (up m s) end.

Fixpoint lvl (s : Sort) : nat :=
  match s with SExpr t => S (lvl t) | _ => O end.

(* Small_Col and Huge_Col share the type constructors (SML Constructors): ColKind picks the sort. *)
Inductive ColKind : Type := KSmall | KHuge.
Definition col (k : ColKind) : Sort := match k with KSmall => SSmall | KHuge => SHuge end.

Inductive Theory : Type := ThFau | ThEau | ThWau.

Inductive Tm : Sort -> Type :=
(* sion: variables and delayed computations, at every sort *)
| EVar   {s} (x : Name) : Tm s
| EAnti  {s} (e : Tm (SExpr s)) : Tm s
| EEval  {s} (e : Tm (SExpr s)) : Tm s
| ESubst {s} (e : Tm s) (t : Tm SLO) (x : Name) : Tm s      (* e(|t/x|) *)
| ELet   {s} (e : Tm s) (t : Tm SLO) (x : Name) : Tm s      (* let x = t in e *)
| EIf    {s} (c : Tm SFm) (a b : Tm s) : Tm s
| ELOS   {s} (v : Tm SLO) : Tm s
(* expre: quotation, one metalevel up *)
| HQuote {s} (e : Tm s) : Tm (SExpr s)
| HSubst {s} (e : Tm (SExpr s)) (t : Tm (SExpr SLO)) (x : Tm (SExpr SVar)) : Tm (SExpr s)
(* constants *)
| KName  (x : Name) : Tm SVar
| KStr   (x : string) : Tm SStr
| KBool  (b : bool) : Tm SBool
| KUnit  : Tm SUnit
| KZ : Tm SNat
| KS (n : Tm SNat) : Tm SNat
(* formulas (Truth); a typed binder (x : T). phi is written as its three parts *)
| TTop : Tm SFm
| TNeg  (a : Tm SFm) : Tm SFm
| TImpl (a b : Tm SFm) : Tm SFm
| TIff  (a b : Tm SFm) : Tm SFm
| TAnd  (a b : Tm SFm) : Tm SFm
| TOr   (a b : Tm SFm) : Tm SFm
| TFora (x : Name) (T : Tm SHuge) (a : Tm SFm) : Tm SFm
| TExis (x : Name) (T : Tm SHuge) (a : Tm SFm) : Tm SFm
| TIn   (a b : Tm SCls) : Tm SFm
| TSymbol (f : string) (is_infix : bool) (args : list (Tm SLO)) : Tm SFm
| TBinder (f : string) (x : Name) (T : Tm SHuge) (a : Tm SFm) : Tm SFm
| THolds (st : Tm SStmt) : Tm SFm
| TSubst (a : Tm (SExpr SFm)) (t : Tm SLO) (x : Name) : Tm SFm   (* phi[t/x] *)
(* class terms *)
| CBinder (f : string) (x : Name) (T : Tm SHuge) (a : Tm SFm) : Tm SCls
| CKappa  (x : Name) (T : Tm SHuge) (a : Tm SFm) : Tm SCls
| CEps    (x : Name) (T : Tm SHuge) (a : Tm SFm) : Tm SCls
| CEpsClass (x : Name) (T : Tm SHuge) (a : Tm SFm) : Tm SCls
| CEnc    (v : Tm SLO) : Tm SCls
| CFV     (t : Tm (SExpr SLO)) : Tm SCls
| CCtxFV  (g : Tm SCtx) : Tm SCls
(* large objects at every level n (n = 0: Large_Obj, n = 1: Large_Term) *)
| VClass  {n} (c : Tm (up n SCls)) : Tm (up n SLO)
| VTruth  {n} (a : Tm (up n SFm)) : Tm (up n SLO)
| VClassExpression {n} (c : Tm (up (S n) SCls)) : Tm (up n SLO)
| VTruthExpression {n} (a : Tm (up (S n) SFm)) : Tm (up n SLO)
| VSmallObj {n} (o : Tm (up n SSO)) : Tm (up n SLO)
| VDec    {n} (c : Tm (up n SCls)) (T : Tm (up n SHuge)) : Tm (up n SLO)
(* small objects at every level n (n = 0: Small_Obj, n = 1: Small_Term) *)
| SDBool   {n} (b : Tm (up n SBool)) : Tm (up n SSO)
| SDString {n} (x : Tm (up n SStr)) : Tm (up n SSO)
| SDCtx    {n} (g : Tm (up n SCtx)) : Tm (up n SSO)
| SDPrf    {n} (p : Tm (up n SPrf)) : Tm (up n SSO)
| SDStmt   {n} (st : Tm (up n SStmt)) : Tm (up n SSO)
| SDTruth  {n} (a : Tm (up n SFm)) : Tm (up n SSO)
| SDExpression {n} (v : Tm (up (S n) SLO)) : Tm (up n SSO)
(* Huge_Col and Small_Col *)
| OLOST : Tm SHuge
| OTypeOf (v : Tm SLO) : Tm SHuge
| OSet : Tm SHuge
| OClass : Tm SHuge
| OFamily : Tm SHuge
| OSubtype (x : Name) (T : Tm SHuge) (a : Tm SFm) : Tm SHuge
| OSmall (c : Tm SSmall) : Tm SHuge
| OList (T : Tm SHuge) : Tm SHuge
| OExpression (T : Tm SHuge) : Tm SHuge
| UVoid {k} : Tm (col k)
| UUnit {k} : Tm (col k)
| UTruth {k} : Tm (col k)
| UNat {k} : Tm (col k)
| UString {k} : Tm (col k)
| UCtx {k} : Tm (col k)
| UPrf {k} : Tm (col k)
| UStmt {k} : Tm (col k)
| UTheory {k} : Tm (col k)
| UUn {k} (i : nat) : Tm (col k)
| UList {k} (c : Tm (col k)) : Tm (col k)
| UBinaryProduct {k} (c d : Tm (col k)) : Tm (col k)
| UExpression {k} (T : Tm SHuge) : Tm (col k)
| UVariable {k} : Tm (col k)
| UType {k} : Tm (col k)
(* statements, contexts, theories, restrictions; every sequent slot holds an Fm object *)
| XCtx (hs : list (Tm (SExpr SFm))) : Tm SCtx
| HTheory (th : Theory) : Tm STheory
| HSequent (th : Tm STheory) (g : Tm SCtx) (c : Tm (SExpr SFm)) : Tm SStmt
| HRSubst {n} (x : Tm (up n SVar)) (t : Tm (up (S n) SLO)) : Tm (up n SRestr)
(* proofs at every level n (n = 0: Prf, n = 1: Prf_Expre); a selection of the rules *)
| PWeakening {n} (a : Tm (up n SFm)) (p : Tm (up n SPrf)) : Tm (up n SPrf)
| PA1    {n} (g : Tm (up n SCtx)) (a b : Tm (up n SFm)) : Tm (up n SPrf)
| PMP    {n} (p q : Tm (up n SPrf)) : Tm (up n SPrf)
| PImplR {n} (p : Tm (up n SPrf)) : Tm (up n SPrf)
| PIdent {n} (th : Tm (up n STheory)) (a : Tm (up n SFm)) : Tm (up n SPrf)
| PForaL {n} (a : Tm (up (S n) SFm)) (t : Tm SLO) (x : Tm (up n SVar)) (p : Tm (up n SPrf))
    : Tm (up n SPrf)
| PComprAx {n} (x : Name) (T : Tm SHuge) (a : Tm (up n SFm)) : Tm (up n SPrf)
| PTarskiAx {n} : Tm (up n SPrf)
| PThm {n} (thm : string) : Tm (up n SPrf).

(* The SML names, as abbreviations. *)
Definition Fm        := Tm (SExpr SFm).        (* Truth_Expre sion expre sion *)
Definition Large_Obj := Tm SLO.                (* Large_Obj_Expre sion *)
Definition Large_Term := Tm (up 1 SLO).        (* Large_Term_Expre sion *)
Definition Prf       := Tm SPrf.
Definition Prf_Expre := Tm (up 1 SPrf).

Lemma lvl_up : forall n s, lvl (up n s) = n + lvl s.
Proof. induction n; intro s; simpl; [reflexivity | now rewrite IHn]. Qed.

(* One constructor serves both levels. *)
Example vclass0 : Large_Obj  := @VClass 0 (CEnc (EVar "v")).
Example vclass1 : Large_Term := @VClass 1 (HQuote (CEnc (EVar "v"))).
Example mp1 : Prf_Expre := @PMP 1 (EVar "p") (@PThm 1 "thm_x").

(* A sequent  |- forall x : Set, x in x -> x in x  with a quoted conclusion. *)
Example seq : Tm SStmt :=
  HSequent (HTheory ThWau) (XCtx [])
    (HQuote (TFora "x" OSet (TImpl (TIn (EVar "x") (EVar "x")) (TIn (EVar "x") (EVar "x"))))).

(* Metalevel of quoted formulas, computed instead of declared. *)
Example lvl_fm : lvl (SExpr (SExpr SFm)) = 2 := eq_refl.
Example listset : Tm SHuge := @UList KHuge (@UNat KHuge).
