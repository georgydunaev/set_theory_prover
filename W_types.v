

Check (fun (A:Type) => (fun (P:A->Type) => forall (a:A), P a ) ).

Definition PIFORM := (fun (A:Type) => (fun (P:A->Type) => forall (a:A), P a ) ).


Check PIFORM.


Inductive W {A:Type} (F:A->Type):= 
| sup : forall (a:A), (F a -> W F) -> W F
.

Definition IF (A:Type) (B:Type) (q:bool) : Type := if q then A else B.

(* bad
Definition ifdep (A:Type) (B:Type) (a:A) (b:B) (q:bool) : (if q then A else B)  :=
(if q then a else b).
*)



Definition ifdep (A:Type) (B:Type) (a:A) (b:B) (q:bool) : (if q then A else B)  :=
 match q with
 | true  => a
 | false => b
end.

(* bad
Definition fu :=
fun (X : Type) (q : bool) (a : if q then X else X) => (fun a0 : (if q then X else X) =>
(if q return X then a0 else a0)) a.
*)

(*** good *)
Definition fu :=
fun (X : Type) (q : bool) (a : if q then X else X) =>
(if q return ((if q then X else X) -> X) then fun a0 : X => a0 else fun a0 : X => a0) a.

(*
Definition fu :=
fun (X : Type) (q : bool) (a : if q then X else X) =>
(if q as b return ((if b then X else X) -> X) then fun a0 : X => a0 else fun a0 : X => a0) a.
*)
(* OK
Definition fu {X} (q:bool) (a : if q then X else X) : X.
destruct q.
exact a.
exact a.
Defined.
Print fu.
*)


Definition ifindep (X:Type) (a:X) (b:X) (q:bool) : X  := (fu _ _ (ifdep X X a b q)).



Check ifdep.

Inductive Void := .

Check Void_rect.
Check Void_ind.
Check Void_rec.
Check Void_sind.

Check bool_rect.
Print Void_rect.
Print W_rect.
Print sup.
Print unit_rect.
Print bool_rect.

(* It doesn't work.
CoInductive M {A} (F:A->Type):= 
inf : forall (a:A), (M F -> F a) -> M F.
inf : forall (a:A), M F -> (M F -> F a).
.
*)

Definition if_alt_P := fun (r:bool) => forall (A:Type), forall (B:Type), A -> B -> (ifindep _ A B r).
Check bool_rect if_alt_P (fun _ _ a _ => a) (fun _ _ _ b => b).

Theorem if_alt : forall (A:Type), forall (B:Type), A -> B -> forall r, (ifindep _ A B r).
Proof.
intros.
exact ((bool_rect if_alt_P (fun _ _ a _ => a) (fun _ _ _ b => b)) r A B X X0).
Defined.

Print if_alt.

Check nat_rect.

Definition exfalso : forall A : Type, Void -> A := (fun A => Void_rect (fun _ => A)).

Check exfalso.
Check W_rect.
Check W_ind.
Check W_rec.
Check W_sind.
Check sup.
Check sup.

Definition F_VOID := (fun (v:Void) => match v return Type with end).
Definition VOID :=  W F_VOID. 

Check W_rect _ F_VOID.

Theorem VOID_RECT: forall P : VOID -> Type, forall (x:VOID), P x.
Proof.
intros.
Check W_rect _ F_VOID P .
Check W_rect _ F_VOID P (fun a => (match a return _ with end)).
exact (W_rect _ F_VOID P (fun a => (match a return _ with end)) x).
Defined.

Definition VOID_exfalso : forall A : Type, VOID -> A := (fun A => VOID_RECT (fun _ => A)).


Definition F_UNIT := (fun (v:unit) => Void).

Definition UNIT :=  W F_UNIT.

Check unit_rect.


Definition F_NAT := ifindep Type Void unit.
Check F_NAT.
Compute F_NAT.
Eval compute in F_NAT.
Definition NAT := W F_NAT.



Check W_rect bool F_NAT.

Check (fun (P :  -> Type)


(fun (v:bool) =>).



Inductive Unit := .
Check Unit_rect.

Check W_rect _ _ (fun (u : UNIT) => _).
(**
W_rect
     : forall (A : Type) (F : A -> Type) (P : W F -> Type),
       (forall (a : A) (w : F a -> W F), (forall f : F a, P (w f)) -> P (sup F a w)) ->
       forall w : W F, P w
**)


Check VOID.



Check Void_rect.


Definition ifdep (A:Type) (B:Type) (a:A) (b:B) (q:bool)  :=
 match q return (if q then A else B)
 with
 | true  => a
 | false => b
end.






Definition if2 : forall A B : Type, A -> B -> forall q : bool, if q then A else B
:=  (fun A B a b q => if q then a else b).

(**
Good
Definition ifdep (A:Type) (B:Type) (a:A) (b:B) (q:bool)  :=
 match q return (if q then A else B)
 (*match q return 
  Type
 with
  | true  => A
  | false => B
 end*)
 with
 | true  => a
 | false => b
end.



*)


(*
Definition IF (A:Type) (B:Type) (q:bool) : Type := if q then A else B.

Definition small_if (A:Type) (B:Type) (a:A) (b:B) (q:bool)  :=
 match q return IF A B q with
 | false => (a : IF A B false)
 | true  => (b : IF A B true)
end.
*)

if q then a else b. 
Check ALL.


Check IF.


Check (if true then 0 else true).





Inductive Typ :=
| W : forall (A:Type), ((A->Type)-> Type).





Inductive ident : :=
  | : .
