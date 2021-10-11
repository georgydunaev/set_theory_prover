(*
Inductive TVar : Set :=
| v: nat -> TVar
.
*)

Inductive Typ : Set :=
(*| atomT: Var -> Typ*)
| prop : Typ
| set : Typ
| impT: Typ -> Typ -> Typ
.

Fixpoint Typ_eqb (x y:Typ): bool :=
match x,y with
| prop, prop => true
| set, set => true
| impT a1 a2, impT b1 b2 => andb (Typ_eqb a1 b1) (Typ_eqb a2 b2)
| _ , _ => false
end 
.

Notation " x '⇒' y ":=(impT x y) (at level 80,right associativity).

Inductive Var : Typ -> Set :=
| v t: nat -> Var t
.
Definition Var_eqb {t1 t2} (v1 :Var t1) (v2:Var t2) : bool := 
match v1, v2 with
| (v t1 n1),(v t2 n2) => andb (Typ_eqb t1 t2) (Nat.eqb n1 n2)
end.

Reserved Notation "'Fm'".
Reserved Notation "x '∈' y" (at level 80,no associativity).

Inductive Term : Typ -> Set :=
(*| var (t:Typ): nat -> Term t*)
| var {t:Typ}:Var t -> Term t
| ap {a b:Typ} : Term (a ⇒ b) -> Term a -> Term b
| ab {a b:Typ} : Var a -> Term b -> Term (a ⇒ b)
(*| subst {a b:Typ} : Term a -> Var b -> Term b -> Term a*)
| Bot : Fm
| Impl : Fm -> Fm -> Fm
| E : Term (set ⇒ prop) -> Term set
(*| Exis : Term (set ⇒ prop) -> Fm*)
| eps : Term set -> Term set -> Fm
| emp : Term set
| collect : Term set -> Term (set ⇒ prop) -> Term set
where
"'Fm'" := (Term prop).
Notation "x '∈' y" := (eps x y).
Notation "'∅'" := emp.

Notation " '⊥' "   :=(Bot).
Notation " x '→' y ":=(Impl x y) (at level 80,right associativity).
Definition Neg (A:Fm):Fm :=  A → ⊥.
Notation " '¬' x "   := (Neg x) (at level 80).
Definition Top:Fm := ¬ ⊥.
Notation " '⊤' "   :=(Top).
(*Notation " f '@' x "   := (ap f x) (at level 80).*)

Fixpoint isParam {t1 t2:Typ} (xi : Var t1) (f : Term t2) {struct f} : bool :=
   match f with
     | Bot => false
     | var rr => Var_eqb xi rr
     | Impl A B | eps A B | collect A B | ap A B
=> andb (isParam xi A) (isParam xi B)
     | E A => (isParam xi A)
     (*| Exis A => (isParam xi A)*)
     | ab w t => (implb (Var_eqb xi w) (isParam xi t))
     | emp => false
(*     | subst ta vb tb => implb (isParam vb ta) (isParam xi ta)*)
end.


Definition Exis f := ap f (E f).
Check Exis.
(*
Compose a b c: Term (a ⇒ b) -> Term (b ⇒ c) -> Term (a ⇒ c)
*)
Notation " '∃' f " :=(Exis f) (at level 80).

Axiom find_fv : forall {tt:Typ} {vt:Typ}, Term tt -> Var vt.
Axiom find_fv_thm : forall {tt vt:Typ} (e:Term tt),
isParam (@find_fv tt vt e) e = false.


(*A(\x. not A(x))*)
Definition Fora (e:Term (set ⇒ prop)) : Fm :=
ap e (
 E (  (*Term (set ⇒ prop)*)
   let x := @find_fv (set ⇒ prop) set e in
   ab x (
     Neg (
       ap e (var x)
     )
   )
 )
)
.

(*
Theorem lam_hd {a b:Typ}: Term (a ⇒ b) -> Var a.  
Proof.
intro t. destruct t.
WRONG THEOREM
*)

Notation " '∀' f " :=(Fora f) (at level 80).


(*Reserved Notation "'⊢'".*)
Inductive Prf : Fm -> Set :=
| nonemp k: Prf (∃ (ab (v set k) ⊤))
| A1 A B : Prf (A → (B → A))
| A2 A B C : Prf ((A → (B → C)) → (A → B) → (A → C))
| MP A B (f:Prf (A → B)) (a:Prf A): Prf B
| B2 A B k: isParam (v set k) B = false -> Prf (A → B)-> Prf (∃ (ab (v set k) A) → B)
| axemp x : Prf (¬ (x∈∅))
(* where "'⊢'" := Prf *)
.

Theorem t1 A: Prf (A→A).
Proof.
cut (Prf (A → (A → A))).
apply MP.
cut (Prf ((A → ((A → A) → A)))).
apply MP.
apply A2.
apply A1.
apply A1.
Qed.

Theorem t2 x y z: Prf (¬ (x∈ (collect y (ab z Bot)))).
Proof.
  admit.
Admitted.

(* Now let's define a model: *)
Inductive Ens : Type :=
    sup : forall A : Type, (A -> Ens) -> Ens.

(* Extensional equality of sets *)
Fixpoint EQ (E1 E2: Ens) {struct E2}: Prop :=
  match E1, E2 with
  | sup A f, sup B g =>
           (forall x : A, exists y : B, EQ (f x) (g y)) /\
           (forall y : B, exists x : A, EQ (f x) (g y))
  end.

(* Membership on sets *)
Definition IN (E1 E2 : Ens) : Prop :=
  match E2 with
  | sup A f => exists y : A, EQ E1 (f y)
  end.

(* INCLUSION *)
Definition INC : Ens -> Ens -> Prop
 := (fun E1 E2 : Ens =>
      forall E : Ens, IN E E1 -> IN E E2
    ).

(* Soundness theorem *)
Fixpoint Translation (A:Fm) : Prop.
induction A.
exact
(*
| var {t:Typ}:Var t -> Term t
| ap {a b:Typ} : Term (a ⇒ b) -> Term a -> Term b
| ab {a b:Typ} : Var a -> Term b -> Term (a ⇒ b)
(*| subst {a b:Typ} : Term a -> Var b -> Term b -> Term a*)
| Bot : Fm
| Impl : Fm -> Fm -> Fm
| E : Term (set ⇒ prop) -> Term set
(*| Exis : Term (set ⇒ prop) -> Fm*)
| eps : Term set -> Term set -> Fm
| emp : Term set
| collect : Term set -> Term (set ⇒ prop) -> Term set
*)

Theorem Prf_sound (A:Fm): Prf A -> Translation A.
Proof.
Qed.
(*
Definition reduct {t:Typ}: Term t -> Term t :=.
Theorem Prf_sound : Prf(f) <-> Prf (reduct f).
*)

(****
Definition Neg (A:Fo):Fo := Impl A Bot.
Definition Top:Fo := Neg Bot.

 Notation " '⊥' "   :=(Bot) (at level 80) : preuninot.
 Notation " x '∧' y ":=(Conj x y) (at level 80) : preuninot.
 Notation " x '∨' y ":=(Disj x y) (at level 80) : preuninot.
 Notation " x '→' y ":=(Impl x y) (at level 80, right associativity) : preuninot.
 Notation " '∀' x f " :=(Fora x f) (at level 80) : preuninot.
 Notation " '∃' x f " :=(Exis x f) (at level 80) : preuninot.
 Notation " '¬' x "   :=(Neg x) (at level 80)  : preuninot.

****)
