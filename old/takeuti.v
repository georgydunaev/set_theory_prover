Require Import Coq.Arith.PeanoNat.

Axiom IN : Set -> Set -> Prop.

Definition myeq (a b:Set) : Prop := forall x:Set, IN x a <-> IN x b.
Notation "A == B" := (myeq A B) (at level 80).

Axiom EXT: forall (a x y:Set), myeq x y -> (IN x a) -> (IN y a).

Theorem tz3_2_1 (a:Set): myeq a a.
Proof.
unfold myeq.
tauto.
Qed.

Theorem tz3_2_2 (a b:Set): myeq a b -> myeq b a.
Proof.
unfold myeq.
intros.
split; intro J; apply H, J.
Qed.

Theorem tz3_2_3 (a b c:Set): myeq a b -> myeq b c -> myeq a c.
Proof.
unfold myeq.
intros.
split; intro J.
 apply H0, H, J.
 apply H, H0, J.
Qed.

Theorem tz3_3 (a x y:Set): myeq x y -> (IN x a) <-> (IN y a).
Proof.
split.
apply EXT, H.
apply EXT, tz3_2_2, H.
Qed.

Inductive Var : Type :=
| Va : nat -> Var.

Check Nat.eqb.

Definition Var_eqb v1 v2 := 
match v1, v2 with
| Va n1, Va n2 => Nat.eqb n1 n2 
end.

Definition new_var (v1 v2:Var) := 
match v1, v2 with
| Va n1, Va n2 => Va (S (max n1 n2))
end.

(*Lemma lelts n1 n2: n1 <= n2 -> n1 < S n2.
Proof.
Search ((_ < S _) <-> _).
Search (_ < _ \/ _).
intro H.
destruct H.
- apply Nat.lt_succ_diag_r.
- 
*)
Search (S (max _ _) <> _).


Theorem maxS_l n1 n2: (S (max n1 n2) <> n1).
destruct (Nat.le_ge_cases n1 n2).
+ rewrite max_r.
  apply not_eq_sym.
  apply Nat.lt_neq.
  rewrite Nat.lt_succ_r.
  apply H.
  apply H.
+ rewrite max_l.
  apply not_eq_sym.
  apply Nat.lt_neq.
  apply Nat.lt_succ_diag_r.
  apply H.
Qed.

Theorem maxS_r n1 n2: (S (max n1 n2) <> n2).
destruct (Nat.le_ge_cases n1 n2).
+ rewrite max_r.
  apply not_eq_sym.
  apply Nat.lt_neq.
  rewrite Nat.lt_succ_r.
  trivial.
  apply H.
+ rewrite max_l.
  apply not_eq_sym.
  apply Nat.lt_neq.
  rewrite Nat.lt_succ_r.
  apply H.
  apply H.
Qed.

Theorem nvig1 (v1 v2:Var): (new_var v1 v2 = v1) -> False.
Proof.
unfold new_var.
induction v1.
induction v2.
  intro H. inversion H.
  revert H1.
  apply maxS_l.
Qed.

Theorem nvig2 (v1 v2:Var): (new_var v1 v2 = v2) -> False.
Proof.
unfold new_var.
induction v1.
induction v2.
  intro H. inversion H.
  revert H1.
  apply maxS_r.
Qed.


Inductive WFF : Type :=
| CBot : WFF
| CIN (x y: Var): WFF
| CIMP (A B: WFF): WFF
| CFORA (x:Var) (B: WFF): WFF
.



Fixpoint repl_var (f:WFF) (a b:Var) :=
match f with
| CBot => CBot
| CIN x y => 
  match (Var_eqb x a), (Var_eqb y a) with
  | true, true => CIN b b
  | true, false => CIN b y
  | talse, true => CIN x b
  | false, false => CIN x y
  end
| CIMP A B => CIMP (repl_var A a b) (repl_var B a b)
| CFORA x B => CFORA x (repl_var B a b)
end.




(*
Inductive WFF : Prop -> Prop :=
| C0 : WFF (False)
| C1 x y: WFF (IN x y)
| C2 A B: WFF A -> WFF B -> WFF (A->B)
| C3 (B:Set->Prop): 
(forall (x:Set), WFF (B x)) -> WFF (forall (x:Set), B x).
*)

Theorem tz3_4 a b (B:Set->Prop)
(H: forall (x:Set), WFF (B x)):
a == b
  ->
(B a) <-> (B b).
Proof.
inversion H.
induction (H a).
+ 
induction (H b).