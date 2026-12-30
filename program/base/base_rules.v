(* program/base/base_rules.v: the rules of BaseDeduction (base_deduction.ML) as functions, proved
   from the axioms of BASE. Written by hand; base_rocq.ML writes base_axioms.v, which stands before
   this file, and base_proofs.v, which uses these functions. Nothing is assumed here: Rocq lists
   what a theorem rests on (Print Assumptions). *)

Require Import base_axioms.

(* nd (h1 :: h2 :: nil) p:  the proofs of  h2 --> (h1 --> p),  that is, of p from h1 and h2. The
   latest hypothesis is the first one. *)
Inductive hypotheses : Set := none | also (p : Fm) (G : hypotheses).
Fixpoint nd (G : hypotheses) (p : Fm) : Set :=
  match G with none => Prf p | also h G => nd G (imp h p) end.

Lemma identity p : Prf (imp p p).
Proof. exact (mp _ _ (mp _ _ (frege p (imp p p) p) (weakening p (imp p p))) (weakening p p)). Qed.

(* a theorem, and modus ponens, under hypotheses *)
Lemma thm {G p} : Prf p -> nd G p.
Proof.
  revert p. induction G as [|h G IH]; intros p t; [exact t|].
  exact (IH _ (mp _ _ (weakening p h) t)).
Qed.
Lemma impE {G p q} : nd G (imp p q) -> nd G p -> nd G q.
Proof.
  revert p q. induction G as [|h G IH]; intros p q f a; [exact (mp _ _ f a)|].
  exact (IH _ _ (IH _ _ (thm (frege h p q)) f) a).
Qed.

Lemma impI {G} p {q} : nd (also p G) q -> nd G (imp p q).
Proof. exact (fun t => t). Qed.
(* the latest hypothesis, and a proof that does not use it *)
Lemma last {G p} : nd (also p G) p.
Proof. exact (@thm G _ (identity p)). Qed.
Lemma older {G h p} : nd G p -> nd (also h G) p.
Proof. exact (fun t => @impE G _ _ (thm (weakening p h)) t). Qed.

(* the hypotheses G cannot depend on x: this is the side condition of the rule *)
Lemma allI {G p} : (forall x, nd G (p x)) -> nd G (all p).
Proof.
  revert p. induction G as [|h G IH]; intros p t; [exact (gen _ t)|].
  exact (impE (thm (quantified_implication h p)) (IH (fun x => imp h (p x)) t)).
Qed.
Lemma allE {G p} t : nd G (all p) -> nd G (p t).
Proof. exact (impE (thm (instantiation p t))). Qed.
Lemma raa {G} p : nd (also (neg p) G) bot -> nd G p.
Proof. exact (fun t => impE (thm (double_negation p)) t). Qed.
Lemma subst {G} p {a b} : nd G (eq a b) -> nd G (p a) -> nd G (p b).
Proof. exact (fun e => impE (impE (thm (leibniz a b p)) e)). Qed.

Lemma conjI {G p q} : nd G p -> nd G q -> nd G (conj p q).
Proof. exact (fun a b => impI (imp p (neg q)) (impE (impE last (older a)) (older b))). Qed.
Lemma conjE1 {G p q} : nd G (conj p q) -> nd G p.
Proof.
  exact (fun t => raa p (impE (older t) (impI p (raa (neg q) (impE (older (older last)) (older last)))))).
Qed.
Lemma conjE2 {G p q} : nd G (conj p q) -> nd G q.
Proof. exact (fun t => raa q (impE (older t) (impI p (older last)))). Qed.
Lemma exI {G} p t : nd G (p t) -> nd G (ex p).
Proof. exact (fun a => impI (all (fun x => neg (p x))) (impE (allE t last) (older a))). Qed.
Lemma exE {G p q} : nd G (ex p) -> (forall x, nd (also (p x) G) q) -> nd G q.
Proof.
  intros e t. apply raa, (impE (older e)), allI. intro x. apply (impI (p x)).
  exact (impE (older last) (impE (older (older (impI (p x) (t x)))) last)).
Qed.

(* a proof without hypotheses is a theorem *)
Lemma theorem {p} : nd none p -> Prf p.
Proof. exact (fun t => t). Qed.
Global Opaque nd.

(* stands in a proof for a name that its theorem does not have, where every class will do *)
Definition any_class := cls (fun _ => bot).
