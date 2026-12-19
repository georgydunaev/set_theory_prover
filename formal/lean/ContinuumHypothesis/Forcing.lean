/- formal/lean/ContinuumHypothesis/Forcing.lean
Names over a forcing order, the forcing relation, and the soundness of the Hilbert system for it.
`q ≼ p`: the condition q extends p. -/
import ContinuumHypothesis.Syntax

namespace ContinuumHypothesis

class Forcing (P : Type) where
  ext : P → P → Prop
  refl : ∀ p, ext p p
  trans : ∀ {p q r}, ext r q → ext q p → ext r p

infix:50 " ≼ " => Forcing.ext

open Forcing

/-- a set of conditions that contains the extensions of its elements -/
structure Down (P : Type) [Forcing P] where
  has : P → Prop
  mono : ∀ {p q}, q ≼ p → has p → has q

/-- A name: a family of names, each with the conditions that put it in. -/
inductive Name (P : Type) [Forcing P] : Type 1
  | mk (A : Type) (f : A → Name P) (w : A → Down P) : Name P

variable {P : Type} [Forcing P]

/-- X holds at a dense set of extensions of p -/
def Dense (p : P) (X : P → Prop) : Prop := ∀ q, q ≼ p → ∃ r, r ≼ q ∧ X r

structure Regular (X : P → Prop) : Prop where
  mono : ∀ {p q}, q ≼ p → X p → X q
  dense : ∀ {p}, Dense p X → X p

theorem Dense.mono {p q : P} {X : P → Prop} (h : q ≼ p) (d : Dense p X) : Dense q X :=
  fun r hr => d r (trans hr h)

theorem Dense.imp {p : P} {X Y : P → Prop} (d : Dense p X) (h : ∀ q, q ≼ p → X q → Y q) : Dense p Y := by
  intro q hq
  obtain ⟨r, hr, x⟩ := d q hq
  exact ⟨r, hr, h r (trans hr hq) x⟩

theorem Dense.bind {p : P} {X Y : P → Prop} (d : Dense p X) (h : ∀ q, q ≼ p → X q → Dense q Y) : Dense p Y := by
  intro q hq
  obtain ⟨r, hr, x⟩ := d q hq
  obtain ⟨s, hs, y⟩ := h r (trans hr hq) x r (refl r)
  exact ⟨s, trans hs hr, y⟩

theorem dense_regular (X : P → Prop) : Regular (fun p => Dense p X) where
  mono h d := d.mono h
  dense d := Dense.bind (X := fun p => Dense p X) d (fun _ _ h => h)

theorem Regular.bind {X Y : P → Prop} (r : Regular Y) {p : P} (d : Dense p X) (h : ∀ q, q ≼ p → X q → Y q) : Y p :=
  r.dense (d.imp h)

/-- X holds densely if it holds and is kept by extensions -/
theorem dense_of {p : P} {X : P → Prop} (h : ∀ q, q ≼ p → X q) : Dense p X := fun q hq => ⟨q, refl q, h q hq⟩

/-! ### Equality and membership -/

def eqF : Name P → Name P → P → Prop
  | .mk _ f w, .mk _ g v => fun p =>
    (∀ a q, q ≼ p → (w a).has q → Dense q (fun r => ∃ b, (v b).has r ∧ eqF (f a) (g b) r)) ∧
    (∀ b q, q ≼ p → (v b).has q → Dense q (fun r => ∃ a, (w a).has r ∧ eqF (f a) (g b) r))

def Name.Idx : Name P → Type
  | .mk A _ _ => A
def Name.el : (x : Name P) → x.Idx → Name P
  | .mk _ f _ => f
def Name.wt : (x : Name P) → x.Idx → Down P
  | .mk _ _ w => w

def memF (x y : Name P) (p : P) : Prop := Dense p (fun r => ∃ b, (y.wt b).has r ∧ eqF x (y.el b) r)

theorem eqF_iff (x y : Name P) (p : P) : eqF x y p ↔
    (∀ a q, q ≼ p → (x.wt a).has q → memF (x.el a) y q) ∧
    (∀ b q, q ≼ p → (y.wt b).has q → Dense q (fun r => ∃ a, (x.wt a).has r ∧ eqF (x.el a) (y.el b) r)) := by
  cases x; cases y; rfl

theorem eqF_mono {x y : Name P} {p q : P} (h : q ≼ p) (e : eqF x y p) : eqF x y q := by
  rw [eqF_iff] at *
  exact ⟨fun a r hr => e.1 a r (trans hr h), fun a r hr => e.2 a r (trans hr h)⟩

theorem eqF_refl (x : Name P) : ∀ p, eqF x x p := by
  induction x with
  | mk A f w ih =>
    intro p
    exact ⟨fun a q _ h => dense_of fun r hr => ⟨a, (w a).mono hr h, ih a r⟩,
           fun a q _ h => dense_of fun r hr => ⟨a, (w a).mono hr h, ih a r⟩⟩

theorem eqF_symm (x : Name P) : ∀ {y p}, eqF x y p → eqF y x p := by
  induction x with
  | mk A f w ih =>
    intro y p h
    cases y with
    | mk B g v =>
      exact ⟨fun b q hq hb => (h.2 b q hq hb).imp fun _ _ ⟨a, ha, e⟩ => ⟨a, ha, ih a e⟩,
             fun a q hq ha => (h.1 a q hq ha).imp fun _ _ ⟨b, hb, e⟩ => ⟨b, hb, ih a e⟩⟩

theorem eqF_trans (x : Name P) : ∀ {y z p}, eqF x y p → eqF y z p → eqF x z p := by
  induction x with
  | mk A f w ih =>
    intro y z p h k
    cases y with
    | mk B g v =>
      cases z with
      | mk C k' u =>
        constructor
        · intro a q hq ha
          refine (h.1 a q hq ha).bind fun r hr ⟨b, hb, e⟩ => ?_
          exact (k.1 b r (trans hr hq) hb).imp fun s hs ⟨c, hc, e'⟩ => ⟨c, hc, ih a (eqF_mono hs e) e'⟩
        · intro c q hq hc
          refine (k.2 c q hq hc).bind fun r hr ⟨b, hb, e⟩ => ?_
          exact (h.2 b r (trans hr hq) hb).imp fun s hs ⟨a, ha, e'⟩ => ⟨a, ha, ih a e' (eqF_mono hs e)⟩

theorem memF_regular (x y : Name P) : Regular (memF x y) := dense_regular _

theorem eqF_regular (x y : Name P) : Regular (eqF x y) where
  mono := eqF_mono
  dense {p} d := by
    rw [eqF_iff]
    constructor
    · intro a q hq ha
      refine (d.mono hq).bind fun r hr e => ?_
      exact ((eqF_iff _ _ _).1 e).1 a r (refl r) ((x.wt a).mono hr ha)
    · intro b q hq hb
      refine (d.mono hq).bind fun r hr e => ?_
      exact ((eqF_iff _ _ _).1 e).2 b r (refl r) ((y.wt b).mono hr hb)

theorem memF_el (x : Name P) (a : x.Idx) {p : P} (h : (x.wt a).has p) : memF (x.el a) x p :=
  dense_of fun _ hq => ⟨a, (x.wt a).mono hq h, eqF_refl _ _⟩

theorem memF_congr_left {x x' y : Name P} {p : P} (e : eqF x x' p) (h : memF x y p) : memF x' y p :=
  Dense.imp h fun _ hq ⟨b, hb, k⟩ => ⟨b, hb, eqF_trans _ (eqF_symm _ (eqF_mono hq e)) k⟩

theorem memF_congr_right {x y y' : Name P} {p : P} (e : eqF y y' p) (h : memF x y p) : memF x y' p := by
  refine Dense.bind h fun q hq ⟨b, hb, k⟩ => ?_
  exact memF_congr_left (eqF_symm _ k) (((eqF_iff _ _ _).1 e).1 b q hq hb)

/-- Extensionality of names. -/
theorem eqF_ext {x y : Name P} {p : P} (h : ∀ z q, q ≼ p → (memF z x q ↔ memF z y q)) : eqF x y p := by
  rw [eqF_iff]
  constructor
  · intro a q hq ha
    exact (h _ q hq).1 (memF_el x a ha)
  · intro b q hq hb
    exact Dense.imp ((h _ q hq).2 (memF_el y b hb)) fun _ _ ⟨a, ha, e⟩ => ⟨a, ha, eqF_symm _ e⟩

/-! ### The forcing relation -/

def forces : Fm → (Nat → Name P) → P → Prop
  | .bot, _, _ => False
  | .mem i j, e, p => memF (e i) (e j) p
  | .eq i j, e, p => eqF (e i) (e j) p
  | .imp φ ψ, e, p => ∀ q, q ≼ p → forces φ e q → forces ψ e q
  | .all φ, e, p => ∀ a, forces φ (cons a e) p

theorem forces_regular (φ : Fm) : ∀ e : Nat → Name P, Regular (forces φ e) := by
  induction φ with
  | bot => exact fun e => ⟨fun _ h => h, fun {p} d => (d p (refl p)).elim fun _ h => h.2⟩
  | mem i j => exact fun e => memF_regular _ _
  | eq i j => exact fun e => eqF_regular _ _
  | imp φ ψ ihφ ihψ =>
    refine fun e => ⟨fun h k r hr => k r (trans hr h), fun {p} d q hq hφ => ?_⟩
    exact (ihψ e).bind (d.mono hq) fun r hr k => k r (refl r) ((ihφ e).mono hr hφ)
  | all φ ih =>
    refine fun e => ⟨fun h k a => (ih _).mono h (k a), fun {p} d a => ?_⟩
    exact (ih _).bind d fun r _ k => k a

theorem forces_mono {φ : Fm} {e : Nat → Name P} {p q : P} (h : q ≼ p) (k : forces φ e p) : forces φ e q :=
  (forces_regular φ e).mono h k

section connectives
variable (φ ψ : Fm) (e : Nat → Name P) (p : P)

@[simp] theorem forces_imp : forces (.imp φ ψ) e p ↔ ∀ q, q ≼ p → forces φ e q → forces ψ e q := Iff.rfl
@[simp] theorem forces_all : forces (.all φ) e p ↔ ∀ a, forces φ (cons a e) p := Iff.rfl
@[simp] theorem forces_mem (i j : Nat) : forces (.mem i j) e p ↔ memF (e i) (e j) p := Iff.rfl
@[simp] theorem forces_eq (i j : Nat) : forces (.eq i j) e p ↔ eqF (e i) (e j) p := Iff.rfl
@[simp] theorem forces_neg : forces (.neg φ) e p ↔ ∀ q, q ≼ p → ¬ forces φ e q := Iff.rfl

theorem not_not_iff_dense {X : P → Prop} :
    (∀ q, q ≼ p → ¬ ∀ r, r ≼ q → ¬ X r) ↔ Dense p X := by
  constructor
  · intro h q hq
    exact Classical.byContradiction fun k => h q hq fun r hr x => k ⟨r, hr, x⟩
  · intro d q hq k
    obtain ⟨r, hr, x⟩ := d q hq
    exact k r hr x

@[simp] theorem forces_ex : forces (.ex φ) e p ↔ Dense p (fun q => ∃ a, forces φ (cons a e) q) := by
  rw [← not_not_iff_dense]
  constructor
  · intro h q hq k
    exact h q hq fun a r hr x => k r hr ⟨a, x⟩
  · intro h q hq k
    exact h q hq fun r hr ⟨a, x⟩ => k a r hr x

@[simp] theorem forces_and : forces (.and φ ψ) e p ↔ forces φ e p ∧ forces ψ e p := by
  have : forces (.and φ ψ) e p ↔ Dense p (fun q => forces φ e q ∧ forces ψ e q) := by
    rw [← not_not_iff_dense]
    constructor
    · intro h q hq k
      exact h q hq fun r hr x s hs y => k s (trans hs hr) ⟨forces_mono hs x, y⟩
    · intro h q hq k
      exact h q hq fun r hr ⟨x, y⟩ => k r hr x r (refl r) y
  rw [this]
  constructor
  · exact fun d => ⟨(forces_regular φ e).bind d fun _ _ h => h.1, (forces_regular ψ e).bind d fun _ _ h => h.2⟩
  · exact fun h => dense_of fun q hq => ⟨forces_mono hq h.1, forces_mono hq h.2⟩

@[simp] theorem forces_or : forces (.or φ ψ) e p ↔ Dense p (fun q => forces φ e q ∨ forces ψ e q) := by
  constructor
  · intro h q hq
    by_cases k : ∃ r, r ≼ q ∧ forces φ e r
    · obtain ⟨r, hr, x⟩ := k
      exact ⟨r, hr, .inl x⟩
    · exact ⟨q, refl q, .inr (h q hq fun r hr x => k ⟨r, hr, x⟩)⟩
  · intro d q hq h
    refine (forces_regular ψ e).bind (d.mono hq) fun r hr k => ?_
    exact k.elim (fun x => (h r hr x).elim) id

@[simp] theorem forces_iff :
    forces (.iff φ ψ) e p ↔ ∀ q, q ≼ p → (forces φ e q ↔ forces ψ e q) := by
  rw [Fm.iff, forces_and]
  exact ⟨fun h q hq => ⟨h.1 q hq, h.2 q hq⟩, fun h => ⟨fun q hq => (h q hq).1, fun q hq => (h q hq).2⟩⟩

@[simp] theorem forces_allIn (a : Nat) :
    forces (.allIn a φ) e p ↔ ∀ x q, q ≼ p → memF x (e a) q → forces φ (cons x e) q := Iff.rfl

@[simp] theorem forces_exIn (a : Nat) :
    forces (.exIn a φ) e p ↔ Dense p (fun q => ∃ x, memF x (e a) q ∧ forces φ (cons x e) q) := by
  simp [Fm.exIn]

end connectives

/-! ### Soundness -/

theorem forces_ren (φ : Fm) : ∀ (r : Nat → Nat) (e : Nat → Name P) (p : P),
    forces (φ.ren r) e p ↔ forces φ (fun n => e (r n)) p := by
  induction φ with
  | bot => intros; rfl
  | mem i j => intros; rfl
  | eq i j => intros; rfl
  | imp φ ψ ihφ ihψ => intro r e p; simp only [Fm.ren, forces_imp, ihφ, ihψ]
  | all φ ih =>
    intro r e p
    simp only [Fm.ren, forces_all, ih]
    have : ∀ a, (fun n => cons a e (Fm.lift r n)) = cons a (fun n => e (r n)) := by
      intro a; funext n; cases n <;> rfl
    simp only [this]

theorem forces_congr (φ : Fm) : ∀ {e e' : Nat → Name P} {p : P},
    (∀ n, eqF (e n) (e' n) p) → forces φ e p → forces φ e' p := by
  induction φ with
  | bot => exact fun _ h => h
  | mem i j => exact fun h k => memF_congr_right (h j) (memF_congr_left (h i) k)
  | eq i j => exact fun h k => eqF_trans _ (eqF_symm _ (h i)) (eqF_trans _ k (h j))
  | imp φ ψ ihφ ihψ =>
    intro e e' p h k q hq x
    exact ihψ (fun n => eqF_mono hq (h n)) (k q hq (ihφ (fun n => eqF_symm _ (eqF_mono hq (h n))) x))
  | all φ ih =>
    intro e e' p h k a
    exact ih (fun n => by cases n with | zero => exact eqF_refl _ _ | succ n => exact h n) (k a)

theorem forces_inst (φ : Fm) (y : Nat) (e : Nat → Name P) (p : P) :
    forces (φ.inst y) e p ↔ forces φ (cons (e y) e) p := by
  have : (fun n => e (cons y id n)) = cons (e y) e := by funext n; cases n <;> rfl
  rw [Fm.inst, forces_ren, this]

/-- What the axioms prove is forced, if the axioms are. -/
theorem soundness {T : Fm → Prop} (hT : ∀ φ, T φ → ∀ (e : Nat → Name P) p, forces φ e p) {φ : Fm}
    (h : Provable T φ) : ∀ (e : Nat → Name P) p, forces φ e p := by
  induction h with
  | ax h => exact hT _ h
  | weakening φ ψ => exact fun e p q _ x r hr _ => forces_mono hr x
  | frege φ ψ χ => exact fun e p q _ f r hr g s hs x => f s (trans hs hr) x s (refl s) (g s hs x)
  | double_negation φ =>
    intro e p q _ h
    exact (forces_regular φ e).dense ((not_not_iff_dense _).1 h)
  | instantiation φ y => exact fun e p q _ h => (forces_inst φ y e q).2 (h (e y))
  | quantified_implication φ ψ =>
    intro e p q _ h r hr x a
    exact h a r hr ((forces_ren φ Nat.succ (cons a e) r).2 x)
  | reflexivity x => exact fun e p => eqF_refl _ _
  | leibniz φ x y =>
    intro e p q _ h r hr k
    rw [forces_inst] at *
    refine forces_congr φ (fun n => ?_) k
    cases n with
    | zero => exact eqF_mono hr h
    | succ n => exact eqF_refl _ _
  | modus_ponens _ _ ih ih' => exact fun e p => ih e p p (refl p) (ih' e p)
  | generalisation _ ih => exact fun e p a => ih _ p

theorem consistent_of_forced {T : Fm → Prop} (p : P)
    (hT : ∀ φ, T φ → ∀ (e : Nat → Name P) p, forces φ e p) : Consistent T :=
  fun h => soundness hT h (fun _ => .mk Empty Empty.elim Empty.elim) p

end ContinuumHypothesis
