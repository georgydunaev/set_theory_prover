/- formal/lean/ContinuumHypothesis/Reading.lean
A check of the formulas, which are written with de Bruijn indices: what they say in an arbitrary structure (D, E), in the
notation of Lean. The proof of consistency does not use this file. -/
import ContinuumHypothesis.Main

namespace ContinuumHypothesis

/-- truth in the structure (D, E), in the sense of Tarski -/
def Sat {D : Type u} (E : D → D → Prop) : Fm → (Nat → D) → Prop
  | .bot, _ => False
  | .mem i j, e => E (e i) (e j)
  | .eq i j, e => e i = e j
  | .imp φ ψ, e => Sat E φ e → Sat E ψ e
  | .all φ, e => ∀ a, Sat E φ (cons a e)

section
variable {D : Type u} (E : D → D → Prop) (e : Nat → D)

@[simp] theorem sat_mem (i j : Nat) : Sat E (.mem i j) e ↔ E (e i) (e j) := Iff.rfl
@[simp] theorem sat_eq (i j : Nat) : Sat E (.eq i j) e ↔ e i = e j := Iff.rfl
@[simp] theorem sat_imp (φ ψ : Fm) : Sat E (.imp φ ψ) e ↔ (Sat E φ e → Sat E ψ e) := Iff.rfl
@[simp] theorem sat_all (φ : Fm) : Sat E (.all φ) e ↔ ∀ a, Sat E φ (cons a e) := Iff.rfl
@[simp] theorem sat_neg (φ : Fm) : Sat E (.neg φ) e ↔ ¬ Sat E φ e := Iff.rfl
@[simp] theorem sat_and (φ ψ : Fm) : Sat E (.and φ ψ) e ↔ Sat E φ e ∧ Sat E ψ e := by simp [Fm.and]
@[simp] theorem sat_or (φ ψ : Fm) : Sat E (.or φ ψ) e ↔ Sat E φ e ∨ Sat E ψ e := by
  simp only [Fm.or, sat_imp, sat_neg]; exact Classical.or_iff_not_imp_left.symm
@[simp] theorem sat_iff (φ ψ : Fm) : Sat E (.iff φ ψ) e ↔ (Sat E φ e ↔ Sat E ψ e) := by
  simp only [Fm.iff, sat_and, sat_imp]; exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
@[simp] theorem sat_ex (φ : Fm) : Sat E (.ex φ) e ↔ ∃ a, Sat E φ (cons a e) := by simp [Fm.ex]

theorem sat_ren (φ : Fm) : ∀ (r : Nat → Nat) (e : Nat → D), Sat E (φ.ren r) e ↔ Sat E φ (fun n => e (r n)) := by
  induction φ with
  | bot => intros; rfl
  | mem i j => intros; rfl
  | eq i j => intros; rfl
  | imp φ ψ ihφ ihψ => intro r e; simp only [Fm.ren, sat_imp, ihφ, ihψ]
  | all φ ih =>
    intro r e
    have : ∀ a, (fun n => cons a e (Fm.lift r n)) = cons a (fun n => e (r n)) := by
      intro a; funext n; cases n <;> rfl
    simp only [Fm.ren, sat_all, ih, this]

/-! The abbreviations, with the sign ∈ for E. -/

local infix:50 " ∈' " => E

def IsPairD (p x y : D) : Prop := ∀ z, z ∈' p ↔ z = x ∨ z = y
def IsOPairD (p x y : D) : Prop := ∃ s t, IsPairD E s x x ∧ IsPairD E t x y ∧ IsPairD E p s t
def OPairInD (x y g : D) : Prop := ∃ p, p ∈' g ∧ IsOPairD E p x y
def InductiveD (w : D) : Prop :=
  (∃ e, e ∈' w ∧ ∀ z, ¬ z ∈' e) ∧ ∀ x, x ∈' w → ∃ s, s ∈' w ∧ ∀ z, z ∈' s ↔ z ∈' x ∨ z = x
def IsOmegaD (w : D) : Prop := InductiveD E w ∧ ∀ v, InductiveD E v → ∀ x, x ∈' w → x ∈' v
def InjectsD (a b : D) : Prop := ∃ g, (∀ x, x ∈' a → ∃ y, y ∈' b ∧ OPairInD E x y g) ∧
  (∀ x y z, OPairInD E x y g ∧ OPairInD E x z g → y = z) ∧ (∀ x y z, OPairInD E x z g ∧ OPairInD E y z g → x = y)

theorem sat_opairIn (x y g : Nat) : Sat E (.opairIn x y g) e ↔ OPairInD E (e x) (e y) (e g) := by
  simp [Fm.opairIn, Fm.exIn, Fm.isOPair, Fm.isPair, OPairInD, IsOPairD, IsPairD]

theorem sat_inductive (w : Nat) : Sat E (.inductive_ w) e ↔ InductiveD E (e w) := by
  simp [Fm.inductive_, Fm.exIn, Fm.allIn, Fm.empty, Fm.isSucc, InductiveD]

theorem sat_isOmega (w : Nat) : Sat E (.isOmega w) e ↔ IsOmegaD E (e w) := by
  simp [Fm.isOmega, Fm.sub, Fm.allIn, sat_inductive, IsOmegaD]

theorem sat_injects (a b : Nat) : Sat E (.injects a b) e ↔ InjectsD E (e a) (e b) := by
  simp [Fm.injects, Fm.allIn, Fm.exIn, sat_opairIn, InjectsD]

/-- CH says: if w is ω and p is its power set, every subset s of p injects into w, or p injects into s. -/
theorem sat_CH : Sat E .CH e ↔ ∀ w p, (IsOmegaD E w ∧ ∀ y, y ∈' p ↔ ∀ z, z ∈' y → z ∈' w) →
    ∀ s, (∀ y, y ∈' s → y ∈' p) → InjectsD E s w ∨ InjectsD E p s := by
  simp [Fm.CH, Fm.isPower, Fm.sub, Fm.allIn, sat_isOmega, sat_injects]

/-! The axioms. -/

/-- a structure satisfies ZFC exactly if it satisfies these nine conditions -/
structure ModelZFC : Prop where
  extensionality : ∀ a b, (∀ x, x ∈' a ↔ x ∈' b) → a = b
  foundation : ∀ a, (∃ u, u ∈' a) → ∃ u, u ∈' a ∧ ¬ ∃ x, x ∈' u ∧ x ∈' a
  pairing : ∀ x y, ∃ p, x ∈' p ∧ y ∈' p
  union : ∀ a, ∃ w, ∀ y, y ∈' a → ∀ x, x ∈' y → x ∈' w
  power_set : ∀ a, ∃ p, ∀ x, (∀ z, z ∈' x → z ∈' a) → x ∈' p
  infinity : ∃ w, InductiveD E w
  separation : ∀ (φ : Fm) (e : Nat → D) a, ∃ b, ∀ x, x ∈' b ↔ x ∈' a ∧ Sat E φ (cons x (cons a e))
  replacement : ∀ (φ : Fm) (e : Nat → D) a,
    (∀ x, x ∈' a → ∃ y, ∀ z, Sat E φ (cons z (cons x (cons a e))) ↔ z = y) →
    ∃ b, ∀ x, x ∈' a → ∃ y, y ∈' b ∧ Sat E φ (cons y (cons x (cons a e)))
  choice : ∀ a, ((∀ x, x ∈' a → ∃ z, z ∈' x) ∧
      (∀ x, x ∈' a → ∀ y, y ∈' a → ¬ x = y → ¬ ∃ z, z ∈' x ∧ z ∈' y)) →
    ∃ c, ∀ x, x ∈' a → ∃ z, ∀ t, t ∈' x ∧ t ∈' c ↔ t = z

theorem env_sep (x b a : D) (e : Nat → D) :
    (fun n => cons x (cons b (cons a e)) (cons 0 (fun n => n + 2) n)) = cons x (cons a e) := by
  funext n; cases n <;> rfl

theorem env_rep (y x b a : D) (e : Nat → D) :
    (fun n => cons y (cons x (cons b (cons a e))) (cons 0 (cons 1 fun n => n + 3) n)) = cons y (cons x (cons a e)) := by
  funext n; rcases n with _ | _ | n <;> rfl

theorem sat_ZFC : (∀ φ, ZFC φ → ∀ e, Sat E φ e) ↔ (Nonempty D → ModelZFC E) := by
  constructor
  · intro h ⟨d⟩
    let e : Nat → D := fun _ => d
    constructor
    · simpa using h _ .extensionality e
    · have := h _ .foundation e
      simp only [Fm.exIn, sat_all, sat_imp, sat_ex, sat_and, sat_neg, sat_mem, cons_zero, cons_succ] at this
      exact this
    · simpa using h _ .pairing e
    · simpa [Fm.allIn] using h _ .union e
    · simpa [Fm.sub, Fm.allIn] using h _ .power_set e
    · simpa [sat_inductive] using h _ .infinity e
    · intro φ e
      simpa [sat_ren, env_sep] using h _ (.separation φ) e
    · intro φ e
      simpa [Fm.allIn, Fm.exIn, sat_ren, env_sep, env_rep] using h _ (.replacement φ) e
    · have := h _ .choice e
      simp only [Fm.allIn, sat_all, sat_imp, sat_ex, sat_and, sat_neg, sat_iff, sat_mem, sat_eq, cons_zero, cons_succ] at this
      exact this
  · intro h φ hφ e
    have m := h ⟨e 0⟩
    cases hφ with
    | extensionality => simpa using m.extensionality
    | foundation =>
      simp only [Fm.exIn, sat_all, sat_imp, sat_ex, sat_and, sat_neg, sat_mem, cons_zero, cons_succ]
      exact m.foundation
    | pairing => simpa using m.pairing
    | union => simpa [Fm.allIn] using m.union
    | power_set => simpa [Fm.sub, Fm.allIn] using m.power_set
    | infinity => simpa [sat_inductive] using m.infinity
    | separation φ => simpa [sat_ren, env_sep] using m.separation φ e
    | replacement φ => simpa [Fm.allIn, Fm.exIn, sat_ren, env_sep, env_rep] using m.replacement φ e
    | choice =>
      simp only [Fm.allIn, sat_all, sat_imp, sat_ex, sat_and, sat_neg, sat_iff, sat_mem, sat_eq, cons_zero, cons_succ]
      exact m.choice

end

/-- info: 'ContinuumHypothesis.consistent_ZFC_CH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms consistent_ZFC_CH

/-- info: 'ContinuumHypothesis.ZFC_not_proves_not_CH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZFC_not_proves_not_CH

end ContinuumHypothesis
