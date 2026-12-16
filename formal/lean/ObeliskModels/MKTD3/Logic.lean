/-!
# MKTD3 logic encodings, checked in the intended (proof-irrelevant) model

`docs/reference/models/mktd3_model.tex`, Section "Signature and classical logic", encodes the connectives
in the term language (`fun Impl`, `And`, `Or`, `Forall`, `Exists`, `ExistsP` in
`verified_theorems.ML`). In the intended model `Prop` is Lean's impredicative `Prop`; here the
encodings are proved equivalent to the intended connectives, and the two classical postulates
`ax_dneg_elim` and `ax_peirce` are proved interderivable.
-/

namespace Obelisk.MKTD3.Logic

/-- `A ∨ B := Π C : Prop. (A → C) → (B → C) → C`. -/
def OrE (A B : Prop) : Prop := ∀ C : Prop, (A → C) → (B → C) → C

theorem orE_iff (A B : Prop) : OrE A B ↔ A ∨ B :=
  ⟨fun h => h _ Or.inl Or.inr, fun h _ f g => h.elim f g⟩

/-- `∃ᴾ x : A. B := Π C : Prop. (Π x : A. B → C) → C` (`ExistsP`): a proposition even when
`A` is large (`A = Class`). -/
def ExistsP {α : Sort u} (B : α → Prop) : Prop := ∀ C : Prop, (∀ x, B x → C) → C

theorem existsP_iff {α : Sort u} (B : α → Prop) : ExistsP B ↔ ∃ x, B x :=
  ⟨fun h => h _ fun x hx => ⟨x, hx⟩, fun ⟨x, hx⟩ _ f => f x hx⟩

/-- The strong `∃` is a `Σ`-type, which carries its witness as data: this is the difference
between the library's `Exists` (in `Type 1` over `Class`) and `ExistsP` (departure M4). -/
def strongExistsWitness {α : Type u} {B : α → Prop} (p : (x : α) ×' B x) : α := p.1

def DNegElim : Prop := ∀ P : Prop, ¬¬P → P
def Peirce : Prop := ∀ P Q : Prop, ((P → Q) → P) → P

/-- The two classical postulates of `Σ₀` are interderivable (intuitionistically). -/
theorem dnegElim_iff_peirce : DNegElim ↔ Peirce := by
  constructor
  · intro dn P Q h
    exact dn P fun np => np (h fun p => absurd p np)
  · intro pe P nnp
    exact pe P False fun npf => absurd npf nnp

/-- Both hold in the intended model, where `Prop` is two-valued. -/
theorem dnegElim_holds : DNegElim := fun _ nnp => Classical.byContradiction nnp

end Obelisk.MKTD3.Logic
