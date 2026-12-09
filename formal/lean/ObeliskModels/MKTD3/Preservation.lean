import ObeliskModels.MKTD2.Typing

namespace Obelisk.MKTD2

/-- A constant may be assigned a converted type at any depth of a derivation. -/
theorem const_generation {t : Tm} (ht : Typed Sig Defs Γ t A) (hc : t = .const c) :
    ∃ B, Sig c = some B ∧ Conv Defs B A := by
  induction ht <;> cases hc
  case const h => exact ⟨_, h, .refl _⟩
  case conv _ ih =>
    obtain ⟨B, hs, hb⟩ := ih rfl
    exact ⟨B, hs, .trans hb (by assumption)⟩

/-- Exact obligation on the definitions table for preservation of every root
δ-step in Γ. It suffices to check a body at its declared type. The forward
direction handles arbitrarily many conversions on the constant's type. -/
theorem delta_preservation_iff (Sig Defs : String → Option Tm) (Γ : List Tm) :
    (∀ c A t, Sig c = some A → Defs c = some t → Typed Sig Defs Γ t A) ↔
    (∀ c A t, Typed Sig Defs Γ (.const c) A → Defs c = some t → Typed Sig Defs Γ t A) := by
  constructor
  · intro bodies c A t typed body
    obtain ⟨B, declared, conversion⟩ := const_generation typed rfl
    exact .conv (bodies c B t declared body) conversion
  · intro preserve c A t declared body
    exact preserve c A t (.const declared) body

/-- Elimination contexts whose result type stays fixed when the hole changes.
Application uses a fixed argument, so its substituted result type stays fixed
even for dependent functions. -/
inductive ElimContext where
  | hole
  | app (inner : ElimContext) (arg : Tm)
  | fst (inner : ElimContext)
  | succ (inner : ElimContext)

def ElimContext.fill (C : ElimContext) (t : Tm) : Tm :=
  match C with
  | .hole => t
  | .app inner arg => .app (inner.fill t) arg
  | .fst inner => .fst (inner.fill t)
  | .succ inner => .succ (inner.fill t)

private theorem app_replace (h : Typed Sig Defs Γ t A) (eq : t = .app f u)
    (keep : ∀ B, Typed Sig Defs Γ f B → Typed Sig Defs Γ g B) :
    Typed Sig Defs Γ (.app g u) A := by
  induction h <;> cases eq
  case app => exact .app (keep _ (by assumption)) (by assumption)
  case conv _ ih => exact .conv (ih rfl keep) (by assumption)

private theorem fst_replace (h : Typed Sig Defs Γ t A) (eq : t = .fst p)
    (keep : ∀ B, Typed Sig Defs Γ p B → Typed Sig Defs Γ q B) :
    Typed Sig Defs Γ (.fst q) A := by
  induction h <;> cases eq
  case fst => exact .fst (keep _ (by assumption))
  case conv _ ih => exact .conv (ih rfl keep) (by assumption)

private theorem succ_replace (h : Typed Sig Defs Γ t A) (eq : t = .succ p)
    (keep : ∀ B, Typed Sig Defs Γ p B → Typed Sig Defs Γ q B) :
    Typed Sig Defs Γ (.succ q) A := by
  induction h <;> cases eq
  case succ => exact .succ (keep _ (by assumption))
  case conv _ ih => exact .conv (ih rfl keep) (by assumption)

theorem ElimContext.preserves (C : ElimContext)
    (keep : ∀ B, Typed Sig Defs Γ p B → Typed Sig Defs Γ q B) :
    ∀ A, Typed Sig Defs Γ (C.fill p) A → Typed Sig Defs Γ (C.fill q) A := by
  induction C with
  | hole => exact keep
  | app C arg ih => exact fun _ h => app_replace h rfl ih
  | fst C ih => exact fun _ h => fst_replace h rfl ih
  | succ C ih => exact fun _ h => succ_replace h rfl ih

end Obelisk.MKTD2
