import ObeliskModels.MKTD1A.Syntax

namespace Obelisk.MKTD1A.Expr

/-- Syntax-code guard used for the variable/quotation fragment of MKTD1A
quantifier instances. Literal contexts apply the guard to each formula code. -/
def allowedInstance : Expr (.expr s) → Bool
  | .var _ => true
  | .quote e => e.objectLevel
  | _ => false

/-- Interpretation of a variable or literal code under a syntax assignment. -/
def instanceValue (ρ : Nat → Expr s) : Expr (.expr s) → Option (Expr s)
  | .var n => some (ρ n)
  | .quote e => some e
  | _ => none

/-- Under restriction R, the guard succeeds exactly when this interpretation
returns an object-level tree. Applies to class-term and formula-code slots. -/
theorem allowedInstance_iff (ρ : Nat → Expr s) (hρ : ∀ n, (ρ n).objectLevel = true)
    (u : Expr (.expr s)) :
    allowedInstance u = true ↔ ∃ e, instanceValue ρ u = some e ∧ e.objectLevel = true := by
  cases u <;> simp [allowedInstance, instanceValue, hρ]

/-- Every formula in a literal context denotes object-level code under R. -/
theorem literalContext_admissible (ρ : Nat → Expr Frm) (hρ : ∀ n, (ρ n).objectLevel = true)
    (codes : List (Expr (.expr Frm))) (h : codes.all allowedInstance = true) :
    ∃ values, codes.mapM (instanceValue ρ) = some values ∧
      ∀ e ∈ values, e.objectLevel = true := by
  induction codes with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons u us ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨hu, hus⟩ := h
    obtain ⟨e, he, ho⟩ := (allowedInstance_iff ρ hρ u).mp hu
    obtain ⟨es, hes, hos⟩ := ih hus
    exact ⟨e :: es, by simp [List.mapM_cons, he, hes], by simpa [ho] using hos⟩

end Obelisk.MKTD1A.Expr
