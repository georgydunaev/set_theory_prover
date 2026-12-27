import ObeliskModels.MKTD1A.Sequent

/-!
# MKTD1A instance: Morse–Kelley axioms, models, soundness and Russell

The class axioms are object-level formulas (`Fm.isObj`), so the class of models of a theory is
defined by its axioms *without* reference to `Holds` (`mkMods`), and the general soundness
theorem of `Sequent.lean` applies (`mk_soundness`).

Following departure D7 of `mktd1_model.tex`, the axioms are the same in every theory
(`mkAx T = MKAx` for every `T`), instead of being stated in `𝓕` only.

Only extensionality and the comprehension scheme are included here; the remaining class axioms
of FACTBOOK §3 (`PowSetAx`, `PairSetAx`, `SizeLimAx`, …) are further object-level sentences and
enter the same way.
-/

namespace Obelisk.MKTD1A.MK

open _root_.Obelisk.MKTD1A.Seq _root_.Obelisk.MKTD1A.Seq.Fm

/-- `x_i set` ⟺ `∃u. x_i ∈ u`. -/
def setOf (i : Nat) : Fm := .ex (.mem (i + 1) 0)

/-- Extensionality, elements on the right of `∈` (FACTBOOK §7):
`∀x ∀y. (∀z. z ∈ x ↔ z ∈ y) → x = y`. -/
def extAx : Fm := .all (.all (.imp (.all (iff (.mem 0 2) (.mem 0 1))) (.eq 1 0)))

/-- Renaming for the comprehension scheme: `x` stays index 0, parameters move past `y`. -/
def comprRen : Nat → Nat
  | 0 => 0
  | n + 1 => n + 2

/-- Class comprehension `∃y ∀x. x ∈ y ↔ (x set ∧ φ)` for an object-level `φ` whose index 0 is
`x` and whose other free variables are parameters. -/
def comprAx (φ : Fm) : Fm := .ex (.all (iff (.mem 0 1) (.and (setOf 0) (rename comprRen φ))))

/-- The class axioms. Comprehension only for object-level formulas (FACTBOOK §3). -/
inductive MKAx : Fm → Prop where
  | ext : MKAx extAx
  | compr (φ : Fm) : φ.isObj = true → MKAx (comprAx φ)

/-- D7: the same axioms in every theory. -/
def mkAx : Th → Fm → Prop := fun _ => MKAx

theorem isObj_rename : ∀ (φ : Fm) (σ : Nat → Nat), (rename σ φ).isObj = φ.isObj
  | .mem _ _, _ => rfl
  | .eq _ _, _ => rfl
  | .bot, _ => rfl
  | .neg a, σ => by simp [rename, isObj, isObj_rename a]
  | .imp a b, σ => by simp [rename, isObj, isObj_rename a, isObj_rename b]
  | .and a b, σ => by simp [rename, isObj, isObj_rename a, isObj_rename b]
  | .or a b, σ => by simp [rename, isObj, isObj_rename a, isObj_rename b]
  | .all a, σ => by simp [rename, isObj, isObj_rename a]
  | .ex a, σ => by simp [rename, isObj, isObj_rename a]
  | .holds _ _ _, _ => rfl

theorem MKAx.isObj {φ : Fm} (h : MKAx φ) : φ.isObj = true := by
  cases h with
  | ext => rfl
  | compr ψ hψ => simp [comprAx, iff, setOf, Fm.isObj, isObj_rename, hψ]

/-- The trivial semantic theory, used only to evaluate object-level axioms. -/
def K₀ : Mods.{u} := fun _ _ => True

/-- Models of MK: structures in which every class axiom is true. -/
def mkMods : Mods.{u} := fun _ M => ∀ φ, MKAx φ → ∀ ρ : Nat → M.D, eval K₀ M φ ρ

theorem mk_hAx : ∀ T φ, mkAx T φ → ∀ M, mkMods.{u} T M → ∀ ρ : Nat → M.D, eval mkMods M φ ρ := by
  intro T φ h M hM ρ
  exact (eval_objectLevel K₀ mkMods M φ (MKAx.isObj h) ρ).1 (hM φ h ρ)

/-- **Soundness of MKTD1A for MK**, relative to the existence of one model of MK
(the hypothesis that `𝓕` has a model). -/
theorem mk_soundness (hF : ∃ M : Str.{u}, mkMods.{u} .fau M) {T Γ φ}
    (d : Derives mkAx T Γ φ) : Valid mkMods.{u} T Γ φ :=
  soundness mkAx mkMods mk_hAx hF d

theorem mk_consistent (hF : ∃ M : Str.{u}, mkMods.{u} .fau M) : ¬ Derives mkAx .fau [] .bot :=
  consistent mkAx mkMods mk_hAx hF

/-- **Russell** (semantic form): in every model of MK, the class
`R = {x | x ∉ x}` exists and is not a set. -/
theorem russell (M : Str.{u}) (hM : mkMods.{u} .fau M) :
    ∃ r : M.D, ¬ ∃ u : M.D, M.mem r u := by
  have h := hM _ (.compr (.neg (.mem 0 0)) rfl) (fun _ => M.pt)
  simp only [comprAx, iff, setOf, rename, comprRen, eval] at h
  obtain ⟨r, hr⟩ := h
  refine ⟨r, fun hset => ?_⟩
  have h1 := (hr r).1
  have h2 := (hr r).2
  simp only [scons] at h1 h2
  by_cases hrr : M.mem r r
  · exact (h1 hrr).2 hrr
  · exact hrr (h2 ⟨hset, hrr⟩)

end Obelisk.MKTD1A.MK
