import ObeliskModels.MKTD1.Syntax

/-!
# MKTD1 calculus: sequents, reflection, semantics, soundness

Lean counterpart of `docs/models/mktd1_model.tex`, Sections "Intended semantics" and
"The calculus", written in the *ideal* form proposed there:

* D1: hypotheses and conclusion of a sequent are formulas of the same metalevel;
  quotation belongs to `Holds`, not to the sequent;
* D6: contexts are lists read up to membership: one structural rule `weak` covers
  `Weak`, `Weakening`, `InCtx`, exchange and contraction; no rule depends on positions;
* D7: the axioms are a parameter `Ax : Th → Fm → Prop`, one set per theory.

Object terms are variables (de Bruijn indices); class comprehension is the axiom scheme
`compr` of `ObeliskModels.MKTD1.MK`. Quantifiers range over classes.

`Holds(T, Γ ⊢ φ)` is interpreted as *validity* of the statement in every model of `T`.
With that reading both reflection rules are sound by plain structural induction
(`soundness`), and the only extra hypothesis is that `𝓕` has a model (`Credo`).
The semantics of `Holds` is well founded because the axioms of each theory are
object-level (`eval_objectLevel`): this is the semantic role of the stratification of
FACTBOOK §3.
-/

universe u

namespace Obelisk.MKTD1.Seq

/-- Formulas: object level plus the reflection node `holds`. -/
inductive Fm where
  | mem : Nat → Nat → Fm
  | eq : Nat → Nat → Fm
  | bot : Fm
  | neg : Fm → Fm
  | imp : Fm → Fm → Fm
  | and : Fm → Fm → Fm
  | or : Fm → Fm → Fm
  /-- `∀ x. φ` over classes; binds index 0 -/
  | all : Fm → Fm
  | ex : Fm → Fm
  /-- `Holds(T, Γ ⊢ φ)`: a quoted statement. Its variables are those of the quoted statement,
  so it is closed in the surrounding formula. -/
  | holds : Th → List Fm → Fm → Fm

namespace Fm

def iff (a b : Fm) : Fm := and (imp a b) (imp b a)

/-- `Fm₀`: no `holds` anywhere. -/
def isObj : Fm → Bool
  | mem _ _ => true
  | eq _ _ => true
  | bot => true
  | neg a => a.isObj
  | imp a b => a.isObj && b.isObj
  | and a b => a.isObj && b.isObj
  | or a b => a.isObj && b.isObj
  | all a => a.isObj
  | ex a => a.isObj
  | holds _ _ _ => false

/-- Lift a renaming under one binder. -/
def up (σ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => σ n + 1

/-- Renaming of free variables. A quoted statement is closed, so it is left unchanged. -/
def rename (σ : Nat → Nat) : Fm → Fm
  | mem i j => mem (σ i) (σ j)
  | eq i j => eq (σ i) (σ j)
  | bot => bot
  | neg a => neg (rename σ a)
  | imp a b => imp (rename σ a) (rename σ b)
  | and a b => and (rename σ a) (rename σ b)
  | or a b => or (rename σ a) (rename σ b)
  | all a => all (rename (up σ) a)
  | ex a => ex (rename (up σ) a)
  | holds T Γ φ => holds T Γ φ

/-- Extend an assignment (or a renaming) at index 0. -/
def scons {α : Sort _} (d : α) (ρ : Nat → α) : Nat → α
  | 0 => d
  | n + 1 => ρ n

/-- `φ[t/0]`, for a variable `t`. -/
def inst (t : Nat) (φ : Fm) : Fm := rename (scons t id) φ

/-- Weakening by one binder (all free variables move up by one). -/
def shift (φ : Fm) : Fm := rename Nat.succ φ

end Fm

open Fm

/-- A structure: a non-empty domain of classes with membership. -/
structure Str where
  D : Type u
  pt : D
  mem : D → D → Prop

/-- A semantic theory: the class of models of each theory. -/
abbrev Mods := Th → Str.{u} → Prop

mutual
/-- Tarski semantics. `holds` is validity in every model of the theory. -/
def eval (K : Mods.{u}) (M : Str.{u}) : Fm → (Nat → M.D) → Prop
  | .mem i j, ρ => M.mem (ρ i) (ρ j)
  | .eq i j, ρ => ρ i = ρ j
  | .bot, _ => False
  | .neg a, ρ => ¬ eval K M a ρ
  | .imp a b, ρ => eval K M a ρ → eval K M b ρ
  | .and a b, ρ => eval K M a ρ ∧ eval K M b ρ
  | .or a b, ρ => eval K M a ρ ∨ eval K M b ρ
  | .all a, ρ => ∀ d : M.D, eval K M a (scons d ρ)
  | .ex a, ρ => ∃ d : M.D, eval K M a (scons d ρ)
  | .holds T Γ φ, _ =>
      ∀ (M' : Str.{u}), K T M' → ∀ ρ' : Nat → M'.D, evalList K M' Γ ρ' → eval K M' φ ρ'
/-- All formulas of a context are true. -/
def evalList (K : Mods.{u}) (M : Str.{u}) : List Fm → (Nat → M.D) → Prop
  | [], _ => True
  | ψ :: Γ, ρ => eval K M ψ ρ ∧ evalList K M Γ ρ
end

/-- Semantic validity of the statement `(T, Γ ⊢ φ)`. -/
def Valid (K : Mods.{u}) (T : Th) (Γ : List Fm) (φ : Fm) : Prop :=
  ∀ (M : Str.{u}), K T M → ∀ ρ : Nat → M.D, evalList K M Γ ρ → eval K M φ ρ

theorem eval_holds (K : Mods.{u}) (M : Str.{u}) (T : Th) (Γ : List Fm) (φ : Fm) (ρ) :
    eval K M (.holds T Γ φ) ρ ↔ Valid K T Γ φ := by
  simp [eval, Valid]

theorem evalList_iff (K : Mods.{u}) (M : Str.{u}) (ρ : Nat → M.D) :
    ∀ Γ : List Fm, evalList K M Γ ρ ↔ ∀ ψ ∈ Γ, eval K M ψ ρ
  | [] => by simp [evalList]
  | ψ :: Γ => by simp [evalList, evalList_iff K M ρ Γ]

theorem scons_comp_up {α : Sort _} (d : α) (ρ : Nat → α) (σ : Nat → Nat) :
    scons d ρ ∘ up σ = scons d (ρ ∘ σ) := by
  funext n; cases n <;> rfl

/-- The renaming lemma: semantic substitution. -/
theorem eval_rename (K : Mods.{u}) (M : Str.{u}) :
    ∀ (φ : Fm) (σ : Nat → Nat) (ρ : Nat → M.D),
      eval K M (rename σ φ) ρ ↔ eval K M φ (ρ ∘ σ)
  | .mem i j, σ, ρ => by simp [rename, eval]
  | .eq i j, σ, ρ => by simp [rename, eval]
  | .bot, σ, ρ => by simp [rename, eval]
  | .neg a, σ, ρ => by simp [rename, eval, eval_rename K M a σ ρ]
  | .imp a b, σ, ρ => by simp [rename, eval, eval_rename K M a σ ρ, eval_rename K M b σ ρ]
  | .and a b, σ, ρ => by simp [rename, eval, eval_rename K M a σ ρ, eval_rename K M b σ ρ]
  | .or a b, σ, ρ => by simp [rename, eval, eval_rename K M a σ ρ, eval_rename K M b σ ρ]
  | .all a, σ, ρ => by
      simp only [rename, eval]
      exact forall_congr' fun d => by rw [eval_rename K M a (up σ), scons_comp_up]
  | .ex a, σ, ρ => by
      simp only [rename, eval]
      exact exists_congr fun d => by rw [eval_rename K M a (up σ), scons_comp_up]
  | .holds T Γ φ, σ, ρ => by simp [rename, eval]

theorem eval_inst (K : Mods.{u}) (M : Str.{u}) (t : Nat) (φ : Fm) (ρ : Nat → M.D) :
    eval K M (inst t φ) ρ ↔ eval K M φ (scons (ρ t) ρ) := by
  unfold inst; rw [eval_rename]
  have : ρ ∘ scons t id = scons (ρ t) ρ := by funext n; cases n <;> rfl
  rw [this]

theorem eval_shift (K : Mods.{u}) (M : Str.{u}) (d : M.D) (φ : Fm) (ρ : Nat → M.D) :
    eval K M (shift φ) (scons d ρ) ↔ eval K M φ ρ := by
  unfold shift; rw [eval_rename]; rfl

/-- Object-level formulas do not depend on the semantic theory `K`. This is what makes it
legitimate to define the models of a theory by its (object-level) axioms. -/
theorem eval_objectLevel (K K' : Mods.{u}) (M : Str.{u}) :
    ∀ (φ : Fm), φ.isObj = true → ∀ ρ : Nat → M.D, (eval K M φ ρ ↔ eval K' M φ ρ)
  | .mem _ _, _, _ => by simp [eval]
  | .eq _ _, _, _ => by simp [eval]
  | .bot, _, _ => by simp [eval]
  | .neg a, h, ρ => by
      simp only [isObj] at h; simp only [eval]; rw [eval_objectLevel K K' M a h ρ]
  | .imp a b, h, ρ => by
      simp only [isObj, Bool.and_eq_true] at h; simp only [eval]
      rw [eval_objectLevel K K' M a h.1 ρ, eval_objectLevel K K' M b h.2 ρ]
  | .and a b, h, ρ => by
      simp only [isObj, Bool.and_eq_true] at h; simp only [eval]
      rw [eval_objectLevel K K' M a h.1 ρ, eval_objectLevel K K' M b h.2 ρ]
  | .or a b, h, ρ => by
      simp only [isObj, Bool.and_eq_true] at h; simp only [eval]
      rw [eval_objectLevel K K' M a h.1 ρ, eval_objectLevel K K' M b h.2 ρ]
  | .all a, h, ρ => by
      simp only [isObj] at h; simp only [eval]
      exact forall_congr' fun d => eval_objectLevel K K' M a h _
  | .ex a, h, ρ => by
      simp only [isObj] at h; simp only [eval]
      exact exists_congr fun d => eval_objectLevel K K' M a h _
  | .holds _ _ _, h, _ => by simp [isObj] at h

/-- The calculus. `Ax T` is the set of axioms of theory `T` (D7: one set per theory).
`Derives Ax T Γ φ` is the statement `(T, Γ ⊢ φ)`. -/
inductive Derives (Ax : Th → Fm → Prop) : Th → List Fm → Fm → Prop where
  | ident {T Γ φ} : φ ∈ Γ → Derives Ax T Γ φ
  | ax {T Γ φ} : Ax T φ → Derives Ax T Γ φ
  | cut {T Γ a b} : Derives Ax T Γ a → Derives Ax T (a :: Γ) b → Derives Ax T Γ b
  /-- one structural rule: `Weak`, `Weakening`, `InCtx`, exchange, contraction -/
  | weak {T Γ Δ φ} : (∀ ψ ∈ Γ, ψ ∈ Δ) → Derives Ax T Γ φ → Derives Ax T Δ φ
  | botL {T Γ φ} : Fm.bot ∈ Γ → Derives Ax T Γ φ
  | negR {T Γ a} : Derives Ax T (a :: Γ) .bot → Derives Ax T Γ (.neg a)
  | negL {T Γ a φ} : .neg a ∈ Γ → Derives Ax T Γ a → Derives Ax T Γ φ
  | impR {T Γ a b} : Derives Ax T (a :: Γ) b → Derives Ax T Γ (.imp a b)
  | impL {T Γ a b c} : .imp a b ∈ Γ → Derives Ax T Γ a → Derives Ax T (b :: Γ) c →
      Derives Ax T Γ c
  | andR {T Γ a b} : Derives Ax T Γ a → Derives Ax T Γ b → Derives Ax T Γ (.and a b)
  | andL {T Γ a b c} : .and a b ∈ Γ → Derives Ax T (a :: b :: Γ) c → Derives Ax T Γ c
  | or1R {T Γ a b} : Derives Ax T Γ a → Derives Ax T Γ (.or a b)
  | or2R {T Γ a b} : Derives Ax T Γ b → Derives Ax T Γ (.or a b)
  | orL {T Γ a b c} : .or a b ∈ Γ → Derives Ax T (a :: Γ) c → Derives Ax T (b :: Γ) c →
      Derives Ax T Γ c
  /-- `A12`, excluded middle -/
  | em {T Γ a} : Derives Ax T Γ (.or a (.neg a))
  | eqRefl {T Γ i} : Derives Ax T Γ (.eq i i)
  | eqSubst {T Γ i j φ} : .eq i j ∈ Γ → Derives Ax T Γ (inst i φ) → Derives Ax T Γ (inst j φ)
  /-- `ForaR`: the eigenvariable is index 0 after shifting the context -/
  | allR {T Γ φ} : Derives Ax T (Γ.map shift) φ → Derives Ax T Γ (.all φ)
  | allL {T Γ φ c} (t : Nat) : .all φ ∈ Γ → Derives Ax T (inst t φ :: Γ) c → Derives Ax T Γ c
  | exR {T Γ φ} (t : Nat) : Derives Ax T Γ (inst t φ) → Derives Ax T Γ (.ex φ)
  | exL {T Γ φ c} : .ex φ ∈ Γ → Derives Ax T (φ :: Γ.map shift) (shift c) → Derives Ax T Γ c
  /-- `Omnis`: from `(W, Γ ⊢ φ)` infer `(𝓕, [] ⊢ Holds(W, Γ ⊢ φ))` -/
  | omnis {W Γ φ} : Derives Ax W Γ φ → Derives Ax .fau [] (.holds W Γ φ)
  /-- `Credo`: from `(𝓕, [] ⊢ Holds(S))` infer `S` -/
  | credo {T Γ φ} : Derives Ax .fau [] (.holds T Γ φ) → Derives Ax T Γ φ

/-- **Soundness** of the MKTD1 calculus, including both reflection rules.
Hypotheses: every axiom of `T` is true in every model of `T`, and `𝓕` has a model. -/
theorem soundness (Ax : Th → Fm → Prop) (K : Mods.{u})
    (hAx : ∀ T φ, Ax T φ → ∀ M, K T M → ∀ ρ : Nat → M.D, eval K M φ ρ)
    (hF : ∃ M, K .fau M) :
    ∀ {T Γ φ}, Derives Ax T Γ φ → Valid K T Γ φ := by
  intro T Γ φ d
  induction d with
  | ident h =>
      intro M _ ρ hΓ; exact (evalList_iff K M ρ _).1 hΓ _ h
  | ax h => intro M hM ρ _; exact hAx _ _ h M hM ρ
  | cut _ _ ih1 ih2 =>
      intro M hM ρ hΓ; exact ih2 M hM ρ ⟨ih1 M hM ρ hΓ, hΓ⟩
  | weak hsub _ ih =>
      intro M hM ρ hΔ
      exact ih M hM ρ ((evalList_iff K M ρ _).2 fun ψ hψ => (evalList_iff K M ρ _).1 hΔ ψ (hsub ψ hψ))
  | botL h =>
      intro M _ ρ hΓ; exact absurd ((evalList_iff K M ρ _).1 hΓ _ h) (by simp [eval])
  | negR _ ih =>
      intro M hM ρ hΓ; simp only [eval]; intro ha; exact ih M hM ρ ⟨ha, hΓ⟩
  | negL h _ ih =>
      intro M hM ρ hΓ
      have hn := (evalList_iff K M ρ _).1 hΓ _ h
      simp only [eval] at hn
      exact absurd (ih M hM ρ hΓ) hn
  | impR _ ih =>
      intro M hM ρ hΓ; simp only [eval]; intro ha; exact ih M hM ρ ⟨ha, hΓ⟩
  | impL h _ _ ih1 ih2 =>
      intro M hM ρ hΓ
      have hi := (evalList_iff K M ρ _).1 hΓ _ h
      simp only [eval] at hi
      exact ih2 M hM ρ ⟨hi (ih1 M hM ρ hΓ), hΓ⟩
  | andR _ _ ih1 ih2 =>
      intro M hM ρ hΓ; exact ⟨ih1 M hM ρ hΓ, ih2 M hM ρ hΓ⟩
  | andL h _ ih =>
      intro M hM ρ hΓ
      have hab := (evalList_iff K M ρ _).1 hΓ _ h
      simp only [eval] at hab
      exact ih M hM ρ ⟨hab.1, hab.2, hΓ⟩
  | or1R _ ih => intro M hM ρ hΓ; exact Or.inl (ih M hM ρ hΓ)
  | or2R _ ih => intro M hM ρ hΓ; exact Or.inr (ih M hM ρ hΓ)
  | orL h _ _ ih1 ih2 =>
      intro M hM ρ hΓ
      have hab := (evalList_iff K M ρ _).1 hΓ _ h
      simp only [eval] at hab
      cases hab with
      | inl ha => exact ih1 M hM ρ ⟨ha, hΓ⟩
      | inr hb => exact ih2 M hM ρ ⟨hb, hΓ⟩
  | em => intro M _ ρ _; simp only [eval]; exact Classical.em _
  | eqRefl => intro M _ ρ _; simp [eval]
  | eqSubst h _ ih =>
      intro M hM ρ hΓ
      have he := (evalList_iff K M ρ _).1 hΓ _ h
      simp only [eval] at he
      have := ih M hM ρ hΓ
      rw [eval_inst] at this ⊢; rw [← he]; exact this
  | allR _ ih =>
      intro M hM ρ hΓ; simp only [eval]; intro d
      apply ih M hM (scons d ρ)
      rw [evalList_iff] at hΓ ⊢
      intro ψ hψ
      obtain ⟨χ, hχ, rfl⟩ := List.mem_map.1 hψ
      rw [eval_shift]; exact hΓ χ hχ
  | allL t h _ ih =>
      intro M hM ρ hΓ
      have ha := (evalList_iff K M ρ _).1 hΓ _ h
      simp only [eval] at ha
      exact ih M hM ρ ⟨(eval_inst K M t _ ρ).2 (ha (ρ t)), hΓ⟩
  | exR t _ ih =>
      intro M hM ρ hΓ; simp only [eval]
      exact ⟨ρ t, (eval_inst K M t _ ρ).1 (ih M hM ρ hΓ)⟩
  | @exL T' Γ' φ' c' h _ ih =>
      intro M hM ρ hΓ
      have he := (evalList_iff K M ρ _).1 hΓ _ h
      simp only [eval] at he
      obtain ⟨d, hd⟩ := he
      have : evalList K M (φ' :: List.map shift Γ') (scons d ρ) := by
        refine ⟨hd, ?_⟩
        rw [evalList_iff] at hΓ ⊢
        intro ψ hψ
        obtain ⟨χ, hχ, rfl⟩ := List.mem_map.1 hψ
        rw [eval_shift]; exact hΓ χ hχ
      exact (eval_shift K M d _ ρ).1 (ih M hM (scons d ρ) this)
  | omnis _ ih =>
      intro M _ ρ _; exact (eval_holds K M _ _ _ ρ).2 ih
  | credo _ ih =>
      obtain ⟨M, hM⟩ := hF
      exact (eval_holds K M _ _ _ (fun _ => M.pt)).1 (ih M hM (fun _ => M.pt) trivial)

/-- Corollary: if `𝓕` has a model, `(𝓕, [] ⊢ ⊥)` is not derivable. -/
theorem consistent (Ax : Th → Fm → Prop) (K : Mods.{u})
    (hAx : ∀ T φ, Ax T φ → ∀ M, K T M → ∀ ρ : Nat → M.D, eval K M φ ρ)
    (hF : ∃ M, K .fau M) : ¬ Derives Ax .fau [] .bot := by
  intro d
  obtain ⟨M, hM⟩ := hF
  exact soundness Ax K hAx ⟨M, hM⟩ d M hM (fun _ => M.pt) trivial

/-! ## Small derivations -/

example (Ax : Th → Fm → Prop) (T : Th) (a : Fm) : Derives Ax T [] (.imp a a) :=
  .impR (.ident (by simp))

/-- `∀x φ ⊢ ∃x φ` (classes form a non-empty domain). -/
example (Ax : Th → Fm → Prop) (T : Th) (φ : Fm) : Derives Ax T [.all φ] (.ex φ) :=
  .allL (φ := φ) 0 (by simp) (.exR (φ := φ) 0 (.ident (by simp)))

/-- `Omnis` then `Credo` gives back the statement. -/
example (Ax : Th → Fm → Prop) (W : Th) (Γ : List Fm) (φ : Fm) (d : Derives Ax W Γ φ) :
    Derives Ax W Γ φ :=
  .credo (.omnis d)

end Obelisk.MKTD1.Seq
