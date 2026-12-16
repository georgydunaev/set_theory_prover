import ObeliskModels.MKTD3.Syntax

/-!
# MKTD3 reduction, conversion and typing in the reference calculus (declarative rules)

Lean counterpart of `docs/reference/models/mktd3_model.tex`, Section "The reference calculus".

* `Sig c = some A`: the postulate `c : A` of the global signature `Σ₀`
  (`globalTheoremContext` in `verified_theorems.ML`).
* `Defs c = some t`: the definition `c := t`; it unfolds by the δ-rule of `Step`
  and nowhere else (departure M1: no hard-wired unfolding in conversion).
* The context is a list of types, innermost first; `var i` has type `Γ[i]` lifted `i+1` times.
-/

namespace Obelisk.MKTD3

open Tm

/-- One step of reduction: β, projections, ι for `natrec`, ζ for `let`, transport along
`refl`, δ for defined constants, numeral normalisation, and the compatible closure. -/
inductive Step (Defs : String → Option Tm) : Tm → Tm → Prop where
  | beta {A t u} : Step Defs (app (lam A t) u) (inst u t)
  | fst {t u} : Step Defs (fst (pair t u)) t
  | snd {t u} : Step Defs (snd (pair t u)) u
  | rec0 {P b s} : Step Defs (natrec P b s (lit 0)) b
  | recLit {P b s n} : Step Defs (natrec P b s (lit (n + 1))) (app (app s (lit n)) (natrec P b s (lit n)))
  | recSucc {P b s n} : Step Defs (natrec P b s (succ n)) (app (app s n) (natrec P b s n))
  | zeta {A t u} : Step Defs (letE A t u) (inst t u)
  | transpRefl {P t p} : Step Defs (transp P (refl t) p) p
  | delta {c t} : Defs c = some t → Step Defs (const c) t
  | succLit {n} : Step Defs (succ (lit n)) (lit (n + 1))
  -- compatible closure
  | succ {t t'} : Step Defs t t' → Step Defs (succ t) (succ t')
  | pi₁ {A A' B} : Step Defs A A' → Step Defs (pi A B) (pi A' B)
  | pi₂ {A B B'} : Step Defs B B' → Step Defs (pi A B) (pi A B')
  | sigma₁ {A A' B} : Step Defs A A' → Step Defs (sigma A B) (sigma A' B)
  | sigma₂ {A B B'} : Step Defs B B' → Step Defs (sigma A B) (sigma A B')
  | id₁ {A A' t u} : Step Defs A A' → Step Defs (id A t u) (id A' t u)
  | id₂ {A t t' u} : Step Defs t t' → Step Defs (id A t u) (id A t' u)
  | id₃ {A t u u'} : Step Defs u u' → Step Defs (id A t u) (id A t u')
  | lam₁ {A A' t} : Step Defs A A' → Step Defs (lam A t) (lam A' t)
  | lam₂ {A t t'} : Step Defs t t' → Step Defs (lam A t) (lam A t')
  | app₁ {t t' u} : Step Defs t t' → Step Defs (app t u) (app t' u)
  | app₂ {t u u'} : Step Defs u u' → Step Defs (app t u) (app t u')
  | pair₁ {t t' u} : Step Defs t t' → Step Defs (pair t u) (pair t' u)
  | pair₂ {t u u'} : Step Defs u u' → Step Defs (pair t u) (pair t u')
  | fstC {t t'} : Step Defs t t' → Step Defs (Tm.fst t) (Tm.fst t')
  | sndC {t t'} : Step Defs t t' → Step Defs (Tm.snd t) (Tm.snd t')
  | refl {t t'} : Step Defs t t' → Step Defs (Tm.refl t) (Tm.refl t')
  | transp₁ {P P' e p} : Step Defs P P' → Step Defs (transp P e p) (transp P' e p)
  | transp₂ {P e e' p} : Step Defs e e' → Step Defs (transp P e p) (transp P e' p)
  | transp₃ {P e p p'} : Step Defs p p' → Step Defs (transp P e p) (transp P e p')
  | natrec₁ {P P' b s n} : Step Defs P P' → Step Defs (natrec P b s n) (natrec P' b s n)
  | natrec₂ {P b b' s n} : Step Defs b b' → Step Defs (natrec P b s n) (natrec P b' s n)
  | natrec₃ {P b s s' n} : Step Defs s s' → Step Defs (natrec P b s n) (natrec P b s' n)
  | natrec₄ {P b s n n'} : Step Defs n n' → Step Defs (natrec P b s n) (natrec P b s n')
  | letE₁ {A A' t u} : Step Defs A A' → Step Defs (letE A t u) (letE A' t u)
  | letE₂ {A t t' u} : Step Defs t t' → Step Defs (letE A t u) (letE A t' u)
  | letE₃ {A t u u'} : Step Defs u u' → Step Defs (letE A t u) (letE A t u')

/-- Conversion: the equivalence closure of `Step`. -/
inductive Conv (Defs : String → Option Tm) : Tm → Tm → Prop where
  | refl (t) : Conv Defs t t
  | step {t u} : Step Defs t u → Conv Defs t u
  | symm {t u} : Conv Defs t u → Conv Defs u t
  | trans {t u v} : Conv Defs t u → Conv Defs u v → Conv Defs t v

/-- The type of `var i` in `Γ`. -/
def lookup (Γ : List Tm) (i : Nat) : Option Tm :=
  (Γ[i]?).map (rename (· + (i + 1)))

/-- `Π n : Nat. P n → P (succ n)`, the type of the step of `natrec P`. -/
def natrecStepTy (P : Tm) : Tm :=
  pi nat (arrow (app (lift P) (var 0)) (app (lift P) (succ (var 0))))

/-- The typing judgement `Γ ⊢ t : A` over a signature of postulates and a definitions
environment. -/
inductive Typed (Sig Defs : String → Option Tm) : List Tm → Tm → Tm → Prop where
  | prop {Γ} : Typed Sig Defs Γ (srt .prop) (srt (.type 0))
  | type {Γ i} : Typed Sig Defs Γ (srt (.type i)) (srt (.type (i + 1)))
  | classT {Γ} : Typed Sig Defs Γ classT (srt (.type 1))
  | setT {Γ} : Typed Sig Defs Γ setT (srt (.type 0))
  | nat {Γ} : Typed Sig Defs Γ nat (srt (.type 0))
  | var {Γ i A} : lookup Γ i = some A → Typed Sig Defs Γ (var i) A
  | const {Γ c A} : Sig c = some A → Typed Sig Defs Γ (const c) A
  | lit {Γ n} : Typed Sig Defs Γ (lit n) nat
  | succ {Γ t} : Typed Sig Defs Γ t nat → Typed Sig Defs Γ (succ t) nat
  | pi {Γ A B s₁ s₂} : Typed Sig Defs Γ A (srt s₁) → Typed Sig Defs (A :: Γ) B (srt s₂) →
      Typed Sig Defs Γ (pi A B) (srt (piSort s₁ s₂))
  | sigma {Γ A B s₁ s₂} : Typed Sig Defs Γ A (srt s₁) → Typed Sig Defs (A :: Γ) B (srt s₂) →
      Typed Sig Defs Γ (sigma A B) (srt (sigmaSort s₁ s₂))
  | id {Γ A t u s} : Typed Sig Defs Γ A (srt s) → Typed Sig Defs Γ t A → Typed Sig Defs Γ u A →
      Typed Sig Defs Γ (id A t u) (srt .prop)
  | lam {Γ A t B s} : Typed Sig Defs Γ A (srt s) → Typed Sig Defs (A :: Γ) t B →
      Typed Sig Defs Γ (lam A t) (pi A B)
  | app {Γ f u A B} : Typed Sig Defs Γ f (pi A B) → Typed Sig Defs Γ u A →
      Typed Sig Defs Γ (app f u) (inst u B)
  | pair {Γ t u A B} : Typed Sig Defs Γ t A → Typed Sig Defs Γ u (inst t B) →
      Typed Sig Defs Γ (pair t u) (sigma A B)
  | fst {Γ p A B} : Typed Sig Defs Γ p (sigma A B) → Typed Sig Defs Γ (Tm.fst p) A
  | snd {Γ p A B} : Typed Sig Defs Γ p (sigma A B) → Typed Sig Defs Γ (Tm.snd p) (inst (Tm.fst p) B)
  | refl {Γ t A} : Typed Sig Defs Γ t A → Typed Sig Defs Γ (Tm.refl t) (id A t t)
  /-- transport (departure M2): from `e : Id_A(u, v)` and `p : P[u]` infer `P[v]` -/
  | transp {Γ P e p A u v} : Typed Sig Defs Γ e (id A u v) → Typed Sig Defs (A :: Γ) P (srt .prop) →
      Typed Sig Defs Γ p (inst u P) → Typed Sig Defs Γ (transp P e p) (inst v P)
  | natrec {Γ P b s n k} : Typed Sig Defs Γ P (pi nat (srt k)) →
      Typed Sig Defs Γ b (app P (lit 0)) → Typed Sig Defs Γ s (natrecStepTy P) →
      Typed Sig Defs Γ n nat → Typed Sig Defs Γ (natrec P b s n) (app P n)
  | letE {Γ A t u B s} : Typed Sig Defs Γ A (srt s) → Typed Sig Defs Γ t A →
      Typed Sig Defs (A :: Γ) u B → Typed Sig Defs Γ (letE A t u) (inst t B)
  | conv {Γ t A B} : Typed Sig Defs Γ t A → Conv Defs A B → Typed Sig Defs Γ t B

/-! Basic facts about the sort rules. -/

/-- `Π` into `Prop` is a proposition, whatever the domain (impredicativity). -/
theorem piSort_prop (s : Srt) : piSort s .prop = .prop := by cases s <;> rfl

/-- A strong sum is a proposition only when both components are propositions. -/
theorem sigmaSort_eq_prop {s₁ s₂ : Srt} : sigmaSort s₁ s₂ = .prop ↔ s₁ = .prop ∧ s₂ = .prop := by
  cases s₁ <;> cases s₂ <;> simp [sigmaSort]

/-- In particular `Σ x : Class. B` (with `Class : Type 1`) is never a proposition: this is why
the library's strong `∃` over `Class` lives in `Type 1` (departure M4). -/
theorem sigma_over_class_not_prop (s₂ : Srt) : sigmaSort (.type 1) s₂ ≠ .prop := by
  simp [sigmaSort_eq_prop]

end Obelisk.MKTD3
