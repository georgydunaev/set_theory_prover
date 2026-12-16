/-!
# Syntax of the MKTD3 reference calculus

Lean counterpart of `docs/reference/models/mktd3_model.tex`, Section "Syntax", with the following representation choices:

* de Bruijn indices: capture (the bug fixed in `9e2b715`) cannot be expressed;
* variables `var i` and constants `const c` are different constructors: a local binder can never
  shadow a constant (the bug fixed in `0ac84fd`);
* equality has an eliminator `transp` (departure M2): transport along `Id` into a proposition;
* refinement types `{x : A | P}` are left out (departure M3: formation without rules);
* defined constants unfold through an explicit definitions environment (departure M1),
  see `Typing.lean`.
-/

namespace Obelisk.MKTD3

/-- Sorts: `Prop` and the predicative hierarchy `Type i`. -/
inductive Srt where
  | prop
  | type (i : Nat)
  deriving DecidableEq, Repr

/-- The level of a sort (`sortLevel` in `dependent_typechecker.ML`, with `Prop` at 0). -/
def Srt.level : Srt → Nat
  | .prop => 0
  | .type i => i

/-- PTS rules for `Π`: `Prop` is impredicative. -/
def piSort : Srt → Srt → Srt
  | _, .prop => .prop
  | .prop, .type j => .type j
  | .type i, .type j => .type (max i j)

/-- Sort of `Σ`: a strong sum is a proposition only when both parts are
(Coquand's paradox; `dependent_typechecker.ML.dev.md`). -/
def sigmaSort : Srt → Srt → Srt
  | .prop, .prop => .prop
  | s₁, s₂ => .type (max s₁.level s₂.level)

/-- Raw terms. In `pi A B`, `sigma A B`, `lam A t` and `letE A t u` the last argument binds
index 0; in `transp P e p` the motive `P` binds index 0. -/
inductive Tm where
  | srt : Srt → Tm
  | classT : Tm
  | setT : Tm
  | nat : Tm
  | var : Nat → Tm
  | const : String → Tm
  | lit : Nat → Tm
  | succ : Tm → Tm
  | pi : Tm → Tm → Tm
  | sigma : Tm → Tm → Tm
  | id : Tm → Tm → Tm → Tm
  | lam : Tm → Tm → Tm
  | app : Tm → Tm → Tm
  | pair : Tm → Tm → Tm
  | fst : Tm → Tm
  | snd : Tm → Tm
  | refl : Tm → Tm
  | transp : Tm → Tm → Tm → Tm
  | natrec : Tm → Tm → Tm → Tm → Tm
  | letE : Tm → Tm → Tm → Tm
  deriving DecidableEq, Repr, Inhabited

namespace Tm

def up (ξ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => ξ n + 1

def rename (ξ : Nat → Nat) : Tm → Tm
  | srt s => srt s
  | classT => classT
  | setT => setT
  | nat => nat
  | var i => var (ξ i)
  | const c => const c
  | lit n => lit n
  | succ t => succ (rename ξ t)
  | pi A B => pi (rename ξ A) (rename (up ξ) B)
  | sigma A B => sigma (rename ξ A) (rename (up ξ) B)
  | id A t u => id (rename ξ A) (rename ξ t) (rename ξ u)
  | lam A t => lam (rename ξ A) (rename (up ξ) t)
  | app t u => app (rename ξ t) (rename ξ u)
  | pair t u => pair (rename ξ t) (rename ξ u)
  | fst t => fst (rename ξ t)
  | snd t => snd (rename ξ t)
  | refl t => refl (rename ξ t)
  | transp P e p => transp (rename (up ξ) P) (rename ξ e) (rename ξ p)
  | natrec P b s n => natrec (rename ξ P) (rename ξ b) (rename ξ s) (rename ξ n)
  | letE A t u => letE (rename ξ A) (rename ξ t) (rename (up ξ) u)

/-- Weakening by one binder. -/
def lift (t : Tm) : Tm := rename Nat.succ t

def upS (σ : Nat → Tm) : Nat → Tm
  | 0 => var 0
  | n + 1 => lift (σ n)

/-- Parallel, capture-avoiding substitution. -/
def subst (σ : Nat → Tm) : Tm → Tm
  | srt s => srt s
  | classT => classT
  | setT => setT
  | nat => nat
  | var i => σ i
  | const c => const c
  | lit n => lit n
  | succ t => succ (subst σ t)
  | pi A B => pi (subst σ A) (subst (upS σ) B)
  | sigma A B => sigma (subst σ A) (subst (upS σ) B)
  | id A t u => id (subst σ A) (subst σ t) (subst σ u)
  | lam A t => lam (subst σ A) (subst (upS σ) t)
  | app t u => app (subst σ t) (subst σ u)
  | pair t u => pair (subst σ t) (subst σ u)
  | fst t => fst (subst σ t)
  | snd t => snd (subst σ t)
  | refl t => refl (subst σ t)
  | transp P e p => transp (subst (upS σ) P) (subst σ e) (subst σ p)
  | natrec P b s n => natrec (subst σ P) (subst σ b) (subst σ s) (subst σ n)
  | letE A t u => letE (subst σ A) (subst σ t) (subst (upS σ) u)

/-- `t[u/0]`. -/
def inst (u t : Tm) : Tm :=
  subst (fun | 0 => u | n + 1 => var n) t

/-- `A → B := Π _ : A. B`. -/
def arrow (A B : Tm) : Tm := pi A (lift B)

end Tm

end Obelisk.MKTD3
