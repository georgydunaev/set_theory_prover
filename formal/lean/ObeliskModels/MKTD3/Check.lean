import ObeliskModels.MKTD3.Typing

/-!
# A verified bidirectional checker for the MKTD3 reference calculus

The same architecture as the SML pedestal (`dependent_typechecker.ML`: `infer` / `check`,
conversion by fuel-bounded evaluation as in `dependent_eval.ML`), for the reference calculus of
`Typing.lean`, with a proof that it is **sound**: whatever it accepts is derivable
(`infer_sound`, `check_sound`).

Running out of fuel can only make the checker reject (departure M5: incompleteness, never
unsoundness), and this is now a theorem rather than an argument.
-/

namespace Obelisk.MKTD3

open Tm

variable (Defs : String → Option Tm)

/-- One leftmost-outermost reduction step, if any. -/
def step? : Tm → Option Tm
  | srt _ | classT | setT | nat | var _ | lit _ => none
  | const c => Defs c
  | succ t =>
      match t with
      | lit n => some (lit (n + 1))
      | _ => (step? t).map succ
  | pi A B =>
      match step? A with
      | some A' => some (pi A' B)
      | none => (step? B).map (pi A)
  | sigma A B =>
      match step? A with
      | some A' => some (sigma A' B)
      | none => (step? B).map (sigma A)
  | Tm.id A t u =>
      match step? A with
      | some A' => some (Tm.id A' t u)
      | none =>
        match step? t with
        | some t' => some (Tm.id A t' u)
        | none => (step? u).map (Tm.id A t)
  | lam A t =>
      match step? A with
      | some A' => some (lam A' t)
      | none => (step? t).map (lam A)
  | app t u =>
      match t with
      | lam _ b => some (inst u b)
      | _ =>
        match step? t with
        | some t' => some (app t' u)
        | none => (step? u).map (app t)
  | pair t u =>
      match step? t with
      | some t' => some (pair t' u)
      | none => (step? u).map (pair t)
  | fst p =>
      match p with
      | pair t _ => some t
      | _ => (step? p).map Tm.fst
  | snd p =>
      match p with
      | pair _ u => some u
      | _ => (step? p).map Tm.snd
  | refl t => (step? t).map Tm.refl
  | transp P e p =>
      match e with
      | refl _ => some p
      | _ =>
        match step? P with
        | some P' => some (transp P' e p)
        | none =>
          match step? e with
          | some e' => some (transp P e' p)
          | none => (step? p).map (transp P e)
  | natrec P b s n =>
      match n with
      | lit 0 => some b
      | lit (k + 1) => some (app (app s (lit k)) (natrec P b s (lit k)))
      | succ m => some (app (app s m) (natrec P b s m))
      | _ =>
        match step? P with
        | some P' => some (natrec P' b s n)
        | none =>
          match step? b with
          | some b' => some (natrec P b' s n)
          | none =>
            match step? s with
            | some s' => some (natrec P b s' n)
            | none => (step? n).map (natrec P b s)
  | letE _ t u => some (inst t u)

/-- Every step the function takes is a step of the relation. -/
theorem step?_sound (t : Tm) : ∀ t', step? Defs t = some t' → Step Defs t t' := by
  fun_induction step? Defs t <;> intro t' h <;>
    try simp_all only [Option.map_eq_some_iff, Option.some.injEq, reduceCtorEq]
  all_goals (try obtain ⟨_, _, rfl⟩ := h)
  all_goals (try subst h)
  all_goals solve_by_elim (maxDepth := 8) [rfl, Step.beta, Step.fst, Step.snd, Step.rec0, Step.recLit, Step.recSucc, Step.zeta, Step.transpRefl, Step.delta, Step.succLit, Step.succ, Step.pi₁, Step.pi₂, Step.sigma₁, Step.sigma₂, Step.id₁, Step.id₂, Step.id₃, Step.lam₁, Step.lam₂, Step.app₁, Step.app₂, Step.pair₁, Step.pair₂, Step.fstC, Step.sndC, Step.refl, Step.transp₁, Step.transp₂, Step.transp₃, Step.natrec₁, Step.natrec₂, Step.natrec₃, Step.natrec₄]

/-- Normalise with a fuel bound (`dependent_eval.ML` uses 20 000 steps). -/
def nf : Nat → Tm → Tm
  | 0, t => t
  | k + 1, t =>
      match step? Defs t with
      | some t' => nf k t'
      | none => t

theorem nf_conv : ∀ (fuel : Nat) (t : Tm), Conv Defs t (nf Defs fuel t)
  | 0, t => .refl t
  | k + 1, t => by
      simp only [nf]; split
      · exact .trans (.step (step?_sound Defs t _ ‹_›)) (nf_conv k _)
      · exact .refl t

/-- Conversion test: compare normal forms. -/
def conv? (fuel : Nat) (a b : Tm) : Bool := decide (nf Defs fuel a = nf Defs fuel b)

theorem conv?_sound {fuel : Nat} {a b : Tm} (h : conv? Defs fuel a b = true) : Conv Defs a b := by
  simp only [conv?, decide_eq_true_eq] at h
  exact .trans (nf_conv Defs fuel a) (h ▸ .symm (nf_conv Defs fuel b))

variable (Sig : String → Option Tm) (fuel : Nat)

mutual
/-- Type inference. -/
def infer (Γ : List Tm) : Tm → Option Tm
  | srt .prop => some (srt (.type 0))
  | srt (.type i) => some (srt (.type (i + 1)))
  | classT => some (srt (.type 1))
  | setT => some (srt (.type 0))
  | nat => some (srt (.type 0))
  | var i => lookup Γ i
  | const c => Sig c
  | lit _ => some nat
  | succ t => if check Γ t nat then some nat else none
  | pi A B =>
      match infer Γ A with
      | some TA =>
        match nf Defs fuel TA with
        | srt s₁ =>
          match infer (A :: Γ) B with
          | some TB =>
            match nf Defs fuel TB with
            | srt s₂ => some (srt (piSort s₁ s₂))
            | _ => none
          | none => none
        | _ => none
      | none => none
  | sigma A B =>
      match infer Γ A with
      | some TA =>
        match nf Defs fuel TA with
        | srt s₁ =>
          match infer (A :: Γ) B with
          | some TB =>
            match nf Defs fuel TB with
            | srt s₂ => some (srt (sigmaSort s₁ s₂))
            | _ => none
          | none => none
        | _ => none
      | none => none
  | Tm.id A t u =>
      match infer Γ A with
      | some TA =>
        match nf Defs fuel TA with
        | srt _ => if check Γ t A && check Γ u A then some (srt .prop) else none
        | _ => none
      | none => none
  | lam A t =>
      match infer Γ A with
      | some TA =>
        match nf Defs fuel TA with
        | srt _ =>
          match infer (A :: Γ) t with
          | some B => some (pi A B)
          | none => none
        | _ => none
      | none => none
  | app f u =>
      match infer Γ f with
      | some Tf =>
        match nf Defs fuel Tf with
        | pi A B => if check Γ u A then some (inst u B) else none
        | _ => none
      | none => none
  | pair _ _ => none
  | fst p =>
      match infer Γ p with
      | some Tp =>
        match nf Defs fuel Tp with
        | sigma A _ => some A
        | _ => none
      | none => none
  | snd p =>
      match infer Γ p with
      | some Tp =>
        match nf Defs fuel Tp with
        | sigma _ B => some (inst (Tm.fst p) B)
        | _ => none
      | none => none
  | refl t =>
      match infer Γ t with
      | some A => some (Tm.id A t t)
      | none => none
  | transp P e p =>
      match infer Γ e with
      | some Te =>
        match nf Defs fuel Te with
        | Tm.id A u v =>
          match infer (A :: Γ) P with
          | some TP =>
            match nf Defs fuel TP with
            | srt .prop => if check Γ p (inst u P) then some (inst v P) else none
            | _ => none
          | none => none
        | _ => none
      | none => none
  | natrec P b s n =>
      match infer Γ P with
      | some TP =>
        match nf Defs fuel TP with
        | pi nat (srt _) =>
          if check Γ b (app P (lit 0)) && check Γ s (natrecStepTy P) && check Γ n nat
          then some (app P n) else none
        | _ => none
      | none => none
  | letE A t u =>
      match infer Γ A with
      | some TA =>
        match nf Defs fuel TA with
        | srt _ =>
          if check Γ t A then
            match infer (A :: Γ) u with
            | some B => some (inst t B)
            | none => none
          else none
        | _ => none
      | none => none
termination_by t => (sizeOf t, 0)

/-- Type checking. -/
def check (Γ : List Tm) (t A : Tm) : Bool :=
  match t with
  | lam A' b =>
      match nf Defs fuel A with
      | pi Ad B =>
        match infer Γ A' with
        | some T =>
          match nf Defs fuel T with
          | srt _ => conv? Defs fuel A' Ad && check (A' :: Γ) b B
          | _ => false
        | none => false
      | _ => false
  | pair a b =>
      match nf Defs fuel A with
      | sigma A₁ B => check Γ a A₁ && check Γ b (inst a B)
      | _ => false
  | refl a =>
      match nf Defs fuel A with
      | Tm.id T x y => check Γ a T && conv? Defs fuel a x && conv? Defs fuel a y
      | _ => false
  | t =>
      match infer Γ t with
      | some A' => conv? Defs fuel A' A
      | none => false
termination_by (sizeOf t, 1)
end

/-! ## Soundness -/

theorem Conv.pi₁ {A A' B : Tm} (h : Conv Defs A A') : Conv Defs (pi A B) (pi A' B) := by
  induction h with
  | refl => exact .refl _
  | step s => exact .step (.pi₁ s)
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

theorem Conv.id₂ {A t t' u : Tm} (h : Conv Defs t t') : Conv Defs (Tm.id A t u) (Tm.id A t' u) := by
  induction h with
  | refl => exact .refl _
  | step s => exact .step (.id₂ s)
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

theorem Conv.id₃ {A t u u' : Tm} (h : Conv Defs u u') : Conv Defs (Tm.id A t u) (Tm.id A t u') := by
  induction h with
  | refl => exact .refl _
  | step s => exact .step (.id₃ s)
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

/-- Retype along normalisation. -/
theorem typed_of_nf {Γ t T U} (h : Typed Sig Defs Γ t T) (e : nf Defs fuel T = U) :
    Typed Sig Defs Γ t U :=
  .conv h (e ▸ nf_conv Defs fuel T)

/-- Retype against `A` when `nf A = U`. -/
theorem typed_of_unnf {Γ t A U} (h : Typed Sig Defs Γ t U) (e : nf Defs fuel A = U) :
    Typed Sig Defs Γ t A :=
  .conv h (.symm (e ▸ nf_conv Defs fuel A))

mutual
theorem infer_sound (Γ : List Tm) (t A : Tm) (h : infer Defs Sig fuel Γ t = some A) :
    Typed Sig Defs Γ t A := by
  match t with
  | srt .prop => simp [infer] at h; subst h; exact .prop
  | srt (.type i) => simp [infer] at h; subst h; exact .type
  | classT => simp [infer] at h; subst h; exact .classT
  | setT => simp [infer] at h; subst h; exact .setT
  | nat => simp [infer] at h; subst h; exact .nat
  | var i => simp only [infer] at h; exact .var h
  | const c => simp only [infer] at h; exact .const h
  | lit n => simp [infer] at h; subst h; exact .lit
  | succ t =>
      simp only [infer] at h; split at h
      · cases h; exact .succ (check_sound Γ t _ ‹_›)
      · cases h
  | pi A' B =>
      simp only [infer] at h
      split at h <;> try contradiction
      rename_i TA hA; split at h <;> try contradiction
      rename_i s₁ hs₁; split at h <;> try contradiction
      rename_i TB hB; split at h <;> try contradiction
      rename_i s₂ hs₂; cases h
      exact .pi (typed_of_nf Defs Sig fuel (infer_sound Γ A' TA hA) hs₁)
        (typed_of_nf Defs Sig fuel (infer_sound (A' :: Γ) B TB hB) hs₂)
  | sigma A' B =>
      simp only [infer] at h
      split at h <;> try contradiction
      rename_i TA hA; split at h <;> try contradiction
      rename_i s₁ hs₁; split at h <;> try contradiction
      rename_i TB hB; split at h <;> try contradiction
      rename_i s₂ hs₂; cases h
      exact .sigma (typed_of_nf Defs Sig fuel (infer_sound Γ A' TA hA) hs₁)
        (typed_of_nf Defs Sig fuel (infer_sound (A' :: Γ) B TB hB) hs₂)
  | Tm.id A' t u =>
      simp only [infer] at h
      split at h <;> try contradiction
      rename_i TA hA; split at h <;> try contradiction
      rename_i s hs; split at h <;> try contradiction
      rename_i hc; cases h
      simp only [Bool.and_eq_true] at hc
      exact .id (typed_of_nf Defs Sig fuel (infer_sound Γ A' TA hA) hs)
        (check_sound Γ t A' hc.1) (check_sound Γ u A' hc.2)
  | lam A' b =>
      simp only [infer] at h
      split at h <;> try contradiction
      rename_i TA hA; split at h <;> try contradiction
      rename_i s hs; split at h <;> try contradiction
      rename_i B hB; cases h
      exact .lam (typed_of_nf Defs Sig fuel (infer_sound Γ A' TA hA) hs) (infer_sound (A' :: Γ) b B hB)
  | app f u =>
      simp only [infer] at h
      split at h <;> try contradiction
      rename_i Tf hf; split at h <;> try contradiction
      rename_i Ad B hpi; split at h <;> try contradiction
      rename_i hc; cases h
      exact .app (typed_of_nf Defs Sig fuel (infer_sound Γ f Tf hf) hpi) (check_sound Γ u Ad hc)
  | pair _ _ => simp [infer] at h
  | fst p =>
      simp only [infer] at h
      split at h <;> try contradiction
      rename_i Tp hp; split at h <;> try contradiction
      rename_i A₁ B hs; cases h
      exact .fst (typed_of_nf Defs Sig fuel (infer_sound Γ p Tp hp) hs)
  | snd p =>
      simp only [infer] at h
      split at h <;> try contradiction
      rename_i Tp hp; split at h <;> try contradiction
      rename_i A₁ B hs; cases h
      exact .snd (typed_of_nf Defs Sig fuel (infer_sound Γ p Tp hp) hs)
  | refl t =>
      simp only [infer] at h
      split at h <;> try contradiction
      rename_i A' hA; cases h
      exact .refl (infer_sound Γ t A' hA)
  | transp P e p =>
      simp only [infer] at h
      split at h <;> try contradiction
      rename_i Te he; split at h <;> try contradiction
      rename_i A₁ u v hid; split at h <;> try contradiction
      rename_i TP hP; split at h <;> try contradiction
      rename_i hprop; split at h <;> try contradiction
      rename_i hc; cases h
      exact .transp (typed_of_nf Defs Sig fuel (infer_sound Γ e Te he) hid)
        (typed_of_nf Defs Sig fuel (infer_sound (A₁ :: Γ) P TP hP) hprop) (check_sound Γ p _ hc)
  | natrec P b s n =>
      simp only [infer] at h
      split at h <;> try contradiction
      rename_i TP hP; split at h <;> try contradiction
      rename_i k hk; split at h <;> try contradiction
      rename_i hc; cases h
      simp only [Bool.and_eq_true] at hc
      exact .natrec (typed_of_nf Defs Sig fuel (infer_sound Γ P TP hP) hk)
        (check_sound Γ b _ hc.1.1) (check_sound Γ s _ hc.1.2) (check_sound Γ n _ hc.2)
  | letE A' t u =>
      simp only [infer] at h
      split at h <;> try contradiction
      rename_i TA hA; split at h <;> try contradiction
      rename_i s hs; split at h <;> try contradiction
      rename_i hc; split at h <;> try contradiction
      rename_i B hB; cases h
      exact .letE (typed_of_nf Defs Sig fuel (infer_sound Γ A' TA hA) hs) (check_sound Γ t A' hc)
        (infer_sound (A' :: Γ) u B hB)
termination_by (sizeOf t, 0)

theorem check_sound (Γ : List Tm) (t A : Tm) (h : check Defs Sig fuel Γ t A = true) :
    Typed Sig Defs Γ t A := by
  match t with
  | lam A' b =>
      simp only [check] at h
      split at h <;> try contradiction
      rename_i Ad B hpi; split at h <;> try contradiction
      rename_i T hT; split at h <;> try contradiction
      rename_i s hs
      simp only [Bool.and_eq_true] at h
      have hl : Typed Sig Defs Γ (lam A' b) (pi A' B) :=
        .lam (typed_of_nf Defs Sig fuel (infer_sound Γ A' T hT) hs) (check_sound (A' :: Γ) b B h.2)
      exact typed_of_unnf Defs Sig fuel (.conv hl (Conv.pi₁ Defs (conv?_sound Defs h.1))) hpi
  | pair a b =>
      simp only [check] at h
      split at h <;> try contradiction
      rename_i A₁ B hs
      simp only [Bool.and_eq_true] at h
      exact typed_of_unnf Defs Sig fuel (.pair (check_sound Γ a A₁ h.1) (check_sound Γ b _ h.2)) hs
  | refl a =>
      simp only [check] at h
      split at h <;> try contradiction
      rename_i T x y hid
      simp only [Bool.and_eq_true] at h
      have hr : Typed Sig Defs Γ (refl a) (Tm.id T a a) := .refl (check_sound Γ a T h.1.1)
      exact typed_of_unnf Defs Sig fuel
        (.conv hr (.trans (Conv.id₂ Defs (conv?_sound Defs h.1.2)) (Conv.id₃ Defs (conv?_sound Defs h.2)))) hid
  | srt _ | classT | setT | nat | var _ | const _ | lit _ | succ _ | pi _ _ | sigma _ _
  | Tm.id _ _ _ | app _ _ | fst _ | snd _ | transp _ _ _ | natrec _ _ _ _ | letE _ _ _ =>
      simp only [check] at h
      split at h
      · exact .conv (infer_sound Γ _ _ ‹_›) (conv?_sound Defs h)
      · cases h
termination_by (sizeOf t, 1)
end

end Obelisk.MKTD3
