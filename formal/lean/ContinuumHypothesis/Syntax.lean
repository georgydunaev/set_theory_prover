/- formal/lean/ContinuumHypothesis/Syntax.lean
The language {∈, =}, the Hilbert system and the axioms of ZFC of docs/reference/rules/zfct_axioms.tex, and the
formula CH of program/obt/zfct.obt. Variables are de Bruijn indices: `all φ` binds the variable 0 of φ. -/

namespace ContinuumHypothesis

inductive Fm : Type
  | bot : Fm
  | mem : Nat → Nat → Fm
  | eq : Nat → Nat → Fm
  | imp : Fm → Fm → Fm
  | all : Fm → Fm

/-- `cons a e` is the sequence a, e 0, e 1, ... -/
def cons {α : Type _} (a : α) (e : Nat → α) : Nat → α
  | 0 => a
  | n + 1 => e n

@[simp] theorem cons_zero {α : Type _} (a : α) (e : Nat → α) : cons a e 0 = a := rfl
@[simp] theorem cons_succ {α : Type _} (a : α) (e : Nat → α) (n : Nat) : cons a e (n + 1) = e n := rfl

namespace Fm

/-- a renaming of the free variables under a binder -/
def lift (r : Nat → Nat) : Nat → Nat := cons 0 (fun n => r n + 1)

def ren : Fm → (Nat → Nat) → Fm
  | bot, _ => bot
  | mem i j, r => mem (r i) (r j)
  | eq i j, r => eq (r i) (r j)
  | imp φ ψ, r => imp (ren φ r) (ren ψ r)
  | all φ, r => all (ren φ (lift r))

/-- φ with the variable y for the variable 0 -/
def inst (φ : Fm) (y : Nat) : Fm := φ.ren (cons y id)

/-! The connectives that are abbreviations. -/

def neg (φ : Fm) : Fm := imp φ bot
def and (φ ψ : Fm) : Fm := neg (imp φ (neg ψ))
def or (φ ψ : Fm) : Fm := imp (neg φ) ψ
def iff (φ ψ : Fm) : Fm := and (imp φ ψ) (imp ψ φ)
def ex (φ : Fm) : Fm := neg (all (neg φ))
/-- ∀x∈a. φ and ∃x∈a. φ; the variable a is counted outside the quantifier -/
def allIn (a : Nat) (φ : Fm) : Fm := all (imp (mem 0 (a + 1)) φ)
def exIn (a : Nat) (φ : Fm) : Fm := ex (and (mem 0 (a + 1)) φ)

/-! The abbreviations of *Axioms of ZFCT*. -/

def sub (a b : Nat) : Fm := allIn a (mem 0 (b + 1))
def empty (e : Nat) : Fm := all (neg (mem 0 (e + 1)))
def isPair (p x y : Nat) : Fm := all (iff (mem 0 (p + 1)) (or (eq 0 (x + 1)) (eq 0 (y + 1))))
/-- in the body s is 1 and t is 0 -/
def isOPair (p x y : Nat) : Fm :=
  ex (ex (and (isPair 1 (x + 2) (x + 2)) (and (isPair 0 (x + 2) (y + 2)) (isPair (p + 2) 1 0))))
def opairIn (x y g : Nat) : Fm := exIn g (isOPair 0 (x + 1) (y + 1))
def isSucc (s x : Nat) : Fm := all (iff (mem 0 (s + 1)) (or (mem 0 (x + 1)) (eq 0 (x + 1))))
def inductive_ (w : Nat) : Fm := and (exIn w (empty 0)) (allIn w (exIn (w + 1) (isSucc 0 1)))
def isOmega (w : Nat) : Fm := and (inductive_ w) (all (imp (inductive_ 0) (sub (w + 1) 0)))
/-- ∃g. (∀x∈a ∃y∈b. ⟨x,y⟩∈g) ∧ ∀x y z. (⟨x,y⟩∈g ∧ ⟨x,z⟩∈g → y = z) ∧ ∀x y z. (⟨x,z⟩∈g ∧ ⟨y,z⟩∈g → x = y) -/
def injects (a b : Nat) : Fm :=
  ex (and (allIn (a + 1) (exIn (b + 2) (opairIn 1 0 2)))
    (and (all (all (all (imp (and (opairIn 2 1 3) (opairIn 2 0 3)) (eq 1 0)))))
         (all (all (all (imp (and (opairIn 2 0 3) (opairIn 1 0 3)) (eq 2 1)))))))
def isPower (p x : Nat) : Fm := all (iff (mem 0 (p + 1)) (sub 0 (x + 1)))

/-- The continuum hypothesis: ∀w p. (w = ω ∧ p = 𝒫(w) → ∀s. (s ⊆ p → s injects into w ∨ p injects into s)) -/
def CH : Fm :=
  all (all (imp (and (isOmega 1) (isPower 0 1)) (all (imp (sub 0 1) (or (injects 0 2) (injects 1 0))))))

end Fm

open Fm

/-- The axioms of ZFC. In the schemas the variables of φ from the third (separation) or fourth (replacement) on are
parameters; they are free, and the rule of generalisation closes the formula. -/
inductive ZFC : Fm → Prop
  | extensionality : ZFC (all (all (imp (all (iff (mem 0 2) (mem 0 1))) (eq 1 0))))
  | foundation : ZFC (all (imp (ex (mem 0 1)) (exIn 0 (neg (ex (and (mem 0 1) (mem 0 2)))))))
  | pairing : ZFC (all (all (ex (and (mem 2 0) (mem 1 0)))))
  | union : ZFC (all (ex (allIn 1 (allIn 0 (mem 0 2)))))
  | power_set : ZFC (all (ex (all (imp (sub 0 2) (mem 0 1)))))
  | infinity : ZFC (ex (inductive_ 0))
  /-- ∀a ∃b ∀x. (x ∈ b ↔ x ∈ a ∧ φ(x, a, parameters)) -/
  | separation (φ : Fm) :
      ZFC (all (ex (all (iff (mem 0 1) (and (mem 0 2) (φ.ren (cons 0 (fun n => n + 2))))))))
  /-- ∀a. (∀x∈a ∃y ∀z. (φ(x, z) ↔ z = y)) → ∃b ∀x∈a ∃y∈b. φ(x, y); in φ: y is 0, x is 1, a is 2 -/
  | replacement (φ : Fm) :
      ZFC (all (imp (allIn 0 (ex (all (iff (φ.ren (cons 0 (fun n => n + 2))) (eq 0 1)))))
        (ex (allIn 1 (exIn 1 (φ.ren (cons 0 (cons 1 (fun n => n + 3)))))))))
  /-- a set of nonempty disjoint sets has a choice set -/
  | choice : ZFC (all (imp
      (and (allIn 0 (ex (mem 0 1)))
           (allIn 0 (allIn 1 (imp (neg (eq 1 0)) (neg (ex (and (mem 0 2) (mem 0 1))))))))
      (ex (allIn 1 (ex (all (iff (and (mem 0 2) (mem 0 3)) (eq 0 1))))))))

/-- The formulas provable from the axioms T in classical first-order logic with equality. -/
inductive Provable (T : Fm → Prop) : Fm → Prop
  | ax {φ} : T φ → Provable T φ
  | weakening (φ ψ) : Provable T (imp φ (imp ψ φ))
  | frege (φ ψ χ) : Provable T (imp (imp φ (imp ψ χ)) (imp (imp φ ψ) (imp φ χ)))
  | double_negation (φ) : Provable T (imp (neg (neg φ)) φ)
  | instantiation (φ : Fm) (y : Nat) : Provable T (imp (all φ) (φ.inst y))
  | quantified_implication (φ ψ : Fm) :
      Provable T (imp (all (imp (φ.ren Nat.succ) ψ)) (imp φ (all ψ)))
  | reflexivity (x) : Provable T (eq x x)
  | leibniz (φ : Fm) (x y : Nat) : Provable T (imp (eq x y) (imp (φ.inst x) (φ.inst y)))
  | modus_ponens {φ ψ} : Provable T (imp φ ψ) → Provable T φ → Provable T ψ
  | generalisation {φ} : Provable T φ → Provable T (all φ)

def Consistent (T : Fm → Prop) : Prop := ¬ Provable T bot

/-- T with the sentence σ as one more axiom -/
def plus (T : Fm → Prop) (σ : Fm) : Fm → Prop := fun φ => T φ ∨ φ = σ

end ContinuumHypothesis
