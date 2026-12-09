import ObeliskModels.MKTD2.Check

/-!
# MKTD2 checker: executable examples

Run at build time with `#guard`. The first two are the regression tests of the soundness
fixes recorded in `mktd2_model.tex` (Section "Fixed on 2026-11-24").
-/

namespace Obelisk.MKTD2.Examples

open Tm

/-- Empty signature and definitions. -/
def noSig : String → Option Tm := fun _ => none

def chk (Sig Defs : String → Option Tm) (t A : Tm) : Bool := check Defs Sig 10000 [] t A

/-- `∀ x y : Class. x = y`, de Bruijn: `Π Class. Π Class. Id_Class(1, 0)`. -/
def allEq : Tm := pi classT (pi classT (Tm.id classT (var 1) (var 0)))

/-- `λ x. λ x. refl x`: in named syntax the inner `x` captured the outer `y` (`9e2b715`).
With de Bruijn indices the inner `refl` is `refl (var 0)` and cannot check against `Id(1, 0)`. -/
def captureTerm : Tm := lam classT (lam classT (refl (var 0)))

#guard chk noSig noSig captureTerm allEq = false

/- The correct reflexivity proof `∀ x : Class. x = x` is accepted. -/
#guard chk noSig noSig (lam classT (refl (var 0))) (pi classT (Tm.id classT (var 0) (var 0))) = true

/-- A local binder never shadows a constant (`0ac84fd`): with `V : Class` postulated,
`λ V : Nat. V` has type `Nat → Nat`, and `V` inside refers to the bound variable. -/
def sigV : String → Option Tm := fun | "V" => some classT | _ => none

#guard chk sigV noSig (app (lam nat (var 0)) (lit 0)) nat = true
#guard chk sigV noSig (app (lam nat (const "V")) (lit 0)) nat = false

/-- δ-unfolding through the definitions environment only (M1): `two := succ 1`. -/
def defsTwo : String → Option Tm := fun | "two" => some (succ (lit 1)) | _ => none
def sigTwo : String → Option Tm := fun | "two" => some nat | _ => none

#guard chk sigTwo defsTwo (refl (const "two")) (Tm.id nat (const "two") (lit 2)) = true
#guard chk sigTwo noSig (refl (const "two")) (Tm.id nat (const "two") (lit 2)) = false

/-- Transport (M2) proves symmetry of equality as a theorem, not a postulate:
`λ a b : Class. λ e : a = b. transp (x. x = a) e (refl a) : Π a b. a = b → b = a`. -/
def symTy : Tm :=
  pi classT (pi classT (pi (Tm.id classT (var 1) (var 0)) (Tm.id classT (var 1) (var 2))))
def symTm : Tm :=
  lam classT (lam classT (lam (Tm.id classT (var 1) (var 0))
    (transp (Tm.id classT (var 0) (var 3)) (var 0) (refl (var 2)))))

#guard chk noSig noSig symTm symTy = true

/-- Consequently, by `check_sound`, symmetry is derivable in the declarative system.
`check` is defined by well-founded recursion, which the kernel does not unfold, so the run of
the checker is evaluated by `native_decide`: this theorem additionally trusts the compiler
(axiom `Lean.ofReduceBool`). The soundness theorems themselves do not. -/
theorem sym_derivable : Typed noSig noSig [] symTm symTy :=
  check_sound noSig noSig 10000 [] symTm symTy (by native_decide)

end Obelisk.MKTD2.Examples
