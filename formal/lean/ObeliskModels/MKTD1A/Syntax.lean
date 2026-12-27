/-!
# MKTD1A syntax: sorts, metalevels and the sort-indexed expression family

Lean counterpart of `docs/reference/models/mktd1_model.tex`, Section "Syntax".

The SML implementation (`program/mktd1/pedestal/typetheory.ML`, `program/mktd1/pedestal/01_core_ast.ML`)
encodes this family as `'a expression` with `EAnti of 'a expression expression`. Its type
parameter changes inside its own definition, so a function over every metalevel needs
polymorphic recursion, which SML lacks; the code unrolls a fixed number of levels and writes one
function per level. Here the family is one inductive type indexed by the sort, and each function
below is written once for all metalevels.

Only a representative part of the signature is included (enough to show every *kind* of
constructor: binders, quotation, antiquotation, the conditional, reflection, hygiene
predicates). Binders use de Bruijn indices: `compr φ` binds index 0 of `φ`.
-/

namespace Obelisk.MKTD1A

/-- Base sorts: domains of values (`mktd1_model.tex`, Definition "Sorts"). `Expr s` is the sort
`s.Expression` of expressions denoting values of `s`. -/
inductive Base where
  | cls | bool | ty | ctx | stmt | theory | var
  deriving DecidableEq, Repr

/-- Sorts: the closure of the base sorts under `s ↦ s.Expression`. -/
inductive Srt where
  | base : Base → Srt
  | expr : Srt → Srt
  deriving DecidableEq, Repr

/-- The metalevel of a sort: how many times `·.Expression` was applied. -/
def Srt.level : Srt → Nat
  | .base _ => 0
  | .expr s => s.level + 1

abbrev Cls := Srt.base .cls
/-- Formulas: `Fm = Bool.Expression`, the expressions of the base sort of truth values. -/
abbrev Frm := Srt.base .bool

/-- The four theories of `datatype Theory_p` (FACTBOOK §2). -/
inductive Th where
  | tau | fau | eau | wau
  deriving DecidableEq, Repr

/-- Expressions of every sort at every metalevel (`mktd1_model.tex`, Definition
"Expressions"). -/
inductive Expr : Srt → Type where
  /-- variables (`EVar`), at every sort -/
  | var {s : Srt} : Nat → Expr s
  /-- quotation `⟨e⟩` (`HQuote`): raises the metalevel by one -/
  | quote {s : Srt} : Expr s → Expr (.expr s)
  /-- antiquotation / evaluation `⟦u⟧` (`EAnti`, `EEval`): lowers it by one -/
  | anti {s : Srt} : Expr (.expr s) → Expr s
  /-- the one conditional, at every sort (`EIf`) -/
  | ite {s : Srt} : Expr Frm → Expr s → Expr s → Expr s
  -- classes
  /-- comprehension `{x | φ}`, binds index 0 -/
  | compr : Expr Frm → Expr Cls
  /-- Hilbert choice `ε x. φ`, binds index 0 -/
  | eps : Expr Frm → Expr Cls
  /-- `Enc(o)`: the class coding an object of any sort (`CpEnc`) -/
  | enc {s : Srt} : Expr s → Expr Cls
  -- formulas
  | falsum : Expr Frm
  | imp : Expr Frm → Expr Frm → Expr Frm
  /-- typed quantifier `∀ (x : A). φ`, binds index 0 of `φ` -/
  | all : Expr (.base .ty) → Expr Frm → Expr Frm
  | mem : Expr Cls → Expr Cls → Expr Frm
  /-- `Holds(S)` takes a *code* of a statement (the rule specified in D1) -/
  | holds : Expr (.expr (.base .stmt)) → Expr Frm
  /-- `IFV(x, ⟨φ⟩)`: the variable `x` occurs free in the quoted formula -/
  | ifv : Expr (.base .var) → Expr (.expr Frm) → Expr Frm
  -- types
  | tyClass : Expr (.base .ty)
  | tySet : Expr (.base .ty)
  -- contexts, statements, theories
  | nil : Expr (.base .ctx)
  | cons : Expr Frm → Expr (.base .ctx) → Expr (.base .ctx)
  | seq : Expr (.base .theory) → Expr (.base .ctx) → Expr Frm → Expr (.base .stmt)
  | thy : Th → Expr (.base .theory)

namespace Expr

/-- Size, written once for every metalevel (this is the polymorphic recursion that SML cannot
express). -/
def size : {s : Srt} → Expr s → Nat
  | _, var _ => 1
  | _, quote e => e.size + 1
  | _, anti u => u.size + 1
  | _, ite c a b => c.size + a.size + b.size + 1
  | _, compr φ => φ.size + 1
  | _, eps φ => φ.size + 1
  | _, enc e => e.size + 1
  | _, falsum => 1
  | _, imp a b => a.size + b.size + 1
  | _, all A φ => A.size + φ.size + 1
  | _, mem a b => a.size + b.size + 1
  | _, holds S => S.size + 1
  | _, ifv x φ => x.size + φ.size + 1
  | _, tyClass => 1
  | _, tySet => 1
  | _, nil => 1
  | _, cons φ Γ => φ.size + Γ.size + 1
  | _, seq T Γ φ => T.size + Γ.size + φ.size + 1
  | _, thy _ => 1

/-- `Fm₀`-membership as a *predicate* (what the code does today:
`PedestalDefinitions.is_object_level_fm0`). It rejects reflection (`holds`), hygiene predicates
(`ifv`), antiquotation and `Enc`. -/
def objectLevel : {s : Srt} → Expr s → Bool
  | _, var _ => true
  | _, quote e => e.objectLevel
  | _, anti _ => false
  | _, ite c a b => c.objectLevel && a.objectLevel && b.objectLevel
  | _, compr φ => φ.objectLevel
  | _, eps φ => φ.objectLevel
  | _, enc _ => false
  | _, falsum => true
  | _, imp a b => a.objectLevel && b.objectLevel
  | _, all A φ => A.objectLevel && φ.objectLevel
  | _, mem a b => a.objectLevel && b.objectLevel
  | _, holds _ => false
  | _, ifv _ _ => false
  | _, tyClass => true
  | _, tySet => true
  | _, nil => true
  | _, cons φ Γ => φ.objectLevel && Γ.objectLevel
  | _, seq T Γ φ => T.objectLevel && Γ.objectLevel && φ.objectLevel
  | _, thy _ => true

/-- Contract every redex `⟦⟨e⟩⟧` to `e`, bottom-up, at every metalevel. -/
def contract : {s : Srt} → Expr s → Expr s
  | _, var n => var n
  | _, quote e => quote e.contract
  | _, anti u =>
      match u.contract with
      | quote e => e
      | u' => anti u'
  | _, ite c a b => ite c.contract a.contract b.contract
  | _, compr φ => compr φ.contract
  | _, eps φ => eps φ.contract
  | _, enc e => enc e.contract
  | _, falsum => falsum
  | _, imp a b => imp a.contract b.contract
  | _, all A φ => all A.contract φ.contract
  | _, mem a b => mem a.contract b.contract
  | _, holds S => holds S.contract
  | _, ifv x φ => ifv x.contract φ.contract
  | _, tyClass => tyClass
  | _, tySet => tySet
  | _, nil => nil
  | _, cons φ Γ => cons φ.contract Γ.contract
  | _, seq T Γ φ => seq T.contract Γ.contract φ.contract
  | _, thy t => thy t

/-- The dual-pair law `⟦⟨e⟩⟧ = e` (`mktd1_model.tex`, Section "Dual pairs"), up to contraction
of the inner expression. -/
theorem contract_anti_quote {s : Srt} (e : Expr s) :
    (anti (quote e)).contract = e.contract := by
  simp [contract]

/-- Quotation raises the metalevel of the sort by exactly one. -/
theorem level_quote {s : Srt} (_ : Expr s) : (Srt.expr s).level = s.level + 1 := rfl

/-- Every sort is inhabited at every metalevel (by a variable), so no level is empty and the
unrolling to a fixed depth in the SML code is a restriction, not a property of the language. -/
theorem inhabited_every_level (s : Srt) : Nonempty (Expr s) := ⟨var 0⟩

/-- Reflection is never object-level: comprehension over a formula that mentions `Holds` is
rejected (FACTBOOK §3, the stratification that blocks the diagonal lemma). -/
theorem holds_not_objectLevel (S : Expr (.expr (.base .stmt))) :
    (holds S).objectLevel = false := rfl

theorem compr_holds_not_objectLevel (S : Expr (.expr (.base .stmt))) :
    (compr (holds S)).objectLevel = false := rfl

end Expr

end Obelisk.MKTD1A
