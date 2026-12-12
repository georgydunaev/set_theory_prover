/-
A sketch of the structure of program/types/typetheory.ML as one sort-indexed inductive family.
The same model as formal/rocq/TypeTheory.v; the two are kept in step.

[WHY] In SML each sort and each metalevel is a separate datatype: a pattern functor X_p with up
to 12 type parameters, tied by hand at every level (Truth_Expre, Prf / Prf_Expre,
Large_Obj_Expre / Large_Term_Expre, Small_Obj_Expre / Small_Term_Expre), wrapped in sion/expre.
Here:
- the sort is an index (Tm : Srt → Type), so one parameter replaces the 12;
- "expre" is the sort former Srt.expr, so Fm = Truth_Expre sion expre sion is Tm (.expr .fm) and
  the metalevel of a sort is the number of .expr in it (lvl);
- the "sion" constructors (eVar, eAnti, eEval, eSubst, eLet, eIf) exist once, for every sort;
- families that SML instantiates once per metalevel (Prf_p, Large_Obj_p, Small_Obj_p) have
  constructors quantified over the level n (Large_Term = Large_Obj one level up);
- there are no pattern functors (_p): every constructor is a constructor of Tm.
Only a selection of the proof rules is written out; the rest follow the same pattern.
-/
namespace ObeliskModels.TypeTheory

abbrev Name := String

inductive Srt : Type where
  | unit | bool | nat | str | var
  | fm      -- Truth: formulas
  | cls     -- class terms
  | lo      -- large objects
  | so      -- small objects
  | huge    -- Huge_Col: large types
  | small   -- Small_Col: small types
  | stmt | ctx | theory | prf | restr
  | expr (s : Srt)  -- expressions denoting codes of sort s: one metalevel up
  deriving DecidableEq, Repr

def up : Nat → Srt → Srt
  | 0, s => s
  | n + 1, s => .expr (up n s)

def lvl : Srt → Nat
  | .expr t => lvl t + 1
  | _ => 0

/-- Small_Col and Huge_Col share the type constructors (SML Constructors): ColKind picks the sort. -/
inductive ColKind : Type where
  | small | huge

def col : ColKind → Srt
  | .small => .small
  | .huge => .huge

inductive Theory : Type where
  | fau | eau | wau

inductive Tm : Srt → Type where
  -- sion: variables and delayed computations, at every sort
  | eVar   {s} (x : Name) : Tm s
  | eAnti  {s} (e : Tm (.expr s)) : Tm s
  | eEval  {s} (e : Tm (.expr s)) : Tm s
  | eSubst {s} (e : Tm s) (t : Tm .lo) (x : Name) : Tm s      -- e(|t/x|)
  | eLet   {s} (e : Tm s) (t : Tm .lo) (x : Name) : Tm s      -- let x = t in e
  | eIf    {s} (c : Tm .fm) (a b : Tm s) : Tm s
  | eLOS   {s} (v : Tm .lo) : Tm s
  -- expre: quotation, one metalevel up
  | hQuote {s} (e : Tm s) : Tm (.expr s)
  | hSubst {s} (e : Tm (.expr s)) (t : Tm (.expr .lo)) (x : Tm (.expr .var)) : Tm (.expr s)
  -- constants
  | kName (x : Name) : Tm .var
  | kStr  (x : String) : Tm .str
  | kBool (b : Bool) : Tm .bool
  | kUnit : Tm .unit
  | kZ : Tm .nat
  | kS (n : Tm .nat) : Tm .nat
  -- formulas (Truth); a typed binder (x : T). phi is written as its three parts
  | tTop : Tm .fm
  | tNeg  (a : Tm .fm) : Tm .fm
  | tImpl (a b : Tm .fm) : Tm .fm
  | tIff  (a b : Tm .fm) : Tm .fm
  | tAnd  (a b : Tm .fm) : Tm .fm
  | tOr   (a b : Tm .fm) : Tm .fm
  | tFora (x : Name) (T : Tm .huge) (a : Tm .fm) : Tm .fm
  | tExis (x : Name) (T : Tm .huge) (a : Tm .fm) : Tm .fm
  | tIn   (a b : Tm .cls) : Tm .fm
  | tSymbol (f : String) (isInfix : Bool) (args : List (Tm .lo)) : Tm .fm
  | tBinder (f : String) (x : Name) (T : Tm .huge) (a : Tm .fm) : Tm .fm
  | tHolds (st : Tm .stmt) : Tm .fm
  | tSubst (a : Tm (.expr .fm)) (t : Tm .lo) (x : Name) : Tm .fm   -- phi[t/x]
  -- class terms
  | cBinder (f : String) (x : Name) (T : Tm .huge) (a : Tm .fm) : Tm .cls
  | cKappa  (x : Name) (T : Tm .huge) (a : Tm .fm) : Tm .cls
  | cEps    (x : Name) (T : Tm .huge) (a : Tm .fm) : Tm .cls
  | cEpsClass (x : Name) (T : Tm .huge) (a : Tm .fm) : Tm .cls
  | cEnc    (v : Tm .lo) : Tm .cls
  | cFV     (t : Tm (.expr .lo)) : Tm .cls
  | cCtxFV  (g : Tm .ctx) : Tm .cls
  -- large objects at every level n (n = 0: Large_Obj, n = 1: Large_Term)
  | vClass  {n} (c : Tm (up n .cls)) : Tm (up n .lo)
  | vTruth  {n} (a : Tm (up n .fm)) : Tm (up n .lo)
  | vClassExpression {n} (c : Tm (up (n + 1) .cls)) : Tm (up n .lo)
  | vTruthExpression {n} (a : Tm (up (n + 1) .fm)) : Tm (up n .lo)
  | vSmallObj {n} (o : Tm (up n .so)) : Tm (up n .lo)
  | vDec    {n} (c : Tm (up n .cls)) (T : Tm (up n .huge)) : Tm (up n .lo)
  -- small objects at every level n (n = 0: Small_Obj, n = 1: Small_Term)
  | sdBool   {n} (b : Tm (up n .bool)) : Tm (up n .so)
  | sdString {n} (x : Tm (up n .str)) : Tm (up n .so)
  | sdCtx    {n} (g : Tm (up n .ctx)) : Tm (up n .so)
  | sdPrf    {n} (p : Tm (up n .prf)) : Tm (up n .so)
  | sdStmt   {n} (st : Tm (up n .stmt)) : Tm (up n .so)
  | sdTruth  {n} (a : Tm (up n .fm)) : Tm (up n .so)
  | sdExpression {n} (v : Tm (up (n + 1) .lo)) : Tm (up n .so)
  -- Huge_Col and Small_Col
  | oLOST : Tm .huge
  | oTypeOf (v : Tm .lo) : Tm .huge
  | oSet : Tm .huge
  | oClass : Tm .huge
  | oFamily : Tm .huge
  | oSubtype (x : Name) (T : Tm .huge) (a : Tm .fm) : Tm .huge
  | oSmall (c : Tm .small) : Tm .huge
  | oList (T : Tm .huge) : Tm .huge
  | oExpression (T : Tm .huge) : Tm .huge
  | uVoid {k} : Tm (col k)
  | uUnit {k} : Tm (col k)
  | uTruth {k} : Tm (col k)
  | uNat {k} : Tm (col k)
  | uString {k} : Tm (col k)
  | uCtx {k} : Tm (col k)
  | uPrf {k} : Tm (col k)
  | uStmt {k} : Tm (col k)
  | uTheory {k} : Tm (col k)
  | uUn {k} (i : Nat) : Tm (col k)
  | uList {k} (c : Tm (col k)) : Tm (col k)
  | uBinaryProduct {k} (c d : Tm (col k)) : Tm (col k)
  | uExpression {k} (T : Tm .huge) : Tm (col k)
  | uVariable {k} : Tm (col k)
  | uType {k} : Tm (col k)
  -- statements, contexts, theories, restrictions; every sequent slot holds an Fm object
  | xCtx (hs : List (Tm (.expr .fm))) : Tm .ctx
  | hTheory (th : Theory) : Tm .theory
  | hSequent (th : Tm .theory) (g : Tm .ctx) (c : Tm (.expr .fm)) : Tm .stmt
  | hRSubst {n} (x : Tm (up n .var)) (t : Tm (up (n + 1) .lo)) : Tm (up n .restr)
  -- proofs at every level n (n = 0: Prf, n = 1: Prf_Expre); a selection of the rules
  | pWeakening {n} (a : Tm (up n .fm)) (p : Tm (up n .prf)) : Tm (up n .prf)
  | pA1    {n} (g : Tm (up n .ctx)) (a b : Tm (up n .fm)) : Tm (up n .prf)
  | pMP    {n} (p q : Tm (up n .prf)) : Tm (up n .prf)
  | pImplR {n} (p : Tm (up n .prf)) : Tm (up n .prf)
  | pIdent {n} (th : Tm (up n .theory)) (a : Tm (up n .fm)) : Tm (up n .prf)
  | pForaL {n} (a : Tm (up (n + 1) .fm)) (t : Tm .lo) (x : Tm (up n .var)) (p : Tm (up n .prf)) :
      Tm (up n .prf)
  | pComprAx {n} (x : Name) (T : Tm .huge) (a : Tm (up n .fm)) : Tm (up n .prf)
  | pTarskiAx {n} : Tm (up n .prf)
  | pThm {n} (thm : String) : Tm (up n .prf)

-- The SML names, as abbreviations.
abbrev Fm := Tm (.expr .fm)          -- Truth_Expre sion expre sion
abbrev LargeObj := Tm .lo            -- Large_Obj_Expre sion
abbrev LargeTerm := Tm (up 1 .lo)    -- Large_Term_Expre sion
abbrev Prf := Tm .prf
abbrev PrfExpre := Tm (up 1 .prf)

theorem lvl_up : ∀ n s, lvl (up n s) = n + lvl s := by
  intro n s
  induction n with
  | zero => simp [up]
  | succ n ih => simp [up, lvl, ih]; omega

-- One constructor serves both levels.
example : LargeObj := Tm.vClass (n := 0) (.cEnc (.eVar "v"))
example : LargeTerm := Tm.vClass (n := 1) (.hQuote (.cEnc (.eVar "v")))
example : PrfExpre := Tm.pMP (n := 1) (.eVar "p") (.pThm "thm_x")
example : Tm .huge := Tm.uList (k := .huge) .uNat

-- A sequent  |- forall x : Set, x in x -> x in x  with a quoted conclusion.
example : Tm .stmt :=
  .hSequent (.hTheory .wau) (.xCtx [])
    (.hQuote (.tFora "x" .oSet (.tImpl (.tIn (.eVar "x") (.eVar "x")) (.tIn (.eVar "x") (.eVar "x")))))

-- Metalevel of quoted formulas, computed instead of declared.
example : lvl (.expr (.expr .fm)) = 2 := rfl

end ObeliskModels.TypeTheory
