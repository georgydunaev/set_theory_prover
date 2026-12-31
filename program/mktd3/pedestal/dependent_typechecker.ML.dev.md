# dependent_typechecker.ML: local invariants

TCB for MKTD3-system (with the other files of this folder). See GitLab #8079 and
the cross-repo audit of 2026-11-24, P1.

## Formation rules (never weaken)
- `fst` and `snd` are reserved constant names for the evaluator's projection
  shorthands. Public `infer`, `check`, and `sortOf` reject signatures containing
  either name; `checkDecl` and telescope validation reject their declarations.
  Otherwise a declaration `fst : Nat -> Nat` could typecheck while its
  application reduces to `Fst 0`. Local `Var` binders may still use these names.
  Slice p covers collisions, wrong signatures, and typed shorthand computation.
- `sortOf ctx a` is the only way to accept `a` as a type: its type must normalize to
  `Universe i` or `TProp`; anything else raises `TypeError`. Pi, Sigma, Lam, Let, Id
  ValDecl, FunDecl and TypeDecl all go through it. Never reintroduce a `| _ => Universe 0` fallback.
- `Pi` into `TProp` is `TProp` (impredicative Prop, proof-irrelevant model). All other Pi are
  predicative: `Universe (max i j)`, with `TProp` counting as level 0 (`TProp : Universe 0`).
- `Sigma` is `TProp` only if both components are `TProp`. A strong Sigma over a large carrier
  (e.g. `Exists x : TClass`) must stay in `Universe i`: an impredicative strong sum is
  inconsistent (Coquand).
- The refinement type `Refine (x : A | p)` was removed on 2026-12-03 (M3, #8135): it had
  formation only. Before #8079 it was always `Universe 0` (the Type:Type pattern); a future
  refinement type needs introduction and elimination rules and a re-check of universe levels.
- `TypeDecl` declares `name : Pi params. <actual sort of body>`, not a hard-coded `Universe 0`.
- `illFormedContextEntries ctx` reads the context as a telescope (head declared first): each
  type is checked against the earlier entries only, and a repeated name is an error. It must
  return `[]` for `VerifiedTheorems.globalTheoremContext`;
  `verifyTheorem` checks `sortOf` of every statement before checking the proof.

- `let x : A = t in u` checks `A` and `t`, then substitutes a typed identity
  application for `x` in `u`. This exposes the local defining equality while
  preserving its ascription; the bound `x` must not escape. The direct body `x`
  returns the already checked annotation. Substitution remains capture avoiding.
- Every binder extension in inference, formation, and checking renames the new binder when
  its name is the name of a context entry or occurs in the relevant expected/domain types.
  The names suffice because of `scoped`: each public entry refuses a context type, a term or an
  expected type with a free variable that is not the name of an entry, and no rule breaks this
  below (definitions are closed). A new public entry must call `scoped`; code that extends a
  context must add the entry of every variable its type mentions. Earlier declaration types must retain their original dependencies.
  This includes Pi, Sigma, Lam, and Let. Pair inference chooses an unused product
  binder fresh for the component types; `_` is an ordinary name, not a wildcard.
- `Const c` resolves only in the signature supplied to the public `infer`, `check`, or `sortOf`
  call. Internal recursive calls carry that fixed signature separately from the variable
  context. A local-only name must never become a constant, even when there is no global
  declaration with that name. Caller-supplied contexts must still be well formed: code that adds a
  symbol to a signature uses `assume` or `define`, never `ctx @ [...]` with a name it did not check,
  because a second entry of one name changes the meaning of what was checked before it.
- Function and type declarations check parameter lambdas through the same internal scope
  boundary. Do not pass an extended parameter context back through a public checking entry
  point: doing so would promote parameters into signature constants.
- `NatRec` builds its step type with `fresh` names over the motive's free variables.
- Encodings that introduce a binder (`VerifiedTheorems.Or`) take a `fresh` name over the
  operands' free variables; a fixed name captured the class variable `C` in three bridged
  statements.

## Tests

`checkRecursorMotive` shares the list/sum/tree family check: infer and evaluate
the motive's type, compare its domain by conversion, and require a Type- or
Prop-valued codomain. Each recursor still checks its own carrier, target,
branches and fresh dependent step binders. This does not relax formation.
`poly -q --use tests/sml_slices/slice_e_mktd3_formation_rules.ML </dev/null` (run from repo root):
31 exact assertions (formation, scope, contexts and numeric boundaries).
`program/bridge/assistant.ML` (gate step 3b) cross-checks all bridged
statements.

`tests/sml_slices/slice_p_mktd3_contexts.ML` covers signature/local separation, context
capture, alpha-invariant inference, beta reduction, pair binders, and declarations. Its
closed false equality was accepted by the previous checker; the repaired checker rejects
it while accepting the alpha-renamed term's correct type.

Definition instantiation in `dependent_definitions.ML` is simultaneous: internal `%0`, `%1`, ...
placeholders are renamed to fresh temporary variables before inserting arguments. Those
strings are legal in ASTs built by a program (a theory file cannot write them) and cannot be treated as reserved names. Slice r
checks permutations, capture avoidance, membership candidates, and an arbitrary-subset
proof that sequential substitution incorrectly accepted.

Membership conversion for `UPair` and `Inter` requires `isSet` of the candidate
member. The former unguarded UPair rewrite admitted a proof of `forall A:Class. isSet(A)`
without axioms. Library records `def_upair` and `def_unary_inter` now expose their guards;
`thm_upair_left_in` / `thm_upair_right_in` require sethood of the introduced component.
The singleton inclusion and intersection inclusion statements retain their
wording; their proofs extract or construct the guard. Slice s rejects the old all-classes-set
proof and checks both guarded introductions and rejection of unguarded conditions. No
postulate was added to perform these repairs.

The guard of membership definitions (`membershipGuardViolation`) compares names, so it reads the body with its binders
apart (`bindersApart`): no two binders share a name, and none has the name of the member. A new clause of `properClassFalse` needs no
test of names of its own. Before, a variable `%0` bound by a Sigma counted as the member `%0`, and Russell's class of all classes was
accepted (GitHub #316; slice s keeps the proof of `False`).

## Threads

The table of definitions, the names declared and the types that definitions use are the only state of the type checker. A name is tested and
entered in one step (`alone`), and a check that saw two states of the table is done again (`withOneTable`), so every public entry that reads the
table must go through `withOneTable`, and every new writer through `alone`. GitHub #317; slice as.

## Numeric syntax/model boundary (2026-12-03)

Raw `Universe`, `SmallUniverse` and `NatLit` carry `IntInf.int`, so no level and no literal
is too large, but inference rejects negative levels/literals with TypeError. Slice e checks both rejection and
ordinary zero/positive cases. This implements the model's natural-number
indices; it does not assert completeness of numeral conversion.

`tests/sml_slices/slice_ac_mktd3_family_values.ML` checks registered `Dom` and
`ValOf` definitions against both guarded-evaluation branches. It checks
represented empty values separately from absent fibres and requires the
membership sethood guard. Projection of an opaque predicate proof uses an
explicit let-ascription to its unfolded conjunction, as in `thm_pigraph_characterization`.

## Conversion, eta, and the expected type

Conversion is untyped. Why it is sound all the same is the theorem "Conversion of the checker" of docs/reference/models/mktd3_model.tex: every
reduction keeps the value of a term, and the comparison accepts two terms of one type only if their values are equal. A change of
`dependent_eval.ML`, `iotaStep`, `makeNormalizer`, `evalFuel` or `alphaEqEnv` has to keep that proof. In particular:
- Eta is a case of the comparison (`pointwise`), never a step of the normal form or of `alphaEq`: `fn (X : SmallType 0) => f X` is not `f` when
  f takes every large type.
- An application or projection is compared by `heads`, not by `loop`, because `loop` is right only for terms of one type.
- The public `check` computes the sort of the expected type. Slice as ("eta") has the two ill-formed expected types that were accepted before.

## Uniqueness of pairs

`convFuel` compares `Pair (x, y)` with a term p that computes no further by comparing x with `Fst p` and y with
`Snd p`. Conversion is untyped, so the rule looks at the form only; p has a Sigma type because both sides of a
comparison are typed and `Fst p` is made only there. Uniqueness for the inductive types and for the existential is not
part of conversion. Slice j has accepted and rejected cases.

## The type False

`falseRules` holds the types of `False`, `false_intro` and `false_elim`; `lookupConst` knows them in every context, and
a context that declares one of them with another type is rejected, as for `fst` and `snd`. The computation rule
`false_elim P (false_intro f) = f P` is in `DependentEval.iotaStep`. `False` is in no definition, so conversion never
replaces it by `Pi (P : Prop) -> P`. Slice j has accepted and rejected cases.

## One type for a name with a fixed meaning

Conversion unfolds a registered definition by its name and reads `In` in the membership definitions, whatever type the
context gives them. So `declared`, which every public `infer`, `check` and `sortOf` applies to each entry, refuses an
entry with the name of a definition and a type other than its `definitionType`, and `In` with a type other than
`Class -> Class -> Prop`; the names of bound variables do not matter. `checkDecl` refuses the name of a definition with every type, because conversion would not
use the declared body, and `define` refuses `In`. `In` and `False` are the only constants without a definition in the bodies of the definitions;
a further one of the pedestal needs its type in `declared`. For a definition of a theory file `define` records the types of the declared
names that it uses (`recordTypesUsed`, with the reason there), and `declared` refuses another type for them. Slice as has the proof of `False` that this stops. Slice p has the proof of `False` that the check stops (#8513).

## Executable natural-number fragment (2026-12-03)

Slice ad checks literal/successor conversion, NatRec on zero and positive
literals, dependent equality checking (including rejection), neutral arguments,
fuel exhaustion, and a literal and a level beyond 63 bits. It parses and type-checks every
declaration in examples/natural_numbers_theorems.odl and evaluates its closed
addition program. The ODL lexer must reject unsupported input rather than silently
change the program, and the parser exposes NatRec as nat_rec. The normalize helper reduces beneath binders, without eta; eval remains
a separate execution operation. Neither is unrestricted mathematical delta normalization.
No primitive Nat/omega bridge is claimed; the transparent top-level runtime is described below.

## Propositional transport and stage zero

Transport(A,P,x,y,e,px) checks A's sort, P : A -> Prop, x/y : A,
e : Id A x y, and px : P x, then returns P y. It introduces no binder.
Only Refl evidence reduces. All six fields participate in substitution,
free-variable/constant collection, alpha equivalence and definition unfolding.
Motive codomains in Type are rejected. Slice ae tests these boundaries and
checks all library records without the five old equality axiom declarations.

ODLModule is untrusted elaboration: it substitutes earlier closed definitions
capture-avoidably and checks each resulting term/type against an empty signature.
Only its opaque module values can be executed. Duplicate names, recursive or
forward references and non-type aliases are rejected. This is an SML stage-zero
runtime, not a self-hosted pedestal. Slice af checks its boundary and the ODL
arithmetic compiler against an independent ODL interpreter.

## Computational normal forms and fixed lists

normalizeFuel descends under every binder and constructor, after reducing the
elimination spine. It shares fuel across the whole traversal and keeps inserted
environment variables free. convFuel shares a budget between both operands,
structural comparisons and definition exposure. Common subterms are compared
before further unfolding, so self-exposing comprehensions need not be saturated.
No successful result or negative equality is returned on budget exhaustion.

List(A) is a fixed strictly positive data type in the same Type universe as A,
with Prop-valued A promoted to Type0. Nil and Cons check the element carrier;
ListRec checks its list-indexed motive, base and full dependent step, with names
fresh for both A and P. It eliminates into Type or Prop, since the list itself
is always data. All AST traversals handle the new constructors.

Slices ag/ah exercise normalization/capture/resource boundaries, dependent
ascriptions across module inlining, non-projectability of Prop existentials,
list formation and recursion, the bytecode VM and the ODL implicational checker.
These checks do not prove general normalization, canonicity, parametricity of
Church proof encodings, or soundness of the entire MKTD1A/MKTD3 implementation.


## Fixed sums, trees and proof-producing hosting

Sum(A,B) inhabits Type(max(level A,level B)); a Prop carrier counts as level 0.
InL/InR validate both carriers and the selected payload. SumRec checks a motive
on Sum(A,B), with branches Pi x:A.P(inl x) and Pi y:B.P(inr y).
Tree(A) has the List universe rule, leaves labeled by A and binary branches.
TreeRec checks leafCase : Pi x:A.P(leaf x) and branchCase :
Pi l r:Tree(A).P(l)->P(r)->P(branch l r). Both recursors eliminate into Type or
Prop, since their source data lives in Type. Branch names are fresh for A/P.
Beta rules select the sum branch, or apply the tree branch to both children and
recursive results. These are fixed positive types, not arbitrary schemas.

Slice ai covers formation, dependent recursion and rejection boundaries. Slice
aj compares finite K/S/MP trees with MKTD1A. Slice ak checks generic ODL equality
and validity evidence, independently checks the computed universal identity
proof, and rejects invalid evidence. The JSON boundary calls the proof-producing
checker; its successful payload has type Pi valuation. meaning valuation goal.
This is a relative fragment soundness contract, not global pedestal consistency.


## Transparent local definitions

A let binding checks its annotation and value first, including unused bindings.
The body is checked/inferred after capture-avoiding substitution of
`(fn (fresh : A) => fresh) value` for the bound variable. This typed identity
application preserves a dependent annotation while making the defining value
available to conversion. Merely extending the variable context would reject
valid local equality proofs; raw value substitution can lose a dependent pair's
ascription. Slice al tests both issues and shadowing/unused-binding rejection.

The common ascription `let x:A=t in x` returns its already checked annotation
(and compares that annotation in checking mode), avoiding duplicate checking of
t through a generated identity. The value is still checked first. General lets
continue to use capture-avoiding typed substitution.

ObeliskCompiler.compileString now delegates to ODLModule and reports its actual
entry types. Slice an checks source agreement, universe reporting, dependent
ascriptions, rejected modules and lexical errors. Both paths use an empty
external signature; no primitive-name assumptions or second declaration
semantics are introduced by the reporting facade.
