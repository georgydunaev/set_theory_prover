# MKTD3 computation: implemented contract and mathematical limits

The executable core consists of variables, lambda/application, Pi/Sigma, pairs
and projections, let, universes, primitive Nat, List, Sum and Tree, W-types, identity/reflexivity,
Prop-only equality transport, and their structural recursors. The stage-zero
ODL loader expands checked nonrecursive definitions with checked ascriptions.
It accepts no postulate declarations. Primitive Class/Set carriers are not
algorithms for enumerating their inhabitants or deciding membership.

## Evaluation, normalization and conversion

- `evalFuel` executes terms without descending into lambda bodies. `eval` uses
  its default budget. This execution mode is retained for existing clients.
- `normalizeFuel` computes full computational normal forms, including beneath
  binders, proof constructors, neutral eliminators and type annotations. It
  uses normal-order head reduction followed by recursive normalization, without
  function eta. It handles beta, let, pair projections, NatRec,
  ListRec, SumRec, TreeRec, WRec (on `sup`) and reflexivity transport. Each phase shares its caller's budget.
- Mathematical `definitionTable` constants are not automatically expanded by
  computational normalization. `convFuel` compares computational normal forms,
  checks common subterms, and exposes registered definitions as needed, with
  the same budget for both operands and recursive comparisons. Neutral-spine
  exposure makes membership rules visible after an argument such as V unfolds.
  Structural `unfoldDefs` is also bounded. Conversion remains a bounded
  decision procedure: an exhausted search is distinct from inequality.
- Function eta and Sigma eta (uniqueness of pairs) are part of conversion only: `convFuel`
  accepts `f = fn (x : A) => f x` and `p = (fst p, snd p)` for neutral `f` and `p`, and
  `normalizeFuel` contracts neither (why: `docs/reference/models/mktd3_model.tex`). Arbitrary extensional equality
  is not assumed. Numerals have no largest value (`IntInf.int`), so a
  successor of a literal is a literal.
- `EvalFuelExhausted` is an explicit failure, never an accepted proof, a returned
  partial normal form, or a claim that two terms are unequal. The budget counts
  visits/reductions, not wall-clock time or memory. A valid program may need a
  larger budget. Structural substitution and allocation still depend on the host.

The raw normalizer accepts ASTs and environments, so it is not itself a proof
checker. Environment substitution is capture-avoiding, and bound variables and
signature constants retain distinct scope behavior. Checked inspection validates
the input and checks the returned term against the original type. This per-run
check is not a general subject-reduction proof.

Normal-order reduction can discard a subterm before visiting it: an unused
beta argument or let value, the other component of a projected pair, or the
step branch of a zero-valued Nat recursor. Slice ag tests these cases using a
divergent raw AST in the discarded position, while normalizing that AST alone
exhausts fuel. These are reduction-strategy tests on raw syntax, not examples
of well-typed divergent programs or proofs of strong normalization.

## Why unrestricted unfolding has no normalization guarantee

Let `K = Kappa (fn (x : Class) => In x x)` and `R = In K K`.
The registered comprehension rule, followed by beta reduction, gives

    R  -->  Sigma (_ : isSet K). R

Conjunction is represented by that Sigma. Its right component again contains
R, so unrestricted reduction under every constructor can repeat forever. Every
stage has another reducible R occurrence; neither the conjunction nor its left
component erases the right component. This construction uses no choice or LEM.
It is a well-formed proposition in a signature declaring In and Kappa. It is not
an assertion that R is provable, and it is not a new paradox or inconsistency:
definitional expansion of a presentation is different from deciding its truth.
A lambda annotated by R also exhibits this problem when annotations are unfolded.

Thus “all MKTD3 terms without choice/LEM have fully unfolded normal forms” is
false for the current definitional presentation. Acyclic *named definitions*
do not rule out repeated exposure through their substituted arguments.
Conversion can compare R with one expansion by matching their common R, without
attempting infinite saturation. The regression suite checks that case.

A strong-normalization/canonicity theorem must instead specify a pure calculus
and allowed signatures, and exclude this unrestricted delta relation. The
metatheory ticket (#8295)
remains open for that proof. Tests, the finite budget, and the following
constructor descriptions do not discharge it.

## Reading a computed result

`DependentComputation.inspect` checks a signature in telescope order, infers
and normalizes a term and its type, and checks the result again. `inspectAs`
preserves a supplied, checked annotation; ODL module inspection uses the original
declaration's dependent type rather than a weaker inferred product type.

The report distinguishes a natural-number value, function normal form, pair
normal form, constructor list/tree, sum injection, proof normal form, type/proposition normal form,
and neutral normal form. It lists remaining free variables and constants.
A constructor list/tree or sum can still contain neutral payloads; a function may depend
on an opaque operation in its body. These labels report shape, not a proof of
computability on every future input. There is deliberately no “no LEM means
computable” flag. An opaque constant of type Nat is reported as neutral.

A proof in Prop is still a proof after normalization. To compute a witness with
its certificate, use a strong `Sigma (x : A) * P x` and project its first
component. The impredicative Prop existential does not provide that projection.
`examples/bootstrap/computational_witness.odl` demonstrates both the computed
witness 5 and its separate equality proof. A regression rejects projection from
the propositional existential.

## Numeric entries and extraction

The interpreter and extractor use the same checked interface. Each parameter is
a `Nat`; the result is either a `Nat` or a strong Sigma with a `Nat` first
projection and a certificate in Prop. For the latter, the loader keeps the
declared dependent type on the pair, projects the witness, and checks the
resulting function. A proof by itself has no numeric result. Use `inspect`
to view the full checked term, including its certificate.

Interpretation normalizes the application to concrete inputs. Extraction
normalizes the function with symbolic inputs, then translates the remaining
simple functions, ordinary products, lists, sums, trees and structural
recursors into Standard ML. A residual dependent recursion motive or
unsupported construct makes extraction fail. A successful interpretation on
one input can therefore coexist with an unsupported extraction.

CLI inputs are decimal digits in the host `Int` range. Direct SML calls to
`obeliskEntry` accept nonnegative `IntInf.int` arguments and raise `Domain`
on a negative argument to a fully applied entry. A zero-argument entry is an
SML value. The target uses `IntInf` for arithmetic. `OBELISK_ODL_FUEL` is a positive
decimal budget for source normalization. Native execution uses the host's time
and memory. Differential tests compare executions. The
preservation ticket (#8318)
records the remaining proof obligation.

### Agreement for the simply typed residual fragment

Take a successfully extracted residual term with a simple typing derivation
using Nat, ordinary products, sums, lists, finite trees and function types.
Use the ordinary total interpretation of those types, with functions as total
maps and recursion on finite values. Interpret both terms in environments
representing the same assignments. Relate a source Nat to an equal nonnegative SML integer, a product
componentwise, and a sum, list or tree by its constructor and related payloads.
Interpret a lambda as the map given by its body in the extended environment.
Application is map application. Substitution agrees with extending the
environment by induction on the term, with the binder case using fresh names.
Thus beta and function eta preserve this interpretation. The following
induction compares the denotation of the residual with that of the emitted
expression, abstracting from implementation resource limits.

| Residual case | Argument |
|---|---|
| Variable, lambda, application | The emitter looks up the nearest binding and gives each nested binder a distinct SML name. Extending both environments by related arguments proves the lambda case. The function relation gives application. |
| Literal, successor | The typed integer literal denotes its nonnegative source value. Target addition by one agrees with source successor, including a symbolic successor at the host `Int` boundary. |
| Pair, projections, injections, nil, cons, leaf, branch | Each emitter branch constructs the corresponding target value from its related components. Both projections select the same component. |
| Nat recursion | After `k` iterations the accumulator represents the source recursor at `k`. The initial value represents its zero branch. Applying the related step to index `k` and that accumulator establishes the invariant at `k + 1`. Returning at the input index proves the case. |
| List and sum elimination | For a cons, structural induction relates the recursive result on the tail. Both steps receive the head, original tail and that result in order. Nil returns the base. Both sum eliminators select the matching branch and pass the payload. |
| Tree elimination | A leaf passes its payload to the leaf handler. At a branch the two subtree inductions relate the two results. Both handlers receive the left tree, right tree, left result and right result in that order. |

Consequently, a closed residual of numeric interface returns the same integer
on related inputs when both executions succeed. This argument assumes the
displayed SML constructors, arithmetic and functions have their Standard ML
semantics, and native compilation preserves that behavior. Eager SML can
evaluate an argument the normal-order source discards, so completion within a
given resource budget is a separate question.

The end-to-end obligation also covers elaboration, projection of a certified
witness and symbolic normalization. A successful type recheck establishes the
residual's type. Connecting its value on every input to the original application
requires semantic preservation for those transformations and a coverage argument
from the implemented emitter to the simple derivations above.

## Commands

```sh
./obelisk inspect examples/bootstrap/computational_witness.odl witness
./obelisk inspect examples/bootstrap/computational_witness.odl successorFunction
bash tools/run_odl.sh --emit-nats examples/bootstrap/instruction_compiler.odl bytecode
OBELISK_ODL_FUEL=2000000 ./obelisk inspect examples/bootstrap/propositional_checker.odl accepted
```

Inspection fuel covers normalization of the entry and its type. Module checking
and the final type check use the pedestal's own bounded conversion; the environment
variable is not a switch to bypass checking. `--emit-nats` accepts only a fully
computed List Nat of representable nonnegative literals and emits a JSON array.
