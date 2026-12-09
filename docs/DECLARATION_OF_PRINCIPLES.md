# Declaration of Principles

Design principles of `set_theory_prover` (MKTD1-system and MKTD3-system), `foundations` and
`obeliskproofassistant.github.io`. This file states principles only. Every term it uses is
defined in `FACTBOOK.md`; when this file and the FACTBOOK disagree, the FACTBOOK wins and this
file is corrected. Working rules (git, limits, "one change in one file") are in
`/botworkspace/AGENTS.md`.

## 0. Principles before ad-hoc solutions

A principle stated once and applied uniformly is worth more than a quick fix of one symptom,
above all in the kernels, the grammar and the names of constructors. A string replacement or a
display hack that conflates two entities may hide a symptom, but it breaks the boundary between
syntax and semantics and misleads later readers. Improving a principle never means deleting a
proved theorem, a kernel axiom or a live definition (AGENTS.md, principle 5).

## 1. What makes a principle good

A good principle simplifies without oversimplifying: it unifies concepts that are genuinely the
same and keeps apart concepts whose identification would make the system inconsistent or
meaningless. Each separation below exists because collapsing it leads to a known paradox or
error.

| Unified | Kept apart | Why | Definition |
|---|---|---|---|
| Constants are 0-ary function or predicate symbols (`∅`, `V`, `On`, `ω`; `⊤`, `⊥`). | A symbol, the expression built from it, and the class it denotes. | Substitution and free variables exist for expressions only; a class is neither free nor bound. | FACTBOOK §4 |
| A type is a predicate on classes; the default type is `Class`. | Sets, proper classes, and types (conglomerates). Comprehension `{x \| φ}` binds a `Class` variable and admits only sets as members. | Russell's class `{x \| x ∉ x}` is a proper class, so it is not a member of itself, without contradiction. | FACTBOOK §4 |
| One pair for all classes: the Dunaev pair. | The Dunaev pair `(A, B)` and the Kuratowski pair `opairK(a, b)`. | The Kuratowski pair collapses when a component is a proper class. | FACTBOOK §7 |
| One sequent calculus for all derivations of MKTD1. | Object-level formulas (stratum 0, `Fm₀`) and reflective formulas (those that use `Holds`, `FFI`, `IFV`, `Enc`, ...). Both have metalevel 1. | Comprehension over reflective formulas yields Tarski's undefinability paradox; the kernel admits only `Fm₀` (`is_object_level_fm0`, `newchecker/06_definitions.ML`). | FACTBOOK §3, §6 |
| Syntax and derivability are reasoned about inside the theory. | The base theory 𝘛, the theory 𝘍 of the intended model, and the metatheory 𝘌. | By Gödel's incompleteness theorems 𝘛 is not complete and does not prove its own consistency; 𝘍 is complete and not recursively axiomatizable. | FACTBOOK §2 |
| Class equality is extensional. | Elements on the right (`∀Y (Y ∈ A ⟺ Y ∈ B)`, all classes) and membership profiles on the left (sets only). | A proper class is a member of nothing, so the left profile would identify all proper classes. | FACTBOOK §7 |
| The two systems describe one domain. | MKTD1 (sequents, derivation trees) and MKTD3 (typing, λ-terms). | Different primitive judgments; merging them would hide which kernel checked what. | FACTBOOK §1 |
| Binders are uniform (one binder payload). | A binder and the occurrences it binds; typing `:` and membership `∈`; the four arrows. | Confusing them produces ill-formed displays and wrong rules. | FACTBOOK §5, §8 |

## 2. Define once, display by generation

An entity is defined once, as an SML datatype or a kernel definition; names of constructors
follow one formula (FACTBOOK §9); every display is generated from the definition
(`docs/PRESENTATION_RULES.md`). A change of a symbol, a tag or a colour is one change in one
file (AGENTS.md, principle 7).

## 3. Grammar is not logic

A formation rule says how an expression is built; its premises and conclusion are syntactic
sorts. A typing judgment is not a formula and is never written as an implication between
formulas (FACTBOOK §5, §6).

## 4. Claims rest on checks

Nothing is called "verified", "proved" or "complete" without a check that was run and is named;
counts come from generated reports (AGENTS.md, principle 4).
