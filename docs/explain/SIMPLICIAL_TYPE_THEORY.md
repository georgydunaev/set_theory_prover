# DIHoTT, simplicial homotopy type theory: what it is, what it is for, what it costs

DIHoTT stands for homotopy type theory with a directed interval. The literature calls the theory simplicial type theory (STT) or sHoTT.

The rules, definitions and proofs are in `program/obt/dihott.obt`; `./obelisk compile program/obt/dihott.obt` checks them.
Names in `code` are names in that file. A claim marked *(on paper)* is not checked there.

## The idea

HoTT has one notion of connection between two elements, the path, and every path can be reversed. DIHoTT adds a second one,
the arrow, which has a direction. There is a type `I` with a first point `i0` and a last point `i1`, and an arrow from x to y
is a function f on `I` with f(i0) = x and f(i1) = y (`hom`).

| Notion | Meaning | Name |
|---|---|---|
| arrow | a function on `I` with given ends | `hom` |
| discrete type | a type with only constant arrows, such as `Nat` (by the axiom `nat_discrete`) | `isDiscrete` |
| Segal type | two composable arrows are two sides of exactly one triangle; its third side is the composite | `isSegal`, `composite` |
| covariant family | a value over the beginning of an arrow continues along the arrow in exactly one way | `isCov`, `move` |

`isSegal` and `isCov` are definitions: some types and families have the property, others do not. Neither may be assumed as an axiom for all types or families.

## What a programmer gets

1. **Mapping without a proof.** Every function takes arrows to arrows (`map_hom`). There is no instance to write and no law to forget.
2. **Naturality without a proof.** If the families C and D are covariant, every function g(x) : C(x) -> D(x) commutes with
   transport: g(y)(move(u)) = move(g(x)(u)) for an arrow from x to y and u : C(x) (`move_natural`). In Haskell this is a "free theorem" about the language; here it is a theorem inside the
   theory, which another proof can use.
3. **Conversion in one direction.** In HoTT a value is transported only between equivalent types. `move` goes along an arrow,
   which need not have an inverse.

What is still missing for daily use is a type whose arrows are the conversions one cares about: from version 1 of a record to
version 2, or from one monoid to another. That needs a universe whose arrows are the functions (directed univalence).

The example of Gratzer, Weinberger and Buchholtz: sum(map f xs) = f(sum xs) for every homomorphism f of monoids. Usually it is
proved by induction on the list. In their theory it follows from the type of `sum`, because `Monoid` is there a type whose
arrows are the homomorphisms *(on paper)*. **`dihott.obt` cannot do this example**: the universe with directed univalence is
constructed with modalities, which the file does not have.

## Is there a use case?

Yes, a narrow one: libraries of verified generic code, where many proofs say only that an operation respects a
conversion, and proofs about categories. For ordinary programs there is none: types with parametric polymorphism give, in our judgement, much of
the benefit without these costs, and programs of this theory do not compute (below).

The part of the idea that is useful for programs exists without these costs: `ABSTRACT_PROGRAMS.md`.

## The price

1. **Excluded middle and the axiom of choice.** `no_excluded_middle` proves a contradiction from "every proposition is true or
   false": the decision whether t is `i0` would be a function from `I` to `Nat` that jumps, but `Nat` has only constant arrows.
   Choice implies excluded middle (Diaconescu; HoTT book, theorem 10.1.14), so it is lost too *(on paper)*. Therefore nothing
   proved with these rules may be used in ZFCT, NBGT, MKTDS, MKTD1A, MKTD2, MKTD3 or BASE.
2. **Direction has to be proved.** Transport along an arrow needs `isCov`. Many families are not covariant: X -> `Nat` goes
   against the arrow, and X -> X goes neither way. Composition needs `isSegal`.
3. **Programs stop computing.** The order of `I`, the discreteness of `Nat` and univalence are axioms, so a closed term of type `Nat` need not compute to a numeral.
   The compiler (`./obelisk extract`) accepts such a term, but where an axiom is needed the value is the name of the axiom.
4. **Proofs of equality are not unique**, as in HoTT.

**HoTT itself does not cost the axiom of choice.** Univalence contradicts two stronger statements: that every *type* (not only
every proposition) is empty or has a chosen element, and that proofs of equality are unique. Choice for sets and
excluded middle for propositions are consistent with univalence, as Voevodsky's simplicial model shows *(on paper)*.
What HoTT with the axiom costs is the uniqueness of proofs of equality, and computing.

## Why not a category of spheres

The first idea was a category with the spheres S^0, S^1, S^2, ... as objects, whose contravariant functors to sets would be "spherical
sets". Let the sphere S^n be the boundary of the simplex with n+2 vertices *(all on paper)*.

- The face maps S^(n-1) -> S^n exist. The degeneracies S^n -> S^(n-1) do not: a degeneracy maps one face of the boundary onto the
  whole smaller simplex, not into its boundary.
- No other choice of maps helps. A map s with s(d(x)) = x would make S^(n-1) a retract of S^n, which homology excludes.
- If one keeps only the combinatorics, the objects [1], [2], [3], ... of the simplex category, nothing new arises: [0] is a
  retract of [1], so the functors on this category are equivalent to the simplicial sets.
- With face maps alone one gets semisimplicial sets without their lowest level. This is a sound definition with little structure.

A direction comes from the simplices themselves, and `I` is the simplex with two vertices. So DIHoTT is the
theory that this idea leads to.

## Sources

- E. Riehl, M. Shulman, *A type theory for synthetic infinity-categories*, https://arxiv.org/abs/1705.07442
- D. Gratzer, J. Weinberger, U. Buchholtz, *Directed univalence in simplicial homotopy type theory*, https://arxiv.org/abs/2407.09146
- N. Kudasov, V. Sim, B. Ahrens, *Rzk: a proof assistant for synthetic infinity-categories*, https://arxiv.org/abs/2607.12207
