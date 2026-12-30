# Plan 17: the constructible sets in theory files, Con(ZFC + CH)

Issue #20. The proof on paper is `docs/explain/papers/zfct/ch_consistent.tex`. This plan proves, by a shorter way,
the part of it that ZFCT can state: each axiom of ZFC and CH hold in L (decision `zfct/lean-proof`). The way was chosen because
`program/obt/zfct.obt` has formulas only: no terms for sets, no classes, no functions, and no recursion.

## The way

Three things of the paper are avoided: satisfaction of coded formulas, ordinals with recursion on them, and reflection.

1. **One step.** `Step(u)` has the elements of u, u itself, and the sets {z ∈ u : Φ(z,a,b)} for a, b ∈ u, where Φ is one fixed formula. If b ∉ a, it says z = a ∨ z = b. If b ∈ a, it applies
   one of eight operations, which b names: difference, product, domain, successor, and four that handle functions and tuples. This replaces Def(u).
2. **Levels without ordinals** (the method of Scott, Montague and Derrick; short proofs: T. Button, *Level theory*). A set h is a *history* if each x ∈ h is the union of Step(y) for y ∈ h ∩ x. A *level* is the
   union of Step(y) for y in a history. The levels are well-ordered by ∈. L is the class of the elements of levels.
3. **Separation in L without reflection.** L is transitive, almost universal and closed under the eight operations. So {s ∈ a : P(s)} ∈ L holds for ∈, and it is kept by not, and, ∃: for ∃ a
   bound for the witnesses comes from replacement, and the domain of a relation is taken. Each formula gets its instance by putting these lemmas together.
4. **V = L in L.** "h is a history" is absolute, and the history of a level is in L by point 3.
5. **Order, from V = L.** The first level and the least (a,b) that give a set order all sets. This gives choice.
6. **CH, from V = L.** Let x ⊆ ω. The hull N of ω ∪ {x} under ten functions is countable, its collapse is a level, and x is in it. So in the order of point 5 each real
   has countably many before it. Let S be a set of reals. Map each real to the least element of S that is not yet a value: either this is an injection of all reals into S, or it stops, and then S is countable.
   No ordinal and no ω₁ is used.
7. **CH in L.** The proofs of points 5 and 6, with each quantifier restricted to L. A program writes them from the proofs (Lemma 2.1 of the paper, carried out for these proofs), and
   the type checker checks the result.
8. **Tarski's axiom in L** (from ZF and `tarski`; no cardinals and no regularity as a notion). Let x ∈ L, let v be a level with x and ω in it, and u a universe with v ∈ u. Let l be the union of the levels in u.
   - u contains each image of an element of u that is a subset of u (Cantor's diagonal), and the union of each element h of u: let j be an injection of u into ⋃h, and for r ∈ h let c(r) be the set of all s(r) with
     j(s) ∈ r. Then r ↦ c(r) is an element s of u, so j(s) ∈ r for some r ∈ h, and c(r) ∈ c(r).
   - So l ∉ u is a limit level, each h ∈ u with h ⊆ l is a subset of a level in l, and there are limit levels in l above each element of l.
   - From V = L: a subset z of a limit level w is in a level that has an injection into w (the hull of w ∪ {z} and its collapse, as in point 6). In L this puts each z ∈ L with z ⊆ y ∈ l into l, because l has no
     injection into an element of u. From this and point 6 the properties of a universe follow for l in L.

## Steps

| Step | Content | State |
|---|---|---|
| 0 | `tools/set_proofs.py`: writes a theory file from proofs in steps, and finds the small steps itself. Not trusted: the type checker checks what it writes | done |
| 1 | Pairs, ordered pairs, unions, images, functions | done: `sets`, `operations` |
| 2 | Step, histories, levels; L is transitive and almost universal; a limit level, so infinity in L | done: `levels`, `constructible`, `limit` |
| 3 | L is closed under the operations; separation in L: ∈, not, and, ∃ | done: `separation`, `definability` |
| 4 | V = L in L | done: `relative` (`constructible_in_l`) |
| 5 | Recursion on a well-founded relation, one schema for all five uses | done: `recursion` |
| 6 | The order of L; choice from V = L | done: `order`, `choice_from_l` |
| 7 | From V = L: the least limit level injects into ω | done: `injections`, `countable` (`first_limit_countable`) |
| 8 | Hull, collapse, each real is in a countable level; CH from V = L | done: `hull`, `collapse`, `continuum` (`continuum_from_l`) |
| 9 | The program for point 7: CH and choice in L | done: `axioms_in_l`, `tools/proofs_in_l.py`, `model` (`choice_holds_in_l`, `continuum_holds_in_l`), check of the generated formulas in `relative_check` |
| 10 | Tarski's axiom in L | done: `universe`, `condensation`, `tarski_in_l`, `model_with_tarski` (`tarski_holds_in_l`), check in `tarski_check` |

Neither `choice` nor `tarski` may be used in steps 1 to 9, so that the result starts from ZF.
