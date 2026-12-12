# Plan 6: derive UnionSetAx and CardLessOrderAx in the MKTD1 kernel library

Operator, 2026-12-03: step 3 of the plan ("derive UnionSetAx (Levy) and CardLessOrderAx").
Both are kernel primitives that are theorems of the core (FACTBOOK section 3). When derived,
the primitive stays in the kernel only as long as some proof still uses it (principle 5: no
proved theorem is weakened); entry `thm_union` becomes a theorem, and the footprints change.

## What the kernel has (2026-12-03)

- `SizeLimAx`: X ∈ V ⟺ |X| ≺ |V|. `CardLessOrderAx`: |A| ≺ |B| ⟺ A ≺ B, where A ≺ B is
  ¬(B ≼ A) (3.42) and A ≼ B is "an injective class function maps A into B" (3.40).
  Together: **X is a set ⟺ ¬(V ≼ X)**. This is von Neumann's limitation of size in injection
  form, and it is the form Levy's argument needs.
- Ordinals: Ord(A) ⟺ Tr(A) ∧ every element is transitive (3.16, with ∈-induction `EpsIndAx`);
  On, Ord(On) (3.18), ω, successors (`th_fa_ord_succ_is_ord`), Card(On) (3.66).
- Not there yet: comparability of ordinals, least element of a nonempty class of ordinals,
  images of sets under class functions, Kuratowski-pair graphs without union.

## UnionSetAx: done 2026-12-03, from Tarski's axiom

While planning Levy's argument it turned out that the core makes it unnecessary: Tarski's axiom
(3.70) puts every set x into a universe u that is a set; u is transitive, so the union of x is a
subclass of u, and HeredityAx makes it a set. `program/types/union_from_tarski.ML` proves this
in about thirty lines, checks that the statement is exactly that of `Thm.UnionSetAx`, and that
its footprint has no `AxmUnion`. Entry `thm_union` is now a theorem (former name
`AxmUnion`); the two library proofs that used the primitive (3.58 Ind(V), the sethood of the
Dunaev pair in `omega_cardinal.ML`) use the theorem, so no entry depends on the primitive.
The primitive stays in the kernel (AGENTS.md principle 5). Levy's argument (milestones below)
remains of interest only for a core without Tarski's axiom; it is not scheduled.

## CardLessOrderAx: open

The core proof of `thm_set_less_than_universal_class` uses Cantor's diagonal argument.
It discharges the cardinal-order dependency of `thm_ordinals_cardinal`. The unresolved
part of `thm_universal_class_is_class_universe` is exactly the proper-class comparison
in `thm_universal_tightness_iff_proper_class_injections`. Its specialization to the
ordinals is `thm_universal_tightness_implies_ordinal_injection`.

The full system includes global choice and the checked recursion theorem
`thm_transfinite_recursion`. A derivation of the general comparison rule still needs
a construction identifying each class with its ordinal-valued cardinal, including
an ordinal enumeration for proper classes.

### Milestones (operator 2026-12-12: derive both converses with global ε-choice)

Already derived: |A| < |B| → A < B (`thm_card_less_order_one_direction`) and
A ⪯ B → |A| ⪯ |B| (`lem_card_le_implies_cardinal_le`, both `class_injection_bounds.ML`). Open:
A < B → |A| < |B|, the contrapositive of (C) |B| ⪯ |A| → B ⪯ A. So (C) is the only missing
lemma, and it follows from (A) X ⪯ |X| and (B) |X| ⪯ X by transitivity
(`thm_card_less_eq_transitive`) together with `thm_subclass_implies_card_less_eq`.

1. **Enumeration by ε (sets).** For a set X, transfinite recursion (`thm_transfinite_recursion`)
   with F(γ) = εx. (x ∈ X ∖ F[γ]) as long as X ∖ F[γ] ≠ ∅ (`PEpsChoiceAx_prf`;
   `thm_exists_via_epsilon` turns ∃ into ε). The least γ with X ⊆ F[γ] exists because
   otherwise F injects On into the set X, and `thm_set_from_injection_into_set` would make On a
   set (`lem_nonempty_ordinal_subclass_has_least_element`). F↾γ: γ → X is a bijection.
   This gives X ⪯ γ and γ ⪯ X with γ ∈ On.
2. **(A) and (B) for sets.** Here |X| is the least ordinal δ with X ⪯ δ
   (`lem_set_injects_into_ordinal_cardinal`, `lem_nonempty_ordinal_subclass_contains_intersection`),
   so δ ⊆ γ (`lem_ordinal_trichotomy`, minimality). Then |X| ⪯ γ ⪯ X by `thm_subclass_implies_card_less_eq`
   and the inverse of F↾γ.
3. **(A) and (B) for proper classes.** In this case |X| = On (`thm_proper_class_iff_cardinality_ordinals`).
   - On ⪯ X: G(γ) = εx. (x ∈ X ∖ G[γ]). Each G[γ] is a set (the image of a set), so X ∖ G[γ] ≠ ∅.
   - X ⪯ On: enumerate V by H(γ) = εx. (x ∈ V_α ∖ H[γ]) for the least α with V_α ⊄ H[γ]
     (`thm_von_neumann_hierarchy_by_transfinite_recursion`, MK foundation: V = ⋃ V_α). If some
     x ∈ V_α were never reached, H would inject On into the set V_α, which is impossible, so H is
     onto V. Then X ⪯ V ⪯ On via the inverse x ↦ least γ with H(γ) = x, which is definable without choice.
4. **Combine.** Prove (C), then the converse of `lem_strict_cardinal_comparison_implies_class_comparison`.
   Derive CardLessOrderAx as `thm_card_less_order` (an iff) and repoint its two users:
   `thm_universal_class_is_class_universe` and `thm_universal_tightness_iff_proper_class_injections`.
   Then delete `CardLessOrderAx` from the kernel (principle 5) and remove section 3.0 of
   `docs/extensions.txt`.

Size: milestones 1 and 3 are the large ones (H needs the hierarchy), several hundred lines
each. Use the proof aliases (`Thm.alias`, `seq_kit_base.ML`) so that the derivation pages stay short.

## Levy's argument (not scheduled)

### Milestones (foundations/080_azriel_levi_union_thm.tex)

Each milestone is one commit, with its lemmas in a new library file
`program/types/levy_union.ML`, checked by the gate (`--full`), and none of them may use
`Thm.UnionSetAx` (checked by a slice: `Thm.axioms_used` of the final proof has no `AxmUnion`).

1. **Size lemmas.** X ≼ y and y a set ⟹ X is a set; X proper ⟹ V ≼ X. (Short: from
   SizeLimAx, CardLessOrderAx and composition of injections.)
2. **Ordinals are well-ordered.** Trichotomy for ordinals; every nonempty subclass of On has a
   least element (by EpsIndAx); On is proper.
3. **Images.** The image of a set under a class function is a set (from the injection back,
   given by least ordinals in milestone 4 or by ε); Kuratowski pairs of sets are sets.
4. **Enumeration.** An injection T : V → On (milestone 1 with X = On); its least-preimage
   inverse G and the surjection F : On → V with F(G(y)) = y.
5. **Sets of ordinals are bounded** (Levy's diagonal step with the restricted function u).
6. **Union.** H(b) = least bound of G[b]; F[α] ⊇ ⋃a for α ⊇ H[a]; hence ⋃a ⊆ F[α], a set by
   milestone 3 and heredity.

## How to tell it is done

- `Thm.axioms_used` of the new theorem "⋃a is a set" does not contain `AxmUnion`; a gate slice
  checks this.
- Entry `thm_union` is a theorem with that proof; the nine entries that used `AxmUnion` (3.38, 3.58,
  3.106, 3.110–3.112, 3.116, 3.118 and `thm_union` itself) use the theorem instead; then
  `PUnionSetAx_prf` is retired (commented, kept in the history) if no proof uses it.
- CardLessOrderAx: `Thm.axioms_used` of `thm_universal_class_is_class_universe` no longer lists it,
  and the kernel rule is gone (milestones above).

## Size

Milestones 2 and 5 are the large ones (each several hundred lines of kernel proof in the style
of `universe_definitions.ML`). The work spans several sessions; each milestone is useful on its
own (milestone 2 is needed by much of the ordinal library).
