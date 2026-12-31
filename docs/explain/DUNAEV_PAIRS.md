# Dunaev pairs: ordered pairs of proper classes

This page explains the ordered pair that Obelisk uses. Each linked page of the system MKTD1A has the exact statement.

## Why another ordered pair

In a class theory such as Morse–Kelley, the usual pair of Kuratowski, $(a, b)_K = \{\{a\}, \{a, b\}\}$, works only for
sets, because a proper class cannot be an element of $\{a\}$. Families of classes, dependent sums for example, need pairs of
proper classes too.

## Definition

Write $1 = \{\emptyset\}$ and $2 = \{\emptyset, \{\emptyset\}\}$. For a class $A$ and a tag $n$ let

$$\mathrm{mark}(A, n) = \{\{\emptyset, n\}\} \cup \{\, \{\{\{\{a\}\}\}, n\} \mid a \in A \,\}.$$

The Dunaev pair of two classes is

$$(A, B) = \mathrm{mark}(A, 1) \cup \mathrm{mark}(B, 2).$$

Only the elements of $A$ and $B$ are used, never $A$ and $B$ themselves. So both may be proper classes, and every element of
$(A, B)$ is a set.

The definitions in MKTD1A: [def_class_lists](https://obeliskproofassistant.github.io/MKTD1A/definitions/def_class_lists.html)
(marks and lists of classes) and
[def_dunaev_ordered_pair](https://obeliskproofassistant.github.io/MKTD1A/definitions/def_dunaev_ordered_pair.html).

## What is proved

The pedestal of MKTD1A has checked:

- Both components can be recovered from the pair:
  [thm_dunaev_first_projection](https://obeliskproofassistant.github.io/MKTD1A/theorems/thm_dunaev_first_projection.html) and
  [thm_dunaev_second_projection](https://obeliskproofassistant.github.io/MKTD1A/theorems/thm_dunaev_second_projection.html).
- So $(A, B) = (C, D)$ implies $A = C$ and $B = D$, for all classes:
  [thm_dunaev_opair_injective](https://obeliskproofassistant.github.io/MKTD1A/theorems/thm_dunaev_opair_injective.html).

These proofs are checked in Obelisk only, and in no other proof assistant.

## Where it is used

Families of classes, class functions, dependent sums and products use this pair, for example
[thm_sigma_model](https://obeliskproofassistant.github.io/MKTD1A/theorems/thm_sigma_model.html). So does the proof that ω is a
cardinal, [thm_omega_cardinal](https://obeliskproofassistant.github.io/MKTD1A/theorems/thm_omega_cardinal.html). The words
used here are explained in the [glossary](https://obeliskproofassistant.github.io/glossary/math.html#dunaev-pair).
