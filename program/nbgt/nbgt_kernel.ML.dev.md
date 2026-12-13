# program/nbgt/: NBGT, NBG with Tarski's axiom

## FROZEN: development veto (operator, 2026-12-13)

NBGT was added as a minimalistic implementation of the finite axiomatization of NBG with Tarski's
axiom, and it is not developed further. **No new features, theorems, axioms or refactoring in
`program/nbgt/` unless the operator explicitly lifts this veto.** General permissions to change or
delete code (AGENTS.md section 2) do not lift it. The request does not say what to do about a
soundness error: report it to the operator, who decides.

Lifted once (operator, 2026-12-13): "too many rules; make it Hilbert style, after the MKTD1
outline". The nine natural-deduction rules became seven axiom schemas of logic and two rules; the
natural deduction is now derived, outside the kernel. The veto holds again after that change.

## Files

| File | Content | Trusted |
|---|---|---|
| `nbgt_kernel.ML` | language, abbreviations, axioms, the abstract type `thm`, the axiom schemas of logic and the two rules | yes, all of it; it loads nothing |
| `nbgt_theorems.ML` | natural deduction derived from the kernel (`NBGTDeduction`), derived rules and a few theorems | no |
| `nbgt_print.ML` | formulas as text | no, but a wrong display would mislead a reader |
| `../site/NBGT_html_generator.ML`, `../site/export_NBGT.ML` | the NBGT pages (index, outline, entries, one page per record) and NBGT_library.json, NBGT_outline.txt | no |

Test: `python3 tests/test_nbgt_kernel.py` (runs `tests/nbgt_kernel.ML`). It is not named
`tests/kernel_*.ML`, because those files are loaded after the MKTD1 kernel.

`program/nbg/` is a different thing: an older propositions-as-types compiler for `.nbg` files, with
class comprehension terms and an MK mode. The two share no code.

## Logic

Classical first-order logic with equality, one sort (classes), one predicate (membership), and
variables as the only terms. Primitive: falsity, implication, the universal quantifier; the other
connectives are their classical abbreviations. "x is a set" abbreviates "x is an element of some
class". Free variables denote classes, so the domain is nonempty.

Hilbert style, after the logic of the MKTD1 outline (`axm_prop_*`, `rul_modus_ponens`,
`rul_generalisation`). A theorem `|- p` has no hypotheses. Axiom schemas of logic, each a kernel
function from formulas and names to one instance: `weakening` p -> (q -> p), `frege`
(p -> (q -> r)) -> ((p -> q) -> (p -> r)), `double_negation` ((p -> Bot) -> Bot) -> p,
`instantiation` (all x. p) -> p[y/x], `quantified_implication` (all x. p -> q) -> (p -> all x. q)
with x not free in p, `refl` x = x, `leibniz` a = b -> (p[a/x] -> p[b/x]). Rules: `mp` (modus
ponens) and `gen` (generalisation). Then the 16 axioms of the theory (`axiom`).

- `[WHY]` Locally nameless formulas: alpha-equivalent formulas are equal as SML values, and
  `instantiation`/`leibniz` put in a name, which no binder can capture.
- `[WHY]` `gen` has no side condition: a theorem has no hypotheses and holds for every value of its
  free names. The condition of natural deduction ("x not free in a hypothesis") lives in
  `quantified_implication` and in the derived `allI`.
- `[WHY]` Proofs are written in natural deduction all the same: `NBGTDeduction` in
  `nbgt_theorems.ML` keeps a sequent H |- p with the kernel theorem |- h1 -> ... -> p and builds it
  for each step (the deduction theorem, run step by step). It is untrusted: a mistake there can only
  make a step fail.
- `[WHY]` The schemas take a formula, but they are schemas of logic. There is no axiom schema of the
  theory and no rule that turns a formula into a class. `nbgt_kernel.ML` is predicative NBG: there is
  no comprehension for formulas that quantify over classes, as MK has. No equivalence with MKTD1,
  MKTD2 or MKTD3 is claimed.

## Axioms

Source: the finite axiomatization by Goedel and Bernays as presented in Wikipedia, "Von
Neumann-Bernays-Goedel set theory" (read 2026-12-13), which follows Goedel 1940 and Mendelson's
*Introduction to Mathematical Logic*. The books themselves were not consulted. The list is
`NBGTLanguage.axioms`; the NBGT pages on the site print it (`NBGT/axioms/`).

Choices:

- Pairs are Kuratowski pairs {{x,x},{x,y}}. Triples are ((x,y),z), as in the article; Goedel uses
  (x,(y,z)), which changes the two permutation axioms.
- The article's lower-case (set) variables are written with the guard `Set(x)`.
- Replacement asks that the class F is single-valued, not that it contains only pairs. This is
  not stronger in effect: the pairs in F form a class, by intersection with V x V.
- Union and power set are stated with an implication (a set that contains at least the wanted
  elements). Infinity: a nonempty set in which every element has a proper superset.
- Regularity is for sets. MKTD1 has induction over classes instead.
- Choice is global choice: one class function that picks an element of every nonempty set.
- Kept although Tarski's axiom makes them redundant (informal arguments, not proved here):
  infinity (omega is an element of a universe), power set (a universe is closed under it) and union
  (from transitivity and separation). Tarski's axiom gives choice for each set; global choice is
  not claimed to be redundant.

## Tarski's axiom compared with the project's

`tarski` says: every set is an element of a set u that is a `ClassUniverse`: omega is in u, and u is
transitive, contains the subsets and the power set of each element, is tight and contains the pair
of two elements. Tight: a class b included in u is an element of u exactly if u does not inject into
b. This follows `def_class_universe`, `def_universe`, `def_tight_class` and `axm_tarski_universes` in
`program/newchecker/06_definitions.ML`. Differences:

- ordered pairs are Kuratowski pairs, not Dunaev pairs;
- there are no class terms, so each notion is a relation ("y is the power set of x");
- an injection of a into b is a single-valued, injective class defined on all of a with a value
  in b for each element; its domain may be larger than a;
- the classes it speaks about are those of predicative NBG, not of MK.
