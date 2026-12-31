# program/nbgt/: NBGT, NBG with Tarski's axiom

## Design

A minimal implementation of the finite axiomatization of NBG with Tarski's axiom, in Hilbert style
after the MKTD1A outline: seven axiom schemas of logic and two rules; natural deduction is derived,
outside the pedestal. Each axiom except extensionality and regularity speaks about a term (the 14 function symbols and 24 axioms below)
instead of saying "there exists". `isSingleValued` and `isOneToOne` quantify over sets: over all
classes they were false for every f with some (x,x) in it, because (x,y) = (x,x) for a proper
class y, and replacement did not apply to such an f.

## Files

| File | Content | Trusted |
|---|---|---|
| `nbgt_pedestal.ML` | language, abbreviations, axioms, the abstract type `thm`, the axiom schemas of logic and the two rules | yes, all of it; it loads nothing |
| `nbgt_deduction.ML` | recorded Hilbert proof DAGs (`NBGTProof`), natural deduction derived from the pedestal (`NBGTDeduction`, `NBGTRules`) | no |
| `theorems.nbgt`, `nbgt_reader.ML`, `nbgt_theorems.ML` | the theorems with proofs in natural deduction as text, their reader (`nbgt_reader.ML.dev.md`), and the list that it gives | no |
| `nbgt_print.ML` | formulas as text (Unicode for pages, ASCII of `NOTATION.txt` and Hilbert proof steps for `NBGT.nbgt`) | no, but a wrong display would mislead a reader |
| `nbgt_proof_words.ML` | the recorded proofs as text for the checker written as a theory file (`../obt/checkers/nbgt_checker.obt.dev.md`) | no |
| `site/NBGT_html_generator.ML`, `site/export_NBGT.ML` | the NBGT pages (index, outline, entries, one page per record) and NBGT_library.json, NBGT.obt, NBGT.nbgt | no |

Test: `python3 tests/test_nbgt_pedestal.py` (runs `tests/nbgt_pedestal.ML`). It is not named
`tests/pedestal_*.ML`, because those files are loaded after the MKTD1A pedestal.

`program/mktd3/surface/` and `program/mktd3/library/nbg_*.mktd3` are a different thing: proof expressions of `.mktd3` files, with
class comprehension terms and an MK mode. The two share no code.

## Logic

Classical first-order logic with equality, one sort (classes), one predicate (membership), and
terms built from variables and the function symbols of `NBGTLanguage.functions`. Primitive: falsity, implication, the universal quantifier; the other
connectives are their classical abbreviations. "x is a set" abbreviates "x is an element of some
class". Free variables denote classes, so the domain is nonempty.

Hilbert style, after the logic of the MKTD1A outline (`axm_prop_*`, `rul_modus_ponens`,
`rul_generalisation`). A theorem `|- p` has no hypotheses. Axiom schemas of logic, each a pedestal
function from formulas, a name and terms to one instance: `weakening` p -> (q -> p), `frege`
(p -> (q -> r)) -> ((p -> q) -> (p -> r)), `double_negation` ((p -> Bot) -> Bot) -> p,
`instantiation` (all x. p) -> p[t/x], `quantified_implication` (all x. p -> q) -> (p -> all x. q)
with x not free in p, `refl` t = t, `leibniz` s = t -> (p[s/x] -> p[t/x]). Rules: `mp` (modus
ponens) and `gen` (generalisation). Then the 24 axioms of the theory (`axiom`).

- `[WHY]` Locally nameless formulas: alpha-equivalent formulas are equal as SML values, and
  `instantiation`/`leibniz` put in a term without bound variables (`well_formed_term`; free names are allowed), which no
  binder can capture.
- `[WHY]` `gen` has no side condition: a theorem has no hypotheses and holds for every value of its
  free names. The condition of natural deduction ("x not free in a hypothesis") lives in
  `quantified_implication` and in the derived `allI`.
- `[WHY]` Proofs are written in natural deduction all the same: `NBGTDeduction` in
  `nbgt_deduction.ML` keeps a sequent H |- p with the pedestal theorem |- h1 -> ... -> p and builds it
  for each step (the deduction theorem, run step by step). It is untrusted: a mistake there can only
  make a step fail.
- `[WHY]` The schemas take a formula, but they are schemas of logic. There is no axiom schema of the
  theory and no rule that turns a formula into a class. `nbgt_pedestal.ML` is predicative NBG: there is
  no comprehension for formulas that quantify over classes, as MK has. No equivalence with MKTD1A,
  MKTD2 or MKTD3 is claimed.

## Axioms

Source: the finite axiomatization by Goedel and Bernays as presented in Wikipedia, "Von
Neumann-Bernays-Goedel set theory" (read 2026-12-13), which follows Goedel 1940 and Mendelson's
*Introduction to Mathematical Logic*. The books themselves were not consulted. Each class or set
whose existence the article asserts is named by a function symbol, and the axiom speaks about that
term. The list is `NBGTLanguage.axioms`; the NBGT pages on the site print it (`NBGT/axioms/`).

Choices:

- `[WHY]` No axiom is a conjunction: a symbol with several properties has one
  axiom for each (`upair_members` and `pairing`; `infinity`, `omega_inductive`, `omega_least`;
  `tarski`, `universe_contains`, `universe_least`). Checked by `tests/nbgt_pedestal.ML`, which
  treats an instance of an abbreviation as one property: `omega_inductive` is `isIndClass(omega)`
  and `tarski` is `isUniverse(U(x))`, each a single defined property.
- `[WHY]` omega and U(x) are fixed by an existence axiom and a minimality axiom (operator,
  2026-12-13): each is a subclass of every other class with the same property, written once with the
  SML helper `least` and the shared definitions `isIndClass` and `isUniverse`. With extensionality
  they are unique.
- "Add a definition of isUniverse and use it for the universe symbol" is read as: `isUniverse(u)`
  is a formula abbreviation (`isSet(u)` and `isClassUniverse(u)`), and the function symbol is
  `universe`, specified by `tarski` and `universe_least` through it.
- Every symbol is total. On a proper class the axioms still fix the members where they say
  something ({x,y} keeps only the arguments that are sets); where they say nothing (choice of a
  proper class, U of a proper class), the value is arbitrary.
- `image` and `union` give classes for every argument, and `power` the class of subsets; in NBG
  these are theorems of class existence. The sethood axioms `replacement`, `union_set`, `power_set` are
  the article's.
- The choice term `choice` is global choice as a term; it is conservative over the class form
  ("a single-valued class picking an element of every nonempty set").
- Pairs are Kuratowski pairs {{x,x},{x,y}} (term abbreviation `pair`). Triples are ((x,y),z), as in
  the article; Goedel uses (x,(y,z)), which changes the two permutation axioms.
- The empty class is E intersected with its complement, V the complement of the empty class;
  successor(x) is the union of {x,{x}}. These are term abbreviations, not symbols.
- The article's lower-case (set) variables are written with the guard `isSet(x)`.
- Replacement asks that f is single-valued, not that it contains only pairs.
- Regularity is for sets. MKTD1A has induction over classes instead.
- Kept although Tarski's axiom makes them redundant (informal arguments, not proved here):
  infinity (omega is an element of a universe), power set and union. Tarski's axiom gives choice
  for each set; global choice is not claimed to be redundant.

## Tarski's axiom compared with the project's

`tarski` says: for every set x, U(x) satisfies `isUniverse`: a set, omega is in it, and it is
transitive, contains the subsets and the power set of each element, is tight and contains the pair
of two elements. Tight: a class b included in u is an element of u exactly if u does not inject
into b. This follows `def_class_universe`, `def_universe`, `def_tight_class` and
`axm_tarski_universes` in `program/mktd1/pedestal/06_definitions.ML`. Differences:

- ordered pairs are Kuratowski pairs, not Dunaev pairs;
- the universe is a function symbol U, the least set universe containing x, not an existence claim;
- an injection of a into b is a single-valued, injective class defined on all of a with a value
  in b for each element; its domain may be larger than a;
- the classes it speaks about are those of predicative NBG, not of MK.
