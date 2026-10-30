# Unfinished Important Tasks — `set_theory_prover`

**Audit date:** 2026-10-30  
**Baseline verified in this session:**

- `python3 -m unittest discover -s tests -p 'test_*.py'` → **112 tests OK**
- `bash build.sh` → **all six stages PASS** (PolyML kernel, HTML/PDF catalog, anchors, tests, secret scan)
- `python3 tests/acceptance_stp.py` → **all acceptance gates PASS** (676 tickets checked)
- `dist/obelisk_unfolded.ML` → **42/42 dependent theorems**, monolith compiles in Poly/ML
- Web: `python3 -m unittest discover -s obeliskproofassistant.github.io/tests` → **31 tests OK**
- Web REPL JS engine: **6/6 true presets compile, 6/6 false presets rejected**

This file records the remaining substantive gaps so future sessions do not mistake a
green test suite for full foundational completeness.

---

## P1 — Epistemic soundness of `program/verified_theorems.ML`

`globalTheoremContext` still contains **23 `plan_*` entries** used as proof programs:

```
plan_isSet_def, plan_isProper_def, plan_empty_set_def, plan_universal_class_def,
plan_subclass_def, plan_extensionality, plan_heredity, plan_exponent,
plan_regularity, plan_ord_def, plan_global_choice,
plan_kuratowski_opair_def, plan_relational_func_def,
plan_omega_def, plan_omega_set, plan_card_def, plan_tarski_axm,
plan_bin_union, plan_bin_inter, plan_unary_union, plan_unary_inter,
plan_singleton, plan_upair
```

They are a mixture of:

- **Definitional axioms** (`isSet`, `Proper`, `EmptySet`, `V`, `Subset`, `Ord`,
  `Card`, pair/union/intersection/singleton operations, `omega` definition).
  These cannot be derived without a definitional unfolding environment (delta
  rules) for the dependent checker; they should be labelled as definitions.
- **Genuine MK axioms** (Extensionality, Heredity, Power/Exponent, Regularity,
  Global Choice, Infinity, Tarski universe). These are legitimate assumptions but
  must be named `ax_*` and labelled as axioms, never displayed as "verified
  theorems".

**Next action:** add a `kind` field (`Definition | Axiom | Theorem`) to
`TheoremRecord`, classify all 23 entries, and make the CLI/catalog summary report
the three counts separately. This is a truthfulness fix, not a proof search.

---

## P1 — Legacy Kuratowski pairs in the dependent-checker approach

`program/verified_theorems.ML` still declares:

- `thm_35_def_kuratowski_opair` — `Pair(a,b) = {{a},{a,b}}`
- `thm_36_def_relational_func` — `Func(F)` defined using Kuratowski `OPair`

This is the historical "Approach A" dependent checker. The active NBG/MK kernel
(`program/nbg_compiler.ML`) uses `CDunaevPair` everywhere and now has a machine
checked injectivity theorem:

```
NBGTactics.proofDunaevPairInjectivity :
  forall A B C D:Class. [A,B]_D = [C,D]_D -> (A = C /\ B = D)
```

and the corresponding surface theorem in `examples/nbg_verified_programs.nbg`
(`dunaev_pair_injective`).

**Next action:** keep the historical approach intact (multi-approach mandate) but
add an explicit `DunaevPair` counterpart and mark the Kuratowski entry as
"set-only / deprecated for proper classes", or gate it behind a `Set(a) /\ Set(b)`
precondition. Do not silently claim it works for arbitrary classes.

---

## P1 — `newchecker.ML` incomplete expression paths

The following active-looking branches still raise `WIP` at runtime:

- `liftupstring` (`newchecker.ML:913`)
- `Truth_Expression_Expression_subst` for non-quoted forms (`newchecker.ML:8352`)
- `checkPlus` catch-all `raise (excErr "checkPlus _")` (`newchecker.ML:9909`)
- `Large_TypeTerm_pp` for `EAnti`, `EEval`, `ELOS` (`newchecker.ML:3580-3582`)

The current test suite exercises the quoted paths, so these do not fail today.
They matter for the multi-approach checker and for antiquotation/substitution
completeness.

**Next action:** audit which of these are reachable from the active surface
pipeline; either implement or make the failure explicit and ticket it.

---

## P2 — Incompleteness section (Löb / Gödel II)

`program/types/demo.ML:166` and `:180` still mark the metalogical and
incompleteness sections as `WIP: too much known errors in this section`.
`newchecker.ML` contains the corresponding schematic statements but not full
witness derivations.

**Next action:** isolate into `program/incompleteness.ML` (recommended option in
Question #21 of `QUESTIONS_FOR_USER.md`) or complete the Henkin/reflection
construction. This is the largest remaining foundational item; it should not be
mixed into the routine kernel test loop until the metatheory is settled.

---

## P2 — Web REPL / live PolyML bridge

The offline JS engine now passes all 12 presets and the parser bug for
`formula ... = forall ...` / `theorem ... = Lam ...` is fixed. The hybrid
`/api/obelisk/compile` bridge in `js/obelisk_repl.js` is present and the live
endpoint compiles the new Dunaev injectivity theorem.

**Next action:** add the new NBG standard-library theorems (Dunaev injectivity,
separation/Russell, successor closure) as named REPL presets only when the JS
engine supports their proof syntax; always keep the live bridge as the
authoritative checker.

---

## P3 — Operational tickets

- **7511** — modularize `newchecker.ML` into syntactic verification, typing, and
  axiom-discharge passes. This is a large refactor; do it behind a preserved
  `newchecker.prev` and with the full 112-test suite.
- **7441** — proof timing telemetry in `obelisk_cli.py` (low mathematical value,
  useful for performance regressions).
- **7528** — split the 9,000-line `mybot/local-gitlab/server.py` monolith (fleet
  infrastructure, not prover semantics).

---

## Verification commands

```bash
cd /botworkspace/set_theory_prover
python3 -m unittest discover -s tests -p 'test_*.py'
python3 tests/acceptance_stp.py
bash build.sh
python3 obelisk_cli.py check examples/nbg_verified_programs.nbg
python3 obelisk_cli.py theorem proofDunaevPairInjectivity
cd /botworkspace/obeliskproofassistant.github.io
python3 -m unittest discover -s tests -p 'test_*.py'
```
