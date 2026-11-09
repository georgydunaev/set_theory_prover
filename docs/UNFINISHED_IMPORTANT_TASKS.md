# Unfinished Important Tasks — `set_theory_prover`

**Audit date:** 2026-10-30  
**Baseline verified in this session:**

- `python3 -m unittest discover -s tests -p 'test_*.py'` → **115 tests OK**
- `bash build.sh` → **all six stages PASS** (PolyML kernel, HTML/PDF catalog, anchors, tests, secret scan)
- `python3 tests/acceptance_stp.py` → **all acceptance gates PASS** (676 tickets checked)
- `dist/obelisk_unfolded.ML` → **42/42 dependent theorems**, monolith compiles in Poly/ML
- Web: `python3 -m unittest discover -s obeliskproofassistant.github.io/tests` → **36 tests OK**
- Web manual: **17-theorem NBG propositions-as-types appendix**, generated from
  `examples/nbg_verified_programs.nbg`; also rendered in the publication PDFs
- Web REPL JS engine: **6/6 theorem presets compile, 6/6 unprovable presets rejected**

This file records the remaining substantive gaps so future sessions do not mistake a
green test suite for full foundational completeness.

---

## P1 — Epistemic soundness of `program/verified_theorems.ML`

`globalTheoremContext` contains **23 `plan_*` entries**. They are a mixture of:

- **Conservative definitions** (`isSet`, `Proper`, `EmptySet`, `V`, `Subset`,
  `Ord`, `Card`, pair/union/intersection/singleton operations, `omega`).
- **Genuine MK axioms** (Extensionality, Heredity, Power/Exponent, Regularity,
  Global Choice, Infinity, Tarski universe).

**Status (2026-10-30):** the catalog now classifies every plan witness as
`Definitional` or `Axiomatic` via `VerifiedTheorems.proofKind`. `countProofKinds()`
reports **42 derived / 16 definitional / 7 axiomatic / 65 total**, and the module
refuses to load an unclassified `plan_*` witness. The new regression test
`test_plan_witness_classification_is_exhaustive` locks these counts. The remaining
work is to derive any definitional entries that can be eliminated by a delta rule,
and to surface the three counts in the CLI/catalog summary instead of a single
"verified" number.

---

## P1 — Dunaev vs Kuratowski pairs in the dependent-checker approach

**Status (2026-10-30): RESOLVED for the active catalog.**

`program/verified_theorems.ML` previously declared:

- `thm_35_def_kuratowski_opair` — `Pair(a,b) = {{a},{a,b}}`
- `thm_36_def_relational_func` — `Func(F)` defined using Kuratowski `OPair`

These used Kuratowski pairs for arbitrary classes, which collapse on proper
classes. The catalog now uses Dunaev tagged pairs throughout the general pair
and function interface:

- `thm_35_def_dunaev_opair` — `Pair(A,B) = [A,B]_D`
- `thm_36_def_relational_func` — `Func(F)` is defined with `[x,y]_D`
- `program/demo_types.ML` mirrors the same Dunaev definitions.
- `export/obelisk_theorems.lp` was regenerated and revalidated in the correct
  symbol order.
- The NBG kernel already had `proofDunaevPairInjectivity`
  (`[A,B]_D = [C,D]_D -> A = C /\ B = D`), and the surface theorem
  `dunaev_pair_injective` is in `examples/nbg_verified_programs.nbg`.

Kuratowski `OPair` remains only as a set-level encoding helper, never as the
general class pair.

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

**Status (2026-10-30): the `PCheat_prf` escape hatch is closed.** `ThmWithPrf.cheat`
now raises, and `derive`, `check`, `slow_check`, and `checkPlus` all reject
`PCheat_prf` with an explicit untrusted-placeholder error. TKT-008's regression
test covers all four entry points. The unsupported legacy constructors
`PS1_prf` and `PHenkin_prf` are also rejected explicitly instead of crashing with
a non-exhaustive `Match`.

**Next action:** audit which of the remaining WIP branches are reachable from the
active surface pipeline; either implement or make the failure explicit and ticket
it.

---

## P1 — Kernel free-variable set heuristic (mitigated at the API boundary)

`NBGCompiler.isKnownSetTerm` treats an unbound `FVar` as a set:

```sml
| NONE => true
```

That is unsound for an open formula: a free class variable `Y` could be a proper
class, yet `ETApp`/`EPack` may accept it as a `Set` witness. The CLI and WebREPL
now enforce a closedness gate on every verified theorem formula (and therefore
reject the known exploit), but direct callers of `NBGSurfaceCompiler` remain
exposed. The clean fix is a Tier-1 kernel edit changing the fallback to `false`
and relying on `ctxProvesSet` for genuine set facts.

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
  `newchecker.prev` and with the full 115-test suite.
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
