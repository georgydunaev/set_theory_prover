# Cross-Repository Audit 2026-11-24: Most Important Problems

Scope: `set_theory_prover`, `obeliskproofassistant.github.io`, `foundations`.
Baseline commits: `set_theory_prover@c4ed8b7`, `obeliskproofassistant.github.io@2beb2f5`, `foundations@2cbbc9c`.
Every claim below was checked against the code or by running it on 2026-11-24. "Confirmed" means it was
reproduced; "Suspected" means it is backed by code reading and still needs a minimal counterexample.

Priority order follows Operator Principle 2 (kernel soundness and architecture before surface work).

| # | Repo | Problem | Severity | Ticket |
|---|------|---------|----------|--------|
| P1 | set_theory_prover | MKTD2 type checker accepts non-types as types; `Refine` collapses universe levels | Critical (soundness) | STP |
| P2 | set_theory_prover | MKTD1 LCF boundary not sealed; redundant `VUniverseAx` still in TCB and used; no axiom-footprint report | Critical (trust) | STP |
| P3 | all three | Five independent "kernels" (SML MKTD1, SML MKTD2, `lcf.ML`, `obelisk_kernel.py`, browser JS) with no single declared TCB | High (trust / architecture) | STP |
| P4 | all three | No CI anywhere; kernel load is never run automatically; `generated/` and the PDF are not gated on a passing kernel | High (process) | STP |
| P5 | foundations | Python "formalizations" that verify nothing (hard-coded `True`, finite toy checks, placeholder ticket stubs) | High (integrity) | foundations |
| P6 | foundations | Monograph theorem statements are hand-transcribed from the kernel; no generated link, so drift is undetectable | High (architecture) | foundations |
| P7 | site | 546 broken footer links in `generated/symbols/` and `generated/proofs/` (`symbol_pages.ML` uses root footer) + 7 dead links in `points_of_view.html` + missing link-check tool | High (user-visible) | site |
| P8 | site | Site test suite is red (8 failures in 3 modules), including a real double-escaped `\\unicode` MathJax bug | Medium | site |
| P9 | site | 15 MB / 7.5 MB single pages, byte-identical duplicates (`output.html` = `manual.html`), 131 MB `generated/` committed on every regeneration | Medium (UX / repo health) | site |
| P10 | foundations | 15 orphan `.tex` files, unrelated thesis in the same repo, scope sprawl (PDE / Schroedinger chapters in a foundations monograph) | Medium | foundations |
| P11 | all three | Stale `/hostramdisk` paths (27 / 41 / 5 files) incl. regeneration commands baked into generated provenance headers | Low-Medium (hygiene) | STP |

---

## P1. MKTD2 dependent type checker: missing sort checks (Confirmed)

File: `program/dependent_typechecker.ML`, `infer`.

```sml
| Pi (x, a, b) => ... case (sortA, sortB) of
      (Universe i, Universe j) => Universe (Int.max (i, j))
    | _ => Universe 0            (* silently accepts non-types *)
| Sigma ...  (same fallback)
| Refine (x, a, p) => ... Universe 0   (* ignores the level of a *)
| Lam (x, a, body) => let val _ = infer ctx a ... (* a is never required to be a type *)
```

Reproduction (run 2026-11-24, `poly -q --use` with `dependent_syntax/eval/typechecker.ML`):

```
Pi (x : 0) -> Nat                      : Type 0     (domain is the numeral 0)
Sigma (x : Nat) . 3                    : Type 0
Lam (x : 0) . x                        : Pi (x : 0) -> 0
Refine (x : Universe 0 | 0 = 0)        : Type 0     (a type of small types inside Type 0)
Refine (x : TClass | 0 = 0)            : Type 0     (TClass itself is Type 1)
```

Why it matters:
- A dependent type theory is only as sound as its formation rules. Accepting `0` as a domain means the
  checker no longer distinguishes terms from types; the 216 "derived" theorems are checked by a judgment
  that is weaker than the one documented.
- `Refine(x, Universe 0, p) : Universe 0` is the Type:Type pattern (Girard / Hurkens). It is latent today
  only because `Refine` has no introduction or elimination rule in `check`; adding one (planned for the
  surface compiler, #8006) would make the paradox reachable.
- Additional TCB growth in `dependent_eval.ML`: the evaluator rewrites `In t (Refine ..)`, `In t EmptySet`,
  `In t V`, `And True x`, `Or False x`, `Pair` to `DunaevPair`. These are axioms hidden inside conversion.
- `globalTheoremContext` (`verified_theorems.ML` lines ~60-140) postulates 34 `ax_*` / `plan_*` constants
  (e.g. `ax_on_intro`, `ax_ord_succ_set`, `plan_regularity`) and many uninterpreted constants (`Card`,
  `Universe`, `Union`, ...). `countProofKinds` reports `derived=216 definitional=16 axiomatic=7 total=239`,
  but "derived" theorems may depend on postulates that are not MK axioms. Closed ticket #8018 asked to
  replace the `plan_*` shortcuts; they are still present.

Fix plan:
1. `infer`: require `whnf(infer a)` to be `Universe i` or `TProp` for `Pi`, `Sigma`, `Lam`, `Let`, `Refine`;
   raise `TypeError` otherwise. `Refine (x, a, p)` lives in the universe of `a`.
2. Add `tests/sml_slices/mktd2_negative_formation.ML` with the five terms above as `= rejected` assertions
   (Kernel Invariant 5, exact assertions).
3. Move the evaluator rewrites into named, typed constants with explicit computation rules listed in one
   place (`dependent_eval.ML.dev.md`), or remove those that are not definitional unfoldings.
4. Per-theorem axiom footprint: walk each `proofProgram`, collect free `Const` names that resolve to
   `ax_*` / `plan_*` entries, print the table, and fail the build if a `Derived` theorem uses a `plan_*`.
5. Re-run the 239-record load-time check; record which theorems break.

## P2. MKTD1 kernel: LCF boundary and axiom base (Confirmed by reading; forging test still to write)

- `newchecker/07_theorems.ML:77`: `structure ThmWithPrf(*TMP :>ThmWithPrf *)=` with
  `type Thm = Stmt.Expression * Prf`. The opaque ascription is commented out, so any SML code can build
  `(anyStmt, anyPrf) : Thm`. The file's own comment says `:>` "is needed here to avoid the fatal direct
  access to the type Thm".
- Mitigation exists only where code explicitly calls `Thm.checkPipeline (Thm.prf th)` and compares statements
  (`def_generators.ML:172`, `universe_definitions.ML:1851, 2081`). Entry metadata in `types/entries.ML`
  says "verified by Thm.checkPipeline and Thm.slow_check" in free-text comments; that string is not evidence.
- Primitive axiom constructors accepted by `derive`: `PComprAx`, `PEpsIndAx`, `PHeredityAx`, `PLeftInSoundAx`,
  `PRightInSoundAx`, `POmegaSetAx`, `PPairSetAx`, `PPowSetAx`, `PSizeLimAx`, `PCardLessOrderAx`,
  `PIfTrueAx`, `PIfFalseAx`, `PVUniverseAx`, plus reflection rules `Credo` / `Omnis`.
  - `PVUniverseAx_prf` ("V is a universe") is derivable (`v_universe_thm_proof`) yet still a primitive,
    and `universe_definitions.ML:~2204` derives 11 structural lemmas for `V` by `MP` with
    `Thm.VUniverseAx ()` (documented in `docs/MKTD1_KERNEL_AUDIT.md` section 5.5). Those 11 lemmas therefore
    rest on a redundant axiom instead of the proved theorem.
  - `PCardLessOrderAx_prf` (`|A| < |B|` iff `A < B`) is a theorem of MK + global choice, added as an axiom.
  - Entry list contains `AxmSoundnessOfBaseTheory`, `AxmSoundnessOfFullTheory`,
    `AxmCompletenessOfFullTheory`, `AxmTarskiUniverses`, `AxmUniversalClassIsUniverseBackup`: each needs an
    explicit statement of whether it is a kernel rule, a metatheorem, or a display-only remark.
- `Credo` (`05_rules.ML:1028`): from `F, [] |- Holds(S)` conclude `S` for any statement `S` (any theory).
  Sound only if every `Holds(S)` atom provable in `F` comes from `Omnis` or from a consistent `F`. The
  stratification note (`generated/metatheory.txt`) covers comprehension only; it does not discuss
  `Holds` under quantifiers / `ForaR`/`ForaL` instantiation of antiquoted variables inside `S`.

Fix plan:
1. Re-enable `:>` for `ThmWithPrf` (or wrap `Thm` in an abstract datatype); fix every compile error by
   routing through rules. Add a negative test that `(stmt, prf) : Thm` no longer type-checks.
2. One registry pass over `entry_registry`: for each theorem entry, `derive (prf th)` must equal its
   statement; delete the free-text "verified by" claims or generate them from the pass result.
3. Rewrite the 11 `V` lemmas to use `v_universe_thm_proof ()`; then remove `PVUniverseAx_prf` from
   `derive` (keep the code commented, Principle 6). Decide for `PCardLessOrderAx_prf`: derive it or
   document it in `FACTBOOK.md` as an intentional extra axiom.
4. Axiom-footprint printer for MKTD1 (`Prf` walk) with the same table as P1 step 4.
5. Write `docs/REFLECTION_RULES_SOUNDNESS.md`: precise side conditions for `Credo`/`Omnis`, with a test
   that `Credo` rejects a `Holds` atom introduced by `ForaL` on a non-closed quoted statement.

## P3. Kernel proliferation (Confirmed)

| Component | Claims |
|-----------|--------|
| `program/newchecker/*.ML` (MKTD1) | sequent kernel |
| `program/dependent_typechecker.ML` + `nbg_compiler.ML` (MKTD2) | dependent kernel |
| `program/lcf.ML` | "Sealed Milner LCF Theorem-Without-Proof Kernel" |
| `obelisk_kernel.py` (repo root) | "The Trusted Computing Base (TCB) for the Obelisk Proof Assistant" |
| site `js/obelisk_engine.js` / `obelisk_repl.js` | client-side "bidirectional kernel type-checker", prints `[OK] COMPILATION SUCCEEDED: All proof terms deterministically type-checked` |

They have different syntax and rules; none is checked against another. A visitor to `repl.html` sees a
success message from a JavaScript re-implementation, not from the SML kernel.

Fix plan: declare the TCB in `FACTBOOK.md` (MKTD1 = `newchecker/`, MKTD2 = `dependent_typechecker.ML`);
rename/move `obelisk_kernel.py` to `probably-outdated/` or mark it "untrusted teaching model"; change the JS
REPL message to "parsed and type-checked by the in-browser preview checker (not the kernel)" and link the
`theory_db.json` entries that the SML kernel actually verified; mark `lcf.ML` as an experiment.

## P4. No CI, no gate between kernel and published artifacts (Confirmed)

- No `.gitlab-ci.yml` or `.github/workflows` in any of the three repos.
- Full MKTD1 load measured on 2026-11-24: about 6 min wall / 10 CPU-min (most of it in `eq_subst` congruence
  generation). MKTD2 load: under 2 min. Nobody runs either automatically.
- `generated/` and `foundations.pdf` on the site are committed by agents; build stamps record a source hash,
  but nothing proves the kernel passed at that hash.

Fix plan: GitLab CI job (local runner) in `set_theory_prover`: MKTD2 load, MKTD1 load (detached, 15 min
limit), negative-test slices, then `export_theory_db.ML`; emit `generated/KERNEL_PASS.json` with hash, date,
counts. Site CI checks that `KERNEL_PASS.json` hash equals the build-stamp hash in `generated/`. Cache or
memoize `eq_subst` congruence theorems (or move them to an opt-in slice) so the default load fits 2 min.

## P5. foundations: Python code that claims verification but verifies nothing (Confirmed)

- `foundations/classes.py:510` `eval_tight_universe_indexed_union_closure()` "verifies Items 3.68 and 3.69";
  it checks one finite example in `V_3` and sets `v_is_universe_369 = True` as a literal.
- `implementation_ticket_7329.py` + `tests/test_implementation_ticket_7329.py`: placeholder class whose
  `process()` returns `"expected_output"`; the test asserts exactly that string.
- Commit messages such as "Add Python and SML formalization of U = V_{U cap On}" describe finite Python checks
  as formalization. `run_tests.py`: 292 tests, all pass, so the green suite gives false assurance.

Fix plan: classify every function in `foundations/*.py` as (a) finite illustration, (b) executable model
check, or (c) dead/placeholder; rename (a) to `illustrate_*`, delete (c) (`git rm`, history keeps it),
strip "verifies"/"formalization" wording; point the monograph to the SML kernel entry for the real proof.
Add a test that greps for literal `= True` assignments named `*_proven`/`*_ok`/`*_369` etc.

## P6. foundations: theorem statements are hand-copied from the kernel (Confirmed)

Recent commits ("Document statement-exact 3.66 ...", "statement-exact Dunaev pair projection theorems")
retype kernel statements into `.tex`. No file in the monograph is generated from `set_theory_prover`.
Fix plan: `export_theory_db.ML` additionally writes `generated/latex/<EntryId>.tex` (statement only, with
provenance header); `foundations` `\input`s those via a `\kernelstmt{EntryId}` macro with a fallback when
the file is missing; a test compares every `\kernelstmt` id against `theory_db.json`.

## P7. Site: broken links (Confirmed)

- `program/symbol_pages.ML` lines 2673, 2833, 2931 append `html_footer` (= `make_html_footer ""`,
  `html_generator.ML:3588`) to pages written into subdirectories; they need `html_footer_sub`
  (`make_html_footer "../"`). Result: 150 pages in `generated/symbols/` and 32 pages in `generated/proofs/`
  (16 `item-F.*`, 16 `Form*`) link `changelog.html`, `symbols.html`, `glossary.html` relative to the wrong
  directory: 182 pages x 3 = 546 broken links. Pages written by `html_generator.ML` itself are correct.
- `points_of_view.html` links 7 pages that are not generated: `generated/proofs/{AxmGoedelCodingRoundtrip,
  DefFiniteOrdinalsOmega, DefIsFamily, DefIsFunction, DefKuratowskiOrderedPair,
  DefTransfiniteRecursionOperator, ThmDunaevOpairInjective}.html`.
- `BUGREPORT.html` and `docs/*.html` contain `file:///botworkspace/...` links and links to `../program/...`.
- `PROJECT.dev.md` names `tools/check_html_links.py` as the verification command; the file does not exist.
  `tests/test_web_links_and_anchors.py` passes, so it does not cover `generated/proofs/`.

## P8. Site: red test suite (Confirmed)

`python3 -m unittest` per module (pytest is not installed): failures in
`test_latex_rendering` (2: missing `μ_` in four-theory section; double-escaped `\\unicode` in HTML),
`test_proof_regression` (5: `Fm.FFI` quoting form, `x:Variable` vs `x:Name`, nbg subpage count 239 vs 225,
3.69 proof constructor name, missing "Löb" text), `test_site_shell_invariants` (1: informal "First-order"
wording in `points_of_view.html:298`). Each must be triaged as "generator bug" vs "stale expectation"; the
`\\unicode` one is a real rendering bug.

## P9. Site: page weight and duplication (Confirmed)

`generated/variant2.html` 15.4 MB, `generated/nbg_library.html` 15.4 MB, `generated/proofs/index.html` 7.7 MB,
`output.html` = `manual.html` (identical md5, 7.5 MB each), `variant1.html` 7.5 MB, `manual_the_rest.html`
7.5 MB, `sections/sec-3.html` 6.2 MB. `generated/` is 131 MB, `.git` 67 MB and grows with each regeneration.
Fix: one canonical page per content with redirects/aliases; split by section; stop emitting identical files;
consider not committing large duplicates (or publish via Pages artifact).

## P10. foundations: repository structure (Confirmed)

Orphan `.tex` (not `\input` anywhere): `010_ordered_pairs.tex` (duplicate topic of `070_ordered_pair.tex`),
`025_unified_descriptors.tex`, `035_unified_type_semantics.tex`, `040_partial_functions.tex`,
`050_descriptor_systems.tex`, `050_unified_interface.tex`, `100_classes.tex`, `200_relations.tex`, `MYTREE.tex`,
`sections_5_6_and_presentation_completion.tex`, `test.tex`, `unfinished_sections_completions.tex`
(closed #8019 said it was integrated), `wanted_but_forgot_completions.tex`; `thesis_schrodinger.tex` is a
second manuscript. Chapters 230-310 (analysis, PDE, Schroedinger semigroups, differential geometry) sit in a
foundations monograph. `001_foundations.tex:483` conditionally inputs `../THESIS/TEX/AcademicWriting.tex`
(banned project). The build itself is clean: 0 LaTeX errors, 0 undefined references, 51 overfull boxes.

## P11. Stale `/hostramdisk` references (Confirmed)

Files mentioning `/hostramdisk`: set_theory_prover 27, foundations 41, site 5 (+ generated files). Most
important: regeneration commands inside generator output headers (`html_generator.ML` lines 2995, 3674, 3777,
3919, 4298; `nbg_html_generator.ML` 1064, 1295, 1315), `PROJECT.dev.md` commands in all three repos,
`tools/kernel_integrity_gate.py`, `js/obelisk_repl.js`. Since 2026-11-23 these paths are banned and empty.
