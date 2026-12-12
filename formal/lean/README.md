# ObeliskModels: Lean 4 sketches of the MKTD1 and MKTD3 reference calculi

A development aid, used only when it helps to get the articles `docs/models/mktd{1,2}_model.tex`
right. It is not cited by the articles and is not a goal of the project. Lean core only.

Build: `bash tools/build_models.sh --lean` (from `set_theory_prover/`); fails on any warning or `sorry`.

`Seq.soundness` reads `Holds` as validity and assumes a model of 𝓕; the articles state the
foundational assumption instead (FACTBOOK §2).

| File | Content | Main results |
|---|---|---|
| `MKTD1/Syntax.lean` | sorts, metalevels, the sort-indexed expression family with quotation/antiquotation | `contract_anti_quote`, `holds_not_objectLevel` |
| `MKTD1/Instances.lean` | syntax assignments satisfying R, variable and quotation instances, literal contexts | `allowedInstance_iff`, `literalContext_admissible` |
| `MKTD1/Sequent.lean` | sequent calculus with `Omnis`/`Credo`, Tarski semantics, `Holds` = validity | `soundness`, `consistent`, `eval_objectLevel` |
| `MKTD1/MK.lean` | extensionality, comprehension schema over `Fm₀`, the same axioms in every theory | `mk_soundness`, `russell` |
| `MKTD3/Syntax.lean` | de Bruijn terms, substitution, `piSort`, `sigmaSort` | |
| `MKTD3/Typing.lean` | reduction, conversion, declarative typing with `transp` | `sigma_over_class_not_prop` |
| `MKTD3/Preservation.lean` | root δ preserving types in a context, propagation through nested function position, first projection and successor | `delta_preservation_iff`, `ElimContext.preserves` |
| `MKTD3/Check.lean` | bidirectional checker with fuel-bounded normalisation | `step?_sound`, `infer_sound`, `check_sound` |
| `MKTD3/Examples.lean` | `#guard` regression tests (capture, shadowing, δ, transport) | `sym_derivable` (uses `native_decide`) |
| `MKTD3/Logic.lean` | logic encodings in the intended model | `orE_iff`, `existsP_iff`, `dnegElim_iff_peirce` |
| `TypeTheory.lean` | the structure of `program/types/typetheory.ML` as one sort-indexed family `Tm : Srt → Type` (twin of `formal/rocq/TypeTheory.v`) | `lvl_up` |

**What these models do not cover** (external report 2026-11-28, GitLab #8108). The soundness
results above are about the fragments formalized here, not about the SML kernels. Not modelled: in MKTD1
the conglomerate types (`Huge_Col`, e.g. `Set`, `Void`), the typed objects `VDec`, the polymorphic
injection `ELOS`, substitution under antiquotation/evaluation, and the kernel definition store;
in MKTD3 named binders (the model uses de Bruijn indices, so `alphaEqEnv` is not modelled). The
two kernel contradictions of that report (#8109, #8110) lay exactly in these parts; the regression
tests are SML slices `l` and `m` of `tools/verify_kernels.sh`.

Check the axioms of a theorem with `#print axioms` (e.g. `check_sound` uses only `propext` and `Quot.sound`).
