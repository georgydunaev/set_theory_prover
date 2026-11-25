# ObeliskModels: Lean 4 formalisation of the ideal MKTD1 and MKTD2

Companion of `docs/models/mktd1_model.tex` and `mktd2_model.tex` (section "Lean formalisation"
in each). It formalises the *ideal* models, not the SML code. Lean core only, no Mathlib.

Build: `bash tools/build_models.sh` (from `set_theory_prover/`); it fails on any error, warning or `sorry`.

| File | Content | Main results |
|---|---|---|
| `MKTD1/Syntax.lean` | sorts, metalevels, the sort-indexed expression family with quotation/antiquotation | `contract_anti_quote`, `holds_not_objectLevel` |
| `MKTD1/Sequent.lean` | sequent calculus with `Omnis`/`Credo`, Tarski semantics, `Holds` = validity | `soundness`, `consistent`, `eval_objectLevel` |
| `MKTD1/MK.lean` | extensionality, comprehension scheme over `Fm₀`, the same axioms in every theory | `mk_soundness`, `russell` |
| `MKTD2/Syntax.lean` | de Bruijn terms, substitution, `piSort`, `sigmaSort` | |
| `MKTD2/Typing.lean` | reduction, conversion, declarative typing with `transp` | `sigma_over_class_not_prop` |
| `MKTD2/Check.lean` | bidirectional checker with fuel-bounded normalisation | `step?_sound`, `infer_sound`, `check_sound` |
| `MKTD2/Examples.lean` | `#guard` regression tests (capture, shadowing, δ, transport) | `sym_derivable` (uses `native_decide`) |
| `MKTD2/Logic.lean` | logic encodings in the intended model | `orE_iff`, `existsP_iff`, `dnegElim_iff_peirce` |

Check the axioms of a theorem with `#print axioms` (e.g. `check_sound` uses only `propext` and `Quot.sound`).
