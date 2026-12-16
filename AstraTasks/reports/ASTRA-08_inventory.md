# Review of the existing MKTD2 additions

Source baseline: `86917a5`. This inventory describes implementation and dependencies; it does not establish mathematical soundness. The user requests preservation of meaningful work and cleanup rather than further feature expansion.

| Addition | Purpose and implementation | Existing consumers and checks | Recommendation |
|---|---|---|---|
| Propositional `Transport` | Substitute equal terms in a proposition; syntax, evaluator and checker in `program/mktd3/dependent_*.ML`; closed equality proofs in `program/mktd3/library/verified_theorems.ML`. | The library uses `equalityProof` for symmetry, transitivity, substitution and both projection congruences. `slice_ae_mktd2_transport.ML` checks formation, computation, neutral evidence, substitution, rejection of large elimination and the five closed proofs. | Keep the current implementation; document its rule and limits in the model's M2 review subsection. Removing it would invalidate dependent proofs or restore postulates. |
| Lists and list recursion | Finite data for instruction streams, implemented throughout syntax, parsing, substitution, evaluation, typechecking and printing. | `examples/bootstrap/instruction_compiler.odl`, the serialized bytecode runner, `slice_ah_lists_bootstrap.ML`, `tests/test_odl_bytecode.py`. | Keep; consolidate reduction rules without changing evaluation strategy or budgets. No general inductive declarations are implied. |
| Full normalization and inspection | Inspect a checked normal form, type and result kind; `dependent_eval.ML` and `dependent_computation.ML`. | ODL inspection and computation examples; `slice_ag_mktd2_normalization.ML` checks scope, fuel, discarded arguments and output rechecking. | Keep; document the difference between eager execution and normal-order normalization. A successful bounded computation is not a normalization theorem. |
| Sums and finite binary trees | Represent errors, finite syntax and proof trees; constructors and recursors in the dependent modules. | Typed and certified propositional checker and certified arithmetic compiler; `slice_ai_sum_tree.ML`, `slice_aj_typed_checker.ML`, and bootstrap boundary tests. | Keep as fixed data types. MKTD2 data constructors are retained. The user selected renaming NBG disjunction to TOr; callers and its source documentation are updated. |
| ODL module loader and bootstrap tools | Elaborate sequential closed declarations and execute checked examples; `odl_module.ML`, `examples/bootstrap/`, `tools/run_odl*`, and the four bootstrap/computation documents. | The compiler facade, CLI, finite compiler and K/S/MP checker; module, bytecode and proof boundary tests. | Keep the working interfaces and documents. Add module contracts and a source map; do not expand toward full self-hosting during cleanup. |

## Decisions and limits

- Preservation follows the user's instruction; it is not retrospective approval of every mathematical claim. Nothing is hidden, reverted or deleted by this review.
- `docs/reference/models/mktd2_model.tex` owns mathematical rules and the M2 proposal. `PROJECT.dev.md` owns commands; module sidecars own implementation invariants. The four existing bootstrap documents retain their distinct tutorial, correctness-contract, computation-contract and future-proposal purposes.
- Existing paper proofs of semantic soundness, normalization and source/target fidelity remain open work. Neither regression tests nor this inventory discharge them.
- The M2 subsection compares Prop-only transport with full J, states closed terms for the five library uses and limits its confluence discussion to beta plus transport. No kernel behavior change is needed for that documentation.

Validation: both model articles build with the existing TeX Live 2024 installation and mathpartir dependency. Baseline and post-change kernel gates each passed the same 51 checks. This is implementation regression evidence, not a proof of semantic soundness.
