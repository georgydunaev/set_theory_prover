# Export of BASE to Rocq

`python3 tools/check_base_in_rocq.py [DIR]` writes the theorems of `base_theorems.ML` as text in the
language of Rocq (formerly Coq), an independent proof checker, and lets `coqc` check them. It is a
second opinion on the proofs: it does not use Poly/ML or `BaseKernel`. Nothing is computed by
"running" the files; Rocq accepts or refuses them. Test: `tests/test_base_rocq.py` (broken copies
must be refused).

| File | Content | Written by |
|---|---|---|
| `base_axioms.v` | language, `mp`, `gen`, the axioms of BASE | `base_rocq.ML`, from `BaseLanguage` |
| `base_rules.v` | the derived rules (`impI`, `allE`, `conjI`, ...) as functions, each proved once from the axioms | hand, in this directory |
| `base_proofs.v` | the theorems | `base_rocq.ML`, from the record made by `base_recorder.ML` |

- `[WHY]` Functions, not kernel steps (operator, 2026-12-14). `BaseKernel` has no hypotheses, so
  each derived rule expands into many kernel steps. A first version exported these steps: 11 MB for
  four theorems. Now a proof has one call for each rule that the source calls.
- What Rocq checks: that the theorems follow from `base_axioms.v`. It does not check the kernel's own
  steps, nor that `base_axioms.v` and the statements say the same as BASE. A reader compares these
  two; `Print Assumptions` after each theorem lists the axioms that it rests on, and the tool refuses
  any that `base_axioms.v` does not declare.
- `inst_term` and `inst_meta` are not declared: a theorem with free names and metavariables is a
  function of them, so an instance is an application. The side condition of `allI` is a type: the
  hypotheses `G` are fixed before `x`.
- Not covered: `base_pairs.ML` and the later files, which use `BaseTrees` and the proof search.
  The `.v` files in `DIR` are output and are not committed.
