# Export of BASE to Rocq

`python3 tools/check_base_in_rocq.py [DIR]` writes all theorems of BASE as text in the language of Rocq
(formerly Coq), an independent proof checker, and lets `coqc` check them; about two minutes. It is a
second opinion on the proofs: it does not use Poly/ML or `BasePedestal`. Nothing is computed by
"running" the files; Rocq accepts or refuses them. Test: `tests/test_base_rocq.py` (broken copies
must be refused).

| File | Content | Written by |
|---|---|---|
| `base_axioms.v` | language, `mp`, `gen`, the axioms of BASE | `base_rocq.ML`, from `BaseLanguage` |
| `base_rules.v` | the derived rules (`impI`, `allE`, `conjI`, ...) as functions, each proved once from the axioms | hand, in this directory |
| `base_proofs.v` | `base_theorems.ML`, `theories/basic.base`, `theories/pairs.base` | `base_rocq.ML` |
| `base_library_proofs.v` | the other files of `theories/` (`BaseFiles.library`) | `base_rocq.ML` |
| `base_inference_proofs.v` | `base_inference.ML` | `base_rocq.ML` |

`base_rocq_files.ML` lists the theorems and definitions of each file. The proofs come from the record that
`base_recorder.ML` makes: it wraps the pedestal, `BaseDeduction`, `BaseTrees` and the sequents of the proof
search (`ClassSequents`), so the files with the theorems are loaded unchanged. A new file with theorems needs
a line in `base_rocq_files.ML` and in `FILES` of the tool.

- `[WHY]` Functions, not pedestal steps. `BasePedestal` has no hypotheses, so
  each derived rule expands into many pedestal steps. A first version exported these steps: 11 MB for
  four theorems. Now a proof has one call for each rule that the source calls.
- `step_<n>` are lemmas that have no name in the source: a derivation without hypotheses that is used, or a
  theorem that the source never names. `[WHY]` Written once and cited, a shared proof is not repeated.
- Definitions of BASE are Rocq definitions. `[WHY]` Written out, the statements about pairs and coded formulas
  are too long to read or check. Rocq unfolds them itself.
- Renamed: `forall` and `exists` of `base_inference.ML` are keywords of Rocq, so they are `forall_code`
  and `exists_code`.
- What Rocq checks: that the theorems follow from `base_axioms.v`. It does not check the pedestal's own
  steps, nor that `base_axioms.v`, the definitions and the statements say the same as BASE. A reader compares
  these three; `Print Assumptions` after each theorem lists the axioms that it rests on, and the tool refuses
  any that `base_axioms.v` does not declare. No exported proof rests on
  `global_choice`. The theorems of the pages that only restate an axiom, such as `global_choice` itself, are not exported again.
- `inst_term` and `inst_meta` are not declared: a theorem with free names and metavariables is a
  function of them, so an instance is an application. The side condition of `allI` is a type: the
  hypotheses `G` are fixed before `x`.
- In a recorded session, do not bind a theorem at top level: Poly/ML would print its whole proof.
  The `.v` files in `DIR` are output and are not committed.
