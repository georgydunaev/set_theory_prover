# ASTRA-04: MKTD1, conservativity of each definition form

Status: done 2026-12-05: docs/models/mktd1_model.tex, section "Conservativity of definitions" (five forms, one proof by translation; the allow-listed general definitions are axioms, each shown valid under R; no missing check needed, one to make explicit: Dec in is_object_level_*).

## Background

`docs/QUARANTINED_CLAIMS.md`, claim 8: the website said definitions are conservative because the
kernel checks them. The checks (closed right-hand side, no circularity, matching parameters,
object-level body) do not by themselves prove conservativity.

Read: FACTBOOK §3 ("Unchecked postulates", "Other definitions", "Predefined symbols",
"Stratification"); `program/newchecker/06_definitions.ML` (`KernelDefinitions`,
`general_definition_allowlist`, `is_object_level_fm0`); `docs/models/mktd1_model.tex`.

## Task

1. List every definition form the store accepts (predicate symbol, class-term symbol, binder
   definitions such as `!` and `∃!`, the class conditional (rule `IfDef`, D12),
   `new_general_definition`).
2. For each form, prove on paper that adding the definition is conservative and eliminable over
   the theory without it (translation that removes the symbol, and preservation of derivations),
   or show why it is not.
3. State the exact conditions the proofs use. Compare them with the checks the code makes, and
   list every condition the code does not check.
4. Treat `new_general_definition` separately: it emits a theorem with no check, so it is an axiom.
   For each allow-listed name, say whether it is in fact a conservative definition or a genuine
   new axiom.

## Output

A section "Conservativity of definitions" in `docs/models/mktd1_model.tex`, plus, if the code
misses a needed check, a short list of proposed checks (no kernel edit in this task).
Build with `bash tools/build_models.sh`.

## Done when

Each form has a paper proof or a counterexample, and each missing check is named.
