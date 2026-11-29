# ASTRA-03: MKTD1, soundness of the rules in the intended model

Status: open

## Background

`docs/QUARANTINED_CLAIMS.md`, claim 5: no soundness theorem for the kernel rules was ever proved.
FACTBOOK §2 states the foundational assumption: the axioms of 𝘛 are true in the intended model,
and 𝘍 is the theory of that model. The reflection rules `Omnis` and `Credo` connect levels, and
stratification (FACTBOOK §3) forbids reflective formulas in comprehension and definitions.

Read: `FACTBOOK.md` §2, §3, §6; `docs/models/mktd1_model.tex` (syntax, strata, intended
semantics, calculus); `program/newchecker/05_rules.ML`, `06_definitions.ML` (the rules as coded).

## Task

1. Define the interpretation of a sequent `(T, Γ ⊢ φ)` in the intended model, including
   `Holds(W, S)` (provability in `W`), and the meaning of `FFI`, `IFV`, `Enc`, `eval`.
2. Prove, rule by rule, that each primitive rule and axiom of FACTBOOK §3 preserves truth under
   the foundational assumption. Group the propositional and quantifier rules; give full detail
   for `Omnis`, `Credo`, `ComprAx`, `TarskiAx`, `SigmaAx`/`ZetaAx`, `CardLessOrderAx`, and the
   unchecked postulates (`ThmLoeb`, `ThmSecondIncompleteness`, 4.01–4.06).
3. Explain exactly where stratification is used: show the liar sentence and a Löb fixed point
   are not formulas that comprehension or `ForaL`/`ExisR` instances accept.
4. Name each place where the coded rule is stronger than the ideal one (positional contexts D6,
   `Cut` removing all copies, theory fixed in axioms D7) and whether soundness still holds.

## Output

A section "Soundness relative to the intended model" in `docs/models/mktd1_model.tex`.
Build with `bash tools/build_models.sh`. No code change.

## Done when

Every primitive rule and axiom has a soundness case or is listed as an open condition.
