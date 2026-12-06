# ASTRA-03: MKTD1, soundness of the rules with respect to a defined class of structures

Status: partial: semantic obstacles identified in ASTRA-07; dedicated rule-by-rule soundness section remains open

## Background

`docs/QUARANTINED_CLAIMS.md`, claim 5: no soundness theorem for the kernel rules was ever proved.
FACTBOOK §2 states the foundational assumption: the axioms of 𝘛 are true in the intended model,
and 𝘍 is the theory of that model. The reflection rules `Omnis` and `Credo` connect levels, and
stratification (FACTBOOK §3) forbids reflective formulas in comprehension and definitions.

Read: `FACTBOOK.md` §2, §3, §6; `docs/models/mktd1_model.tex` (syntax, strata, intended
semantics, calculus); `program/newchecker/05_rules.ML`, `06_definitions.ML` (the rules as coded).

Note (2026-11-30). The operator considers "true in the intended model" too vague: only relative
results can be established. The structures are now defined: `docs/models/mktd1_model.tex`,
section "Semantics" (admissible structures, literal reading of Holds, 𝘍 = Th(M) for a fixed
admissible M), and FACTBOOK §2. Prove the theorem "every derivable statement holds in every
admissible structure" and claim nothing more.

## Task

1. Confirm in the code the two conditions under which the literal reading is well-defined
   (article, paragraph "Well-definedness"): formula and expression metavariables are schematic
   (no binder ranges over expressions), and `Dec` can be read on codes of object-level formulas
   only. If either fails, stop and report: the reading of `Holds(𝘍, ·)` could be circular.
2. Prove, rule by rule, that each primitive rule and axiom of FACTBOOK §3 preserves truth in
   every structure of the class. Group the propositional and quantifier rules; give full detail
   for `Omnis`, `Credo`, `ComprAx`, `TarskiAx`, `SigmaAx`/`ZetaAx`, `CardLessOrderAx`, and the
   unchecked postulates (`thm_loeb`, `thm_second_incompleteness`, 4.01–4.06).
3. Explain exactly where stratification is used: show the liar sentence and a Löb fixed point
   are not formulas that comprehension or `ForaL`/`ExisR` instances accept.
4. Name each place where the coded rule is stronger than the corresponding rule in the reference calculus (positional contexts D6,
   `Cut` removing all copies, theory fixed in axioms D7) and whether soundness still holds.

## Output

A section "Soundness with respect to the structures" in `docs/models/mktd1_model.tex`.
Build with `bash tools/build_models.sh`. No code change.

## Done when

Every primitive rule and axiom has a soundness case or is listed as an open condition.
