# Plan 5: one table of axioms instead of one proof constructor per axiom

**Done on 2026-12-31**, way 2 below; approved by the operator on 2026-12-30. The table is `program/mktd1/pedestal/axiom_table.ML`; 31
constructors became `PAxiom_prf of string * 'VARIABLE list`. Two things are simpler than planned:

- The arguments of a row are only names of bound variables, because plan 9 had closed the axioms in the meantime. So their type is checked by
  Standard ML, and no row needs a guard for formulas or class terms.
- `IfDef`, `BinderDef`, `SigmaAx`, `SigmaClassAx` and `ZetaClassAx` take formulas or class terms. They are schemata of definitions
  and stayed constructors, and so did `EncAx`, which has its own table of formers.

The test is `tests/sml_slices/slice_at_axiom_table.ML`: it states every row once more and checks what is refused.

Operator, 2026-12-03: "A pedestal contains a lot of `_prf` constructors for each new axiom. Maybe we
can, again using somehow opaque structures (as for definitions), organise it in a way which allows
to introduce new axioms? Is it a good idea? Is it easy to do? Think."

## The situation

Every axiom of MKTD1A (comprehension, ε-induction, power set, heredity, limitation of size,
pairing, infinity, union, Tarski, global choice, the conditionals, σ/ζ, the cardinal order, the
backup "V is a class-universe", ...) has

- its own constructor in `Prf_p` (`typetheory.ML`),
- a proof builder in `02_globvars.ML`,
- a statement function `..._Stmt_Expression` in `05_rules.ML` or `06_definitions.ML`,
- a function in the signature and the body of `ThmWithPrf` (`07_theorems.ML`),
- a case in each pass over proofs that decides something about the rule: `inference_conclusion`
  (`derive`), `slow_check`, `syntacticVerifyRule`, `InT_guard_rule`, `rule_principle`,
  `axioms_used_by_rule`.

Since 2026-12-13 the other passes (`prev_proofs`, `prf_node_count`, `prf_tree_summary`,
`Prf_isFree`) and the builders `X_prf` need no edit: `tools/gen_proof_passes.py` generates them from
the datatype `Prf_p` (`program/mktd1/pedestal/proof_passes.ML`).

So one new axiom is about 12 edits in 6 files (for example `TarskiAx` appears 10 times in
`07_theorems.ML`). The binder definitions of 2026-12-03 already replaced three such constructors
(`UniqDef`, `ExisUniqDef`, `IotaDef`) by one rule.

## Two different things the question can mean

1. **Open registration** (like `PedestalDefinitions.new_pred_definition`): library code calls
   `new_axiom {...}` and gets a certificate. *Not recommended.* A definition can be checked to be
   conservative; an axiom cannot. Whoever can call `new_axiom` can make the theory inconsistent,
   so the trusted base would no longer be visible in the pedestal sources. The general definitions
   showed the problem: they needed an allowlist inside the pedestal, and were its unchecked
   postulates until they were removed on 2026-12-31.

2. **A closed table inside the pedestal** (recommended): one constructor
   `PAxiom_prf of string * 'VALUE list` (axiom name and the instantiating classes / formulas /
   variables), and one table in the pedestal, fixed at compile time:

   | field | example (Tarski) |
   |---|---|
   | name (= index entry) | `axm_tarski_universes` |
   | layer | core, or extension *e* (see `docs/reference/extensions.txt`) |
   | parameters | none; for comprehension: a binder payload |
   | guard | object-level checks (`is_object_level_fm0`), variable conditions |
   | statement | the existing `..._Stmt_Expression` function |

   Every pass handles `PAxiom_prf` once, by looking the name up in the table. Adding an axiom is
   then one row in one file (principle 7 of AGENTS.md), the list of axioms is visible in one place
   for review, and the core/extension marking (goal 1) is a column of that table instead of a
   separate list. The table is not extensible at run time: the structure is sealed, so the
   library cannot add rows.

## Costs and risks

- Medium-size refactor of the pedestal: about 25 constructors move into the table, every pass loses
  about 25 cases, the proof terms of the library change shape (`PTarskiAx_prf` becomes
  `PAxiom_prf ("axm_tarski_universes", [])`), so the exported proofs and the footprint report
  change.
- Parameters must be typed by hand (a list of values checked by each row's guard), where
  today the SML types of the constructors check them. A wrong row could accept arguments of the
  wrong sort, so every row needs a test in the gate (a slice like slice y).
- Rules with premises (MP, Cut, quantifier rules, Omnis, Credo, InT) stay constructors: they are
  inference rules, not axioms, and the passes treat them differently.

## Recommendation

Do (2), after the current steps (D4 finished, core marking, derivations of union and of the
cardinal order), because the core/extension column would then replace the separate
classification function of goal 1. Do not do (1).

How to tell it is done: `Prf_p` has no constructor per axiom; `grep -c _prf typetheory.ML`
drops by about 25; one file holds the axiom table; the gate passes with a slice that applies every
row once and checks one refusal per guard.
