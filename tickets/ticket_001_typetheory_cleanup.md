# Ticket 01: `typetheory.ML` `VTyVa` Retirement and Canonical `TyVariable_id` / `TClass` Audit

- **Ticket ID**: `TKT-001` (`ticket_001_typetheory_cleanup`)
- **System**: `MKTD1-framework` / `MKTD1-system` / `MKTD1-theory`
- **Status**: CLOSED / VERIFIED

## Summary

1. **Historical `VTyVa` Preservation**:
   - Verified that all deprecated `VTyVa` constructors and pattern-match branches remain commented out (preserving historical comment blocks per repository policy) in:
     - `program/types/typetheory.ML` (lines 439-444, 468-472)
     - `program/newchecker/03_printers.ML` (lines 668-670, 1328-1337, 1445-1455)
     - `program/newchecker/04_subst.ML` (lines 375-382)
     - `program/types/foundations.ML` (lines 866-874)
2. **Canonical `TyVariable_id` / `TClass` Representation**:
   - Documented in `docs/MKTD1_KERNEL_AUDIT.md` how `TyVariable_id (v, TClass)` and `LVariable_id v` provide the canonical binder representation across `program/types/typetheory.ML` and `program/newchecker/01_core_ast.ML`..`09_entries.ML`, with `mk_tyvar_large_obj` in `05_rules.ML` handling `ForaR` and `ExisL` variable injection directly into `VClass (CEVar y)` / `VTruth (EVar y)`.
3. **Conservative Definition & Grothendieck Universe Helpers**:
   - Added `lookup_formula` and `def_count` to `KERNEL_DEFINITIONS` in `program/newchecker/06_definitions.ML`.
   - Added named conservative definition rule wrappers in `ThmWithPrf` (`program/newchecker/07_theorems.ML`).
   - Added general Grothendieck Universe projection and introduction helpers (`universe_def_at`, `universe_elim_all6`, `universe_elim_omega_in`, `universe_elim_transitive`, `universe_elim_hereditary`, `universe_elim_powerful`, `universe_elim_tight`, `universe_elim_pairful`, `universe_intro`) in `program/types/universe_definitions.ML`.
