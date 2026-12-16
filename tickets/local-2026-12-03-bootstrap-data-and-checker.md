# Extend bootstrap representations toward an ODL checker

**State:** partial: executable pilots implemented; full hosting is paused pending separate feature approval; GitLab #8139 (open)
**Date:** 2026-12-03

Depends on computation-contract and full-normalization. Specify readable finite syntax and proof representations and an explicit target instruction list with error outcomes. Separate a propositional pilot from full MKTD1 and MKTD2. General compiler correctness, complete source coverage and eventual self-compilation are separate acceptance milestones; the existing Church arithmetic compiler is only a prototype. Follow docs/want/SELF_HOSTING_PLAN.md and link existing inductive datatype tickets TKT-028/TKT-608 without importing their completion claims.

Jech is excluded. Record implementation evidence and remaining obligations separately.

## Implementation evidence

Added the fixed strictly positive List type and dependent structural recursor, explicit ODL instruction-list mktd3/compiler/VM, JSON opcode output, and an ODL K/S/MP proof checker. Slice ah checks universes, recursion, malformed data, underflow, bad opcodes, requested conclusions and invalid MP. docs/reference/bootstrap/BOOTSTRAP_CORRECTNESS.md gives mathematical proofs for constructor-generated trees. General inductive declarations, parametricity of the Church proof representation, machine-checked general correctness and full MKTD1/MKTD2 hosting remain open as specified by SELF_HOSTING_PLAN.md.

Targeted suites: slice ag 27/27 and slice ah 25/25. The final gate certificate records validation of the committed source revision.

The serialized boundary is implemented by tools/run_odl_bytecode.py. It performs
only input validation and invokes the ODL VM; success is checked inside the ODL
module. Python boundary tests cover compiler output round-trip, underflow,
unknown opcodes, persistent failure, invalid JSON element types and paths with
spaces. This does not change the remaining full-hosting obligations above.


The later typed-proof-bootstrap and certified-checker tickets replace the current
JSON acceptance path with finite Sum/Tree syntax and a proof-producing checker.
Church parametricity is no longer an obligation for that new path; it still
applies to the retained historical Church prototype. The certified arithmetic
compiler also supplies a general checked stack invariant for its distinct
finite-tree/typed-instruction target. Full hosting, general inductive schemas,
and global metatheory remain open.

**Done when:** Each hosting milestone has a checked implementation and its own acceptance evidence; pilot execution alone does not close full hosting.
