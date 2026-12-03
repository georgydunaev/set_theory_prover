# Align active type, syntax and proof terminology

**State:** resolved locally; not submitted to GitLab
**Date:** 2026-12-03

typetheory.ML contained an obsolete comment claiming types are sets/classes
and x in Class is the foundational typing relation. Its IpTau comment called
Tau a metatheory of Fau. These conflict with FACTBOOK and the model's active
predicate interpretation and fixed-structure Th(M) convention. Comments now
state the active interpretation and retain the old interpretation only as a
historical note. No datatype meaning was silently changed.

The foundations approach inventory and front guide now distinguish MKTD1
sequent proofs from MKTD2 proposition-as-type proof terms. The MKTD2 article
also distinguishes the base type TSet from the library predicate Const "Set".
FACTBOOK section 11 records the cross-representation contract.

Scope excludes Jech.

**Done when:** Active comments and terminology agree with FACTBOOK on predicate types, object membership and the intended theory.
