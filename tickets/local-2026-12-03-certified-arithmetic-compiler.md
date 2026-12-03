# Finite-data compiler with checked stack invariant

**State:** implemented; final gate tracked by revision certificate; local, not synchronized remotely
**Date:** 2026-12-03

The existing instruction compiler uses Church source syntax and has a written
induction argument, but only sample correctness proofs checked in ODL. Add a
clear finite-tree arithmetic compiler and explicit typed instruction list/VM.
Prove the execution/append law and the compiler's stack invariant in ODL with
no new postulates. The invariant should quantify over every source tree and
initial stack. Keep the existing opcode example as a historical prototype.

Acceptance: generic theorem checks in MKTD2; execution and proof normalization
examples pass; underflow propagates as a typed error; documentation states the
exact source/target and remaining runtime/metatheory/self-compilation limits.
Jech is excluded.

## Implementation evidence

Implemented a finite-tree literal/add compiler, typed Push/Add instruction
lists and explicit success/error VM. executionAppend and compilerCorrect are
generic checked ODL proofs with no postulates. The latter quantifies over every
expression and initial stack. Its sample instance normalizes to reflexivity for
[9,17,23]. Slice am validates code order, proof normalization, stack preservation,
underflow, absorbing errors and the append proof on error states. Documentation
distinguishes this target/theorem from the original opcode prototype and global
runtime/metatheory/self-compilation obligations.

**Done when:** The finite-tree compiler and VM satisfy the generic checked stack invariant, with positive and rejection examples and the kernel gate passing.
