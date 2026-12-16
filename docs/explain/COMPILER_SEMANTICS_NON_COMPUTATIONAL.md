# Proof checking and computation in Obelisk

This historical filename is retained for existing links. The earlier global
claim that Obelisk never executes code or produces instructions is superseded
by the executable ODL bootstrap. The mathematical library remains classical.

## Proof checking and execution

MKTD1 checks explicit sequent derivations. MKTD3 checks dependent proof terms.
The `ObeliskCompiler` reporting facade and executable runner share `ODLModule`:
every declaration is checked before any entry is run. The declaration report lists types. The numeric interpreter applies checked terms to input, and the extraction backend translates residual computations to standalone Standard ML. Earlier definitions are transparent and
dependent annotations are preserved. Duplicate, recursive and forward
references are rejected.

The pure core has Nat, List, Sum and Tree with structural recursion, dependent
functions and pairs, and equality transport into Prop. It can compute data,
proofs and functions. Checked ODL programs already implement explicit instruction
compilers/VMs and a proof-producing implicational checker. File input/output
remains in external adapters; the SML runtime remains trusted.

## Normalization and classical principles

These are different questions:

1. Does a particular input pass the type checker?
2. Does a specified reduction relation terminate for all well-typed terms?
3. Are closed normal forms of a chosen data type constructor values?

Opaque constants have no computation rules. In a calculus already known to
normalize for open terms, replacing finitely many opaque constants by fresh
variables gives the usual preservation argument for that inert extension.
This does not prove that the full MKTD3 implementation normalizes. An opaque
constant of a data type can leave a closed neutral value, but its presence does
not prevent every other program from computing.

In particular, excluding choice and excluded middle does not guarantee
unrestricted mathematical definition normalization. The comprehension
presentation admits a self-exposing proposition whose delta expansion repeats
beneath conjunction. [bootstrap/COMPUTATION_CONTRACT.md](bootstrap/COMPUTATION_CONTRACT.md) gives the
counterexample and distinguishes full computational normalization from bounded
mathematical definition exposure. Exhaustion is an explicit failure.

The library signature declares classical and choice principles explicitly.
The bootstrap's generic equality, checker and compiler proofs use an empty
external signature; no such postulates are needed for those programs.
A Prop existential is impredicatively encoded and does not provide a data
projection. A strong Sigma carries a witness and its certificate.

## Checked bootstrap results and limits

The certified propositional checker returns an error or a proof of its exact
requested formula under every atom valuation. The finite-tree arithmetic
compiler has a checked theorem preserving every initial stack beneath the
computed result. [bootstrap/BOOTSTRAP_CORRECTNESS.md](bootstrap/BOOTSTRAP_CORRECTNESS.md) states the
precise types and their relative meaning; [bootstrap/BOOTSTRAP.md](bootstrap/BOOTSTRAP.md) gives
executable commands and the JSON proof format.

These are hosted fragments running under SML. The full MKTD1 and MKTD3 kernels
are not yet written in ODL, and no compiler has compiled itself. Global typing
soundness, the full reflective model, general normalization and runtime
correctness remain distinct obligations in the [self-hosting plan](bootstrap/SELF_HOSTING_PLAN.md).
Native execution of extracted entries and proof-checking complexity are separate questions. Conversion cost and resource limits must be accounted for explicitly.
