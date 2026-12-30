# PLAN 16: the Lebesgue integral and L² in `texts/integration/`

Operator, 2026-12-30: confirmed; agents may work on it in parallel. Begun by AgentG, finished by AgentM. It serves #18 (section 2.3 of the notes Functional Analysis 1)
and #19 (the thesis needs L²(R^d) and Fubini's theorem).

## Approach

The integral is defined by series of simple functions (Daniell, Mikusiński), not by measures: no σ-algebra, no outer measure and no value ∞.
`texts/integration/base.obt` has the definitions. For K^d the simple functions L are the Lipschitz functions that vanish outside a bounded set:

- `texts/analysis/integral.obt` integrates them for d = 1.
- If f(x, y) is in L, then so are f(x, ·) and the function that integrates out y, so K^d follows by induction on d.
- The condition on falling sequences is needed for d = 1 only (`interval_chain` in `mean_value.obt`). A product has it from its factors.

An element of L² is a class of functions, a padded predicate as in `texts/numbers/predicates.obt`, since MKTD3 has no quotient types.

## Steps

State of 2026-12-30: all six steps are proved. Where:

- steps 1 to 4: `texts/integration/`, up to `tonelli.obt` and `power_orders.obt`;
- step 5: `measurable.obt`, `l2_complete.obt`, `l2_dense.obt` for real functions; `l2_hilbert.obt` and `l2_power_space.obt` for the classes, real and complex;
- step 6: `l2_multiplier.obt`, `l2_pulled.obt`, and `texts/schroedinger/l2_perturbation.obt`.

| Step | Statements | Main point |
|---|---|---|
| 1 | The integral does not depend on the series; it is linear and monotone; \|f\| is integrable with f | if Σ s_n(x) >= 0 where the series converges absolutely, then Σ I(s_n) >= 0: the negative part of s_1 + ... + s_N + \|s_(N+1)\| + ... + \|s_(N+k)\| falls to 0 |
| 2 | Null sets; Beppo Levi, Fatou, dominated convergence (2.3.6 to 2.3.8); L¹ is complete | one series from countably many, by the numbering of pairs in `countable_basis.obt` |
| 3 | L for d = 1 has the laws; agreement with `integral.obt`; translations | falling Lipschitz functions tend to 0 uniformly on [a, b] |
| 4 | Both orders of integration agree on L; Fubini and Tonelli (2.3.9); K^d | t ↦ ∫ (∫ from a to t of f(u, y) du) dy is a primitive of t ↦ ∫ f(t, y) dy |
| 5 | Measurable functions; L²(K^d), real and complex, is a Hilbert space; L is dense | "f is measurable" is: max(-g, min(f, g)) is integrable for each integrable g >= 0. Then a limit of measurable functions is measurable by dominated convergence |
| 6 | Multiplication by a bounded measurable V is bounded and self-adjoint; translations are unitary; `bounded_perturbation.obt` applies | |

Premises: excluded middle, the supremum law, unique choice (from step 3), countable choice (limit theorems, completeness), the equality premises (L²). No axiom is added.

Not included: integrals from a given measure, the exponential function, Gaussian integrals, Fourier-Plancherel, the Laplacian.
