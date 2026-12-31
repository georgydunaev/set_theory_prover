# Functional Analysis 2 (E. Rosenberger, Summer Term 2020): what is proved

Compared with the lecture notes on 2026-12-30. The numbers are those of the notes; the address of the PDF is in `docs/reference/textbooks.tsv`. All files are in
`texts/functional_analysis/` unless another folder is named. "Part" means that something of the statement is missing; it is said what.

## Chapters 1 and 2: spectral theorem, operators with a domain, semigroups

| Number | Subject | Where, and what is missing |
|---|---|---|
| 1.1 | spectrum | `resolvent_set.obt`, `eigenvalue.obt`; division into point, continuous and residual spectrum: `spectrum_kinds.obt`; a self-adjoint operator has no residual spectrum: `selfadjoint_kinds.obt` |
| 1.2, 1.11 | functional calculus | `operator_functions.obt`: what f(A) is for real f, only one, sums, products, norm bound; `function_exists.obt`, `continuous_functions.obt`: f(A) exists for each continuous f; `functions_on_spectrum.obt`, `spectral_mapping.obt`: iv) to vii); `complex_functions.obt`: complex f = g + i h, their spectrum in `complex_spectral_mapping.obt`; `bounded_operator_calculus.obt`: 1.11, i) to iv), for real Borel functions on the spectrum, with uniqueness; v) to viii) are in the files named for 2.44, complex functions in `complex_borel.obt` |
| 1.3 | theorem of Riesz and Schauder | `compact_operator.obt`, `compact_spectrum.obt`; finite multiplicity as "no orthonormal sequence of eigenvectors has eigenvalues that stay away from 0", and for symmetric operators as a finite set of vectors that spans the eigenspace (`finite_eigenspaces.obt`); part: such a finite set only for symmetric operators |
| 1.4, 1.5 | theorem of Hilbert and Schmidt, spectral theorem for compact operators | `compact_eigenvalue.obt`, `compact_deflation.obt`, `compact_sum.obt`; formula (1.10) with convergence in the operator norm; `hilbert_basis.obt`, `compact_basis.obt`: 1.4, with an orthonormal basis of the kernel; `compact_eigenspaces.obt`: (1.11), with the projections on the whole eigenspaces |
| 1.9, 1.10 | lemma of Riesz, bounded forms | `riesz_theorem.obt`, `bounded_form.obt` |
| 1.14, 1.15 | spectral projections | `spectral_family.obt`; for the sets of all numbers up to r; `line_measure.obt`, `line_projections.obt`: for all Borel sets of the line, also for unbounded A, with complements and growing unions in place of disjoint unions |
| 1.18 | spectral theorem with projections | `spectral_sums.obt`; with the family P(r) and limits of sums; `family_operator.obt`: from the family to exactly one operator; `measure_operator.obt`: the same for measures on the Borel sets; `bounded_measure.obt`: the operator is bounded exactly if a bounded interval has the projection 1 |
| 1.19 | invertible operators are an open set | `nearby_inverse.obt` |
| 1.20 | the spectrum is the support of the projections | `resolvent_and_projections.obt`, also for unbounded operators: a real a is in the resolvent set exactly if P(a + e) = P(a - e) for some e > 0; `spectrum_measure.obt`: the real numbers outside the spectrum have the projection 0 |
| 1.29 to 1.31 | discrete and essential spectrum | `discrete_spectrum.obt`, also for unbounded operators; finite dimension means: no orthonormal sequence |
| 1.21 to 1.28 | cyclic vectors, multiplication form | `cyclic_parts.obt`, `splitting_sequence.obt`, `generating_sequence.obt`: 1.24; `level_vectors.obt`, `line_model.obt`, `line_space.obt`, `multiplication_model.obt`: 1.23 for countably many vectors at once; `multiplication_form.obt`: 1.25, 1.26, for bounded and unbounded A and with a finite measure (`total_measure.obt`); the measures live on the spectrum of A (LivesOnSpectrum), said with the continuous functions that are 0 on the spectrum; 1.27 (a remark) is this form written with sums and integrals; `cyclic_eigenvectors.obt`, `weighted_eigenvectors.obt`, `simple_spectrum.obt`: Example 1.28 i), for each self-adjoint operator with such eigenvectors; `circle_continuous.obt`, `circle_kernel.obt`, `circle_approximation.obt`: the theorem of Fejér for 1.28 ii); `two_way_shift.obt`, `circle_space.obt`, `circle_series.obt`, `circle_shift.obt`: `circle_mean.obt`, `circle_integral_space.obt`, `full_turn_shift.obt`: 1.28 ii) |
| 2.1, 2.3, 2.8 | domain, closed, adjoint | `closed_operator.obt`, `unbounded_selfadjoint.obt`, with graphs; the closure is in `essential_selfadjoint.obt` |
| 2.11 | adjoint of an operator | `unbounded_selfadjoint` (i), `graph_projection` (ii), `essential_selfadjoint` (iii) |
| 2.12, 2.14 | symmetric extensions | `double_adjoint` (2.12, 2.14 iv), `essential_selfadjoint` (`adjoint_reverses`, `unique_extension`: 2.14 i, ii), `selfadjoint_is_maximal` (iii) |
| 2.15, 2.16 | resolvent of a closed operator | `closed_operator.obt`; the resolvent formula is in `resolvent.obt` |
| 2.21 | criterion for self-adjointness | `selfadjoint_shift_onto`, `selfadjoint_from_shifts`, `selfadjoint_from_defects` |
| 2.13, 2.20, 2.22 | essential self-adjointness and its criterion | `essential_selfadjoint.obt`, `shifted_values_closed` |
| 2.26, 2.29 | extension of Friedrichs | `friedrichs_form`, `friedrichs_extension` (by least energy, not by Lemma 2.30) |
| 2.23, 2.24 | deficiency indices | `selfadjoint_extension`, with an isometry of the two spaces; `equal_bases.obt`: it exists exactly if some orthonormal bases of the two spaces have the same cardinality; that all bases of one space have the same cardinality is not proved |
| 2.30, 2.32 | the inverse of J J*, and A* A, are self-adjoint | `inverse_of_product`, `graph_projection` (with the space E x E of `pair_space`) |
| 2.41 | spectrum of a self-adjoint operator | yes: `selfadjoint_inverse.obt` (it is real), `selfadjoint_has_spectrum.obt` (it is not empty) |
| 2.43 | multiplication form | `multiplication_form.obt`, with `calculus_of_operator.obt` and `total_measure.obt`. Done |
| 2.42 | normal operators | `normal_function.obt`: a bounded normal T on a Hilbert space is f(C) for a continuous complex f and one symmetric C with 0 <= C <= 1 (by binary digits of the two parts of T, not the way of the notes); `normal_multiplication.obt`: with a dense sequence, T is the multiplication by a bounded continuous function on L^2 of the pairs (n, r), with a finite measure; `normal_projections.obt`: exactly one projection valued measure on the Borel sets of the plane whose strips have the spectral projections of A and B; `normal_calculus.obt`, `plane_complex.obt`: exactly one h -> h(T) on the bounded Borel functions of the plane with the calculi of A and B as coordinates, with sums, products, conjugates, bounds and limits, and T as the limit of the operators of z cut off; it gives the measure at the indicator functions that are Borel functions of the plane (that all indicators of Borel sets are is not proved), and h(T) is not written as an integral |
| 2.46 | transformation formula | `pushed_integral.obt`, for integrals given on a class of simple functions, as in `texts/integration`, in place of measures; for the direction from X to Y the target has an exhaustion (true for finite and sigma-finite measures) |
| 2.44, 2.49 to 2.55 | functional calculus for unbounded A | `clipped_family.obt`, `bounded_functions.obt`: f(A) for bounded continuous real f, i) and ii); `positive_functions.obt`: v) and vi) for them; `spectral_integral.obt`: f -> <x, f(A) x> is an integral as in `texts/integration` `borel_functions.obt`, `borel_values.obt`: f(A) x for bounded Borel f, as the limit of the g(A) x with continuous g near f in the mean square ; `borel_operators.obt`, `borel_calculus.obt`: the operator f(A), i), ii), iv), v), vi) for real f; `function_graph.obt`: g(A) for each continuous real g is self-adjoint, and it is A for g(r) = r; `domain_limit.obt`: iii); `complex_borel.obt`: i), ii), iv) for complex f, and existence of the integrals; `calculus_unique.obt` (with `half_line_steps.obt`): i) to iv) determine the map; `calculus_exists.obt`: the theorem without a spectral family among its premises. Done |
| 2.45 | spectral projections of Borel sets | `borel_projections.obt`: i) to iv); `half_line_projections.obt`: the projection of ]-oo, a] is P(a) |
| 2.47 | spectral theorem for unbounded operators | `unbounded_spectral_sums.obt`, `family_operator.obt`; `measure_operator.obt`: each self-adjoint operator has a projection valued measure, and each such measure belongs to exactly one operator; they belong together if the functional calculus takes the indicator of W to the projection of W; `function_calculus.obt`: g(A) for each real Borel function g, bounded or not, exactly one, with h(g(A)) = (h after g)(A) and the projections of the preimages; `function_domain.obt`: its domain, the x with a finite integral of g^2 (a common bound for the integrals over the sets g^2 <= n); 2.55 as a limit in `unbounded_borel.obt` |
| 2.49, 2.52, 2.59 | semigroups and generators | `time_family.obt`; our operator is minus the generator of the notes |
| 2.51, 2.54, 2.55 | first properties | `growth_bound.obt`: 2.51; `general_semigroup_laws.obt`: 2.55 and 2.54 ii); `semigroup_integrals.obt`: 2.54 i), iv) |
| 2.57 | the generator determines the semigroup | `general_unique` (`general_semigroup_laws.obt`), for two semigroups with the same bound; `generated_unique` for contraction semigroups |
| 2.60, 2.61 | theorem of Hille and Yosida | `hille_yosida_both`; 2.60 for real numbers only, and without the integral formula |
| 2.62, 2.63 | the same for general semigroups | `general_semigroups.obt` (with `largest_value_norm.obt`, `power_bounded_steps.obt`), for M e^(wt) with w >= 0; `growing_semigroup.obt` has M = 1; `semigroup_integrals.obt`: 2.62 ii) for real numbers |
| 2.64, 2.65, 2.67 | dissipative operators | `tangent_functionals.obt` (of 2.65 only that tangent functionals exist) |
| 2.68 | theorem of Lumer and Phillips | `lumer_phillips.obt` |
| 2.71 | a generator from the adjoint operator | `dissipative_adjoint.obt` |
| 2.66 | the Laplace operator is dissipative | `supremum_space.obt`: for real functions, on each space with the four laws of C_oo(R^n); that C_oo(R^n) itself has them is not proved |
| 2.70 | a boundary value problem | `endpoint_space.obt`, `boundary_value_problem.obt`: x -> x'' generates a contraction semigroup, for real functions; premise: a complete space with the laws of the continuous functions on [0, 1] that are 0 at both ends |
| 2.73 | non-positive self-adjoint operators | `selfadjoint_semigroup.obt`, with minus the operator |
| 2.74, 2.77, 2.78 | theorem of Stone | `isometric_flow.obt`, `stone.obt`: the generator is self-adjoint |
| 2.75 | the unitary group of a self-adjoint operator, and only one | `group_from_semigroups.obt`, `stone_converse.obt`; `unitary_exponential.obt` (bounded A), `unbounded_exponential.obt` (every self-adjoint A): it is e^(itA) of the functional calculus |
| 2.79 | weakly continuous unitary groups | `weak_unitary_group.obt` |
| 2.80, 2.81 | cores from invariant domains | `invariant_core.obt` (contraction semigroups on normed spaces), `unitary_core.obt` |
| 2.88, 2.89 | commuting operators | `commuting_operators.obt` (resolvents and groups), `commuting_projections.obt` (spectral projections, for the sets ]-∞, r] only) |
| 2.90, 2.93 | residual theorem, example of Nelson | `common_domain.obt`, `reflected_group.obt`: the general theorem behind 2.93 (two groups U, W and a reflection G); `self_similar_bump.obt`, `self_similar_exists.obt`, `bump_copies.obt`: a smooth F, 0 outside of [-1, 1], whose derivatives are copies of F; `hump_sums.obt` to `plane_example.obt`: the example in each space of functions on the plane that fulfils the laws of `plane_space.obt`; `plane_bumps.obt` to `nelson_l2.obt`: L^2 of the plane is such a space, so 2.93 is complete; 2.90 itself is not proved, as the notes use it only for (2.103), which has a proof with the arctangent instead |
| formula (2.103) | Stone's formula | `stone_formula.obt` (with `arctangent.obt`, `resolvent_kernels.obt`, `resolvent_integral.obt`): pi i (P[a,b] + P]a,b[) x is the limit of the integrals of the resolvents, for each self-adjoint operator with a functional calculus; `point_projection.obt`: the projection at one point is the limit of i e (a + i e - A)^(-1) |
| 2.94, 2.96, 2.98 | commutation relation, Weyl relation | `weyl_relation.obt`: P Q x = Q P x - i x if P x, Q x and Q P x exist; `full_integral.obt`, `orbit_averages.obt`, `weyl_averages.obt`, `weyl_domain.obt`, `hump_weights.obt`, `weyl_corollary.obt`: 2.96 is complete, in each Hilbert space and without the theorem of von Neumann, by averages of U(t) V(s) x with smooth weights; `bounded_commutator.obt`: 2.98 |
| 2.95 | theorem of von Neumann (no proof in the notes) | open |
| 2.97 | P Q - Q P = -i without the Weyl relation | `canonical_pair.obt`: the general theorem; `line_factors.obt`, `wave_class.obt`, `copy_class.obt`, `wave_slopes.obt`, `product_span.obt`, `wave_plane.obt`: the example in each space of functions on the plane given by laws; `wave_multiplier.obt`: the unitary group of the multiplications by e^(itx) from cos(tx) and sin(tx); `wave_example.obt`, `multiplier_rules.obt`, `wave_multiplier_l2.obt`, `wave_example_l2.obt`: L^2 of the plane has the example, so 2.97 is complete |
| 2.99 | position and momentum on L^2(R) | `position_momentum_l2.obt`: Q f = x f and P f = -i f' are essentially self-adjoint on the smooth functions of compact support, P Q - Q P = -i there, and e^(itP), e^(itQ) have the Weyl relation, for a translation invariant integral on the line. The domain is the span of sums and products of humps, x, cos and sin (`copy_class.obt`) and not the Schwartz space of the notes. Parts: `coordinate_waves_l2.obt`, `wave_generator.obt`, `coordinate_slopes_l2.obt`, `generated_core.obt`, `line_grid_dense.obt`, `momentum_slope_l2.obt`, `position_momentum.obt` |
| 2.102 | product formula | `product_of_groups.obt`; `texts/schroedinger/lie_trotter.obt` has the formula for a bounded perturbation |
| 2.101, 2.103, 2.104 | other product formulas | `growing_products.obt`: 2.101 for bounded operators on a Banach space, for each vector; `product_of_semigroups.obt`: 2.104 if A + B itself is the generator; open: 2.103 and 2.104 if only the closure of A + B is (the notes give no proof) |

## Chapter 3: locally convex spaces

The scalars are an ordered field, so the real case; the notes allow complex scalars. A finite sum of seminorms takes the place of the maximum of finitely many.

| Number | Subject | Where, and what is missing |
|---|---|---|
| 3.1, 3.3 | seminorms, their topology | `seminorm_family.obt` |
| 3.2 | sums and multiples are continuous | `family_sum_continuous`, `family_multiple_continuous` |
| 3.4 | examples | vii) and viii) in `weak_topology.obt` |
| 3.5 | Hausdorff property | i) <=> ii) (`family_hausdorff`, `family_separating`) |
| 3.6 | Minkowski functional | `minkowski.obt` |
| 3.7 | convex base and seminorms | `vector_topology.obt` |
| 3.8 to 3.10, 3.14 | continuous seminorms, linear maps | `continuous_seminorms.obt` |
| 3.11 to 3.13 | nets | `nets.obt` |
| 3.15 | continuous functionals | `continuous_below_sum`, `below_sum_continuous` |
| 3.17 | Hahn-Banach | `extended_functional` |
| 3.18, 3.20, 3.22 | separating hyperplanes | `separating_hyperplane.obt`; 3.20 iv) in `compact_separation.obt` |
| 3.19 | open set and its functional | `minkowski_continuous` |
| 3.21 | functionals separate points | `functional_not_zero` |
| 3.23, 3.25 | dual pairs | `dual_pairs.obt`; `dual_pair_examples.obt`: the examples 3.24 (a), (c), where the dual space is given by its laws; open: 3.24 (b), bounded continuous functions and measures |
| 3.26 | a functional in the span | i) <=> ii), for sums, as part of `functional_span.obt` |
| 3.27 | dual space of the weak topology | `functional_from_pair`, `functional_of_pair` in `dual_pairs.obt` |
| 3.28, 3.29 | metrizable spaces | `countable_seminorms.obt`, `metrizable_space.obt` (a supremum for the series (3.15)) |
| 3.30, 3.31 | Fréchet spaces, uniform boundedness | `frechet_space.obt` |
| 3.32 | open mapping theorem | `open_mapping_frechet.obt` |
| 3.33, 3.35 | examples of Fréchet spaces | `smooth_function_space.obt` (with `nets_of_numbers.obt`), for real functions of one variable; the space is given by its laws; open: several variables |
| 3.36, 3.37, 3.40, 3.43, 3.44 | test functions, distributions, derivative | `union_of_spaces.obt`, `distributions.obt`, for real functions of one variable, with the space of test functions given by its laws; (iv) of 3.40: `test_function_sequences.obt` |
| 3.41, 3.45 | examples of distributions | `distributions.obt`: the delta distribution and its derivative; `regular_distributions.obt` (with `curve_products.obt`): continuous functions, the Heaviside function, where the functional is given by its integrals; `measure_distributions.obt`: locally integrable functions and measures (3.41 iii, v); `schwartz_embedding.obt` (with `line_tails.obt`): Schwartz functions and functions of L^q are tempered distributions, the first one to one, and the Schwartz space is in L^(k + 1) with continuous identity (3.41 i, ii). `distribution_determines.obt` (with `smooth_test_functions.obt`, `texts/integration/tested_by_bumps.obt`): a locally integrable function or a measure is determined by its distribution (footnote 10), and the delta distribution is given by no function (3.41 iv) |
| 3.38 | convergent sequences of test functions | `convergent_in_a_part.obt`, `test_function_sequences.obt` (the supremum of the sizes in place of their sum) |
| 3.39 | inductive limits | `union_of_spaces.obt` for seminorms that are given on the whole space; open: the general definition |
| 3.42, 3.47 | adjoint map, transforms of tempered distributions | `tempered_distributions.obt`, for each continuous linear map of the Schwartz space into itself; open: that the Fourier transform is one |
| 2.91, 2.92, 3.46 | Fourier transform on the Schwartz space | `whole_line_integral.obt`, `smooth_multiplier.obt`, `wave_transform.obt`: one real variable, each bounded wave (cos, sin): into the Schwartz space, linear, continuous, derivative and multiplication exchanged; `linear_factor.obt`, `transform_pair.obt`, `circle_waves.obt`, `fourier_inversion.obt`, `bell_in_space.obt`: the inversion, one to one and onto, without the exchange of integrals; `line_primitive.obt`, `moved_factor.obt`, `symmetric_transform.obt`, `plancherel.obt`: the formula of Plancherel (3.26); `quarter_tangent.obt`, `gauss_square.obt`, `two_pi_factor.obt`: the factor is 2 pi; open: several variables |
