# Chapters 4 and 5 of Bär's notes, and 2.6.5 to 2.6.10

All files are in `texts/differential_geometry/` unless said otherwise. PR 283 split several large ones, so a theorem named
here may stand in a file beside the one given.

| Numbers | File |
|---|---|
| 3.1.12 | `taylor_second.obt`, `normal_metric.obt`, for coordinates in which the lines through 0 are geodesics (`RaysAreGeodesics`); `normal_rays.obt`: the exponential map of a metric on an open set of K^n gives such coordinates |
| 4.4.22 | `joined_spaces.obt` for the spheres and the hyperbolic spaces (with `turn_functions.obt`, `texts/analysis/intermediate_value.obt`). For mixed signatures the lemma of the notes is false: `not_joined.obt`, and in R^3 `sum_form.obt` |
| 4.4.23 | `isometry_linear.obt`, `sphere_isometries.obt`, for the spheres and the hyperbolic spaces; an isometry is there a map onto the surface that keeps geodesics and their speed; `riemannian_isometry.obt`: a map that is smooth near the surface and keeps the products of tangent vectors does this (4.4.17), so 4.4.23 holds for it; `mixed_isometries.obt`: all signatures with two orthogonal points, by phi(-x) = -phi(x) |
| 4.1.3, 4.1.9, 4.1.18, 4.4.4 | `level_sets.obt`, `level_normal.obt` (`quadric_exists` gives the premises of the `quadric_*` theorems) |
| 4.2.7, 4.2.9 to 4.2.11, 4.2.14 | `submanifold.obt` |
| 4.2.2, 4.2.4, 4.2.5, 4.2.15, 4.2.16 | `submanifold_curvature.obt` |
| 4.3.2, 4.3.3 | `submanifold_geodesics.obt` |
| 4.1.4, Examples 4.1.5 to 4.1.7, 4.1.10, 4.1.13 | `critical_points.obt` |
| Example 4.2.3 | `minkowski_lines.obt`, in numbers |
| Examples 4.2.12, 4.3.8 | `great_subspheres.obt`; 4.2.8 and 4.3.1 are `quadric_geodesic` in `hypersurface.obt` |
| Examples 4.3.4, 4.3.5 (2) and (3) | `geodesic_submanifolds.obt` |
| 4.4.4 to 4.4.9 | `hypersurface.obt`: curvature 1/c and geodesics of the surface g(x, x) = c |
| 4.3.7, 4.4.16, 4.4.18 | `isometry_rigidity.obt` |
| Examples 4.4.21, 4.5.7 | `model_isometries.obt`, with 3 x 3 matrices as linear maps (`matrixMap`) |
| 4.5.6, 4.5.9, 4.5.10 | `trigonometry.obt` and the files beside it, each curvature in one formula |
| 5.1.1, 5.1.3, 5.1.16 | `curve_length.obt` |
| 5.1.6 | `gauss_lemma.obt` |
| the estimate inside 5.1.7 | `texts/analysis/increasing.obt`, `radial_length.obt` |
| 5.1.7 with its best constant, 5.1.10 to 5.1.12, in a chart | `ray_lands.obt`, `root_growth.obt`, `smoothed_radius.obt`, `short_geodesics.obt` |
| 5.1.8, in a chart in K^n | `metric_lower_bound.obt`, `riemannian_distance.obt`, without the exponential map |
| 5.1.8, on a manifold with several charts in K^n | `chart_ball.obt`, `curve_in_chart.obt`, `manifold_distance.obt`: a curve of M is a chain of curves in charts (`ManifoldPiece`) |
| 5.3.2, the shortest geodesic between two points, on a manifold with several charts | `shortest_on_manifold.obt` (geodesics that last forever are a premise, `RaysExist`); used by it: `local_distance.obt`: near a point the distance on M is the distance in a chart (`DistancesAgree`); `first_step_on_manifold.obt`: the first step towards a point in another chart |
| 5.3.2, if the geodesics last forever, closed balls are compact and M is a complete metric space, on a manifold with several charts | `compact_balls.obt`; used by it: `ray_in_charts.obt` (a geodesic read in two charts), `near_rays.obt` (geodesics with near starts stay near), `texts/analysis/cluster_sequence.obt` |
| 2.6.5 to 2.6.10 | `energy_variation.obt`, `critical_curves.obt` |
| 5.1.13, 5.1.14, 5.1.15 | `distance_topology.obt`, `isometry_distance.obt` |
| 5.3.2, (3) => (4) => (5), and 5.3.6 | `complete_distance.obt` |
| 5.3.2, (5) => geodesics last forever, in a chart | `geodesic_lasts.obt`, `complete_geodesics.obt` |
| 5.3.2, (5) => geodesics last forever, on a manifold with several charts | `rays_on_intervals.obt`, `rays_together.obt`, `rays_go_on.obt`, `rays_last_forever.obt`; put together with the rest for K^n in `hopf_rinow_on_manifold.obt`. Premise `ucM`: unique choice for values in M |
| 5.3.2, the shortest geodesic between two points, in a chart | `divided_curves.obt`, `first_step.obt`, `endless_geodesics.obt`, `no_corner.obt`, `shortest_geodesic.obt`, `texts/analysis/cluster_points.obt` |
| 5.2.1, 5.2.2 | `broken_variation.obt`, `critical_curves.obt`, `broken_critical.obt` (critical with corners implies geodesic), `second_variation.obt` |
| 5.1.17, for a complete metric in a chart | `least_energy.obt` |
| 5.1.17 without completeness, in a chart; the curve has no corner, its rivals may | `least_with_corners.obt` |
| Examples 5.1.5 and 5.3.4, for a constant metric | `flat_distance.obt`, `open_ball.obt` |
| 5.1.18, 5.1.19 in a chart | `shortest_is_geodesic.obt` (constant speed), `arc_length.obt`, `even_time.obt`, `constant_speed.obt` (each shortest curve with a velocity that is never 0) |
| Examples 5.1.20, 5.4.2 | `sphere_diameter.obt`, for the sphere; `nonneg_if_rising` there: a function whose slope is >= 0 wherever it is negative stays >= 0 |
| Examples 2.2.12, 2.3.12, 2.4.8 | `polar_coordinates.obt`; general: the Levi-Civita connection of A + q(x) B on E x F (`warped_levi_civita`) |
| 1.3.17 | `inverse_on_manifold.obt`, for smooth maps, with the derivative read in two charts |
| Example 5.4.5 (2) | `projective_diameter.obt`: curves on the sphere between {x, -x} and {y, -y}; the charts of `projective_space.obt` are not used |
| Example 2.6.29 | `sphere_exponential.obt`; also the slopes of the root and of 1 / t |
| Examples 2.6.18, 2.5.3 | `flat_cone.obt`: the metric of the cone; its geodesics are not stated |
| Theorem 4.1.8 (Sard), one variable | `texts/integration/refined_cover.obt`, `sard_on_line.obt`: functions of the class C^2 on an open set of numbers |
| Theorem 4.1.8 (Sard), m < n | `sard_small_dimension.obt`, with `cubes.obt`, `high_tent.obt`, `product_tents.obt` in `texts/integration/`: C^1 maps from an open set of K^m to K^n have null images; `sard_between_manifolds.obt`: the same between manifolds |
| Theorem 4.1.8 (Sard), functions on K^m | `flat_points.obt`, `sard_for_functions.obt`: smooth functions on an open set of K^m, for each m |
| Proposition 1.1.9, connected 1-dimensional manifolds | `one_manifolds.obt`, with `line_arcs.obt` to `loops_homeomorphic.obt` |
| Section 1.5, tangent bundle | `tangent_bundle.obt`, with `charts_from_values.obt`, which makes an atlas from the values of the charts |
| 4.1.1, 4.1.15, submanifolds as manifolds | `submanifold_charts.obt`: charts with values in H x Y |
| 2.4.3, 2.4.4, covariant derivative along a map | `covariant_along_map.obt` |
| 2.2.6 and 4.5.3 | `dual_basis.obt`, `model_group.obt` |
| 1.1.14 | Theorem 1.1.10 and Proposition 1.1.13 together: `chart_topology.obt` and the files about its Hausdorff property and countable charts |
| Theorem 4.1.8 (Sard), all m and n | `functionals_by_vectors.obt`, `critical_image.obt`, `sard_general.obt` (K^m to K^n), `sard_on_manifolds.obt` (between manifolds), with `texts/integration/null_slices.obt` |
| Examples 1.1.11, 1.1.15, 1.2.3 (3) | `scalar_actions.obt`, `scalar_spaces.obt`, `projective_charts.obt`, `projective_frames.obt`, `projective_space.obt`, `complex_projective_space.obt`: one proof for a field F of scalars, with the real and the complex projective spaces as cases; the complex plane is given by its two parts, and the pairs over K are a case (`projective_space_of_pairs`). A field of scalars, a space over it, a frame and a set of lines are one object each |
| 3.1.6 | the formula is the definition of `curvatureAt` in `chart_curvature.obt` |
| 5.4.4 (Bonnet-Myers) | `parallel_fields.obt`, `field_variation.obt`, `cosine_smooth.obt`, `short_variation.obt`, `index_form.obt`, `bonnet_myers.obt`: the distance bound pi / s in one chart. On a manifold with several charts, with the compactness: `moving_ends.obt`, `frame_pieces.obt`, `frame_on_piece.obt`, `frames_on_manifold.obt`, `bonnet_myers_on_manifold.obt`; for a complete metric: `hopf_rinow_on_manifold.obt` |

- `gauss_formula.obt` and `second_fundamental_form.obt` have only the algebra.
- Setting: `IsPatch`, a smooth parametrisation f : Q -> W of a piece of the submanifold (H the coordinate space of M, E of
  the surrounding manifold), with the induced metric `inducedForm f D g`. No submanifold charts are needed.
- Integrals: `texts/analysis/integral.obt` (Lipschitz functions only), `integral_schwarz.obt`, and `chain_distance.obt`
  (distance from lengths of chains, for any relation "piece").
- Derivative under the integral: `texts/analysis/parameter_integral.obt`. `IsGrid p ds dt`, a map from pairs (s, t) into a space H, avoids
  slow conversions of pairs.
- Slow in `./obelisk compile`: `radial_length.obt` took 10 minutes, `critical_curves.obt` 9 before it was split, the files
  about level sets 4 to 5, mostly loading.

Open: nothing. On 31 December the numbers and the unnumbered statements of the notes were compared with the texts by content, and the missing ones were proved.

Traps found with the tangent bundle and the submanifolds: a comparison of `PairOf K E E` with `Vec (normedProduct K E E)` is slow, so write the same text on both sides. Give
functions as parameters `v(a : A) (z : P) : T`, then no redexes are left after a substitution. Take a chart that is built from big terms out of an existential statement and use
only its property (`ChartHasValues`). If a proof argument has a type that is only equal after unfolding, convert it by a small named lemma (`in_flat_image`).

How 1.1.9 (`one_manifolds.obt`) was proved, in sixteen files of 267 theorems from `line_arcs.obt` on: an arc is a map from all of K with two numbers a, b, injective, continuous
and open between them, so no subspace is needed. A curve g that leaves an arc f runs along f to one of its two ends (`one_end`). If g does not come back, f and g are one longer
arc; if it does, it comes back at the other end and M is a closed curve. Countably many arcs are absorbed in turn, inside fixed bounds for the parameter, and the union is
open and closed. `interval_chain` replaces every supremum except the ends of the union.

How 4.1.8 was proved: a point is critical if a linear functional, which is the dot product with a vector a of length 1, kills all f'(x)(v). This is a closed condition, so the critical points in a
closed ball have a closed image. Induction over n for f = (p, q) to K^n x K: for t outside of the critical values of q, the level q = t is locally the image of K^(m-1)
(`IsZeroPatch`), so the slice of the critical values at t is null by induction, and a closed set with null slices is null.

Slow conversions of `fst x` for x in a concrete product such as R x R: write a function of the pair as a named term
(`squaredRadius`), let functions take the whole pair (`q x`, not `q (fst x)`), and use the type `PairOf K E F` for the variables.
Finitely many choices need no axiom: `choice_below` in `broken_critical.obt`.
