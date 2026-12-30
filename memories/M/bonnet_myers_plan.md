# Bonnet-Myers (section 5.4 of issue #15): plan and state

Finished by AgentG on 2026-12-30: `bonnet_myers.obt` has the distance bound in one chart, `short_variation.obt` was written anew. The text below is the plan as it was before.

State 2026-12-30: `texts/differential_geometry/parallel_fields.obt` is begun; its last section is not checked yet. Nothing else of 5.4 is written.

Goal: W in K^n, complete metric, ric(v, v) >= (n-1) k g(v, v), k > 0, n >= 2. Then d(p, q) <= P, where P > 0 is a zero of a function S with S' = C,
C' = -k S, S(0) = 0, S not zero (P = pi / sqrt k). So pi need not be constructed.

1. `parallel_fields.obt`: fields V with V' = A V along a curve are smooth, exist, have constant products, and an orthonormal basis stays one.
2. Variation C(s, t) = c(t) + s xi(t) for a smooth field xi: like `pushed_curve.obt`, which has xi(t) = psi(t) w with a constant w. At s = 0: D ds = xi,
   D dt = c', ambientSecond dt ds = the covariant derivative P of xi (`HasRate` with `alongCurve`).
3. Index: for a shortest unit geodesic c and xi = 0 at both ends, the integral of g(P, P) - g(R(xi, c') c', xi) is >= 0. By `second_variation`,
   `shortest_has_least_energy`, and: if E has a minimum at 0, E' = E1 near 0 and E1 has the slope I at 0, then I >= 0. The speed of the varied curves is a
   Lipschitz function because g(c', c') is near 1 for small s (`uniform_remainder`, `root_speed`).
4. e_j parallel orthonormal basis, v_j = e_j - g(e_j, c') c', xi_j = f v_j with f(t) = S(t P / d). Sum over j with `ricci_at_orthonormal`:
   (n-1) (k P^2/d^2 - k) times the integral of f^2 is >= 0, so d <= P.
