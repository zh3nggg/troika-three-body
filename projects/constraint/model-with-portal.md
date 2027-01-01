# A model with a capture portal in which the constraint theorem fails

2027-01-01. Grade P. **A model class, not the three-body problem.** AI-assisted; read by two AI referees, one of whom had no part in the work. No human review, not formalised.

## 1. Setting and result
*Constraint property*: every oscillatory state is a limit of escaping states. It holds in the Sitnikov problem (proved in Lean). Do symplecticity, parabolic infinity and the presence of portals imply it in four dimensions?

Let C1 = R/2pi and M = C1 x R x D with coordinates (s,delta,z), z = x + iy, D an open disc of large radius about 0, omega = ds^d(delta) + dx^dy. delta > 0 means bound, with a flight of duration T(delta) = kappa delta^{-3/2}, kappa > 0; delta <= 0 means escape.
Flight: Phi(s,delta,z) = (s + T(delta), delta, z) for delta > 0. Encounter: a smooth diffeomorphism S of M, the time-one map of a compactly supported Hamiltonian isotopy. f = S Phi, defined on {delta > 0} only.
A state escapes if some iterate has delta <= 0. It is oscillatory if it never escapes and its flight durations have limsup infinite and liminf finite.
Capture portal: a non-empty open set of z with delta(S(s,0,z)) > 0 for every s.

**Theorem 1.** For some S with a capture portal there is a non-empty open W in {delta > 0} with f(W) = W which contains an oscillatory point. The closure of W meets {delta = 0} in one circle only.

No point of W escapes and W is open, so this oscillatory point is not a limit of escaping states: the constraint property fails for f.

## 2. The basic encounter
tau(s,delta,z) = (s, delta + rho^2/2 + rho Re(e^{-is}z), z + rho e^{is}), rho > 0. With ds/dt = H_delta, d(delta)/dt = -H_s it is the time-one map of H = rho Im(e^{-is}z), hence symplectic.
For |z| < r < rho/2 it raises delta by more than c = rho^2/2 - rho r > 0.
Let sigma(s,delta,z) = (s+pi, delta, z). Then **tau sigma tau = sigma**: the second tau adds rho^2/2 - rho Re(e^{-is}(z + rho e^{is})) to delta and -rho e^{is} to z, and rho^2/2 + rho^2/2 - rho^2 = 0.

## 3. Construction
Order of choices: rho; then r so small that 2r^2 < c; then a in (2r^2, c); then a' in (a,c); then eps small. D has radius greater than 2(rho + r). Let G = delta - |z|^2/2 and
 V = {G > 0, delta < a, |z| < r}.   Then tau(V) lies in {c < delta < c', |z| < rho + r}, c' = rho^2/2 + rho r + a.
- K: time-one map of k(delta) times a cut-off equal to 1 for |z| <= rho + r. Here k' = pi - T on [c,c'], k is supported in (a', infinity) and compact; k' is free between a' and c and beyond c', so this is possible. K preserves delta, K Phi = sigma on tau(V), and K = id for delta <= a.
- Theta: time-one map of eps eta(G) chi(|z|) cos s, with eta(G) = G^2 for |G| <= a/4, eta > 0 on (0,a/2], eta = 0 for G >= 3a/4 and G <= -a/2, chi = 1 near 0, chi supported in |z| < r. On its support delta < 3a/4 + r^2/2 < a.
- S = Theta tau K, where the Hamiltonian of tau is cut off outside a neighbourhood of the traces, under its isotopy, of {|delta| <= a, |z| <= r} and of sigma tau(V).
The Hamiltonian of Theta depends on z through |z| only, so Theta preserves |z|. Its differential vanishes on {G = 0}, since eta(0) = eta'(0) = 0, so Theta fixes that set pointwise. Hence Theta(V) = V, and Theta = id for delta >= a. Also Phi(V) = V.
So f(V) = tau(V), f(tau V) = Theta tau sigma tau(V) = Theta sigma(V) = V. W = V u tau(V) is open and f(W) = W. On V
  f^2 = Theta sigma Phi.                                                        (1)
*Portal.* For delta = 0, |z| < r: K = id, tau gives delta > c, Theta = id there. So every phase is captured.
*Closure.* tau(V) stays in delta >= c. The closure of V meets {delta = 0} where |z|^2/2 <= 0, the circle z = 0.

**An oscillatory point with z = 0.** The cylinder {z = 0} is invariant under (1), with G = delta. At levels d < a/4 the kick is the time-one map of eps d^2 cos s: it changes d by eps d^2 sin s + O(eps^2 d^3).
*Step.* Call an arc admissible at level d if it is a graph s = s(d~) over an interval of length L d^{5/2} starting near d, with |s'| <= C/(eps d^2). The constants C = 4 and L (with (3 kappa/2)L > 4 pi) do not depend on the step.
As T' = -(3 kappa/2) d^{-5/2} dominates s' for small d, sigma Phi maps the arc to a graph whose phase theta is monotone and runs over more than one circle. Keep one connected piece with theta in [7pi/6, 4pi/3], where sin <= -1/2 and cos <= -1/2.
On it the kick gives a new phase s_1 with ds_1/dtheta = 1 + O(eps d), and a new level d_1 with |d(d_1)/dtheta| >= eps d^2/3 and d_1 <= d - eps d^2/3. So the image is a graph with |s'| <= 4/(eps d^2), over an interval of length at least c_1 eps d^2, c_1 > 0 fixed.
For small d this exceeds L d^{5/2}, so the image contains an admissible arc at a lower level.
*Limit.* Start at a small level and repeat. The preimages of the pieces are nested non-empty compact arcs; take a point in all of them. Its levels satisfy d_{k+1} <= d_k - eps d_k^2/3 and stay positive, so their limit d satisfies d <= d - eps d^2/3, and d = 0.
Its flights under f have durations T(d_k) -> infinity, alternating with durations at most T(c). It is oscillatory and lies in W. QED

## 4. Contact with infinity at every phase
In Theorem 1 the region touches {delta = 0} along a circle. Some contact of this kind cannot be avoided.

**Lemma 2.** Let W be open, f(W) = W, W in {delta > 0}, of finite measure, with an oscillatory point p. Then W has a component U such that the closure (in C1 x R x closed D) of U or of Phi(U) meets {delta = 0} in a set containing points of every phase.
*Proof.* f is injective, preserves measure and permutes the components of W, so the component of p is periodic. By the pigeonhole principle one component U contains infinitely many points p_k of the orbit with delta(p_k) -> 0. Let e > 0 be below the delta of some point q of U, and join q to p_k by an arc in U. Keep the part after its last visit to {delta = e}; it lies in
{delta <= e}. The lifted phase change along its image under Phi differs from that along the arc by T(delta(p_k)) - T(e), which tends to infinity with k. So for large k the arc or its image covers every phase inside {delta <= e}. One of the two alternatives occurs for a sequence e -> 0. Given a phase, take points with this phase and delta -> 0, and a limit in the compact set of z. QED

If the alternative is Phi(U), then delta(S) >= 0 on the contact set (extend S by the identity), since S Phi(U) is in W. If it is U, then delta(S^{-1}) >= 0 there, since S^{-1}(U) is in Phi(W).
Compare the model without z. In the first case delta(S) >= 0 on the whole circle {delta = 0}. In the second, S^{-1} maps {delta >= 0} into itself, so S maps {delta < 0} into itself and delta(S) <= 0 on the circle. Either way the energy change has no change of sign. This is the mechanism of the theorem on the axis.

## 5. Perturbations
*The example.* Compose S with the time-one map of t cos s, cut off outside a neighbourhood of the circle {delta = 0, z = 0}, t > 0 small. For points of V with z = 0 and level below t/2, the second iterate then has delta < 0 for an open set of arrival phases. So V contains escaping points: the trapped region is destroyed. Whether another one appears is not studied.

*C^0 generic maps.* Fix a compact N in M. Let X be the closure of the set of encounters that equal the identity outside N, in the metric sup|S - S'| + sup|S^{-1} - S'^{-1}|; for S in X put f = S Phi. X is a complete space of homeomorphisms.
**Proposition 3.** For a residual set of S in X the constraint property holds, even with escape to delta < 0, at every oscillatory state whose orbit has a limit point in {delta = 0} within the interior of N.
*Proof.* Let B be a ball of a countable base and O_B the set of S in X for which some point of B reaches delta < 0. It is open: if b has delta > 0 before step n and delta < 0 at step n, this persists for nearby S, since only finitely many flights at delta > 0 are used. Suppose B contains such an oscillatory p for S, and let U be a neighbourhood of S. The orbit of p is not periodic, so its points are distinct. Choose n with x_n so near such a limit point that a Hamiltonian map supported in
a thin tube inside N, moving points by at most a constant times delta_n + (width), and pushing the n-th point x_n below 0, composes with every map near S to a map in U. In dimension four the tube, around a short path from x_n, can be chosen off the finitely many earlier points. Now take a smooth encounter S_j close to S. The first n points of the orbit of p under S_j
are close to those under S, so the same push sends the n-th one below 0 and leaves the earlier ones alone. The composed map is in O_B and in U. So S is in the closure of O_B. Outside the countable union of the nowhere dense boundaries of the O_B, such an S is in O_B, for every B that contains such a p. QED
**In C^1 and C^r the question is unresolved.** This argument gives a C^1-small push only if delta_n is much smaller than the distance from x_n to the earlier points; in the example this is not guaranteed, since successive levels have ratio tending to 1 and the phases stay in one window.

## 6. What it means, and what it does not
- Symplecticity, parabolic infinity, and a condition only on the sign of the energy change at delta = 0 that allows portals, do not imply the constraint property.
- A compactly supported S has zero net flux through {delta = 0}. So with a portal delta(S) < 0 at some other point of {delta = 0}; the example is not one in which every visitor is captured.
- Nothing is claimed about three bodies. The example contains an exact coincidence: a circle of parabolic arrivals returns to parabolic departures. S is not analytic; reversibility was not examined. The true flight may also move z.
- For rho small the construction should fit into a chart of RP^3 x (-e0, e0), the topology of the planar problem. No proof is given.

## 7. Related work
A short search found no earlier version of Theorem 1; this is no claim of priority. Koropecki and Tal (arXiv:1206.2409) give a smooth area-preserving torus diffeomorphism almost all of whose lifted orbits are unbounded. By Poincare recurrence the open set W is non-wandering, so the model bears on Herman's question
whether the non-wandering set of the N-body problem is nowhere dense (on energy levels, after reparametrisation), described as wide open by Clarke, Fejoz and Guardia (arXiv:2210.11311, 2022).

Numerical checks of the identities and of the stretching on z = 0: [check.py](code/check.py).
