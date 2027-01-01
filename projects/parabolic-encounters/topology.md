# A topological constraint on parabolic encounters in the planar three-body problem

2027-01-01. Grade P: complete written proof, AI-assisted, read by an AI referee; no human review, not formalised.
Part (a) is in the tradition of McGehee, Easton and Robinson on parabolic manifolds; no novelty is claimed for it. Part (c) is a soft
corollary of (a) and a non-trivial bundle.

## 1. Statement
Planar Newtonian three-body problem, positive masses m0, m1 (the pair), m2 (the visitor), centre of mass at rest. Binary collisions of the
pair are regularised. Fix the total energy h < 0 and the angular momentum J. A motion *arrives parabolically* if, as t -> -infinity,
the visitor's distance r tends to infinity, its radial speed to 0, and the pair stays bounded. Then the pair has energy h in
the limit, and has a limiting ellipse (the *shape*: angular momentum G in [-L0, L0] and direction of pericentre relative to the
visitor's limiting direction; circles and segments included) and a limiting phase.

After the encounter the motion *escapes* (r -> infinity with positive limiting speed), is *captured* (r reaches a maximum and
decreases again) or is parabolic again.

**Theorem.** For every m0, m1, m2 > 0 and h < 0 there is J0 such that for |J| >= J0:
(a) shapes form a sphere, and motions arriving parabolically, up to time translation and rotation, form a circle bundle over it,
    homeomorphic to RP^3, the circle being the phase;
(b) each of them passes the pair once, without exchange or triple collision, and then escapes, is captured or is parabolic;
(c) **there is a shape for which the circle of phases does not consist of one open arc of escape, one open arc of capture and two
    parabolic phases.**

So for some shape there is no change between capture and escape (possibly F = 0 on the whole circle), or there are at least four, or there
are extra parabolic phases, possibly whole arcs. Degenerate cases are not excluded.
**For m0 = m1 part (c) is immediate:** at a circular shape, exchanging the equal bodies shifts the phase by pi, so there cannot be a single
arc of escape. The content is for m0 != m1. No smallness of eccentricity, no assumption on masses, and no nondegeneracy is used. Illustration only: at moderate J, not known to
exceed J0, all 12 sampled phases are captured near a retrograde circular shape, also for masses 1, .5, 1.

## 2. Equations
Jacobi coordinates: pair (q,p), visitor r, phi, radial momentum y, angular momentum L = J - G, reduced mass m, k = m2(m0+m1):
  H = K(q,p) + E + V,   E = y^2/2m + L^2/(2 m r^2) - k/r,   V = O(|q|^2/r^3),
V analytic for |q| < c r; there is no dipole term. Derivatives of V in q and phi are O(r^-3), in r O(r^-4). J fixed and rotation removed;
G, L, V depend on the pair and its position relative to phi.
C denotes constants depending on masses and h only. As long as r >= R (large) and |E| <= |h|/2, K stays in a compact
interval of negative numbers, |q| <= C, |G| <= C, so |L| >= |J| - C.

**Regularised pair.** With semi-major axis A(K) and dt = |q| (A/M)^{1/2} dtau (M = m0+m1), and position and momentum scaled to a fixed
energy, Levi-Civita (Moser) regularisation gives a state n in RP^3 with
  n' = X(n) + O(r^-3),   (' = d/dtau)
where X generates a free circle action of period 2pi (tau = eccentric anomaly) and the error is smooth in (n, K, 1/r, phi, L/r^2...),
with n-derivatives of the same order, uniformly through collisions. The orbits of X are the Kepler ellipses, so RP^3/X = S^2, the shapes.
Over one turn t and tau increase by comparable amounts, so integrals of powers of r over tau and over t are comparable.

## 3. The encounter
Let rho = k-scaled pericentre of the parabola: rho = L^2/(2mk) for one value of L on the motion, of order J^2. Along the flow
  E' (in t) = -(y/m)V_r - (L/(m r^2)) V_phi.
**Lemma 1.** For |J| >= J0, a motion arriving parabolically satisfies |E| <= C rho^-3 until it either leaves for good or turns back at a
distance >= c rho^3. Its distance r has exactly one minimum before that, and r >= rho/2.
*Proof.* Bootstrap on |E| <= rho^-2. Then r >= rho/2. The first term integrates to at most int |V_r| dr <= C rho^-3 over a monotone piece
of r (no bound on y needed). For the second use r'' >= c/r^2 near the minimum and the resulting lower bound on |y| elsewhere: it is at most C |L| int r^-5 dt <= C rho^{1/2} rho^{-7/2} = C rho^-3. L varies by at most C, that is by a relative amount C rho^{-1/2},
which does not affect these bounds. Where y = 0 and rho/2 <= r <= 2 rho, E = O(rho^-2) gives L^2/(2mr^2) = k/r + O(rho^-2), so
m r'' = L^2/(m r^3) - k/r^2 - V_r = k/r^2 + O(rho^-3) > 0: a minimum. If y = 0 at r > 2 rho then k/r <= 2|E|+..., so r >= c rho^3 and
m r'' < 0. Hence only one minimum before a turn at r >= c rho^3. QED
In particular the visitor stays at distance >= rho/2 while the pair stays within C: no exchange, no triple collision.

## 4. Motions arriving parabolically
**Proposition 2.** For every n_* in RP^3 there is exactly one motion, up to rotation, that arrives parabolically with visitor's
asymptotic time of pericentre 0 and asymptotic state n_*. It depends continuously on n_*. Every motion arriving parabolically is of this
form after a time translation, unique.

*Proof.* Outer elements on the incoming branch: E, L = J - G, and
  T = t - Theta(r,E,L),   w = phi - Phi(r,E,L),
Theta and Phi being the time from and angle from pericentre of the Kepler orbit. For r|E| <= c they are smooth, with
Theta_E = O(r^{5/2}), Theta_EE = O(r^{7/2}), Theta_L = O(r^{1/2}), Phi_E = O(r^{1/2}), Phi_L = O(1) and, relative to its limit, O(r^-1/2). (Constants may now depend on J.)
Inner slow variable: n = e^{tau X} m. Clock: Kepler's equation is t = (A^3/M)^{1/2}(tau - g(n)) with g = e sin u smooth on RP^3 in the
unperturbed problem, so put t = (A(h)^3/M)^{1/2}(tau - g(n)) + s. From E' = O(r^-4 |y| + r^-5) and E -> 0:
E = O(r^-3), K - h = -E - V = O(r^-3); K is defined by h - E - V, implicitly, not through p.
In the time tau the slow variables satisfy
  m' = O(r^-3), s' = O(r^-3), E' = O(r^-9/2), T' = O(r^-2), w' = O(r^-3),
T' because Theta_E E' = O(r^{5/2 - 9/2}), Theta_L L' = O(r^{-5/2}), and the Theta_r terms cancel exactly.
Since r is of order |tau|^{2/3}, integrating from -infinity gives, for prescribed limits (m,s,E,T) = (n_*,0,0,0), deviations
  m: r^-3/2,  s: r^-3/2,  E: r^-3,  T: r^-1/2,  w: r^-3/2.
On tau <= -tau_0 use the norm weighted by these powers. The right sides are Lipschitz with a gain: r depends on (t - T, E, L), with
r_T = O(r^-1/2), r_E = O(r^2), r_L = O(1), so a unit of the norm moves r by O(r^-1/2 r^-1/2 + r^2 r^-3 + r^-3/2) = O(r^-1), and moves m, s by O(r^-3/2);
each right side changes by at most its own bound times O(r^-1) or O(r^-3/2), and T' in addition by O(r^{7/2} r^{-9/2} r^-3). As e^{tau X} is a flow of isometries for a
suitable metric, no loss comes from the inner motion. For tau_0 large the integral operator is a contraction, uniformly in n_*; its fixed
point depends continuously on n_*. The choice w -> 0 fixes the rotation.

Conversely, let a motion arrive parabolically. As q is bounded and K = h - E - V stays bounded, G and L are bounded, so L^2/r^2 -> 0, V -> 0,
E -> 0 and K -> h. For large r, m r'' = -(k/r^2)(1 + O(1/r)), so r is eventually monotone; integrating m r'' dr from infinity, where y = 0, gives
y^2/2m = (k/r)(1 + O(1/r)). (E -> 0 alone would not give this.) So r is of order |t|^{2/3}, and the equations above give
E = O(r^-3) and convergence of m, s, T, w; a time translation makes T -> 0, the constant s is absorbed in the origin of tau, and
uniqueness of the fixed point applies. QED

Prescribing n_* with T -> 0 means: the shape is the X-orbit of n_*, and moving n_* along the X-orbit moves the phase of the pair
relative to the visitor. Give motions the topology of their states at tau = -tau_0; a continuous bijection from the compact RP^3 is a
homeomorphism. This proves (a). The bundle RP^3 -> S^2 is not trivial, as pi_1(RP^3) = Z/2 and not Z.

## 5. The outcome as a continuous function
For x in RP^3 let F(x) = lim E > 0 if the motion escapes, F(x) = 0 if it leaves parabolically, F(x) = -k/r_max if it turns back at r_max.
**Lemma 3.** One of the three happens, and F is continuous.
*Proof.* After the minimum r increases as long as y > 0. If it never turns back it tends to infinity (a finite limit would need
y -> 0 and r'' -> 0, impossible by Lemma 1), and E converges, since |E(infinity) - E(R')| <= C R'^-3 from the distance R' on:
if the motion never turns, E(r) >= -C r^-3, so y^2 >= ck/r and the second term of E' is also controlled, with constants depending on J. The limit is >= 0. Fix x and R'
large. All motions near x reach R', at a state depending continuously on x, if x does not turn back before R'.
Escape: E at R' is continuous, and differs from F by O(R'^-3), uniformly nearby. So F is continuous there.
Capture: r'' < 0 at the maximum, so r_max depends continuously on x.
Parabolic: nearby motions either leave with F <= |E(R')| + C R'^-3, or turn back beyond R', with |F| <= k/R'. For R' large and then x' near x both are small. QED
This gives (b).

## 6. Proof of (c)
Suppose that on every circle F > 0 on one open arc, F < 0 on one open arc and F = 0 at the two end points. Orient the circles by X and let
z(b) be the end point where F passes from negative to positive on the circle over b. Then z is continuous: near b, in a local trivialisation, F keeps
its signs outside small neighbourhoods of the two zeros over b, so the passage from - to + happens in the small neighbourhood of z(b), once.
So z is a global section of the circle bundle RP^3 -> S^2, which would then be trivial. Contradiction. QED

## 7. Remarks
- By time reversal the same holds for departures.
- For the restricted problem with a fixed pair the shape does not vary and the statement is empty.
