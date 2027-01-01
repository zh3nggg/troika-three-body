# A shape from which every parabolic visitor is captured

2027-01-01. Grade C*: a written proof conditional on (G'), an adaptation of the estimates of Guardia-Martin-Paradela-Seara (GMPS, arXiv:2207.14351) to retrograde inner
motion. **The adaptation is ours. It is not stated or proved in their paper**; we indicate why their proofs carry over and re-prove the steps where the direction matters. AI-assisted,
read by an AI referee; no human expert has checked it and it is not formalised. Companion of README.md (the prograde case), whose notation is used.

## 1. Statement
Same setting: planar three-body problem, masses m0, m1, m2 > 0, fixed negative energy, large total angular momentum Theta of the sign of the visitor's. Now the pair
moves in the sense opposite to the visitor. om ~ Theta^3, E ~ Theta^3 as before.

**Theorem.** Assume (G') below. For Theta >= Theta_0 there is a shape z* of the inner orbit within O(Theta^{-2}) of the retrograde circle from which **every motion that arrives
parabolically is captured, whatever the phase of the pair**. If m0 = m1, z* is the circle.

**Hypothesis (G').** For the reflected problem of section 2, with e^{i phi} replaced by e^{-i phi} in every weight and the three exchanges of section 3: the structural estimates of GMPS,
Theorems 7.4, 7.9, 8.5, 8.7, Proposition 7.5 (also for complex u at distance O(1) from +-i/3), Lemmas 4.1, 8.1-8.11, A.1, D.1-D.11, E.1-E.6. Their explicit first-order formulas (Proposition 4.3, Theorem 4.4,
estimate (39)) are for prograde motion and are **not** used; the sizes of section 4 replace them.

## 2. The reflected problem
Reflect the inner orbit: for the pair use Delaunay variables (l, L, g', |Gamma|) with g' = -g, and Poincare variables lambda' = l + g', eta = (L-|Gamma|)^{1/2} e^{i g'}, xi = conj. The visitor's angular momentum
is Theta + |Gamma| = Theta + L - eta xi. The perturbing potential depends on mutual distances, so it is the same function W of (lambda', L, eta, xi, r) as in the prograde case,
with the visitor's angle entering with the opposite sign. The change (69) of GMPS becomes
  lambda' = gamma - phi_h(u),  eta = e^{-i phi_h}(eta0 + alpha),  xi = e^{i phi_h}(xi0 + beta),  G0 = Theta + L0 - eta0 xi0,
and in the kinetic term Lambda - (eta0+alpha)(xi0+beta) + eta0 xi0 changes sign. So f1 changes sign and f2 does not, signs change in the matrix A, phi_h -> -phi_h in P1, and nothing else changes.

## 3. Why the estimates hold
Norms: harmonic k carries the weight |e^{+ik phi}|, alpha carries e^{-i phi}, beta e^{i phi}. At +i/3, |e^{i phi}| ~ dist^{-1/2}; at -i/3, dist^{1/2}. We use the weight at all u, also at large Re u.
- *Lemma A.1.* P1^{[q]} = P^^{[q]} e^{-iq phi}. The proof uses only that (|eta0| + |xi0|) Theta^{3/2} is small, which bounds e_c e^{i phi} at both ends.
- *D.1-D.4, D.8-D.11, E.1, E.2, E.6, 8.1-8.5.* The proofs use the multiplicativity of the weights, the sizes of r_h, y_h, f1, f2, the bound max(|e^{i phi}|, |e^{-i phi}|) <= C dist^{-1/2}, and (|eta0| + |xi0|) Theta^{3/2} small.
  All are invariant under phi -> -phi. Signs of f1 and A play no role.
- *Operator G (Lemma D.5).* G^s h^{[q]}(u) = int h^{[q]}(u+s) e^{iq om s} ds to Re s = +infinity (G^u likewise). Here om = nu G0^3/L0^3 and dist >= kappa G0^{-3}.
  q = 0: as in GMPS, the weight is absent. q != 0: replace the path by the ray from u to infinity with slope of the sign of q and
  |slope| < min(tan beta_1, tan beta_2); it stays in the domain. On it |e^{iq om s}| = e^{-|q| om |Im s|}, dist(u+s) >= c dist(u), |u+s| >= c|u|. As |phi_h'| <= C/dist, the weight at u+s over that at u is at most
  (1 + |s|/dist)^{C|q|} <= e^{C|q||s|/dist}, **whatever the sign in the weight**. Since om dist >= c kappa, for kappa large the exponential wins uniformly in q and |G h^{[q]}| <= C/(|q| om) times the bound of h^{[q]} at u,
  with the same decay n. This gives (1)-(6), with the gain Theta^{-3} for zero mean, and (7), (8) for the weights shifted by e^{+-i phi} (for q = 0 with exponent m -+ 1/2 >= 1, hence the logarithm at m = 3/2).
- *Operator with end points (Lemma E.3).* For q > 0 the integral starts at the top vertex, so that |e^{iq om(t-u)}| <= 1. Between the vertex and u the weight at t over that at u is at most C (dist_u/dist_t)^{C}, times
  (dist_t/dist_u)^{q/2} <= 1 near +i/3, and near -i/3 the weight increases towards u. The exponential again wins for kappa large. For q < 0 exchange the ends. q = 0 as in GMPS.
- *Exchanges.* (a) In (230)-(231) G+ and G- are exchanged for the alpha- and beta-rows, so that Lemma E.4 is applied to the reversed weights. (b) In Lemma 8.6 the constants g(i/3), g(-i/3) of (119) are exchanged.
  (c) In Lemma B of README.md the two exceptional entries are integrated from the opposite ends. With these, E.4, E.5, Lemma 8.6 and Theorem 8.7 follow as in GMPS.
- *Extension by the flow (7.6-7.9).* At distance O(1) from +-i/3; the same weight is kept there; as |phi_h'| <= C, its variation along the paths is beaten by e^{-|q| om |Im s|}.
- *Action (Lemma 8.11)* and *Lemma 8.8*: unchanged, with the new weight. For k > 0 the coefficient of a function constant along orbits is read at +i/3, where now |e^{-ik phi}| ~ dist^{k/2}. So
  **|h^{[k]}| <= |h| (K Theta^{-3/2})^{|k|} e^{-|k|E}** in place of (K Theta^{3/2})^{|k|}.
The last line is the main difference between the two cases: harmonics are damped, not amplified, by the weights.

## 4. Sizes of the harmonics
All in units of e^{-kE}, logarithms in the errors only.
**Harmonic 1 of F.** The quadrupole term of angular order 0 gives b Theta^{-3/2} xi0, b != 0 for all masses; other multipoles of order 0 are smaller by om^{-(l-2)/6}. The octupole gives O(Theta^{-7/2}), zero if m0 = m1.
The octupole also gives O(Theta^{-1/2}|z|^2), smaller than the slope term by Theta|z| <= c Theta^{-1/2}. The remaining terms of higher degree in z are O(Theta^{-3/2}|z| (Theta^{3/2}|z|)^2) and O(Theta^{-9/2}|z|) for eta0. The error is O(Theta^{-5/2} ln^2)(Theta^{-3/2}) = O(Theta^{-4} ln^2 Theta) in value, and O(Theta^{-5/2} ln^2 Theta) after one derivative in z (Cauchy, radius c Theta^{-3/2}).
So on |z| <= c Theta^{-3/2} there is exactly one zero z*, simple, |z*| = O(Theta^{-2}).
**Mean.** By (1) of README.md, <F>(z*) = -c' Theta^{-3} e^{-2E}(1 + o(1)) with c' > 0: F_1 is to leading order a multiple of xi0, the conjugate of eta0, which was the variable in the prograde case. In terms of the
inner orbit: F_1 is a multiple of e e^{iw}, in both cases, and {w, G} = 1 with G = -G_max sqrt(1-e^2) now. So the bracket is negative: capture.
**Harmonic 2 at z*.** As in README.md, sections 4 and 5, F_2(z*) = lambda_2 + O(Theta^N e^{-3E}) and lambda is read in the straightened frame. Lemma B holds with the same proof (for q = 0 the two exceptional entries change ends); at
+i/3 it gives k_a = O(Theta^{-9/2}), k_b = O(Theta^{-3/2}).
| term | bound |
|---|---|
| D^_Lambda, first order, from Lemma A.1 | Theta^{-3} Theta^{3/2} Theta^{-3} = Theta^{-9/2} |
| D^_Lambda, error | Theta^{-5/2} Theta^{-3} = Theta^{-11/2} |
| k_a D^_a | Theta^{-9/2} . Theta^{-3/2} |
| k_b D^_b | Theta^{-3/2} . Theta^{-9/2} |
| k_Y D^_Y | Theta^{-6} . Theta^{-1} |
| means of the k's times harmonic 2 | Theta^{-3} . Theta^{-3}, and for Y Theta^{-9/2} . Theta^{-3/2} |
| Q | Theta^{-5} . Theta^{-3} |
The first line uses the tilted paths of section 3 for G^u and G^s, evaluated near the vertex; horizontal paths would give only the size of the mean.
All are O(Theta^{-9/2} ln^c Theta), smaller than the mean by Theta^{-3/2} up to logarithms. Harmonics k >= 3 and the nonlinear remainders are O(Theta^N e^{-3E}). Hence F(s, z*) < 0 for all s: capture. QED

## 5. Consequences
- Under (G) and (G'), for large Theta **both kinds of shape exist**: one near the prograde circle from which every visitor escapes, one near the retrograde circle from which every visitor is captured.
- The indices of the first harmonic at the two shapes are +1 and -1 and cancel, while the bundle of topology.md has Euler number +-2. So the simple pattern fails at a third shape, outside both neighbourhoods |z| <= c Theta^{-3/2}. First-order theory predicts a pair of further capture
  shapes at retrograde eccentricity about sqrt(6/(7 om)); they lie at |z| ~ Theta^{-3/2}, outside the range of the estimates.
- Capture at every phase removes the mechanism by which, on the axis, a long return flight leads to an escape for some arrival phase. This does not decide whether oscillatory motions are limits of escaping ones in the planar problem.

## 6. Numerical support
Masses 1,1,1, retrograde circle. All sampled phases are captured at pericentre distances 1.5 to 4.5 (semi-major axis 1). The first-order slope in xi times Theta^{3/2} goes from .190 to .156 and harmonic 2
times Theta^{9/2} from .0402 to .0398 between distances 6 and 48. Direct integration over first order: mean 1.02 at 3.5 and 4; harmonic 2 .98 at 3.5, and 1.19 at 4, where it still depends on the starting distance (700).
Phases between the samples were not checked.
