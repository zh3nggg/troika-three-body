# A shape from which every parabolic visitor escapes

2027-01-01. Grade C* (first released as C, see CORRECTIONS.md): a written proof conditional on hypothesis (G) below. AI-assisted, read by an AI referee; no human expert has checked it and it is
not formalised.

## 1. Statement
Planar three-body problem, masses m0, m1, m2 > 0, equal ones allowed. Notation and estimates of Guardia-Martin-Paradela-Seara, *Hyperbolic dynamics and
oscillatory motions in the 3 body problem*, arXiv:2207.14351 (GMPS). Theta: total angular momentum in their units; E = exponent of their splitting, of order Theta^3;
z = (eta0, xi0) shape of the inner ellipse near the prograde circle.

**Hypothesis (G).** Our formulation of estimates taken from the statements and proofs of GMPS: Proposition 4.3, estimate (39), Theorems 4.4, 7.4, 7.9, 8.5, 8.7,
Proposition 7.5 (extended by us to complex u at distance O(1) from +-i/3), Lemmas 4.1, 8.1-8.11, A.1, D.1-D.4, E.3-E.6. The k-th harmonic h_k e^{ik gamma} is measured with weight |e^{-ik phi}|, where
|e^{i phi}| ~ dist^{-1/2} at +i/3 and ~ dist^{1/2} at -i/3. The theorem is conditional on (G), not only on the theorems stated in the introduction of GMPS.

**Theorem.** Assume (G). For all masses and a fixed negative energy there is Theta_0 such that for total angular momentum Theta >= Theta_0 there is an inner shape z*,
|z*| = O(Theta^{-2}), from which **every motion that arrives parabolically escapes with positive limiting speed, whatever the phase of the pair**.

So here the first harmonic vanishes, and the second-order drift beats the second harmonic: by Theta^{1/2} up to logarithms in the proof, by Theta^{3/2} in the
first-order prediction.

## 2. The function F and its mean
In the orbit space near the parabolic level take Darboux coordinates (s, Lambda, x, y) adapted to W- = {Lambda = Lambda_0}, the incoming parabolic motions, s the phase.
The outgoing parabolic motions form W+ = {Lambda = Lambda_0 + F(s,x,y)}. A point of W- with F > 0 escapes, with F < 0 is captured
(topology.md, Lemmas 1 and 3: the sign decides the outcome). This F is a height in Lambda, the F of topology.md an energy; only the signs agree.
W- and W+ are the unions of the cylinders W^u(P_z), W^s(P_z) of the periodic orbits at infinity. These are isotropic and each circle on them has the action
2 pi Lambda_0 (GMPS, Lemma 8.11). This replaces the Lemma of mean.md, section 2. Hence (mean.md, Theorem 1)
  <F> = 2 sum_k (1/k){u_k, v_k} + O(Theta^N e^{-3E}),   F_k = u_k + i v_k.                          (1)

## 3. The first harmonic
On |z| <= c Theta^{-3/2} the first harmonic is, up to e^{-E} and constants, Theta^{-1/2} a + Theta^{3/2} b eta0 + errors, a ~ m1 - m0, b != 0. It is enough that the error is
O(Theta^{-1} ln^2 Theta) in value, hence O(Theta^{1/2} ln^2 Theta) in the first derivative; the quadratic terms give O(Theta). So F_1 has exactly one zero z* there, simple, |z*| = O(Theta^{-2}); z* = 0 if m0 = m1.
The bracket at z* has size c Theta^3 e^{-2E}, so by (1) <F>(z*) = c' Theta^3 e^{-2E}(1 + o(1)), and c' > 0 (escape): the leading part of
F_1 is a non-zero multiple of the complex eccentricity e e^{iw} in the phase l + w, and {e cos w, e sin w} > 0 with {w, G} = 1, G = G_max sqrt(1-e^2), for prograde motion.

It remains to show F_k(z*) = o(Theta^3) e^{-2E} for k = 2, with a summable bound for k >= 3.

## 4. Reduction to one cylinder
Take W^s(P_z'), z' constant, chosen so that its curve s -> (Lambda_0 + lambda(s), z* + zeta(s)) has <zeta> = 0. Then |z' - z*| = O(Theta^{-6}), in the range |dz| <= c Theta^{-3} of
GMPS. The curve is a characteristic of W+: F(s, z* + zeta(s)) = lambda(s), zeta' = (-F_y, F_x). Therefore
  F(s,z*) = lambda(s) - grad F . zeta + O(Theta^N e^{-3E}),
and in harmonic 2 the products of first harmonics give a multiple of {F_1,F_1} = 0, exactly. So F_2(z*) = lambda_2 + O(Theta^N e^{-3E}), and similarly lambda_1 = O(Theta^N e^{-3E}).

## 5. Bound of lambda_2
**Frame.** Along W^u(P_z*) let Psi be the fundamental matrix of the equation of variations given by Theorem 8.7 (both manifolds equal to W^u), Psi = Phi~_A(Id + P), Phi~_A the modified matrix of Lemma 8.6,
|P| <= C Theta^{-3} ln Theta in the matrix norm of weight 1/2. The tangent vectors of W- in the directions eta, xi are Psi c^eta, Psi c^xi, with c constant along orbits.

**Lemma B.** For harmonic +1, |c^eta_Lambda| <= C Theta^{3/2} ln^2 Theta e^{-E} and |c^xi_Lambda| <= C Theta^{-3/2} ln^2 Theta e^{-E}.
*Proof.* Work in (u, gamma); the straightening of Theorem 8.5 is applied afterwards. The tangent vectors solve the linear equation of variations
L X = (A + B + R)X. At Re u = -rho, rho fixed, and distance O(1) from +-i/3, they are e_eta + O(Theta^{-3} ln Theta) and e_xi + O(Theta^{-3} ln Theta), by Proposition 7.5 and Cauchy estimates in z.
Write X = Phi~_A (Id + P^-) e + (data of size Theta^{-3} ln Theta), Phi~_A the modified matrix of Lemma 8.6, where P^- solves the integral equation of Theorem 8.7 with the integrals started at Re u = -rho
instead of the complex end points, except for two entries, see below.

Claim: up to a factor C ln Theta the integral maps weight 3/2 to weight 1/2. Take harmonic q and entry weight e^{ij phi}, j in {-2,...,2}; near +i/3 the integrand is at most
dist^{-3/2 - (q+j)/2} and we want dist^{-1/2 - (q+j)/2}.
 * q >= 1: horizontal path. The exponent 3/2 + (q+j)/2 is >= 1, with equality only for q = 1, j = -2, which costs a logarithm.
 * q <= -1: |e^{iq om s}| decays when Im s < 0. Start in that direction; the exponential gains 1/(|q| om), which is at most dist/(|q| kappa), and beats the powers, uniformly in q for kappa large.
 * q = 0, j >= -1: the exponent is >= 1; at most a logarithm.
 * q = 0, j = -2 (the alpha-entry of the xi-column): the exponent is 1/2 and the integral from Re u = -rho tends to a constant at +i/3 instead of vanishing. **For this entry integrate from +i/3.**
Near -i/3 the same holds with (q,j) replaced by (-q,-j) and the two columns exchanged; the exceptional entry is the mean of the beta-entry of the eta-column, integrated from -i/3.
The two exceptions change the initial data: the solutions obtained are the tangent vectors with e_eta, e_xi replaced by e_eta + O(Theta^{-3} ln Theta) e_xi and e_xi + O(Theta^{-3} ln Theta) e_eta.
Only the span of the two tangent vectors matters below, so this is allowed.
The factor Theta^{-3} of R times the largest value Theta^{3/2} of the weight, times logarithms, is small, so the equation is a contraction and |P^-| <= C Theta^{-3} ln^2 Theta in weight 1/2.
By the algebra property of the matrix norm c = (Id + P)^{-1}(Id + P^-)e has a Lambda-component bounded in the column-weighted norm by C Theta^{-3} ln^2 Theta dist^{-1/2}. It is constant along orbits; evaluate at
dist ~ Theta^{-3} from +i/3 (Lemma 8.8), where |e^{i phi}| ~ Theta^{3/2}: harmonic +1 gives Theta^{3/2} e^{-E}, dist^{-1/2} gives Theta^{3/2}, the column weight gives Theta^{3/2} for eta and
Theta^{-3/2} for xi. Total: Theta^{-3 + 3/2 + 3/2 +- 3/2} = Theta^{+-3/2}. QED

**Reading lambda.** Within the energy level W- is a graph Lambda = Lambda^-(u, gamma, alpha, beta). With D^ the straightened difference of W^u(P_z*) and W^s(P_z'),
  kappa_0 lambda = D^_Lambda - k_Y D^_Y - k_a D^_a - k_b D^_b + Q(D^,D^),
where k_a, k_b come from Lemma B, k_Y from P_21, and replacing the matrix of the pair (W^u,W^s) by Psi changes the k's by terms with the same bounds (Theorem 8.7 holds for both).
kappa_0 = 1 + o(1) is an orbit function, whose oscillation O(Theta^N e^{-E}) meets lambda_1 = O(Theta^N e^{-3E}) only. Q has coefficients of the size of second derivatives of the manifolds at real points,
O(Theta^{-5}) + O(Theta^{-3}|z|); Q and the remainders are bounded in sup norm.
As <zeta> = 0, the action and the energy relation make the means of all components of D^, Y included, O(Theta^N e^{-2E}).

**Harmonic 2, in units of e^{-2E}** (logarithms omitted; all bounds for harmonic +1 times +1, or mean times harmonic 2):
| term | bound |
|---|---|
| D^_Lambda, first order | Theta^{3/2}, section 6 |
| D^_Lambda, error | Theta^{1/2} |
| k_a D^_a: (Theta^{3/2})(Theta) | Theta^{5/2} |
| k_b D^_b: (Theta^{-3/2})(Theta^{3/2}) | 1 |
| k_Y D^_Y: Theta^{-3} . Theta^2 | Theta^{-1} |
| means of the k's times harmonic 2: <= Theta^{-3/2} . Theta^{5/2}, and Theta^{-9/2} . Theta^{9/2} for Y | Theta |
| Q | Theta^{-5} . Theta^3 |
All are o(Theta^3), logarithms included. So F_2(z*) = O(Theta^{5/2} ln^c Theta) e^{-2E} = o(<F>). The harmonics k >= 3 of the linear part are
O((K Theta^{3/2})^k Theta^N e^{-kE}) by Lemma 8.8, and the nonlinear remainders beyond Q are O(Theta^N e^{-3E}) in sup norm. Hence F(s,z*) > 0 for all s. QED

## 6. Harmonic 2 of the first order
A multipole of degree l and angular order m contributes at most K^{l+|m-2|} om^{-1 - 2(l-2)/3} om^{(l+m-1)/2} |z|^{|m-2|} e^{-2E}: on the contour at distance om^{-1/2} from sigma = i one has
|1+sigma^2|^{-1} <= K om^{1/2}, and |e^{-imf}| <= (K om^{1/2})^m. With om ~ Theta^3, |z| <= C om^{-2/3} and m = 2 + j, j >= 0, the exponent is 1/2 - (l-2)/6 - j/6. For j < 0 it is smaller; for m < 0 use
|e^{-imf}| <= 1 on the contour. So
the sum is dominated by l = 2, j = 0 and is O(om^{1/2}) = O(Theta^{3/2}), the tail being geometric with ratio K om^{-1/6}.

## 7. Consequence, and what is not covered
- With topology.md: the simple pattern "one arc of escape, one arc of capture" also fails at some shape with |z| > c Theta^{-3/2}. (Only section 3 is used.)
- Retrograde orbits: see [retrograde.md](retrograde.md): near the retrograde circle there is a shape from which every visitor is captured. That result needs a further adaptation of the estimates.
- Numerical support: equal masses, prograde circle, all sampled phases escape for pericentre distances 2.5 to 6 semi-major axes.
