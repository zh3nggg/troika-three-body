# An index formula for mean capture

2027-01-01. Grade P: written proofs, AI-assisted, read by an AI referee; no human review, not formalised. Abstract statements; section 6 says what would be
needed to apply the count to three bodies. We found no earlier version in a few searches and make no claim of priority.

## 1. Setting
(P, w) is a symplectic 4-manifold, {q,p} = 1. Lambda generates a free circle action, period 2pi, angle l, {l,Lambda} = 1.
W- = {Lambda = Lambda_0}, compact connected, B = W-/S^1 with area sigma_0, Euler number e != 0.
W+ is a C^2-close graph over W- whose characteristics all close after one turn and form a circle bundle, with the
**same reduced area** as W-. In Darboux coordinates (l, Lambda, x, y) over a disc D of B, {x,y} = 1, write
  W+ :  Lambda = Lambda_0 + F(l,x,y),   F = sum_k F_k(x,y) e^{ikl},   F_k = u_k + i v_k.
Meaning: W- are the orbits arriving parabolically, W+ those leaving parabolically. For a point of W-, F > 0 means that it lies
below W+ in Lambda, i.e. the outer body has more than parabolic energy: **escape**. F < 0 is **capture**.
(With f = energy gained by the inner pair, f = -nF to first order.)

## 2. Lemma (action)
Every characteristic circle of W+ has action oint (Lambda dl + y dx) = 2 pi Lambda_0 for the charts of section 1.
Intrinsically: the w-area of the thin annulus joining it to the matching circle of W- is 0.
*Proof.* Closed characteristics are critical for the action among nearby closed curves in W+, so the action is constant on the
connected family. Near W-, w = pi^*sigma_0 - d((Lambda-Lambda_0) theta), theta a connection form. C^1-close circle bundles are
isomorphic by a map close to the identity. Pulling back, pi^*(sigma_+ - sigma_0) = d(eta), and oint eta over a fibre is, up to sign, the difference
of the actions. The areas agree, so sigma_+ - sigma_0 = d(rho) on B and eta - pi^*rho is closed. As e != 0 the fibre is torsion in
H_1, so oint eta = 0. QED
Both hypotheses matter: for e = 0, {Lambda = Lambda_0 + c} is a counterexample; for e != 0 unequal areas shift the constant.

## 3. Theorem 1 (mean, in a fixed Darboux chart)
If F is of size d in C^2 over D, then uniformly on smaller discs
  **< F >_l (z) = 2 sum_{k>=1} (1/k) {u_k, v_k}(z) + O(d^3).**
*Proof.* Characteristics of W+ satisfy x' = -F_y, y' = F_x (critical points of oint (F dl + y dx)). Take the closed one with mean z and
write it z + z1(l), <z1> = 0. With Phi the l-primitive of F - <F> of mean 0, z1 = (-Phi_y, Phi_x) + O(d^2). The action, by the Lemma,
gives 0 = <F(z)> + <F_x x1 + F_y y1> + <y1 x1'> + O(d^3). Since <y1 x1'> = (1/2)<y1 x1' - x1 y1'> = -(1/2)<F_x x1 + F_y y1>,
<F(z)> = -(1/2)<F_x x1 + F_y y1> = (1/2)<{F, Phi}>. Insert Phi_k = F_k/(ik) and {u+iv,u-iv} = -2i{u,v}: the sum is
2 sum (1/k){u_k,v_k}. Every small loop's mean is attained, so z is arbitrary (degree argument). QED

**Chart dependence.** <F>(z) is not a function on B: l -> l + alpha(x,y) changes it by a bracket of <F^2> with alpha, of order d^2.
Where F_1 = 0 and the other harmonics are o(d) the change is o(d^2), so the sign of the mean at such a zero is intrinsic.

The size d may depend on the disc: only the constant in the
Lemma is global.

## 4. Theorem 2 (index)
Let F = d h + o(d) in C^3, h fixed, h_1 with nondegenerate zeros, h_k = 0 for k >= 2. For small d,
  **#{zeros of F_1 with <F> < 0} - #{zeros with <F> > 0} = (1/2pi) dArea/dLambda,** which is **2** for Kepler (Area = 4 pi Lambda).
*Proof.* Fix a connection, so that F_1 e^{il} is a global section of a line bundle E; the signed count of its zeros is deg E, and at a zero sign<F> =
sign{u_1,v_1}. Duistermaat-Heckman: deg E = -(1/2pi) dArea/dLambda (sign checked on C^2). Capture is <F> < 0. QED
With d varying over B it is enough that this holds, with d comparable on a disc, near each zero, and |F_1| >> d(z)^2 elsewhere.

**Genuine portal**: F < 0 for all l. Sufficient at a zero with <F> < 0: |<F>| > 2 sum_{k>=2}|F_k|. Not automatic; <F> is only O(d^2).

## 5. Theorem 3 (soft)
N -> B a circle bundle with e != 0 over a closed oriented surface, F: N -> R continuous. Some fibre does not split into one open arc F > 0,
one open arc F < 0 and two points. *Proof.* Else the upward zero is a continuous section. QED
This does not force a portal: more sign changes or tangential zeros are the alternatives.

## 6. Three bodies: what is missing
1. W- and W+ are smooth hypersurfaces in the space of orbits near the parabolic level (known for local manifolds of parabolic
   infinity in related settings; to be located for the full reduced problem, inner collisions regularised) and are complete
   RP^3 bundles: no exchange or triple collision for any shape at the chosen angular momentum J. topology.md gives the bundle of arrivals
   and excludes exchange and triple collision for large |J|; missing are smoothness and that W+, after transport through the encounter, is a global graph over W-.
2. Their reduced spaces are both the Kepler sphere of area 4 pi Lambda_0. This should follow because the limiting inner state exists on
   parabolic orbits and is symplectic. *Sketch, not a proof:* r ~ t^{2/3}, so the tidal force on the inner pair is O(t^-2), and
   the outer energy changes at rate O(t^-3). With the total energy fixed, Lambda differs from its limit by O(t^-2), so l - nt, gamma and G
   converge. On W+ the outer part of w tends to 0 in the radial variables and becomes -d(phi)^dG in the angular ones. The limit is
   d(gamma - phi)^dG, the Kepler form. Missing: the same convergence for first derivatives, and bijectivity.
3. The splitting is exponentially small with F_1 dominating in C^2 near its zeros. The size varies strongly over the sphere as the outer
   momentum is J - G. Guardia-Martin-Paradela-Seara (arXiv:2207.14351) treat near-circular inner motion only.
4. Zeros nondegenerate; for portals the inequality of section 4.

## 7. Numerics
Theorem 1 was compared with random surfaces W+ in C^2 (error/d^3 constant while d drops by 4) and Theorem 2 with 40 random generating functions with 1, 3 or 5 zeros (40 of 40). For three
bodies the mean outer energy change at nine zeros of the first harmonic was compared with the formula, without fitted parameters: ratios .989 to 1.005 where the perturbation is weak, 1.03 and 1.14 at the two strongest.
