# The close pair keeps its energy for exponentially long times

**Question.** Two bodies form a close pair and a third moves far away. The masses are arbitrary, the orbit of the pair may be very eccentric or strongly inclined, and the slow motion may be chaotic. How long does the pair keep its energy, and hence its semi-major axis?

**Short answer.** At least for a time exponential in the cube of the angular momentum.

**Status.** Theorems 1 and 2 are **grade L**: proved in Lean 4 with mathlib from Newton's equations for three point masses in space, with the three standard axioms only. Sections 3 and 4 describe the proof in words. No human expert has reviewed the text or the choice of definitions.

## 1. Statements

Three bodies with masses $m_0,m_1,m_2>0$ and $G=1$ move in $\mathbb R^3$ under Newton's equations, for all time and without collisions, with the centre of mass at rest at the origin. Let $h$ be the total energy and $J$ the length of the total angular momentum. For a pair $i,j$ let

$$E_1=\frac12\,\frac{m_im_j}{m_i+m_j}\,|v_j-v_i|^2-\frac{m_im_j}{|q_j-q_i|}$$

be its energy. While $E_1<0$, the osculating semi-major axis of the pair is $a=-m_im_j/(2E_1)$.

**Theorem 1 (stability of the pair).** Fix the masses, $\eta>0$ and $b\ge0$. There are $J_0,C,a_0>0$, depending only on these, such that the following holds for every motion with $h=-\eta$ and $J\ge J_0$. If at time $0$ the bodies $i,j$ are closer to each other than either is to the third, and

$$-\eta-\frac b{J^2}\le E_1(0)\le-\frac\eta2,$$

then

$$|E_1(t)-E_1(0)|\le\frac C{J^4}\qquad\text{for }0\le t\le e^{a_0J^3}.$$

Lean: [`NBody.pair_energy_stable_cubic`](../../lean/ThreeBody/CubicStability.lean#L221). Release v0.16.0 had the weaker bound $C/J^3$ for times up to $e^{a_0J^2}$, with a simpler proof. It remains as [`NBody.pair_energy_stable`](../../lean/ThreeBody/PairStability.lean#L232).

**Theorem 2 (no exchange).** Let $P=m_0m_1+m_0m_2+m_1m_2$ and $M=m_0+m_1+m_2$. If $h<0$ and $J^2|h|>2P^3/M$, then a pair that is strictly the closest at one time is strictly the closest at all times. Lean: [`NBody.closest_pair`](../../lean/ThreeBody/HillSpace.lean#L139).

## 2. What the theorem says and what it does not

- **No small mass.** The small parameter is $1/J$. The masses are fixed and arbitrary.
- **No condition on the shape.** The eccentricity of the pair may be as close to $1$ as one likes, so that close encounters occur, and the inclination is arbitrary. The outer orbit may be bound. It may also be unbound, as long as the lower bound on $E_1(0)$ holds.
- **The hierarchy is a consequence.** It follows from the hypotheses that the third body stays at a distance of order at least $J^2$ during the whole time.
- **Why it is not a consequence of the conservation laws alone.** As long as $-\eta-(b+1)/J^2\le E_1\le-\eta/4$, energy and angular momentum give $|E_1+\eta|\le D_0/J^2$ with a constant $D_0$. They do not exclude that the third body slowly takes energy from the pair, so that $E_1$ falls below this range. The theorem excludes it for an exponentially long time, with an error smaller than $D_0/J^2$ when $J$ is large.
- **The exponent.** In the units of Theorem 1 the pair has a frequency of order $1$, and the angular velocity of the third body is at most of order $J^{-3}$. So $J^3$ is the exponent one expects from averaging over one fast phase. We prove no lower bound and do not claim that either power of $J$ is optimal.

Limits:

- The constants exist by an explicit construction, but they are not optimised and we have not evaluated them. In the proof $J_0$ is at least the fortieth power of a constant larger than $2$. The theorem gives no life time for an actual triple star.
- Only the axis of the pair is controlled. Its eccentricity and orientation can change substantially on shorter times.
- Collisions are excluded by assumption. Existence of the motion for all time is part of that assumption.
- The Lean statement is for $t\ge0$. Reversing time, $(q(t),v(t))\mapsto(q(-t),-v(-t))$, preserves the hypotheses and gives the same bound for $-e^{a_0J^3}\le t\le0$. This remark is not in the Lean file.
- The constant in Theorem 2 is not sharp. For three unit masses the condition reads $J^2|h|>18$.

## 3. Idea of the proof

The pair is a fast oscillation and everything else is slow. With one fast phase there are no small divisors, so the average of the energy over the fast phase can be corrected to a quantity that is conserved up to an exponentially small error. Four points need care.

1. **Close encounters.** In the variables of Kustaanheimo and Stiefel the Kepler motion of the pair becomes a harmonic oscillator in $\mathbb R^4$, and a collision of the pair is an ordinary point. Every collision-free motion is the projection of a solution of Hamilton's equations for
   $$K=\text{oscillator}+\text{perturbation},\qquad K=0,$$
   in a new time with $dT$ proportional to $dt/|x|$, where $x$ is the separation of the pair.
2. **A domain without an outer edge.** The third body may go very far away. In the units $r=J^2\tilde r$, $P=\tilde P/J$ for its position and momentum the perturbation has a Hamiltonian vector field of size $O(J^{-2})$ (reduced to $O(J^{-3})$ in point 4) on a complex neighbourhood whose width does not depend on $J$ or on the distance.
3. **The energy at each instant.** The action of the oscillator itself is not enough. Its variation is only bounded by $O(1/J)$, and during a close encounter it carries almost no information on $E_1$. One has to go to second order: the average $\overline X$ of the perturbation $X$ over the fast phase is conserved up to $O(J\varepsilon^2)$, where $\varepsilon$ is the size of the vector field. On $K=0$ this average is, up to a constant factor and an error $O(J^{-4})$,
   $$-D\,(k+|x|D)\quad\text{plus a constant},\qquad D=E_1+\eta,\quad k=m_im_j,$$
   and since $k>0$ it controls $D$ at every instant, also when $|x|$ is small. With $\varepsilon=O(J^{-2})$ this gives the earlier bound.
4. **A frame with constant frequency.** The loss in point 2 comes from one effect: the frequency of the pair depends on the slow variables in order $J^{-2}$. Two explicit changes of variables remove it. Each has the form
   $$u\mapsto e^{-g}u,\qquad U\mapsto e^{g}U,$$
   where $g$ depends on $\tilde P$ alone or on $\tilde r$ alone, and the conjugate slow variable is shifted by $\pm J^{-1}(u\cdot U)\nabla g$ so that the map is symplectic. Take for $4g$ the kinetic energy of the outer motion, respectively its Kepler potential, divided by $\eta$. Let $S$ be the sum of the two values of $4g$ along the composition. Then the Hamiltonian in the new variables is exactly
   $$e^{S/2}\,(\text{oscillator}+X),\qquad X=\text{const}+\text{const}\cdot S_0+O(J^{-4}),$$
   where $S_0$ depends on the slow variables only. On the level $0$ the factor $e^{S/2}$ only changes the time. A function of the slow variables has a vector field smaller by the factor $J^{-1}$, hence $\varepsilon=O(J^{-3})$. At real points $S_0=-D/\eta+O(J^{-4})$, so the average still controls $D$ at every instant.

Finally the angular momentum closes the argument. As long as $E_1$ stays within $J^{-2}$ of its initial value the motion is in the good domain, and there the change of $E_1$ is at most $C/J^4<J^{-2}$. So the motion cannot leave the domain before the time $e^{a_0J^3}$.

## 4. Where to find the steps in Lean

| Step | Module |
|---|---|
| One fast phase, abstract form in a Lie algebra of observables, second order | [`AdiabaticSecond`](../../lean/ThreeBody/AdiabaticSecond.lean#L210) |
| The same for a holomorphic Hamiltonian system with a linear circle action | [`CircleSecond`](../../lean/ThreeBody/CircleSecond.lean#L60) |
| Newton's equations in Jacobi coordinates | [`Jacobi`](../../lean/ThreeBody/Jacobi.lean) |
| Lifting collision-free motions to the regularised Hamiltonian system | [`KSHamiltonianMotion`](../../lean/ThreeBody/KSHamiltonianMotion.lean#L39) |
| The potential of the third body on a complex domain | [`NewtonPotential`](../../lean/ThreeBody/NewtonPotential.lean) |
| The vector field of the perturbation is at most a constant over $J^2$ | [`KSEstimate`](../../lean/ThreeBody/KSEstimate.lean#L109) |
| The average of the perturbation at real points | [`KSMean`](../../lean/ThreeBody/KSMean.lean#L74) |
| No exchange, and the distance of the third body | [`HillSpace`](../../lean/ThreeBody/HillSpace.lean#L139) |
| The angular momentum keeps the motion in the domain | [`HillRegion`](../../lean/ThreeBody/HillRegion.lean#L70) |
| The explicit symplectic maps of point 4 | [`Squeeze`](../../lean/ThreeBody/Squeeze.lean#L173) |
| The Hamiltonian in the new variables, an exact identity | [`Frame`](../../lean/ThreeBody/Frame.lean#L141) |
| The remainder is $O(J^{-4})$, the vector field $O(J^{-3})$ | [`FrameRemainder`](../../lean/ThreeBody/FrameRemainder.lean#L310), [`FrameField`](../../lean/ThreeBody/FrameField.lean#L74) |
| Real motions in the new variables | [`FrameMotion`](../../lean/ThreeBody/FrameMotion.lean#L256) |
| One step, then the closing argument | [`CubicStep`](../../lean/ThreeBody/CubicStep.lean#L184), [`CubicStability`](../../lean/ThreeBody/CubicStability.lean#L60) |
| The same for the earlier, weaker bound | [`EnergyStep`](../../lean/ThreeBody/EnergyStep.lean#L110), [`PairStability`](../../lean/ThreeBody/PairStability.lean#L103) |

## 5. Relation to earlier work

**This is not the first machine-checked theorem on exponentially long stability in celestial mechanics.** S. Armstrong and Z. Komargodski's [KAM-dev](https://github.com/scottnarmstrong/KAM-dev) has earlier Lean proofs of exponential stability for $n\ge2$ planets around a moving star, in the plane (after Nekhoroshev 1977) and [in space](https://github.com/scottnarmstrong/KAM-dev/blob/main/docs/results/LP.md), which includes three bodies. We read the statements and did not rebuild the project. There the small parameter is the mass of the planets, for a compact range of axes and a bound on the angular momentum deficit. All semi-major axes are controlled in both time directions, and existence without collisions is proved. Here the masses are fixed and the angular momentum is large, and only the axis of the pair is controlled. Neither result contains the other.

**A statement of this kind is expected by experts.** A. Clarke, J. Fejoz and M. Guardia, [Why are inner planets not inclined?](https://arxiv.org/abs/2210.11311), remark on page 8, for a hierarchical four-body problem, that a drift of the semi-major axes must take an exponentially long time. They refer to Niederman's work and do not give a proof.

**One distant passage.** In stellar dynamics it is known from approximate calculations that the change of the energy of a binary caused by one distant passage of a third star is exponentially small. See A. E. Roy and M. Haddow, [Energy change in a hard binary due to distant encounters](https://eprints.soton.ac.uk/259595/) (2003), for a parabolic passage, where D. C. Heggie (1975) is the usual earlier reference. We know these papers only through the abstract of the first and through citations. Theorem 1 is a rigorous statement about all passages during an exponentially long time, with a bound for $E_1$ itself at each instant.

**The principle is known.** Averaging over one fast phase without small divisors, with an exponentially small remainder, goes back to A. Neishtadt (1984). Q. Chen and G. Pinzari, [Exponential stability of fast driven systems](https://arxiv.org/abs/2009.12270), give a normal form with one fast variable and apply it to the Euler integral of the three-body problem near collisions. L. Niederman, *Stability over exponentially long times in the planetary problem*, Nonlinearity 9 (1996), treats small planetary masses. We know that paper only through its abstract and citations.

**Regularisation and averaging** of the lunar problem to finite order, with KAM tori, are due to J. Fejoz in the plane and to L. Zhao in space ([quasi-periodic solutions](https://arxiv.org/abs/1308.5529), [almost-collision orbits](https://arxiv.org/abs/1308.2484)).

**Theorem 2 is classical** in substance: it is Hill stability, studied through the quantity $J^2h$ by many authors, among them C. Marchal and G. Bozis (1982). We have not read that paper itself. What is offered here is a machine-checked version with an explicit, non-sharp constant.

We have not found Theorem 1, for fixed arbitrary masses and an exponentially long time, in the literature. Our search was limited and references are welcome.

[Research projects](../README.md) · [Claims and grades](../../STATUS.md)
