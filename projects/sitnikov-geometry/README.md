# Oscillatory initial conditions in the elliptic Sitnikov problem

**zh3nggg · 31 December 2026 · Grade L · AI-assisted, no external peer review**

For each eccentricity $0<e<1$, fix the instant at which the particle crosses the plane upwards. How large is the set of upward speeds leading to indefinitely repeated excursions of unbounded height? **In every left neighbourhood of the critical return speed its Hausdorff dimension is strictly greater than $3/5$.** We also obtain local bounds in the physical state plane and identify the common escape boundary there.

[Proof of the dimension bounds](dimension.md) · [Escape boundaries and statistics](boundary.md) · [Lean checks](../../lean/Check.lean)

## Equation and sets

Use the normalization of the [Sitnikov note](../sitnikov/README.md). The two equal primaries have total mass one, their relative semimajor axis is one and their period is $2\pi$. Let $E$ solve $E(u)-e\sin E(u)=u$ and put $c(u)=((1-e\cos E(u))/2)^2$. With initial date $d$ and elapsed physical time $t$ the axial equation is

$$
\dot z=v,\qquad
\dot v=-\frac{z}{(z^2+c(d+t))^{3/2}}.
$$

Write $O_d$ for initial states $(z(0),v(0))$ whose solution has arbitrarily late zeros and exceeds each prescribed height in absolute value at arbitrarily late times. For $O_d^{\pm}$ require the same two properties also in negative time, for the same solution. Write $U_d^+$ and $U_d^-$ for escape to positive and negative infinity, including escape at zero limiting speed. All closures and boundaries below are taken in the full state plane unless specified otherwise.

## Results for every eccentricity

1. **A prescribed crossing date.** At each real date $a$, let $v_*(a)$ be the supremum of positive speeds from $z=0$ which give a later zero. For every $\varepsilon>0$,

$$
\dim_H\{v>0:(0,v)\in O_a,\quad v_*(a)-\varepsilon<v<v_*(a)\}>\frac35.
$$

There is also a bound $C$ depending only on the eccentricity with the following property. At the same date, for every such interval and every $A>0$, consider the speeds giving forward bounded motion which lie on both speed-set frontiers (bounded and oscillatory), reach height greater than $A$ before the first return, and satisfy $|z|\le C$ from that return onward. This set has Hausdorff dimension greater than $3/5$. See the [fixed-line corollary](dimension.md#bounded-motion-on-a-fixed-speed-line).

2. **A prescribed observation date.** For every real $d$ and every open set $V$ meeting $\overline{O_d}$,

$$
\dim_H(V\cap O_d)>\frac85,\qquad \dim_H O_d^{\pm}>\frac65.
$$

The second estimate is global. The first is local even at a point of the closure outside $O_d$.

3. **A common boundary for six outcomes.** At each $d$ the set $X_d=\overline{O_d}$ is nonempty and nowhere dense, and

$$
X_d=\partial U_d^+=\partial U_d^-=\partial(U_d^+\cup U_d^-).
$$

More precisely, there are six disjoint classes of forward motion. A trajectory has bounded height for all future time, is oscillatory, or escapes in one of two directions with either zero or nonzero limiting speed. Every neighbourhood of every point of $X_d$ meets all six classes. **The union of any nonempty proper subfamily has boundary exactly $X_d$.** In particular, even the set of forward bounded states has this boundary.

4. **Physical time on the boundary.** A dense residual subset of $X_d$ consists of points of $O_d$ for which the set of subsequential limits of $z(t)^3/t^2$ as $t\to+\infty$ is exactly $[-9/2,9/2]$. On the same set two families of bounded time averages have the full intervals of limits specified in the [boundary note](boundary.md). The residual set can depend on $e$ and $d$.

These statements concern the axial differential equation itself. They give no sign or value for the Lebesgue area of the oscillatory set. No restriction to a small eccentricity or to a transversal intersection of invariant manifolds is imposed. The circular and collision limits are excluded.

## Prescribed time fractions

For every $0\leq \alpha\leq 1$, one may also prescribe that a fraction $\alpha$ of physical time be spent far above the plane at arbitrarily small speed, and the remaining fraction far below. The speed-line and local plane bounds above still hold for each fraction. The global two-sided bound permits independent prescriptions in the two time directions. See the [proof and precise quantifiers](profiles.md).

## Cumulative occupation times

Instead of prescribing a single fraction, prescribe a running total $F(T)$ for the time spent high above the plane at low speed. The total starts at zero and increases by at most the elapsed time. The target below the plane is $T-F(T)$. The same trajectory follows both targets to within $O(\sqrt{T})$ for each fixed pair of positive cutoffs. The order is optimal for equal sharing. [Theorems 1 and 2](tracking.md#1-statement) · [Proof of the obstruction](tracking.md#7-a-universal-obstruction-at-square-times)

The respective dimension lower bounds are now $3/5$, $8/5$ and $6/5$. At each of these exponents every countable cover contains a member of infinite Hausdorff outer measure. [Theorem A](tracking.md#appendix-a-non-σ-finiteness-at-the-three-lower-bound-exponents)

## Independent choices on a compact family

In every nonempty relatively open part of one compact family, both time directions may be prescribed independently. A direction can exhibit oscillation with a given time fraction or parabolic escape of either sign. Two oscillatory directions give dimension greater than $6/5$, and one paired with parabolic escape gives dimension greater than $3/5$. [Theorem 1](local-families.md#1-the-compact-family)

On this family, choose countably many sequences of observation windows whose left endpoints tend to infinity. A dense set of motions, given by a countable intersection of open sets, exhibits every pair of fractions along whole windows. The subsequence may depend on the motion, window sequence and target pair. [Theorem 2](local-families.md#2-a-typical-motion-on-this-family)

## Trading accuracy for dimension

The square-root bound above gives a launch-line dimension of at least $3/5$. Allowing an error of order $\sqrt{T\log T}$ for general targets gives a strictly larger lower bound $s>3/5$. For a target that assigns all time to a single end, logarithmic error suffices at the same dimension. The two tails are independent, with joint dimension at least $2s$. [Two rates, §1](tracking-scales.md#1-statement)

Why do these rates appear together? A [product inequality](tracking-scales.md#8-a-product-inequality-at-every-observation-time) gives an eventual lower bound of order $T\log T$ on the largest error so far multiplied by the time spent outside both sectors. This obstruction is almost sure under a power bound on parameter cylinders with exponent greater than one. [Examples at the threshold](tracking-scales.md#9-the-exponent-in-the-cylinder-estimate) show the role of that exponent.

## Keeping every observation window

Suppose observations are made at times $2^n$. What is the smallest asymptotic error that works for every sequence of requested fractions? It is $1/3$. For successive windows $[a_n,b_n]$ with $0<a_n\le b_n<a_{n+1}$ and $a_n\to\infty$, the answer is $\limsup b_n/(b_n+a_{n+1})$. [Sharp errors, §2](history-criteria.md#2-prescribed-windows-and-the-price-of-rapid-changes)

The more general [optimal fitting theorem](history-criteria.md#1-an-observation-problem) handles conflicting requests at arbitrary dates. One can also prescribe the entire [joint limit set](history-criteria.md#4-exact-joint-limit-sets) of past and future fractions. Any nonempty compact connected subset of the unit square occurs, with simultaneous visits on selected windows. The local realizations have dimension greater than $6/5$ in every relative patch of a common family.

## How rarely can the particle return?

For forward oscillatory motions, count the crossings of the plane in elapsed time (0,T] from a fixed date. The natural scale for the sparse sets considered here is log log T. At lower frequency zero on this scale the [local Hausdorff dimension](rare-flight.md#1-physical-quantities-and-results) is one, yet no countable collection of finite-length sets covers the states. As a positive frequency bound λ tends to zero, the excess over one has order exp(−1/λ). Asking for positive lower occupation of a preferred end changes the order to exp(−2/λ).

A different question asks for the [smallest error in the count itself](count-tracking.md#12-optimal-tracking) against an increasing bi-Lipschitz target F(log log T). The smallest limsup error is 1/2, or 1 with a preferred end. Optimal counting forces long visits to alternating ends. For a linear target there is a [sharp boundary](count-tracking.md#13-forced-intervals-and-a-sharp-boundary) for the widths of these visits.

## What can a moving observer prescribe?

A fixed minimum length cannot enforce equal sharing above and below the plane. An arbitrarily slowly diverging requirement on length, as a function of the farthest endpoint, suffices. More generally, [moving intervals](moving-windows.md#2-results) can track the increments of any nondecreasing 1-Lipschitz target on a proper family. Incompatible requests have a sharp error computed from finite cycles.

An observer may instead assign a finite probability distribution to unit cells. Suppose each distribution changes by vanishing total variation under a one-cell shift. Then [arbitrary requests](weighted-observations.md#2-results) for complementary occupation fractions are possible exactly when disjoint sets capture asymptotically all the mass of the respective distributions. Small pairwise overlaps alone can leave a positive error.

## Relation to previous results

Gorodetski and Kaloshin obtain **full** dimension for two-sided oscillations for a residual subset of an open set of eccentricities accumulating at zero. Their proof includes the two-dimensional section at date zero. Finite-time flow carries that conclusion to other dates. Our estimates hold for **every** $0<e<1$, and the first one fixes the exact crossing date inside a speed interval of arbitrarily small width. See [their Theorem 2 and §8](https://arxiv.org/pdf/2610.25750v1#page=7) and the [detailed comparison](dimension.md#comparison-with-earlier-work).

The boundary results use the [earlier constraint theorem](../constraint/README.md) and build on classical descriptions of escape layers and separating surfaces. The [boundary note](boundary.md#comparison-with-earlier-work) records these antecedents, including Sitnikov's 1960 forward existence statement and results of Alekseev, Llibre and Simó, Bakker and Simmons, and Costa Lesage. Our claims concern the full combinations of hypotheses and conclusions above. We make no claim of priority for the individual ingredients.

## Verification and attribution

We build on the [TROIKA code at 9937887](https://github.com/zh3nggg/troika-three-body/tree/99378879da15a415eade2b28ef39a3bc2be80600/lean/ThreeBody), in particular the Kepler gate construction, two-sided realization, phase-plane constraint and comparison estimates. The [Lean sources for dimension](../../lean/ThreeBody/SitnikovSize) and [for the escape boundary](../../lean/ThreeBody/SitnikovBoundary) contain the new arguments. In particular, the gate hypotheses used in intermediate statements are proved for the given Kepler law. `Physical.lean` identifies the critical speed by genuine future crossings and unfolds the two-sided section using the differential equation.

From `lean/`, with the pinned Lean and mathlib versions and the dependency cache installed, run

```sh
lake build
lake env lean Check.lean
```

The proofs use only the standard logical axioms `propext`, `Classical.choice` and `Quot.sound`. A kernel check concerns the precise formal statements. The interpretation of those statements and the comparisons with other work require separate scrutiny.

zh3nggg set the research goals and standards for this work. GPT (OpenAI, via Codex) developed the estimates and arguments, wrote the new Lean modules and text, and carried out literature and verification checks. These modules depend on earlier AI-assisted work in this repository, credited in the [main README](../../README.md). The checking and review described here did not involve an external human referee. The [correction record](../../CORRECTIONS.md) applies to these results as well.
