# Hausdorff dimension from physical return estimates

[Statement and notation](README.md) · [Lean sources](../../lean/ThreeBody/SitnikovSize)

The [earlier launch result](../../lean/ThreeBody/SitnikovDimension.lean) used projection onto the date coordinate to get dimension at least one. To obtain a bound inside a single velocity fibre, we need quantitative control on how much the first return can separate two nearby launches. The argument below does not require uniqueness of the realization of a symbolic sequence.

## The first-return estimate

A launch $p=(a,v)$ has height zero at absolute date $a$ and velocity $v>0$. Its flight time $\tau(p)$ is the elapsed time until its first subsequent zero, when that zero exists. Write $F(p)$ for the absolute landing date together with the negative of the landing velocity, and use $\rho(p,q)=\min(1,\lVert p-q\rVert_\infty)$. Dates are real numbers, with no quotient by the period.

For a fixed eccentricity, there are $T_0,L\ge 1$ such that whenever **both** launches return and both flight times belong to $[T_0,U]$,

$$
\rho(F(p),F(q))\le L(3U)^{5/3}\rho(p,q).
$$

This is [`landing_modulus`](../../lean/ThreeBody/SitnikovSize/Landing.lean). The estimate compares actual endpoints, even when the intervening segment of initial conditions is not known to return.

### Where the power comes from

Evaluate both motions at common physical times. Use the first as reference and consider the high part of its positive flight. Let $0<m\le c\le M$, $C=6(M+2)$ and set

$$
r=z-1\ge C,\quad b=\sqrt{r/2},\quad \lambda=rb,\quad u=bv,\qquad
X=z-\widetilde z,\quad Y=\lambda(v-\widetilde v),\quad Q=X^2+Y^2.
$$

On a returning flight $zv^2\le 2$, hence $|u|\le1$. This bound holds on both legs by comparison of the energy with the fixed potential $-1/\sqrt{z^2+m}$. While $|X|\le1$, both heights are at least $r$. The acceleration difference is at most $2|X|/r^3$. Since $\lambda^2=r^3/2$ and $\dot\lambda=3u/2$,

$$
\lambda\dot Q\le 4|X||Y|+3uY^2\le \frac{5+3u}{2}Q.
$$

The second inequality follows by taking the convex combination with weights $(1+u)/2,(1-u)/2$ of the two squares $(2|X|-|Y|)^2$ and $(|X|-2|Y|)^2$. Retaining the sign of $u$ matters on descent.

For $\sigma=1$ on ascent and $\sigma=-1$ on descent, define

$$
B_\sigma=\left(\frac32+\frac{5\sigma}{2}\right)\log r
          -\frac{5\sigma C}{2r}-10u.
$$

Write $f=-\dot v$. The bound $r^2 f\ge1-C/(2r)$, together with $r\ge C$ and $\sigma u=|u|$, gives

$$
\lambda \dot B_\sigma
 =\left(\frac32+\frac{5\sigma}{2}(1+C/r)\right)u+5(r^2 f-u^2)
 \ge \frac{5+3u}{2}.
$$

Consequently $Q\exp(-B_\sigma)$ does not increase on a leg, including at a zero of $Q$. For apex height $H$ the growth factors for $Q$ are bounded by constants times $H^4$ on ascent and $H$ on descent. At both ends of this high passage $r=C$, so $Q$ there is uniformly comparable to squared physical state distance. A first-contact argument keeps the comparison inside the unit tube whenever the prospective error bound is small. If the bound is large, truncation already gives the desired estimate. The flight geometry gives $H^3\le(3\tau)^2$, so the bound for distance has exponent $5/3$.

The lower parts of the flight have uniformly bounded duration by Sturm comparison. Ordinary finite-time dependence suffices there. To account for the difference between landing dates, stop at the earlier landing. Return speed is bounded away from zero for all sufficiently long flights by the uniform short-return bound at low speed and time reversal. When the states are close, the second orbit is already descending. Concavity bounds its remaining time by its height divided by a fixed lower bound on downward speed. Bounded acceleration controls the remaining velocity change. This proves the claimed estimate for the return map.

The corresponding proof steps are in [Clock](../../lean/ThreeBody/SitnikovSize/Clock.lean), [Energy](../../lean/ThreeBody/SitnikovSize/Energy.lean), [Flight](../../lean/ThreeBody/SitnikovSize/Flight.lean), [Split](../../lean/ThreeBody/SitnikovSize/Split.lean), [Growth](../../lean/ThreeBody/SitnikovSize/Growth.lean) and [Landing](../../lean/ThreeBody/SitnikovSize/Landing.lean).

## A code which forces arbitrarily high excursions

Choose well-separated intervals of permitted flight times centred at $R(i+1)$ for $i=0,1,\ldots$, with the same half-width $W$ and $R\ge2W+2$. Here $R$ is a sufficiently large multiple of $2\pi$. The return estimate yields expansion factors $a_i=A(i+1)^{5/3}$, $A\ge1$. For a pair of different digits one uses the larger of the two factors. Distinct digits force separation at the start or end of that flight, since two differences of dates both strictly less than one could not account for the difference of the two durations.

For some finite $N$ and some $3/5<s<1$ we have

$$
\sum_{0\le i<N}\frac{1}{2a_i^s}\ge1.
$$

At $s=3/5$ the infinite series is a constant multiple of the harmonic series. Choose a strict finite excess there, then use continuity. On an ordinary step take consecutive half-open intervals of lengths $1/(2a_i^s)$ and intersect them with $[0,1)$. Rescale the chosen part into $[0,1)$ using its original, uncut length. Each such step earns a spare factor of two. After $j$ forced steps, as soon as the accumulated factor is at least $a_{j+1}^s$, split into two halves labelled $j,j+1$ and reset the factor to one. Every forced step eventually occurs. Every resulting sequence contains arbitrarily large symbols arbitrarily late.

For any realizations $p_x,p_y$ of the codes of $x,y$, the construction gives

$$
|x-y|\le C_0 \rho(p_x,p_y)^s.
$$

Indeed, until the digits differ, the rescaled interval gap grows by at least two at each step. The bound on a common branch pays for the return factor and tracks the spare factor. Were the displayed inequality false with the schedule's constant, the separation test would force matching digits indefinitely, while the rescaled gap would exceed one. The binary steps ensure that the first different digit is covered by the same estimate, even if its label is large.

See [Alphabet](../../lean/ThreeBody/SitnikovSize/Alphabet.lean), [Schedule](../../lean/ThreeBody/SitnikovSize/Schedule.lean) and [Decode](../../lean/ThreeBody/SitnikovSize/Decode.lean). The code prescribes windows, not a phase-space Markov partition. Arbitrarily long flights imply unbounded heights by the bounded flight time in each fixed slab. Actual repeated crossings ensure the returns take place at arbitrarily late times.

## From codes to initial conditions

**One date.** At a direct parabolic launch, nearby slower speeds return ever later. The gate construction allows an entering year followed by any prescribed sufficiently separated tail. The entering year can be fixed uniformly over a short interval of launch dates beginning at the given date. The landing time of that first flight also has an upper bound uniform over this family. Thus the first-return estimate transports the inverse Hölder bound back through the entry flight. The exponent $s$ can be chosen independently of the date and the width of the requested speed interval, for fixed $e$. See [Seed](../../lean/ThreeBody/SitnikovSize/Seed.lean), [Patch](../../lean/ThreeBody/SitnikovSize/Patch.lean) and [Local](../../lean/ThreeBody/SitnikovSize/Local.lean).

**A region of the section.** Use the date as one parameter and the code as a second. A ball of radius $\delta$ in launch space pulls back into a rectangle with side lengths bounded by constant multiples of $\delta$ and $\delta^s$. Comparing the areas of rectangles covering the parameter square yields the lower bound $1+s$. This cover argument needs no measurability of a choice of orbits. On the fixed-date slice the corresponding one-dimensional argument gives $s$. See [Size](../../lean/ThreeBody/SitnikovSize/Size.lean).

**Two directions.** Choose the two codes independently. The [existing two-sided realization](../../lean/ThreeBody/ShiftMotions.lean) gives one launch whose forward orbit realizes the first code and whose time reversal, with the corresponding sign change, realizes the second. Both coordinates of the parameter square now have exponent $s$, giving dimension at least $2s$ on the launch section. This construction allows the crossing date to vary within $[-\pi/2,\pi/2]$. See [Both](../../lean/ThreeBody/SitnikovSize/Both.lean).

**The physical state plane.** Evaluation of a launch at a common date is locally bi-Lipschitz. Near a crossing, nonzero velocity and bounded acceleration give a linear lower bound on displacement from the plane in terms of elapsed time. This recovers the difference of crossing dates from the state difference. Local estimates on a countable cover preserve Hausdorff dimension even though the same orbit may give several launches with the same image. Adding the two possible signs leaves dimension unchanged. Their union is unchanged by a finite number of returns, so this also proves dimension preservation under finite returns.

The [escape-layer result](boundary.md) supplies a launch with a parabolic tail in every open section region meeting the oscillatory closure. Pull the two-parameter construction back through the finitely many actual crossings. Evaluation on the state plane, with the choice of sign at a crossing, then gives the local estimate there. See [Section](../../lean/ThreeBody/SitnikovSize/Section.lean), [SectionLand](../../lean/ThreeBody/SitnikovSize/SectionLand.lean), [SectionBoth](../../lean/ThreeBody/SitnikovSize/SectionBoth.lean) and the [equation-level restatement](../../lean/ThreeBody/SitnikovSize/Physical.lean).

## Bounded motion on a fixed speed line

Here is a consequence of the same estimates for a different set of velocities. For launches at date $a$, let $\mathcal B_a$ be the set of positive speeds with bounded future height, and $\mathcal O_a$ the set of positive speeds with forward oscillation. Take both boundaries in the **real speed line at that date**.

For each $0<e<1$ there are $s>3/5$ and $C>0$ such that, for every $a$, $\varepsilon>0$ and $A>0$, a set of speeds of Hausdorff dimension at least $s$ lies in

$$
(v_*(a)-\varepsilon,v_*(a))\cap\mathcal B_a\cap\partial\mathcal B_a\cap\partial\mathcal O_a
$$

and each speed in the set gives a first return at time $\tau$ with

$$
\max_{0\le t\le\tau} z(t)>A,\qquad |z(t)|\le C\quad\text{for all }t\ge\tau.
$$

In particular the bound after the first return is independent of the height requested for the initial excursion. A closure result in the whole plane would leave open whether the approximating oscillatory launches can keep the date unchanged.

Use only the finite ordinary alphabet after the entry flight. Without forced steps its inverse Hölder estimate still holds. To realize a particular infinite word at a speed in the closure of $\mathcal O_a$, realize its first $n$ symbols followed by symbols tending to infinity. These launches are oscillatory and have exactly the prescribed date. Keep the speeds above a fixed positive number strictly between $\max(0,v_*(a)-\varepsilon)$ and $v_*(a)$, and keep the first flight time in a fixed bounded interval. A subsequence converges. Bounded flight times preserve a genuine return in the limit. In particular the limiting speed is still strictly below critical. At each subsequent fixed index the same finite window eventually applies. Continuity of the preceding returns and the same compactness argument preserve the whole word.

Choose the entry time long enough to force the first height by Sturm comparison. The finite tail alphabet gives a uniform bound on all later flight times, hence on height by the uniform speed bound at the start of every returning flight. The limit belongs to $\mathcal B_a$ and is approximated by points of the disjoint set $\mathcal O_a$, giving both frontiers. Pulling back the decoding estimate gives the dimension bound.

See [CrossDecode](../../lean/ThreeBody/SitnikovSize/CrossDecode.lean), [CrossEntry](../../lean/ThreeBody/SitnikovSize/CrossEntry.lean) and [CrossPhysical](../../lean/ThreeBody/SitnikovSize/CrossPhysical.lean). Long first flights with a bounded tail, and approximation by unbounded itineraries, already arise qualitatively from symbolic constructions. Compare [Alekseev III](https://doi.org/10.1070/SM1969v007n01ABEH001076), Theorems 8–9 and Corollary 11, in the range of that construction. For approximation of finite-alphabet behaviour by sparse remote excursions see [Gorodetski and Kaloshin, §§7–8](https://arxiv.org/pdf/2610.25750v1#page=52). Our approximants have a growing prefix followed by an entire divergent tail. The extra requirements here are the specified speed line at every date, the full eccentricity range and the bound starting at the first return.

## Comparison with earlier work

- A. Gorodetski and V. Kaloshin, [On the Hausdorff dimension of oscillatory motions in three-body problems](https://arxiv.org/pdf/2610.25750v1#page=7), Theorem 2 and [§8](https://arxiv.org/pdf/2610.25750v1#page=76). They prove full dimension for a residual subset of an open set of eccentricities accumulating at zero. This includes dimension two on the date-zero section. Full dimension there transfers to each other observation date for those parameters. Their [§7](https://arxiv.org/pdf/2610.25750v1#page=50) already uses sparse excursions. An [earlier manuscript](https://www.math.uci.edu/~asgor/Sitnikov.pdf#page=2) states the typical-parameter result. Our emphasis is on all eccentricities and the bound in every specified crossing-time fibre.
- M. Garrido, P. Martín and J. Paradela, [Parabolic Saddles and Newhouse Domains in Celestial Mechanics](https://doi.org/10.1007/s00220-025-05299-1), Proposition 2.4 and Lemma 2.8, give the $5/3$ scale in local passage estimates. See also [the preprint](https://arxiv.org/pdf/2411.02761v1#page=13). Their Sitnikov application is Theorem 1.8 of the published version, Theorem 1.7 of the preprint. The estimate used here compares two physical launches over a complete first return and is applied without a transversal horseshoe assumption.
- For qualitative realizations see the [prior work discussed in the Sitnikov note](../sitnikov/README.md#what-was-known) and L. Costa Lesage, [Mixed Phase Space and Chaotic Escape in the Sitnikov Problem](https://upcommons.upc.edu/handle/2117/479472), §§5.1.1 and 5.1.4, on winding arcs and nested intervals. The present proof needs in addition a uniform comparison of nearby launches and a quantitative decoding estimate.

The strict margin above each rational lower bound can depend on eccentricity. We do not obtain a positive margin uniform as $e$ tends to either endpoint, or an upper bound below the ambient dimension.
