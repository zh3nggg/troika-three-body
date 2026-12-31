# Escape directions and recurrent behaviour on their common boundary

[Statement and notation](README.md) · [Lean sources](../../lean/ThreeBody/SitnikovBoundary)

The [constraint theorem](../constraint/README.md) implies that the closure $X_d$ of the forward oscillatory set is nowhere dense. Here we identify it in terms of **each** escape direction and study typical motion relative to this closed set. Throughout, $0<e<1$ and the date $d$ is arbitrary.

## From return counts to the two signs

Use launches from zero with positive speed and real, unwrapped date. At the end of each returning flight reflect the velocity so the next flight is again positive in the reflected coordinates. Let $E_n$ be the set of launches which make exactly $n$ actual returns before escaping. Let $H_n$ denote those in $E_n$ whose final outward speed is bounded away from zero, and let $P_n=E_n\setminus H_n$. Thus $P_0$ consists of direct parabolic escape launches. A non-returning point is fixed by the totalized return map in Lean. The predicate `through` requires each of the $n$ preceding crossings to occur, so this extension cannot affect the count.

In the entire launch section, [`kepler_layers`](../../lean/ThreeBody/SitnikovBoundary/SitnikovEscape.lean) gives

$$
\overline{P_n}=\bigcup_{j\le n}P_j,\qquad
\overline{H_n}=\overline{E_n}=H_n\cup\bigcup_{j\le n}P_j.
$$

The distinction between relative and absolute closure is essential. Previous crossings may be lost in a limit. For $n>0$, $E_n$ is not closed in the whole section. Moreover, for any $A\subseteq\mathbb N$ and **every** $B$ such that $\bigcup_{n\in A}H_n\subseteq B\subseteq\bigcup_{n\in A}E_n$, the theorem `kepler_selection` gives

$$
\operatorname{int} B = \bigcup_{n\in A}H_n,\qquad
\partial B = \overline{\bigcup_{n\in A}\ \bigcup_{j\le n}P_j}.
$$

If $A$ is infinite this last set is the closure of the oscillatory launches. In particular one may take the even and odd counts.

Here are two steps behind the equalities.

1. Earlier parabolic layers occur in the closure of later ones. Close to a direct parabolic launch, nearby returning arcs make arbitrarily long flights. Their landing dates run through the two gates in each sufficiently late year. The open branches of the return map pull this construction back to any prescribed finite return depth. In every open region meeting the oscillatory closure, both $P_n$ and $H_n$ occur for all sufficiently large $n$.
2. On the other hand, repeated use of relative continuity confines the closure of a fixed layer to the indicated union. For a varying count, a small connected neighbourhood which avoids the relevant parabolic layers cannot acquire a new frontier just by changing the escape count. See [Strata](../../lean/ThreeBody/SitnikovBoundary/Strata.lean), [Boundary](../../lean/ThreeBody/SitnikovBoundary/Boundary.lean) and [Exits](../../lean/ThreeBody/SitnikovBoundary/Exits.lean).

To pass to an observation plane one has to cover both signs of velocity, and also the origin. Every nonzero state lies on the trajectory of a signed crossing. This follows from the strict concavity of a positive solution and its counterpart below the plane. The two signed evaluation maps are continuous and open. They cover the punctured plane, so taking inverse images commutes with taking frontiers there. If the origin is a boundary point of one exit, an exit point close to zero and its negative belong to opposite exits on the same small circle. Connectedness of that circle supplies nonzero frontier points tending to zero. This deals with the point missed by both maps. See [EscapePlane](../../lean/ThreeBody/SitnikovBoundary/EscapePlane.lean) and [ParabolicPlane](../../lean/ThreeBody/SitnikovBoundary/ParabolicPlane.lean).

Let $Z_d$ denote states whose velocity tends to zero. In addition to the boundary equalities in the [main statement](README.md), we obtain, for each sign,

$$
\operatorname{int}U_d^\pm=U_d^\pm\setminus Z_d,\qquad
\partial(U_d^\pm\setminus Z_d)=\overline{U_d^\pm\cap Z_d}=X_d .
$$

## Bounded and escaping motion

Call an initial state bounded when $|z(t)|$ is bounded for $t\ge0$. If a trajectory has no sufficiently late zero, it eventually has one sign. In the positive case the velocity is then decreasing. A negative value would force a crossing. Bounded positive height in this regime would keep the acceleration uniformly negative, which is impossible. Hence the height tends to $+\infty$ and the velocity has a finite nonnegative limit. The negative case follows by symmetry. A trajectory with arbitrarily late zeros is bounded or oscillatory. Together these observations give the six classes in the [main statement](README.md). See [Bounded](../../lean/ThreeBody/SitnikovBoundary/Bounded.lean).

To deduce the grouping assertion, the escape equalities above supply four classes accumulating at every point of $X_d$. The fifth accumulates there by the definition of $X_d$. Bounded tails in the construction below supply the sixth. Outside $X_d$ the state lies in the interior of a hyperbolic escape class or in the interior of the bounded class. Therefore a grouping which includes some classes and excludes others has every point of $X_d$ on its frontier and has no other frontier points. See [FinalClasses](../../lean/ThreeBody/SitnikovBoundary/FinalClasses.lean), especially `kepler_final_classes`.

## Late flights and prescribed intervals of physical time

The tail coding in [Coding](../../lean/ThreeBody/SitnikovBoundary/Coding.lean) keeps a realization on the boundary. One chooses a nested family of closed intervals, each retaining a parabolic endpoint. In `kepler_late_codes` an arbitrary neighbourhood of the section boundary admits, after any sufficiently large number of crossings, an arbitrarily long entry flight and then a prescribed sequence of sufficiently large year increments. For each such code at least one realization lies on the boundary. Other realizations of the same code need not be used. A constant sequence of increments yields a common bounded region in which the resulting trajectory eventually stays. This gives density, within the boundary, of points with such a bounded tail.

For some $C=C(e)>0$, fix any countable family of pairs $(A_j,F_j)$ where $A_j$ is an infinite set of natural numbers and $F_j(n)\ge n$ is any real endpoint. There is a dense residual set relative to $X_d$ on which the following holds for every $j$, every $R>0$ and every $\varepsilon>0$. Each line holds on the **whole** interval $[n,F_j(n)]$ for infinitely many $n\in A_j$, with possibly different subsequences for the different lines.

- $z>R$ and $|v|<\varepsilon$.
- $z<-R$ and $|v|<\varepsilon$.
- $|z|<C$ and $|v|<C$.

Here $n$ and $F_j(n)$ are elapsed physical times. The schedule family is specified before the residual set is chosen. The theorem does not require the same set to work for every possible family.

For a fixed compact time interval, confinement to an open region is an open condition by continuous dependence. For the two remote regions density comes from the two sets of parabolic escapes. For the bounded region it comes from bounded tails. Taking the Baire intersection, with integer cutoffs and reciprocal integer tolerances, proves the assertion. See [EscapeStatistics](../../lean/ThreeBody/SitnikovBoundary/EscapeStatistics.lean), [PlaneStatistics](../../lean/ThreeBody/SitnikovBoundary/PlaneStatistics.lean) and `kepler_statistics`.

## Exact cluster sets

Write $[x]_{a,b}=\max(a,\min(b,x))$, and let $\mathcal A_T f=T^{-1}\int_0^T f(t)\,dt$. Denote the set of subsequential limits at $+\infty$ by $\mathcal C$. The [`kepler_envelope` theorem](../../lean/ThreeBody/SitnikovBoundary/ParabolicEnvelope.lean) gives a dense residual subset of $X_d$ consisting of oscillatory states on which the following three conclusions hold simultaneously.

$$
\mathcal C\left(\frac{z(T)^3}{T^2}\right)=[-9/2,9/2].
$$

$$
\mathcal C\left(\mathcal A_T [z(t)/D]_{-1,1}\right)=[-1,1]\qquad(D>0).
$$

$$
\mathcal C\left(\mathcal A_T [|z(t)|-D]_{0,1}\right)=[0,1]\qquad(D\ge C).
$$

For the means, take the long intervals with right endpoint $n^2$. The fraction of the averaging interval before time $n$ then tends to zero. This works for every threshold $D$ in the indicated ranges. Continuity fills the intervals between extremal values. See [Historic](../../lean/ThreeBody/SitnikovBoundary/Historic.lean).

For the first line the upper bound in absolute value holds for every oscillatory trajectory. On a returning positive flight, the outward velocity satisfies $v^2/2<1/\sqrt{z^2+m}$ with $m=((1-e)/2)^2$. Thus the growth rate of $z^{3/2}$ is at most $3\sqrt 2/2$ during ascent. The same upper bound holds during descent. Use $|z|$ on a negative flight and start at any crossing after the observation date. Squaring yields the limiting bound $9/2$.

For a direct parabolic excursion starting at zero, with height magnitude $h$ and time $s$ since its start, the existing comparison gives

$$
h^{3/2}\le (3\sqrt2/2)s\le(h+1)^{3/2}.
$$

Thus the terminal signed limits are $9/2$ and $-9/2$, unchanged by a finite shift of time. For each sign the corresponding parabolic points are dense in $X_d$. A Baire argument for late visits of the scaled observable to neighbourhoods of each endpoint, followed by the intermediate value theorem, yields the first line on the same residual set as the means. This is a relative category assertion. It does not imply a statement for almost every initial condition with respect to area.

## Comparison with earlier work

- K. Sitnikov, [The existence of oscillatory motions in the three-body problems](https://www.mathnet.ru/php/archive.phtml?jrnid=dan&option_lang=eng&paperid=23819&wshow=paper), *Dokl. Akad. Nauk SSSR* **133** (1960), 303–306. The [Russian original](https://www.mathnet.ru/php/getFT.phtml?jrnid=dan&paperid=23819&what=fullt) already states forward existence for arbitrary nonzero elliptic eccentricity and initial phase with prescribed lower bounds on successive excursions (p. 303). It outlines a nested-interval construction near critical velocities (pp. 305–306). This historical forward statement is distinct from prescribing two-sided crossing years. We do not assess the completeness of the short announcement or claim priority for the forward statement or its mechanism.
- V. M. Alekseev, *Quasirandom dynamical systems* [II](https://doi.org/10.1070/SM1968v006n04ABEH001074), Proposition 6, pp. 522–523, and [III](https://doi.org/10.1070/SM1969v007n01ABEH001076), pp. 25–27 and 33–35. See also II, Proposition 1 on terminal velocities. The open hyperbolic layers, closed finite unions of parabolic layers and accumulation of layers have classical antecedents here. In particular, III, Corollary 11 gives density of combinations of past and future behaviours on the specified part of the symbolic image. The frontier statement here concerns the full physical plane at each fixed date and distinguishes the two signs of escape. Check terminology when comparing oscillatory sets. In II, Definition 1 (p. 512), infinitely many zeros suffice. III distinguishes bounded and unbounded motions. For oscillation we require unbounded excursions in addition to late zeros.
- J. Llibre and C. Simó, [Estudio cualitativo del problema de Sitnikov](https://doi.org/10.5565/publmat_18180_03), pp. 66–70, discuss accumulation in the small-eccentricity return picture. Successive accumulation and closedness of the finite filtration already give the corresponding parabolic closure formula wherever both apply on the same section. For a recent account see L. Costa Lesage, [Mixed Phase Space and Chaotic Escape in the Sitnikov Problem](https://upcommons.upc.edu/handle/2117/479472), §§5.1.1, 5.1.3 and 5.1.4. Our formulas specify both the ambient space for each closure and the treatment of parabolic endpoints when grouping exits.
- L. Bakker and S. Simmons construct a separating surface for a class of Sitnikov-like systems in [Theorem 4.4 and §4.3](https://arxiv.org/pdf/1410.2636v3#page=7). See also [their equation (5.1) and Theorems 5.1–5.2](https://arxiv.org/pdf/1410.2636v3#page=12) for the comparison behind the escape scale. V. V. Sidorenko gives the corresponding circular asymptotic explicitly in [equation (5)](https://arxiv.org/pdf/1102.3315v1#page=5). The coefficient $9/2$ is classical. Our assertion specifies the entire cluster interval on a dense residual set on the elliptic escape boundary.
- Baire arguments for irregular time averages are also well established. See M. Carvalho and P. Varandas, [Theorem A and Corollary VIII](https://arxiv.org/pdf/2107.01200), and M. Carvalho, V. Coelho, L. Salgado and P. Varandas, [Sensitivity and historic behavior for continuous maps on Baire metric spaces](https://doi.org/10.1017/etds.2023.3). The argument here works directly on a closed set of initial conditions at a fixed date, using late physical time intervals. It requires no assumption about invariant probability measures having dense basins there.

The results above combine the exact frontier in each physical plane with density for the distinct types of motion and quantitative statements about late excursions. They require neither connected basins nor density of the interior of the bounded class along the boundary.
