# Sharp errors for prescribed time fractions in the elliptic Sitnikov problem

**zh3nggg · 31 December 2026 · AI-assisted, no external peer review**

[Verification and attribution](README.md#verification-and-attribution) · [Lean classification](../../lean/ThreeBody/SitnikovSize/HistoryClassification.lean) · [Local families](local-families.md) · [Physical-time estimates](profiles.md)

## Abstract

A cumulative occupation time can increase by at most the length of the elapsed interval. We show that this elementary restriction determines the **exact asymptotic error** for prescribed time fractions at the two ends of the elliptic Sitnikov problem. For every $0<e<1$, the optimal errors for the past and future are attained together, uniformly on compact sets of doubly oscillatory motions of Hausdorff dimension greater than $6/5$ in every relative patch of a common family. For successive observation windows $[a_n,b_n]$ the worst error over all target sequences is $\limsup b_n/(b_n+a_{n+1})$. An alternating sequence already forces it on a single trajectory. We also prescribe any compact connected joint limit set, with synchronized visits over whole windows chosen from countably many calendars.

## 1. An observation problem

Consider the normalized Sitnikov equation at observation date $d$,

$$
\dot z=v,\qquad
\dot v=-\frac{z}{(z^2+c(d+t))^{3/2}},\qquad
c(u)=\left(\frac{1-e\cos E(u)}{2}\right)^2,\quad E(u)-e\sin E(u)=u.
$$

For a time direction $\delta\in\{+1,-1\}$, a spatial sign $\sigma\in\{+1,-1\}$ and cutoffs $H,V>0$, set

$$
P_{\delta,\sigma}(T)
=\frac1T\operatorname{Leb}\{0<t\le T\mid \sigma z(\delta t)>H,\ |v(\delta t)|<V\}.
$$

We test fractions only at positive lengths. Requests at time zero have no effect on the asymptotic bounds. The suppressed arguments are $d,H,V$ and the state at $d$. A request $(T,c)$ in direction $\delta$ asks that the pair $(P_{\delta,+}(T),P_{\delta,-}(T))$ be close to $(c,1-c)$. We use the maximum of the two absolute errors. Each observation starts at the same date $d$. A window $[a,b]$ tests the cumulative fraction for every length $T\in[a,b]$.

A marked launch $p=(u,w)$ records a crossing at date $u$ with positive speed $w$. Write $\Psi_d p$ for its physical state at date $d$. A doubly oscillatory motion has arbitrarily late zeros and unbounded excursions in each direction of time.

**The fixed family.** For each $0<e<1$ there are $s\in(3/5,1)$ and nested nonempty compact launch sets $Y_L$, $L\ge0$, with the following properties. They are chosen before the observations. No uniformity of $s$ over eccentricities is asserted.

* $Y_L\subset[-\pi/2,\pi/2]\times(0,\infty)$. A first return to height zero in either time direction, when present, takes at least $L$. Each $\Psi_d$ is injective on $Y_0$.
* The intersection over all $L$ consists of the launches in $Y_0$ escaping parabolically in both directions without further zeros. All the local conclusions of the [local families theorem](local-families.md) hold on each $Y_L$ with this same exponent.

In the realization statements below, a **local realization** consists of a sequence of compact sets $C_j\subset Y_0$ of doubly oscillatory launches such that

$$
\dim_H C_j\ge 2s,\qquad
\dim_H \Psi_d(C_j)\ge 2s\quad(d\in\mathbb R).
$$

Every nonempty relatively open subset of every $Y_L$ contains an entire $C_j$. The same holds for the images on every physical plane at date $d$. The sets $C_j$ may depend on the data. Unless otherwise specified, error bounds hold for every fixed $j,d,H,V$, uniformly over $p\in C_j$.

**Theorem 1 (optimal error).** Let $D_+$ and $D_-$ be arbitrary subsets of $[0,\infty)\times[0,1]$ giving the future and past requests. Different targets at one time are allowed. For one set $D$ put

$$
q(D)=\limsup_{T\to\infty}
\sup_{\substack{(T,c),(t,b)\in D\\0\le t\le T}}
\frac{\operatorname{dist}(Tc-tb,[0,T-t])}{T+t}.
\tag{1}
$$

Empty suprema and empty maxima in these formulas are zero. Then $0\le q(D)\le1/2$. For both directions simultaneously there is a local realization on which the error is at most $q(D_\delta)+o(1)$ as $T\to\infty$, uniformly in the requests at time $T$. Even on a single orbit at one fixed date and one fixed pair of cutoffs, no smaller nonnegative bound is possible in that direction.

In particular, for a full history $f\colon(0,\infty)\to[0,1]$ the exact asymptotic criterion is

$$
\sup_{0<t\le T}\operatorname{dist}\big(Tf(T)-tf(t),[0,T-t]\big)=o(T).
\tag{2}
$$

Here exact means an error tending to zero. No continuity or measurability of $f$ is assumed. The value at zero may be assigned arbitrarily. For example, take any two measurable sets of times and prescribe their respective cumulative densities in the future and the past. Both satisfy (2). The local realization follows the two prescribed histories and their complements at all large physical times.

## 2. Prescribed windows and the price of rapid changes

Suppose $0<a_n\le b_n<a_{n+1}$ and $a_n\to\infty$. Assign a constant target $x_n\in[0,1]$ on the whole $n$th window in one direction, and independently $y_n\in[0,1]$ in the other. We keep **every** window.

**Theorem 2.** A local realization with errors tending to zero exists if and only if

$$
\max_{m<n}
\operatorname{dist}\big(a_nx_n-b_mx_m,[0,a_n-b_m]\big)=o(a_n)
\tag{3}
$$

and the same condition holds for $y$. For arbitrary target sequences, the best universal bound on the error in all four fractions, up to $o(1)$, is

$$
Q=\limsup_{n\to\infty}\frac{b_n}{b_n+a_{n+1}}.
\tag{4}
$$

In particular, every pair of sequences can be followed with vanishing error exactly when $b_n/a_{n+1}\to0$.

For point observations $a_n=b_n=2^n$, the worst error is $1/3$. For $a_n=b_n=n+1$ it is $1/2$. At $a_n=b_n=2^{2^n}$ arbitrary targets are possible with error tending to zero.

**Proof from Theorem 1.** Within one window a constant fraction respects the increment condition. For different windows $m<n$, both possible violations are largest at the last time of window $m$ and the first time of window $n$. Indeed the first violation compares $t x_m$ with $T x_n$, and the second compares $t(1-x_m)$ with $T(1-x_n)$. This proves (3).

For the upper bound in (4), replace every target $x_n$ by $x'_n=Q+(1-2Q)x_n$, and do the same for $y$. The replacement costs at most $Q$. Both the new fractions and their complements lie between $Q$ and $1-Q$. For either violation and every $m<n$ we have

$$
b_m(1-Q)-a_n Q\le b_{n-1}-Q(b_{n-1}+a_n)\le o(a_n).
$$

The final inequality means that the positive part is $o(a_n)$, by (4). Thus the modified requests satisfy (3).

For the converse, alternate $1,0,1,0,\ldots$ in the future. At successive endpoints $b_n,a_{n+1}$ one of the two spatial sectors must change from target $1$ to target $0$. Its accumulated time cannot decrease. An eventual error bound $q+\varepsilon$ therefore forces

$$
(1-q-\varepsilon)b_n\le (q+\varepsilon)a_{n+1}.
$$

Taking the upper limit and then $\varepsilon\downarrow0$ gives $q\ge Q$. This proof uses only one motion. $\square$

## 3. Proof of the optimal error formula

We first separate the approximation problem from the dynamics. For any one sector, the accumulated time $A(T)$ satisfies

$$
A(0)=0,\qquad 0\le A(T)-A(t)\le T-t\quad(0\le t\le T).
\tag{5}
$$

If the observed errors are eventually bounded by $q+\varepsilon$, replacing $Tc$ by $A(T)$ and $tb$ by $A(t)$ costs at most $(q+\varepsilon)(T+t)$ for all sufficiently late pairs. When $t$ stays below the threshold, its contribution is bounded independently of $T$. This proves the lower bound (1). The constant fraction $1/2$ gives $q(D)\le1/2$.

### 3.1. Fitting the requests

Put $q=q(D)$. Given $\varepsilon>0$, for all sufficiently large $T$ every pair of requests as in (1) satisfies

$$
-q(T+t)-\varepsilon T
\le Tc-tb\le T-t+q(T+t)+\varepsilon T .
\tag{6}
$$

This follows by applying (1) with tolerance $\varepsilon/2$ and using $T+t\le2T$.

For each $(s,d)\in D$ allow any number $r$ satisfying

$$
r\le s(d-q),\qquad
r\le t(b+q)+(s-t)\quad\text{for all }(t,b)\in D,\ t\le s .
$$

Set $A(T)$ equal to the supremum of zero and all $r-\max(0,s-T)$ from these choices. Each term is nondecreasing and $1$-Lipschitz. It is at most $T$ for $T\ge0$, so $A$ satisfies (5).

At a late request $(T,c)$, the choice $s=T$, $r=Tc-(q+\varepsilon)T$ is allowed by the upper inequality in (6). A term coming from $s\le T$ is at most $Tc+(q+\varepsilon)T$ by the lower inequality applied to $(s,d),(T,c)$. A term from $s\ge T$ is at most $T(c+q)$ by the defining constraint at $t=T$. Hence

$$
|A(T)/T-c|\le q+\varepsilon .
$$

The single function $A$ works at the limiting value $q$ because its definition is independent of $\varepsilon$. This one-sided version of a Lipschitz envelope allows missing times, overlapping windows and incompatible data.

### 3.2. The delayed launch sets

We use the compact launch set $Y$ from [local families, §§3–4](local-families.md), at one fixed choice of return windows. Two facts are needed. Every pair of infinite timing words has a realization in $Y$. Every nonempty relatively open subset contains a compact piece in which every continuation of some finite paired prefix has a realization. For the latter, shrink the open set before applying the prefix property, then take a closure in $Y$.

Let $G_L$ be the set where a first return, in either direction, must have duration strictly greater than $L$ if it exists. This set is open since bounded returns persist under limits, with convergence of their times. Put

$$
Y_L=\overline{Y\cap G_L}.
$$

Every relative neighborhood in $Y_L$ contains a nonempty relatively open piece of $Y$ lying in $G_L$. Thus one countable basis of patches in $Y$ suffices for all delays. The weak bound on return time follows by continuity at every returning point.

The intersection over all $L$ has no returns on either side. Openness of hyperbolic escape and approximation by returning launches give parabolic escape on both sides. Conversely every directly doubly parabolic launch in $Y$ lies in every $Y_L$. Such points occur by the two independent cuts of the local families construction. To retain the global assertions with zero lower threshold for the crossing counts, prescribe an initial digit on each side so large that its duration exceeds $L$. A cut at zero discards that digit. A positive stopping index retains it. On infinite sides use a fixed finite prefix before the usual profile code. This costs a constant in the decoding estimate, so a common exponent can be fixed in advance.

### 3.3. Physical realization of two cumulative functions

Take any two functions satisfying (5). We explain the future construction with one such function $A$. For the past the same construction takes the complementary function $T-A_-(T)$ because reversing an upward crossing interchanges the spatial signs.

Choose a compact piece supporting a full prefix cylinder in each basic patch of $Y$. Extend its fixed prefix to an even number of flights, followed by one fixed entry flight. Among launches realizing the extended prefix, the fixed digit windows and the initial date range bound the marked date, elapsed prefix time and entry duration uniformly. Let $R>0$ be the return-window spacing. With $t_k=Rk^3$, $\Delta_k=t_{k+1}-t_k$, choose

$$
\theta_k=\frac{A(t_{k+1})-A(t_k)}{\Delta_k}\in[0,1].
$$

Use the timing blocks of [the profile construction, §§4–5](profiles.md). The ordinary symbols in block $k$ use a fixed finite alphabet and together take $O(k+1)$ in physical time. The two special flights have opposite signs. Their prescribed durations are $(1-\theta_k)\Delta_k$ and $\theta_k\Delta_k$, in that order after the entry flight. Each actual duration is between its prescribed duration and that value plus $4R$. The longer flight lasts at least $\Delta_k/2$, which tends to infinity. All the retained launches have infinitely many crossings and make unbounded excursions in both directions.

The pressure estimate of that construction is uniform in $\theta_k$. The auxiliary weight returns to one at each block boundary. Hence the estimate is unchanged when we choose a different target in each block. All realizations in a given piece have the same allowed finite alphabet at each position. The launch set $C_j$ of those satisfying these restrictions is compact. In fact each fixed digit bounds its flight time, so the first finitely many landings persist along a convergent sequence. Closedness follows by imposing each successive condition, using finite unions at each position. This argument retains every realization of every permitted word in the piece.

The two free real code parameters still cover a square. The inverse estimate from [the profile construction](profiles.md) bounds the distance between two parameter pairs by a constant times the $s$th power of the distance between their chosen launches. A fixed prefix changes the constant only. Thus $\dim_H C_j\ge2s$. The [fixed-date estimate](../../lean/ThreeBody/SitnikovSize/Section.lean) gives the same lower bound for $\Psi_d(C_j)$ at every date $d$. Take the minimum of the finitely many exponents needed here and for the earlier local assertions. It remains greater than $3/5$.

For the time estimate write $u_k$ for the physical time at the start of block $k$, measured from the start of the entry flight. There are constants $B,D$ independent of the launch in this piece such that

$$
\begin{aligned}
u_k&\le t_k+B(k+1)^2,\\
N_+(u_k)&\ge A(t_k)-Dk,\\
N_-(u_k)&\ge t_k-A(t_k)-Dk .
\end{aligned}
\tag{7}
$$

Here $N_+,N_-$ denote the two actual accumulated sector times in the one direction under consideration. The first line sums the ordinary flights and rounding errors. The last two estimates use the bounded loss per special flight outside the chosen sector, proved in [profiles, §5](profiles.md). For a large physical time $T$, take the last $k$ for which $t_k+B(k+1)^2\le T$. Then $T-t_k+Dk=o(T)$ uniformly. Both cumulative functions in (5), including $T-A(T)$, increase by at most $T-t_k$ in this interval. Monotonicity in (7) gives the two lower bounds at $T$ up to $o(T)$. Disjointness of the sectors gives the matching upper bounds. Moving the origin by $\tau$ costs at most $2|\tau|$ in a cumulative count. This proves uniform convergence for each fixed $j,d,H,V$. The same argument applies independently on the reversed side.

Applying this realization to the two envelopes of §3.1 proves Theorem 1. $\square$

The Lean proof also treats (2) directly. Write $B(T)=Tf(T)$ and $m_0=0$. Project $B(t_{k+1})$ onto $[m_k,m_k+\Delta_k]$ to obtain $m_{k+1}$. When the defect in (2) at time $T$ is at most $\varepsilon T$, induction gives

$$
-\varepsilon T\le B(T)-m_k\le T-t_k+\varepsilon T
\quad(t_k\le T).
$$

Use the increments of $m_k$ in the two special flights. For functions satisfying (5) this projection leaves the sampled values unchanged. The discrete argument gives the same conclusion for all histories satisfying (2) without choosing a continuous representative.

## 4. Exact joint limit sets

Define the pair of positive-height fractions

$$
P(T)=\big(P_{+,+}(T),P_{-,+}(T)\big).
$$

For any trajectory and fixed tests its accumulation set as $T\to\infty$ is a nonempty compact connected subset of the unit square. Each numerator is $1$-Lipschitz in $T$, so $P$ is continuous for positive $T$. Intersect the nested compact connected closures of its tails.

**Theorem 3.** Let $K$ be any nonempty compact connected subset of $[0,1]^2$. Give countably many calendars of finite closed intervals $[a_{i,n},b_{i,n}]$, indexed by $i,n\ge0$, with $a_{i,n}\to\infty$ for each $i$. There is a local realization for which the accumulation set of $P(T)$ is exactly $K$ for every launch, every observation date and every fixed pair of positive cutoffs.

After these compact sets have been chosen, give **any sequence** $x_n\in K$. There exists one strictly increasing sequence of indices $\phi(n)$ with the following simultaneous property. Put $r=n+1$. For all $i,j\le n$, all $p\in C_j$, every

$$
T\in[a_{i,\phi(n)},b_{i,\phi(n)}],\qquad
|d|\le r,\qquad 0<H\le r,\qquad V\ge1/r,
$$

the four fractions are within $1/r$ of

$$
\big(x_{n,1},1-x_{n,1},x_{n,2},1-x_{n,2}\big)
$$

in the order future positive, future negative, past positive, past negative. There is no separation hypothesis on these calendars. Here we may select the indices, whereas Theorem 2 requires every index.

**Proof.** In $K$ choose a sequence $w_j$ with every tail dense and $\|w_{j+1}-w_j\|_\infty\to0$. One can repeatedly visit a countable dense set, joining successive visits by finite chains with arbitrarily small steps. For a fixed step bound the set reachable by such chains is both open and closed relative to $K$. Connectedness suffices even if there are no paths between some points.

Choose $u_0=0$ and $u_{j+1}\ge(j+2)u_j+1$. Once $u_j$ is fixed, choose $m_j\ge j$ so late that every calendar $i\le j$ has $a_{i,m_j}\ge u_j$. Take $u_{j+1}$ strictly greater than all their right endpoints. Put $F(T)=w_j$ on $[u_j,u_{j+1})$. For every fixed $0<\delta<1$ we have

$$
\sup_{\delta T\le t\le T}\|F(t)-F(T)\|_\infty\to0 .
$$

Indeed the indicated interval eventually meets only the current stage and possibly its predecessor. Each component of $F$ satisfies (2). For $t\ge\delta T$ use the displayed estimate, and for smaller $t$ the possible defect is at most $t$. Let $\delta$ decrease to zero.

Apply Theorem 1 to the full history $F$. This fixes the compact sets. All limits belong to $K$ since $F(T)\in K$ for every positive $T$. Every point of $K$ is approached along stage times tending to infinity. The same holds for all the physical fractions with their respective complements.

For step $n$ choose a sufficiently late stage $j\ge n$ with $w_j$ close to $x_n$. At the single test $d=0,H=r,V=1/r$, uniform convergence holds on the first $n+1$ compact sets. Choose both errors, from $F$ to $x_n$ and from the physical fractions to $F$, below $1/(4r)$. This can be done throughout the chosen stage. Make $u_j>4r^2$ and $m_j$ larger than the previous selected index. Every required window lies in that stage. Decreasing $H$ or increasing $V$ can only increase the two fractions in one direction. Their sum is at most one, so their two lower bounds give matching upper bounds at the relaxed cutoffs. Changing the date costs at most $2|d|/T<1/(2r)$ per fraction. Taking $\phi(n)=m_j$ proves the assertion. $\square$

For the full square, each compact set in Theorem 3 consists of points with the simultaneous history property of [local families, Theorem 2](local-families.md). Thus the entire locus of that property has dimension at least $2s$ in every relative patch, in addition to the earlier category conclusion. This gives no dimension bound for an arbitrarily chosen dense $G_\delta$ contained in that locus.

## 5. Relation to earlier results

The orbital inputs are the [two-sided timing theorem](../../lean/ThreeBody/SitnikovTwoSided.lean), the [profile estimates](profiles.md) and the [local prefix construction](local-families.md). [Alekseev, Theorem 8](https://www.mathnet.ru/php/getFT.phtml?jrnid=sm&paperid=3540&what=fullteng#page=29) controlled the phases and spacings of consecutive zeros along admissible paths. [His Theorem 9](https://www.mathnet.ru/php/getFT.phtml?jrnid=sm&paperid=3540&what=fullteng#page=38) applies this construction to the Sitnikov problem at small positive eccentricity. The present dimension exponent comes from the earlier constant-fraction construction. We use its estimates uniformly over the target of each block, keep all compatible realizations in compact pieces, and match the elementary lower bounds for prescribed observation errors in both directions.

The two envelopes from §3.1 satisfy (5). Applied directly to them, [the square-root tracking theorem, Theorem 1(c)](tracking.md) gives simultaneous attainment of (1) on a set of dimension at least $6/5$ in each physical plane. [The two-rate theorem, Theorem 1(3)](tracking-scales.md) gives a global bound $2s'>6/5$ for some system-dependent $s'$. Indeed the tracking errors $O(\sqrt T)$ and $O(\sqrt{T\log T})$ both vanish after division by $T$. Those conclusions alone do not supply one sequence of compact sets in all the relative patches, with estimates uniform on each set.

The envelope in §3.1 is a version of the classical Lipschitz extension construction. Under the change $A(T)\mapsto2A(T)-T$, condition (5) becomes the $1$-Lipschitz condition with value zero at the origin. Compare the [McShane–Whitney formulas, Petrakis, §2](https://arxiv.org/pdf/1804.06757#page=9). For finitely many distinct positive times, the corresponding minimax fit is a special case of [Durfee, Gao, Rao and Wild, §1](https://arxiv.org/pdf/1905.02149v2#page=2) with data $y_i=t_i c_i$, weights $1/t_i$ and slopes in $[0,1]$. Clipping each fitted value to $[0,t_i]$ preserves these slope constraints, permits anchoring at zero and cannot increase the error. The optimization of time counts is independent of the equation. The dynamical assertion is that the same optimum is attained on local compact sets of doubly oscillatory motions with the stated dimension.

Prescribed connected limit sets have a substantial literature. [Coates and Gelfert, Theorem 1.2 and §7](https://arxiv.org/pdf/2509.00241v2#page=21) obtain full dimension for prescribed connected sets of empirical limits in intermittent maps. Their proof uses a sequence with vanishing steps and controls intermediate times on a compact set. [Huang, Tian, Wang and Zhao, Theorems A and B and §4.2](https://arxiv.org/pdf/2610.18148v1#page=21) give local entropy results for saturated sets of flows, including common real-time estimates on a compact family. Lengthening suitable stages in constructions of this type also allows prescribed windows to be placed inside a stage. This is a deduction from those methods. Their theorems concern different systems and observables.

Here $K$ records joint physical fractions in two directions. The empirical probabilities need not have weak limit points on the noncompact physical phase plane. For a history followed with vanishing error at every sufficiently large real duration and for all fixed cutoffs, the two sectors in each direction asymptotically account for all time, and every bounded height strip has time density zero. Our local statements concern the specified compact launch sets and their images. They make no assertion about every open set meeting two oscillation boundaries, full Hausdorff dimension, a unique coding, or uniform convergence over the union of all the $C_j$.

## 6. Formal statements

The namespace is `ThreeBody.SitnikovSize.Twin.Flex`, except for the delayed launch construction in `ThreeBody.SitnikovSize.Twin`. The source also treats symmetric systems with gates as in [profiles, §2](profiles.md).

| Result | Lean declaration |
|---|---|
| One exponent and one nested family for all results | [`classification_gates`, `kepler_classification`, `classification.attained`](../../lean/ThreeBody/SitnikovSize/HistoryClassification.lean) |
| Delay and the intersection of the launch sets | [`Carrier.trim_limit`, `kepler_nested`](../../lean/ThreeBody/SitnikovSize/DelayTheorem.lean) |
| Compact families and their dimension | [`family_compact`, `family_dimension`](../../lean/ThreeBody/SitnikovSize/FlexFamily.lean) |
| Full histories and independent external occupation times | [`kepler_prescribed`, `prescribedFamilies.external_sets`](../../lean/ThreeBody/SitnikovSize/HistoryTheorem.lean) |
| Optimal error for arbitrary data | [`dataCost_formula`](../../lean/ThreeBody/SitnikovSize/HistoryDefect.lean), [`occupied_cost`](../../lean/ThreeBody/SitnikovSize/HistoryThreshold.lean), [`kepler_optimal_data`](../../lean/ThreeBody/SitnikovSize/HistoryData.lean) |
| Exact and minimax criteria for fixed windows | [`kepler_windows`](../../lean/ThreeBody/SitnikovSize/HistoryWindows.lean), [`kepler_sharp_windows`](../../lean/ThreeBody/SitnikovSize/HistoryOptimal.lean) |
| Necessary and sufficient conditions on a joint limit set | [`physical_limits`](../../lean/ThreeBody/SitnikovSize/ContinuumCluster.lean), [`kepler_continua`](../../lean/ThreeBody/SitnikovSize/ContinuumTheorem.lean) |
| Expanding ranges of dates and cutoffs in the selected windows | [`synchronizedAt`, `uniform_indices`](../../lean/ThreeBody/SitnikovSize/ContinuumSelect.lean) |
