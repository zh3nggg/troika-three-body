# Sparse returns in the Sitnikov problem and the dimension cost of preferring one end

**[zh3nggg](https://github.com/zh3nggg) · Research draft · AI-assisted, no external peer review**

[Verification and attribution](README.md#verification-and-attribution) · [Main results](../../lean/ThreeBody/SitnikovSize/RareFlightTheorem.lean) · [Physical zero counts](../../lean/ThreeBody/SitnikovSize/RareFlightPhysical.lean) · [Dimension spectra](../../lean/ThreeBody/SitnikovSize/RareFlightSpectrum.lean)

## Abstract

Count actual passages through the plane of the primaries up to physical time $T$. For every elliptic Sitnikov eccentricity $0<e<1$, the oscillatory initial states with lower crossing frequency zero on the scale $\log\log T$ have Hausdorff dimension exactly one. This holds locally near every point of the oscillatory closure, even if one requires the time missed by a preferred end to grow more slowly than a preassigned divergent function and than $\log\log T$. The resulting sets cannot be covered by countably many sets of finite length. At order $\log\log T$ the local dimension is at least $8/5$. For a lower frequency at most $\lambda$, as $\lambda\downarrow0$ the excess dimension above one is comparable to $\exp(-1/\lambda)$. Requiring a positive lower occupation of one end changes the scale to $\exp(-2/\lambda)$. The upper bounds cover all oscillatory motions. The main geometric estimate compares flights at a common absolute date and then follows the earlier crossings of just one of the two trajectories.

## 1. Physical quantities and results

At an arbitrary fixed date $d$ prescribe a state $x=(z(0),v(0))\in\mathbb R^2$. Elapsed time is denoted by $t$. We consider

$$
\dot z=v,\qquad
\dot v=-\frac{z}{(z^2+c(d+t))^{3/2}},\qquad 0<m\le c\le M .
\tag{1}
$$

The function $c$ is Lipschitz. Let $O_d$ denote the states with unbounded absolute height in forward time and arbitrarily late zeros of $z$. For $T>0$ put

$$
N_x(T)=\#\{t\in(0,T]\mid z(t)=0\},\qquad L(T)=\log\log T \quad(T>1).
$$

All logarithms are natural. We use $L$ only for large $T$. Each crossing in either direction contributes one. The initial instant contributes nothing. Define

$$
\nu_d(x)=\liminf_{T\to\infty}\frac{N_x(T)}{L(T)}\in[0,\infty],\qquad
E_d(\lambda)=\{x\in O_d\mid \nu_d(x)\le\lambda\}.
\tag{2}
$$

For a sign $a=\pm1$ and cutoffs $H,V>0$, write $A_a(T)$ for the length of the set of times $0<t\le T$ for which $az(t)>H$ and $|v(t)|<V$. Write

$$
M_0(T)=T-A_+(T)-A_-(T),\qquad F_a(T)=T-A_a(T).
\tag{3}
$$

Thus $M_0$ measures time outside both sectors. The deficit $F_a$ also counts time in the opposite sector. The arguments $d,x,H,V$ are suppressed. Past quantities use $(z(-t),v(-t))$ and the same cutoffs. All time estimates below hold for real cutoffs $T$.

The dimension results assume that $c$ is even and $2\pi$-periodic. The lower bounds also use [gates](../../lean/ThreeBody/SitnikovGates.lean). This means there are $\alpha<\beta$, $\beta=-\alpha\bmod 2\pi$, and $w>0$ such that for launches at zero with speed $w$ the launch at date $\alpha$ returns, whereas the launch at date $\beta$ does not. The full results apply in each of the following settings.

* In the elliptic Sitnikov problem $c(u)=((1-e\cos E(u))/2)^2$ with $E(u)-e\sin E(u)=u$ and $0<e<1$. See [the Kepler gate construction](../../lean/ThreeBody/SitnikovOscillation.lean).
* A sufficient condition for other even periodic laws is $M\le7$ and $c(u)\le c(\pi-u)$ for $0\le u\le\pi/2$, strict at some point. See [the comparison of critical speeds](../../lean/ThreeBody/ShiftGates.lean).

Fix any open $U\subset\mathbb R^2$ meeting $\overline{O_d}$. All dimensions below are Hausdorff dimensions. We use the maximum norm, which gives the same dimension and the same obstruction to countable finite-length covers as the Euclidean norm.

**Theorem 1 (zero frequency).** For every fixed $H,V>0$,

$$
E_d(0)=\left\{x\in O_d\ \middle|\ \liminf_{T\to\infty}M_0(T)/L(T)=0\right\}.
\tag{4}
$$

The set $U\cap E_d(0)$ has dimension one. It admits no countable cover by sets of finite one-dimensional Hausdorff measure, even allowing nonmeasurable covering sets and using outer measure. Both assertions remain true for the smaller set

$$
\left\{x\in U\cap O_d\ \middle|\
  \forall H,V>0,\quad F_+(T)=o\big(\min\{f(T),L(T)\}\big)\right\}
\tag{5}
$$

for any preassigned function $f(T)\to+\infty$. No monotonicity or measurability of $f$ is required. The function is fixed before the set of states is selected. See [the local theorem](../../lean/ThreeBody/SitnikovSize/RareFlightLocal.lean) and [the cutoff identity](../../lean/ThreeBody/SitnikovSize/RareFlightThreshold.lean).

**Theorem 2 (double-logarithmic order).** The set of $x\in U\cap O_d$ for which the following holds has dimension at least $8/5$. For every $H,V>0$ there is $C>0$ such that, for all sufficiently large $T$,

$$
\begin{aligned}
L(T)/8 &< N_x(T) \le C L(T),\\
\delta L(T)/16 &\le M_0(T)\le F_+(T)\le C L(T),\\
\delta&=\min\{1,m\sqrt m,H/(V+1/m)\}.
\end{aligned}
\tag{6}
$$

In particular both missed times have exact order $L(T)$. The upper coefficient and the starting time may depend on the state, the date and the cutoffs. The lower coefficients displayed here work uniformly. The theorem gives a lower bound for the union with variable upper coefficients. It leaves open the optimum dimension at a fixed upper coefficient.

There are two further conclusions.

* For any fixed upward launch date $b$ and any $\epsilon>0$, restrict the positive speed $u$ to $(u_*(b)-\epsilon,u_*(b))$, where $u_*(b)$ is the critical speed separating return from escape. The speeds giving forward oscillation and $F_+(T)=O(L(T))$ for every $H,V>0$ form a set of dimension at least $3/5$. This statement is an upper order estimate on the deficit. The exceptional-set removal used for (6) takes place in the full plane. See [the speed and local bounds](../../lean/ThreeBody/SitnikovSize/RareDigitThreshold.lean).
* On the entire state plane at date $d$, choose two signs $a,b$ independently. There is a set of dimension at least $6/5$ of states oscillatory in both time directions for which (6) holds in the future with $F_a$ and in the past with $F_b$. Both directions refer to the same initial state. The constants can be chosen separately. See [the two-sided conclusion](../../lean/ThreeBody/SitnikovSize/RareFlightBoth.lean).

**Theorem 3 (two frequency spectra).** Let $P$ consist of states with $F_+(T)=O(L(T))$ for every pair of positive cutoffs. Let $V_+$ consist of states for which some pair of positive cutoffs has $\liminf A_+(T)/T>0$. Thus $P\subset V_+$. For any set $A$ with $P\subset A\subset V_+$ define

$$
D_1(\lambda)=\dim_H(U\cap E_d(\lambda)),\qquad
D_2(\lambda)=\dim_H(U\cap E_d(\lambda)\cap A).
$$

For $j=1,2$ and $0<\lambda<1/192$,

$$
\frac{3}{20}e^{-j/\lambda}\le D_j(\lambda)-1\le384e^{-j/\lambda}.
\tag{7}
$$

Consequently

$$
\lim_{\lambda\downarrow0}\lambda\log(D_j(\lambda)-1)=-j.
\tag{8}
$$

The bounds are uniform over $d,U,A$ and the systems above. We make no regularity assumption on $A$. In particular the second scale applies at both ends of the inclusion $P\subset V_+$. These are [sublevel spectra](../../lean/ThreeBody/SitnikovSize/RareFlightSpectrum.lean) for a lower limit. No assertion about an exact level set or a prescribed limit is needed.

## 2. Earlier results and scope

The classical and symbolic antecedents help distinguish the geometric issue here.

The first page of [Sitnikov's 1960 paper, p. 303](https://www.mathnet.ru/php/archive.phtml?jrnid=dan&option_lang=eng&paperid=23819&wshow=paper) permits prescribed lower bounds on successive excursion distances at a fixed initial phase. Rapidly growing heights already imply examples with very sparse returns, since speeds on returning flights are bounded. Alekseev obtained much more information on a particular invariant set. We spell out a consequence for (5).

For sufficiently small positive eccentricities, [Theorem 9 of *Quasirandom dynamical systems III*, p. 38](https://www.mathnet.ru/php/getFT.phtml?jrnid=sm&paperid=3540&what=fullteng#page=38) puts the planetoid problem in the finite-integral case of that paper. His position variable equals $2z$ in (1). Substitution into his equation with coefficient $8$ gives our normalization without changing time. The section uses [positive speed and crossing phase, p. 2, (2)–(4)](https://www.mathnet.ru/php/getFT.phtml?jrnid=sm&paperid=3540&what=fullteng#page=2). In the finite-integral graph, [Definition 4, pp. 9–10](https://www.mathnet.ru/php/getFT.phtml?jrnid=sm&paperid=3540&what=fullteng#page=10) allows successive transition labels with any sufficiently large integer components. Fix a phase index. By [Theorem 8, pp. 29–30, (171)](https://www.mathnet.ru/php/getFT.phtml?jrnid=sm&paperid=3540&what=fullteng#page=29) these components prescribe consecutive zero gaps up to bounded errors, including along families indexed by paths complete on the right. Use a single admissible label for all short steps and two sufficiently large choices at each long step, alternating short and long. Choose the parity so the long flights are positive, using the odd symmetry in position if needed. Require both choices at each long step to have actual duration beyond the threshold in (28) for the given $f$. Arbitrarily long flights force unbounded height, and the argument of §§3 and 8 gives the deficit condition of (5).

By [Theorem 6, pp. 25–26](https://www.mathnet.ru/php/getFT.phtml?jrnid=sm&paperid=3540&what=fullteng#page=25), fixing the additional finite index and restricting the interval coordinate gives uncountably many pairwise disjoint nondegenerate compact subarcs of the section, one for each binary sequence. Each has positive outer length. A set of finite Hausdorff outer length meets only countably many of these arcs in sets of positive outer length. Indeed, any finite subfamily is positively separated, so the sum of those intersection measures is bounded by the outer length of the covering set. Countably many finite-length sets therefore cannot cover the union. One can lift the phase to real dates on countably many local charts and use the inverse Lipschitz bound in (10) on a countable refinement. The obstruction to such a cover transfers to each fixed observation date. No separation of entire arcs after observation is required. This is a deduction for a specific coded region at small eccentricity. It gives neither an upper estimate on all oscillatory trajectories nor a lower estimate in every open set meeting their closure.

A related calculation is available for interval maps with a countable alphabet. In the setting of [Fang, Moreira, Wang and Zhang, Corollary 4.3, p. 24](https://arxiv.org/pdf/2506.16291v1#page=24), write $\gamma>1$ for the branch decay exponent and $a_n$ for the positive integer digits. The conditions $a_n\ge b^{c^n}$ infinitely often and eventually have the same dimension $1/(1+(\gamma-1)c)$ for $b,c>1$. Their [Lemmas 4.1 and 4.2, pp. 21–23](https://arxiv.org/pdf/2506.16291v1#page=22) treat products and isolate steps of growth relative to earlier products. [Liao and Rams, Theorem 1.2(II), pp. 4–5](https://arxiv.org/pdf/1905.02547v3#page=5) give the related formula for very large sums of digits.

Indeed, give the interval system a holding time $a_n$ at step $n$ and count completed steps by time $T$. Its base set with lower frequency at most $\lambda>0$ on the scale $L(T)$ has dimension

$$
\frac{1}{1+(\gamma-1)\exp(1/\lambda)}.
$$

For $1<c<\exp(1/\lambda)$ an eventual upper bound $a_n<\exp(c^n)$ forces the time of step $n$ to be at most a constant plus $n\exp(c^n)$. The lower frequency is then at least $1/\log c>\lambda$. Apply the infinitely-often result and let $c\uparrow\exp(1/\lambda)$. For the reverse inequality use the eventual lower bound $a_n\ge\exp(c^n)$ at $c=\exp(1/\lambda)$. This calculation concerns initial points on the interval. It uses a specified full-branch geometry. In (1) the upper bound must also control states outside any chosen coding region, including trajectories whose prior returns follow unrelated itineraries.

Special eccentricities can have large sets of oscillatory motions. [Gorodetski and Kaloshin, Theorem 2, p. 7](https://arxiv.org/pdf/2610.25750v1#page=7) give dimension three in extended phase space for two-sided oscillations at generic eccentricities within an open set accumulating at zero. Their [Lemma 7.2 and Remarks 7.5–7.6, pp. 52–58](https://arxiv.org/pdf/2610.25750v1#page=52) use inserted excursions and repeated visits to a finite orbit. These results concern a different restriction on the motion. Dimension of the ambient oscillatory set alone gives no lower bound for the subsets in (2). For another comparison, [Garrido, Martín and Paradela, Lemma 2.8, p. 16](https://arxiv.org/pdf/2411.02761v1#page=16) give a $5/3$ expansion estimate under a direction condition in a local passage. Our use of a polynomial upper bound in §4 is for distances between two physical solutions synchronized in absolute time.

## 3. Returns, clocks and the two missed times

Write $p=(b,u)$ for an upward launch from $z=0$ at absolute date $b$ with $u>0$. Denote its state at absolute date $r$ by $\Psi_r p$. The positive normalized return map $\mathcal R$ sends a returning launch to its next zero date and the absolute value of the speed there. The change of sign in the actual trajectory gives

$$
\Psi_r(\mathcal R^n p)=(-1)^n\Psi_r p
\tag{9}
$$

at every common date, including dates before the launch. Let $t_0=0$, let $t_n$ be the elapsed date of return $n$, and put $\tau_n=t_{n+1}-t_n$. The absolute date of $\mathcal R^n p$ is $b+t_n$. The flight with index $n$ has sign $(-1)^n$.

Every zero on an oscillatory solution is transverse. Otherwise uniqueness with the constant solution gives $z\equiv0$. The zeros form a closed discrete set and there are finitely many in every compact interval. Successive crossings have alternating directions, so an oscillatory state is $\Psi_d p$ for some upward launch. These facts use the [physical flow and section](../../lean/ThreeBody/SitnikovConstraintPlane.lean) and [positive launches](../../lean/ThreeBody/SitnikovSize/NeighbourLocal.lean). The map $p\mapsto\Psi_d p$ is locally bi-Lipschitz. For the inverse estimate, at either of two nearby launch dates compare the solutions at that same absolute date using finite-time flow control. Both speeds stay bounded away from zero in a small time interval about the reference crossing. The height difference bounds the date difference by transversality. Bounded acceleration then bounds the difference of the launch speeds. The forward estimate follows from the same finite-time flow bound and a bounded change of the starting time. A countable cover by these charts gives

$$
\dim_H\Psi_d(B)=\dim_H B
\tag{10}
$$

for every launch set $B$, including sets with multiple launches on one orbit. See [the chart theorem](../../lean/ThreeBody/SitnikovSize/Section.lean).

### 3.1. Literal counts

Put $\ell(t)=1+\log(1+t)$ and $G(t)=\ell(\ell(t))$ for $t\ge0$. Thus $G(t)=L(t)+O(1)$ as $t\to\infty$. For $a=b-d$ the number of zeros in $(a,T]$ is exactly $n$ whenever $a+t_n\le T<a+t_{n+1}$. This follows from (9), positivity of each normalized open flight and the half-open interval convention. The [formal count](../../lean/ThreeBody/SitnikovSize/RareFlightZeros.lean) uses the cardinality of the set of real zero times. Moving the left endpoint from $a$ to $0$ changes the count by at most a fixed finite number.

For every $\lambda\ge0$ we have

$$
\nu_d(\Psi_d p)\le\lambda
\quad\Longleftrightarrow\quad
\forall u>\lambda,\quad n\le uG(t_n)\ \text{for infinitely many }n .
\tag{11}
$$

Here and below the launch in (11) is oscillatory. For the forward implication take $\lambda<v<u$ and arbitrarily large $T$ with $N_x(T)\le vL(T)$. Bracket $T$ as above. Then $n+1\le vG(t_{n+1})+O(1)$, since $G$ is increasing and $L(T)\le G(T-a)+O(1)$. Absorb the bounded error using $u-v$. Conversely, take a subsequence of the prescribed indices with coefficient $v$ and set $T=a+t_n$. Then $N_x(T)\le vL(T)+O(1)$, and again use the slack. These comparisons follow directly by bounding $T$ and $T-a$ by twice one another for large $T$. The [scale comparison](../../lean/ThreeBody/SitnikovSize/RareFlightRatio.lean) and [equivalence](../../lean/ThreeBody/SitnikovSize/RareFlightPhysical.lean) include the possibility $\nu_d=+\infty$.

### 3.2. The cost of a return

We use an earlier [single-flight estimate](../../lean/ThreeBody/SitnikovSize/NeighbourPassage.lean). For a normalized positive flight of length $\tau$, set

$$
M'=\max\{M,H,2/V^2\},\qquad
D(H,V)=\pi\big((6M'+13)^2+M'\big)^{3/4}.
\tag{12}
$$

Throughout $D(H,V)<t\le\tau-D(H,V)$ one has $z(t)>H$ and $|v(t)|<V$. To recall its basis, enlarge the upper bound on the same forcing to $M'$. The [flight decomposition](../../lean/ThreeBody/SitnikovSize/Flight.lean) bounds the two low parts of the flight by comparison with the linear oscillator in the slab of height $6M'+13$. Between these parts the height is at least $6(M'+2)$ and the returning-flight speed bound gives $v^2\le2/(z-1)$ there. Thus the loss from the correct sector over a complete flight, or over any portion of it, is at most $2D(H,V)$.

There is also a positive loss per return, including short uncoded returns. Write $\sigma=\min\{1,m\sqrt m\}$. Every returning flight has length at least $\sigma$. Indeed, if $\tau<\sigma$, then $z(t)\le tu\le u$ before the return by deceleration, so $\dot v\ge-u/(m\sqrt m)$. At the alleged return the velocity would still be positive. During the first $\delta$ units of a flight, with $\delta$ from (6), if $|v(t)|<V$ then the bound $|\dot v|\le1/m$ implies $|z(t)|\le t(V+1/m)\le H$. Neither sector is occupied. These intervals are disjoint up to endpoints. See [the spacing and loss estimates](../../lean/ThreeBody/SitnikovSize/RareFlightSpacing.lean).

At a cutoff lying in flight $n$, the missed time measured from the launch lies between $n\delta$ and $2D(H,V)(n+1)$. Changing back to the date $d$ alters the clock by a fixed amount, so the two values of $M_0$ computed from these different time origins differ by a bounded amount. One may also compare occupations on equal-length intervals shifted by $a$, at cost at most $2|a|$, and then change the interval length at cost at most $|a|$. Since $N_x(T)\to\infty$ we obtain, eventually,

$$
\frac{\delta}{2}N_x(T)\le M_0(T)\le 3D(H,V)N_x(T).
\tag{13}
$$

The [count comparison](../../lean/ThreeBody/SitnikovSize/RareFlightMissing.lean) uses neither gates nor symmetry. It proves (4). It also explains why two cutoffs agree on the vanishing lower frequency even though the constants in a positive-rate bound may change. Since $0\le M_0\le F_+$, (5) lies in the same zero-frequency set.

## 4. A geometric cover for exceptionally long flights

From now on assume symmetry as in §1. The proof of the upper estimates does not use a symbolic realization.

### 4.1. A coordinate at a common date

Suppose two solutions $(z,v),(w,u)$ are compared over the same interval of absolute time, written as $[0,Q]$ relative to its left endpoint. Suppose both heights stay at least $M+1$ and the final speeds have absolute value at most $\varepsilon$. If $z(0)\le w(0)$ then

$$
u(0)-v(0)\le2\varepsilon.
\tag{14}
$$

Indeed if this velocity difference is positive the height order persists while it is positive. In that region the acceleration in (1) is increasing in height, since the sign of its height derivative is the sign of $2z^2-c$. Thus the difference is nondecreasing. Continuity excludes a first loss of positivity. This proves (14) by the final speed bound.

[Bakker and Simmons, Lemmas 4.1–4.2, pp. 4–6](https://arxiv.org/pdf/1410.2636v3#page=5) use the same monotonicity and comparison of ordered trajectories at a common phase for Sitnikov-like systems. Their order lemma starts with positive speeds and follows the solutions while both speeds remain nonnegative. Here the height condition alone lets the comparison continue through an apex. The terminal speed bounds in (14) then control a cover at the earlier date.

Define $y(z,v)=z-v$. In the preceding order, if the two initial $y$ coordinates differ by at most $\varepsilon$, the height difference lies between $0$ and $3\varepsilon$ and the velocity difference lies between $-\varepsilon$ and $2\varepsilon$. Interchanging the solutions deals with the other order. Hence each $y$ interval of length $\varepsilon$ gives a set of diameter at most $3\varepsilon$. See [the comparison proof](../../lean/ThreeBody/SitnikovSize/RareFlightSlope.lean).

This applies uniformly to arbitrarily long flights. For $X\ge1$ put

$$
r_0=D(M+1,1)+1,\qquad Q_X=D(M+1,1/X).
$$

By (12) one has $Q_X\le c_1 X^3$ with $c_1$ depending only on the system. Choose $c_2=2r_0+1+2c_1$. For any positive normalized flight of length at least $c_2 X^3$, observe it at a date between $r_0$ and $r_0+1$ after launch. By (12), it stays above $M+1$ for the next $Q_X$ units of time and ends that interval at speed of absolute value at most $1/X$. For flights launched during a common unit interval we can take a single observation date, namely its upper endpoint plus $r_0$.

At that date $|y|$ is uniformly bounded. A returning launch has speed at most $1+1/\sqrt m$, and the absolute acceleration is bounded by $1/m$ for the bounded initial interval. Thus the observed states admit $O(X)$ sets of diameter at most $3/X$. The [uniform bounds](../../lean/ThreeBody/SitnikovSize/RareFlightTube.lean) use only the shared forcing and the fact of return. The two flights can have different lengths and different apex dates.

### 4.2. Pullback using only a reference flight

Use $\rho_r(p,q)=\min\{1,\|\Psi_r p-\Psi_r q\|_\infty\}$. For a positive reference flight from $b$ to $b+\tau$ and an arbitrary second trajectory there is a constant $K\ge2$ depending only on the system with

$$
\rho_b(p,q)\le K(1+\tau)^2\rho_{b+\tau}(p,q).
\tag{15}
$$

We specify the earlier flow estimate used here. If the reference flight is long enough to admit the [flight decomposition](../../lean/ThreeBody/SitnikovSize/Flight.lean), $\tau\ge1$, and the initial state separation times $C_0(3\tau)^{5/3}$ is below one, the separation at the terminal instant is at most this product. This is [Passage.end_sep](../../lean/ThreeBody/SitnikovSize/Landing.lean), with the [growth bound](../../lean/ThreeBody/SitnikovSize/Growth.lean) across the high part. It compares with any solution of the same equation at the same dates. In particular it has no hypothesis that the second solution returns near the terminal instant.

Reverse time at the terminal instant of the reference flight, retain the height and reverse the velocity. Evenness of $c$ gives (1) starting at absolute date $-(b+\tau)$. The reversed reference flight starts with positive speed and has the same length. Apply the forward estimate just stated. If its smallness condition fails, truncation at one gives the bound directly after increasing $K$. For $\tau\ge1$, $(3\tau)^{5/3}\le9(1+\tau)^2$. For the bounded remaining range of $\tau$ use finite-time Lipschitz dependence. This proves [the single-flight pullback](../../lean/ThreeBody/SitnikovSize/RareFlightBack.lean).

Set

$$
P_0=2,\qquad P_{n+1}=P_n K(1+\tau_n)^2.
\tag{16}
$$

Then $P_n\ge2+n+t_n$. Iterating (15) along the reference history bounds the truncated distance at its launch by $P_n$ times that at its $n$th zero. At each step (9) changes both signs, leaving their distance at any common date unchanged. Thus no matching between the earlier flight dates of $p$ and $q$ is required. [The accumulated estimate](../../lean/ThreeBody/SitnikovSize/RareFlightGrowth.lean) also allows bounded shifts at either end by finite-time flow control.

### 4.3. Counting the covering sets

Let $D>1$ be an integer. Consider all upward launches returning forever for which infinitely many $n$ satisfy

$$
\tau_n\ge c_2(2P_n)^{3D}.
\tag{17}
$$

We claim that this set has dimension at most

$$
1+\frac{4}{D-1}.
\tag{18}
$$

Restrict first to initial dates $|b|\le B$ and work with the physical states at date zero. For each occurrence set $k=\lfloor P_n\rfloor$ and $X=(k+1)^D$. Then $X^3\le(2P_n)^{3D}$ and the estimate of §4.1 applies. Group the occurrences by three integers.

1. The index $n$ has at most $k+1$ options.
2. The unit interval containing $b+t_n$ has $O_B(k+1)$ options. Use its upper endpoint plus $r_0$ as common date.
3. At this date record the interval of width $1/X$ containing $y$ in normalized positive coordinates. There are $O(X)$ options.

Points with all three labels equal have separation at most $3/X$ at the common date by §4.1 and (9). Use the first trajectory as reference. Transfer by a time at most $r_0+1$ to its $n$th crossing, apply (15) back to its launch, and transfer at most $B$ to date zero. The resulting truncated distance is at most $C_B(k+1)^{1-D}$. For large $k$ this is less than one, so it bounds the ordinary distance.

The [integer labels](../../lean/ThreeBody/SitnikovSize/RareFlightIndex.lean) thus give at most $C'_B(k+1)^{D+2}$ pieces at scale $k$. Each point in question belongs to such pieces for arbitrarily large $k$. The tail of the covering cost is bounded by a constant times

$$
\sum_{k\ge k_0}(k+1)^{D+2+s(1-D)},
$$

which tends to zero as $k_0\to\infty$ when $s>1+4/(D-1)$. Countable union over integral $B$ and (10) prove (18) for launches and at every fixed date. The [covering argument](../../lean/ThreeBody/SitnikovSize/RareFlightCover.lean) and [dimension conclusion](../../lean/ThreeBody/SitnikovSize/RareFlightDimension.lean) use no description of the set of possible histories.

## 5. From a lower frequency to the cover

If (17) fails eventually, then for all large $n$ we have

$$
P_{n+1}\le C_D P_n^{6D+1}.
$$

Consequently $\ell(P_{n+1})\le(6D+2)\ell(P_n)$ eventually. In fact for $P\ge1$ and $0\le y\le C P^s$ one has $\ell(y)\le\ell(C)+s\ell(P)$, and $\ell(P_n)\to\infty$ absorbs the constant. Taking the second logarithm gives

$$
G(P_{n+1})\le G(P_n)+\log(6D+2).
\tag{19}
$$

If $\lambda\log(6D+2)<1$ this contradicts (11). Choose $u>\lambda$ with $u\log(6D+2)<1$ and use $n\le uG(t_n)\le uG(P_n)$ along arbitrarily large indices. Thus (17) occurs infinitely often. This proves (18) for $E_d(\lambda)$ in this range. At $\lambda=0$ it applies for every $D>1$, proving the dimension upper bound in Theorem 1.

Suppose now that $x\in V_+$. Measuring from an upward launch instead of $d$ changes each occupation at a common cutoff by a bounded amount. For some $\eta>0$ the positive occupation from launch is at least $\eta t_n$ at all sufficiently late returns. Odd flights lie below the plane. At the end of each such flight we have

$$
\eta t_{n+1}\le A_+(t_{n+1})=A_+(t_n)\le t_n,
$$

where these occupations use the launch origin. It follows that $\tau_n\le P_n/\eta$ on late odd flights. In place of (19) we obtain there $G(P_{n+1})\le G(P_n)+\log 4$, using the exponent $3$ in the bound for $P_{n+1}$. If (17) fails eventually, every late pair therefore adds at most $\log(6D+2)+\log4$ to $G(P_n)$. Applying the preceding contradiction separately to the two parities yields (18) for $E_d(\lambda)\cap V_+$ whenever

$$
\lambda\big(\log(6D+2)+\log4\big)<2.
\tag{20}
$$

This is the source of the second exponential scale. The positive fraction $\eta$ need not be uniform. The eventual threshold may vary from trajectory to trajectory. See [the growth comparison](../../lean/ThreeBody/SitnikovSize/RareFlightGauge.lean), [the alternating recurrence](../../lean/ThreeBody/SitnikovSize/RareFlightCounting.lean) and [the conclusions at an arbitrary date](../../lean/ThreeBody/SitnikovSize/RareFlightOccupation.lean).

To get the upper bounds of (7), put $x_0=\exp(j/\lambda)$ and $D=\lfloor x_0/48\rfloor$. For $0<\lambda<1/192$ we have $x_0\ge192$, $D-1\ge x_0/96$ and $4(6D+2)<x_0$. These inequalities give the requisite strict conditions for $j=1$ and $j=2$ and $4/(D-1)\le384/x_0$. See [the explicit rounding](../../lean/ThreeBody/SitnikovSize/RareFlightUpper.lean).

We will also use a separate numerical consequence of (18). With $D=32$, $\log(6D+2)=\log194<8$, whence

$$
\dim_H E_d(1/8)\le1+\frac4{31}<\frac65 .
\tag{21}
$$

## 6. Realization and the dimension estimate from digits

We now assume gates as well. We state the inputs to all lower bounds, then give the choice of digits in each case.

### 6.1. Return windows and entry

The [two-sided realization theorem](../../lean/ThreeBody/SitnikovTwoSided.lean) and the [window construction](../../lean/ThreeBody/SitnikovSize/TrackingDimension.lean) allow constants $R>0$, $W\ge0$, $A\ge1$ with $R\ge2W+2$. A digit $i\in\mathbb N$, starting at zero, prescribes a first-return duration $\tau$ with

$$
|\tau-R(i+1)|\le W.
\tag{22}
$$

In particular $i+1\le\tau\le(R+W)(i+1)$. Write $\Delta(p,q)=\min\{1,\|p-q\|_\infty\}$ in launch coordinates. If $p,q$ fit digits $i,j$, respectively, then

$$
\Delta(\mathcal R p,\mathcal R q)
 \le \max\{B(i),B(j)\}\Delta(p,q),\qquad
B(i)=A(i+1)^{5/3}.
\tag{23}
$$

These are [the return modulus and separated windows](../../lean/ThreeBody/SitnikovSize/Decode.lean). If $i\ne j$ then either the distance before the step or the distance after it equals one in the truncated metric. Indeed the duration difference is at least $R-2W\ge2$, whereas if both distances were less than one the two differences of absolute dates would give a duration difference strictly below two.

For the local conclusion, [the parabolic launch lemma](../../lean/ThreeBody/SitnikovSize/NeighbourLocal.lean) gives a critical launch $p_0$ with $\Psi_d p_0\in U$. In any sufficiently small neighbourhood of $p_0$ inside $\Psi_d^{-1}(U)$, the [entry construction](../../lean/ThreeBody/SitnikovSize/Patch.lean) gives an interval $b_0+\Delta_0[0,1)$ of dates, $\Delta_0>0$. At each date and for every prescribed infinite digit sequence one can choose a launch $p$ in that neighbourhood whose first return enters the sequence. This first duration lies between a chosen sufficiently large lower bound and a common finite upper bound. The [landing modulus](../../lean/ThreeBody/SitnikovSize/Landing.lean) consequently gives

$$
\Delta(\mathcal R p,\mathcal R q)\le C_{\rm ent}\|p-q\|_\infty
\tag{24}
$$

on the chosen family. The same entry argument at the critical speed on any fixed date $b_0$ takes the date parameter zero. Taking the neighbourhood to require $u>u_*(b_0)-\epsilon$ gives the desired launch interval since every returning launch has speed below $u_*(b_0)$.

The first digit after this entry represents a negative flight on the actual orbit. Even digit indices then correspond to negative flights and odd indices to positive flights. All sequences below have arbitrarily large digits arbitrarily far along. The corresponding durations are unbounded, hence so are the heights by the bounded time in a fixed slab. Each realized motion is oscillatory. The [oscillation criterion](../../lean/ThreeBody/SitnikovSize/Decode.lean) uses only the window sequence and actual returns.

### 6.2. A dimension estimate

Partition $[0,1)$ into $w_n\ge2$ equal parts at stage $n$, label them by the digits $w_n,\ldots,2w_n-1$, and rescale the selected part onto $[0,1)$. Repeat inside each cylinder. Suppose $s>0$ and there are numbers $Q_n\ge1$ such that at every permitted step

$$
 B(i)^s\le Q_n,\qquad
 B(i)^s Q_{n+1}\le Q_n w_n .
\tag{25}
$$

For two distinct parameters $\xi,\xi'$ let $n$ be their first different digit. The length of their common interval is $\prod_{j<n}w_j^{-1}$. Write $b_j$ for the common value of $B$ at prior digits and $b_n$ for the larger value at the differing step. By (23) and separation,

$$
1\le\Delta(\mathcal R p,\mathcal R q)\prod_{j\le n} b_j.
$$

This also covers separation before that differing step since $b_n\ge1$. Multiplication of (25) up to $n$ gives $\prod_{j\le n} b_j^s\le Q_0\prod_{j<n}w_j$. Consequently

$$
|\xi-\xi'|\le Q_0\,\Delta(\mathcal R p,\mathcal R q)^s
\le Q_0 C_{\rm ent}^s\|p-q\|_\infty^s .
\tag{26}
$$

The [abstract scheduling argument](../../lean/ThreeBody/SitnikovSize/Schedule.lean) allows more general partitions. The equal subdivisions suffice here and are implemented via [finite alphabets](../../lean/ThreeBody/SitnikovSize/RareDigitScale.lean).

On a single launch line, (26) gives dimension at least $s$ by covering the parameter interval. On the local family, a set of diameter $r$ in launch coordinates determines a date parameter interval of length at most $r/\Delta_0$ and a second interval of length at most $Q_0 C_{\rm ent}^s r^s$. The parameter square therefore forces dimension at least $1+s$. This proof uses outer area, so it requires no measurable choice of realizing orbit. Equation (10) transfers the conclusion to $U$. For two independent codes the same argument with two estimates of exponent $s$ gives dimension at least $2s$. See [the rectangle estimates](../../lean/ThreeBody/SitnikovSize/Size.lean).

## 7. Lower bounds for the spectra

Fix an integer $b\ge2$, choose an integer $m_0\ge3$ with $m_0\ge(2A)^2$, and write

$$
r_k=m_0^{b^k},\qquad s=\frac{3}{10b}.
$$

In the unrestricted case use width $r_{k+1}=r_k^b$ at step $k$. Take $Q_k=r_k$. For $i<2r_k^b$ one has

$$
 B(i)^s\le A(2r_k^b)^{1/(2b)}\le2A\sqrt{r_k}\le r_k.
\tag{27}
$$

Since the width equals the next $Q$, both estimates (25) hold. In the preferred case use a negative step of width $m_0$ followed by a positive step of width $r_{k+1}$ in pair $k$. Keep $Q=r_k$ through the negative step and increase it to $r_{k+1}$ through the positive step. On the negative step (27) with $r_k$ replaced by $m_0$ gives $B(i)^s\le m_0$. Thus (25) still holds. See [the two digit schedules](../../lean/ThreeBody/SitnikovSize/RareDigitPlan.lean).

On completing the step of width $r_{k+1}$, the number of returns from the initial launch, including the entry, is $j(k+1)+1$ with $j=1$ or $2$ respectively. The elapsed time is at least $r_{k+1}$. Hence $G$ at that instant is at least $(k+1)\log b$. This gives the [frequency bound](../../lean/ThreeBody/SitnikovSize/RareDigitRate.lean) $\nu_d\le j/\log b$ by (11).

In the preferred construction each negative flight has duration at most $2(R+W)m_0$. Each positive flight loses at most $2D(H,V)$ from its own sector. Therefore $F_+$ increases by at most a fixed amount per pair. At a cutoff in pair $k\ge1$ the previous positive step has already forced $G(T)\ge k\log b$ in launch time. Monotonicity of the deficit bounds it by its value at the next pair end. This gives $F_+(T)=O(G(T))$ at every late cutoff, with the bounded shift to $d$ absorbed as in §3. The same states work for all $H,V>0$. See [the preferred-end estimate](../../lean/ThreeBody/SitnikovSize/RareDigitPreferred.lean).

By (26) both families give local dimension at least $1+3/(10b)$ in the appropriate class. Take $b=\lceil\exp(j/\lambda)\rceil$. Then $j/\log b\le\lambda$ and $b\le2\exp(j/\lambda)$. This proves the lower half of (7), even with $A=P$ in the second case. See [the local construction](../../lean/ThreeBody/SitnikovSize/RareDigitDimension.lean) and [the real parameter bound](../../lean/ThreeBody/SitnikovSize/RareDigitContinuous.lean). Taking logarithms of (7) and multiplying by $\lambda$ proves (8) by squeezing, as in [the limit lemma](../../lean/ThreeBody/SitnikovSize/RareDigitLimit.lean).

## 8. Dimension one without a countable cover by finite lengths

For (5), take $g(T)=\min\{f(T),G(T)\}$. It tends to infinity and $G(T)/L(T)\to1$. Use the same entry as in §6, followed by bounded negative flights and very long positive ones. For every odd digit index $n$, choose an integer $J_n\ge n$ so large that

$$
g(T)\ge(n+3)^2\qquad\text{for every }T\ge J_n.
\tag{28}
$$

Set $J_n=0$ at the even indices. At level $n$ choose among a finite set of digits satisfying $J_n\le i$ and $i+1\le C_*(J_n+1)$ for a fixed $C_*$. Use a subdivision of the parameter interval with expansion at least two on each branch. Two equal parts labelled $J_n,J_n+1$ already suffice for this argument. The [formal construction](../../lean/ThreeBody/SitnikovSize/RareFlightCode.lean) uses [an earlier family of alphabets](../../lean/ThreeBody/SitnikovSize/TrackingAlphabet.lean) with the same properties.

At any sufficiently late launch-time cutoff in digit $n$, one of the preceding two completed steps has odd index $r\ge n-2$. Its duration was at least $J_r$, so (28) implies $g(T)\ge(n+1)^2$. The total preferred-end deficit up to this cutoff is $O(n+1)$ by the per-pair estimate in §7. This proves $F_+(T)=o(g(T))$. For the change to date $d$, compare two intervals of the **same length** $T$ at the two origins. The error is at most twice the shift, hence $o(g(T))$. This keeps the argument valid for a highly irregular $f$ without any comparison between $f(T)$ and $f(T+a)$. See [the slow deficit estimate](../../lean/ThreeBody/SitnikovSize/TrackThresholdSlow.lean).

Here a uniform inverse Hölder exponent for the code coordinate is unnecessary. For each fixed $n$, the permitted digits up to that level have finite upper bounds. By (23), (24) and separation, any two selected launches sufficiently close to one another must share their first $n$ digits. Indeed, take the initial separation small enough that the product of the entry factor and all the first $n$ maximum step factors times this separation is less than one. The distance in their code parameters is then at most $2^{-n}$. This is a uniform inverse continuity estimate across all dates of the chosen patch. It says nothing about continuity of a selection in the other direction.

Let $\eta>0$. Every sufficiently small set of diameter $r$ in launch space pulls back to a subset of the parameter square contained in a rectangle with side lengths at most $2r/\Delta_0$ and $2\eta$, using the two coordinates separately. A set of finite one-dimensional Hausdorff outer measure can be covered at arbitrarily small scales with the sum of diameters bounded independently of scale. Its parameter preimage therefore has outer area at most a fixed multiple of $\eta$ times this bound. Letting $\eta\downarrow0$ gives zero outer area. A countable union of such preimages cannot cover the unit square.

The same countable-cover obstruction holds after transfer to the state plane. On each of the countably many inverse Lipschitz charts of §3, the preimage of a finite-length set has finite length. Pull a putative countable cover back chart by chart to obtain a contradiction. See [the endpoint rectangle proof](../../lean/ThreeBody/SitnikovSize/RareFlightRectangle.lean), [the chart argument](../../lean/ThreeBody/SitnikovSize/FineTrackChart.lean) and [the realized patch](../../lean/ThreeBody/SitnikovSize/RareFlightPatch.lean). This proves the lower half of Theorem 1, since failure of such a cover forces dimension at least one.

## 9. Attaining the double-logarithmic order on larger sets

### 9.1. Repeated scales

Fix any $0<s<3/5$, put $\theta=5s/3$ and choose a positive integer $q$ with $2+q\theta\le q$. Take an integer $m_0\ge\max\{3,2A\}$ and write $r_k=m_0^{2^k}$. Block $k$ comprises $q$ pairs, each with a negative step of width $m_0^q$ and a positive step of width $r_k^q$. At the start of pair $j=0,\ldots,q-1$ of this block put $Q=r_k^{q+j}$. Keep it unchanged at the negative step and multiply it by $r_k$ at the positive one. The final value $r_k^{2q}$ equals $r_{k+1}^q$, as required at the next block.

For $r\ge m_0$ and $i<2r^q$,

$$
B(i)^s r \le 2A r^{q\theta+1}\le r^{q\theta+2}\le r^q.
\tag{29}
$$

For the positive step this bounds the cost times the growth factor $r_k$ by its width. For the negative step use $r=m_0$ to bound the cost by its width. In both cases the cost itself is at most the initial $Q$. This verifies (25). See [the repeated scales](../../lean/ThreeBody/SitnikovSize/RareDigitBlockScale.lean) and [the associated schedule](../../lean/ThreeBody/SitnikovSize/RareDigitBlockPlan.lean).

Each pair adds at most $2(R+W)m_0^q+2D(H,V)$ to the preferred-end deficit. After the first pair of block $k$, elapsed launch time is at least $r_k$. There are just $q$ pairs between consecutive such checkpoints, and $G(r_k)\ge k\log 2$. The deficit is nondecreasing. Bounding it at the following checkpoint proves $F_+(T)=O(G(T))$ at all late real cutoffs. The proof with [the actual pair times](../../lean/ThreeBody/SitnikovSize/RareDigitBlockPreferred.lean) includes the first entry flight. The constants here may grow with $q$.

By §6 the single launch line has a subset of dimension at least $s$ and the local state plane one of dimension at least $1+s$. Both consist of oscillatory states with the required upper order. Let $s\uparrow3/5$ in the dimension inequalities for the whole corresponding classes. This proves the speed conclusion and the [local $8/5$ lower bound](../../lean/ThreeBody/SitnikovSize/RareDigitThreshold.lean) with $F_+=O(L)$.

### 9.2. Both time directions

For the global two-sided assertion use the [simultaneous realization](../../lean/ThreeBody/SitnikovSize/Both.lean) of arbitrary forward digit words at $p=(b_0,u)$ and at its reversed launch $p^\dagger=(-b_0,u)$. The trajectory of $p^\dagger$ has height $-z(-t)$ in launch coordinates. The requested physical past sign $b$ therefore becomes $-b$ in that code.

The repeated-scale sequence starts with a bounded step followed by a large one. Add one bounded initial digit to make the large steps positive in the original normalized flight sequence. Add two to make them negative. Thus each required sign can be selected independently. A finite initial segment changes the deficit bound only by a bounded amount. At most two extra factors from (23) enter the inverse estimate. The reversal of the launch date is an isometry of launch space. Apply the two-coordinate version of (26) at the common launch and transfer by (10). This gives dimension at least $2s$ for the two requirements on one solution. Passing to the supremum gives $6/5$. See [the choice of sign](../../lean/ThreeBody/SitnikovSize/RareDigitSigned.lean) and [the joint construction](../../lean/ThreeBody/SitnikovSize/RareDigitBoth.lean).

### 9.3. Removing the low-frequency exception

In the forward local bound remove $E_d(1/8)$. By (21) the removed set has dimension strictly below $6/5$, so the remaining dimension is still at least $8/5$. On every remaining trajectory $N_x(T)>L(T)/8$ eventually. For the joint bound remove that same set and the preimage of $E_{-d}(1/8)$ under the velocity reflection $J(z,v)=(z,-v)$. Reflection is an isometry. By evenness, the future trajectory from $Jx$ at date $-d$ is $(z(-t),-v(-t))$. Its sector labels are the physical past labels without any sign change. These two removed sets together still have dimension below $6/5$. Thus the remaining joint family has dimension at least $6/5$ and the stated lower count in both directions.

For any requested sign, $M_0\le F_a$ by disjointness. Equation (13) and $N_x(T)>L(T)/8$ give the lower bound for $M_0$ in (6). The same equation and the upper bound for $F_a$ give $N_x(T)=O(L(T))$. Enlarging $C$ to cover both upper bounds proves (6) and concludes Theorem 2. See [the uniform lower coefficients](../../lean/ThreeBody/SitnikovSize/RareFlightThreshold.lean) and [the reflection identity](../../lean/ThreeBody/SitnikovSize/RareFlightBoth.lean).

## Verification and attribution

The [main entry file](../../lean/ThreeBody/SitnikovSize/RareFlightTheorem.lean) collects the local and global laws as `RareFlight.laws`, `RareFlight.kepler_rare` and `RareFlight.tilted_rare` in the namespace `ThreeBody.SitnikovSize`. The [frequency comparison](../../lean/ThreeBody/SitnikovSize/RareFlightPhysical.lean) identifies the section condition with the liminf formed from actual real zero times. The explicit estimates (7) are `RareFlight.free_bounds` and `RareFlight.end_bounds` in [the spectrum file](../../lean/ThreeBody/SitnikovSize/RareFlightSpectrum.lean).

The formal time estimates use $G$ for the little-$o$ and big-$O$ predicates and use the actual $L$ in the frequency and the explicit inequalities (6). Their equivalence for order estimates follows from $G/L\to1$. The formal little-$o$ statement in (5) uses the intersection of the two conditions with $f$ and $G$ separately. For eventually positive functions this equals the condition with their minimum. The sector definitions use strict cutoffs, and the formal preferred class accepts a coefficient for each state and each pair of cutoffs. The comparisons with the literature and the interval holding-time calculation in §2 are arguments in prose.

The [verification instructions](README.md#verification-and-attribution) specify the pinned Lean and mathlib versions. The main declarations use only `propext`, `Classical.choice` and `Quot.sound`.

[zh3nggg](https://github.com/zh3nggg) set the research direction and standards. GPT (OpenAI, via Codex) developed the present proofs, wrote the new Lean modules and text, and carried out literature searches and verification checks. The proofs use [earlier TROIKA work](https://github.com/zh3nggg/troika-three-body/tree/99378879da15a415eade2b28ef39a3bc2be80600/lean/ThreeBody) developed with assistance from Claude (Anthropic), including the gate and two-sided realization theorems. The [repository's attribution record](../../atlas/README.md) distinguishes those contributions. This work has had no external human peer review.
