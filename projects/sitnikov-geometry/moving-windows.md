# Moving occupation windows in the elliptic Sitnikov problem

**[zh3nggg](https://github.com/zh3nggg) · Research draft · AI-assisted, no external peer review**

[Verification and attribution](README.md#verification-and-attribution) · [Lean statement](../../lean/ThreeBody/SitnikovSize/SegmentCriterion.lean) · [Sharp threshold](../../lean/ThreeBody/SitnikovSize/SegmentBand.lean) · [Failure of bounded-size tests](../../lean/ThreeBody/SitnikovSize/SegmentFinite.lean)

## Abstract

Can one oscillatory orbit spend half of every sufficiently long observation high above the plane and half far below it, at small speed? A long single flight rules this out when the observer can start anywhere. Suppose instead that the minimum length of an observation increases with its distance from the origin of time. **Any rate of divergence suffices.** For every elliptic eccentricity $0<e<1$ we prescribe the increments of an arbitrary nondecreasing $1$-Lipschitz function on such moving intervals. A common family of marked launches contains compact sets of doubly oscillatory realizations of Hausdorff dimension greater than $6/5$ in every relative open patch. A correction at the last flight of each block bounds the accumulated dating error while preserving the decoding estimate. For possibly inconsistent requests, we give the optimal asymptotic error in terms of finite directed cycles.

## 1. Observations

At absolute observation date $d$, write $z(t),v(t)$ for the solution at elapsed time $t\in\mathbb R$ of

$$
\dot z=v,\qquad \dot v=-\frac{z}{(z^2+c(d+t))^{3/2}},\qquad
c(u)=\left(\frac{1-e\cos E(u)}{2}\right)^2,\quad E(u)-e\sin E(u)=u.
$$

Put $x=(z(0),v(0))$. For $I=(a,b]$ write $\ell=b-a>0$ and $r(I)=\max(|a|,|b|)$. For fixed cutoffs $H,V>0$ and $\sigma=\pm1$ set

$$
P_\sigma(I)=\frac{1}{\ell}\operatorname{Leb}
\{t\in I\mid \sigma z(t)>H,\ |v(t)|<V\}.
$$

The suppressed arguments are $d,x,H,V$. Both endpoints may be negative, or the interval may cross zero. The observation counts only time in $I$.

Call a family $\mathcal I$ of intervals **proper** if, for every $L<\infty$, the intervals of length below $L$ lie in a bounded part of the time axis. Every sequence of intervals with lengths tending to infinity is proper. An uncountable example consists of all the intervals satisfying

$$
\ell\ge m(r(I)),\qquad m(t)\longrightarrow\infty\quad(t\to\infty). \tag{1}
$$

Throughout, $o(1)$ on a family means that given $\varepsilon>0$ the absolute error is at most $\varepsilon$ for **every** interval of sufficiently large length in that family. There is no restriction on the ratio $r(I)/\ell$ or the overlap between observations.

### The sets of initial conditions

A marked launch $p=(u,w)$ is an upward crossing of $z=0$ at absolute date $u$ with speed $w>0$. Write $\Psi_d p$ for its physical state at date $d$. A doubly oscillatory orbit has arbitrarily late zeros and unbounded excursions in each direction of time.

For each $0<e<1$ we obtain $s\in(3/5,1)$ and nested nonempty compact sets $Y_L\subset[-\pi/2,\pi/2]\times(0,\infty)$, $L\ge0$, chosen before any requests. The first return in either time direction, when present, takes at least $L$ for launches in $Y_L$. The intersection consists of the launches in $Y_0$ escaping parabolically both ways without another zero. Each $\Psi_d$ is injective on $Y_0$.

A **local realization** is a sequence of compact sets $C_j\subset Y_0$ of doubly oscillatory launches with

$$
\dim_H C_j\ge2s,\qquad \dim_H\Psi_d(C_j)\ge2s\quad(d\in\mathbb R).
$$

Every nonempty relatively open subset of every $Y_L$ contains an entire $C_j$. The same holds for the images at every date $d$. We allow the sequence to depend on the observation family and targets. Every error estimate is uniform over the launches $p\in C_j$ for each fixed $j,d,H,V$, with $x=\Psi_d p$. We make no claim of uniform convergence on their union.

## 2. Results

**Theorem 1 (moving intervals).** Let $\mathcal I$ be proper and let $F\colon\mathbb R\to\mathbb R$ satisfy

$$
F(0)=0,\qquad 0\le F(b)-F(a)\le b-a\quad(a\le b). \tag{2}
$$

There is a local realization on which

$$
 P_+(I)=\frac{F(b)-F(a)}{\ell}+o(1),\qquad
 P_-(I)=1-\frac{F(b)-F(a)}{\ell}+o(1)
 \quad(I\in\mathcal I). \tag{3}
$$

For example, any measurable set $E\subset\mathbb R$ gives the target $\operatorname{Leb}(E\cap I)/\ell$ by integrating its indicator from $0$ to $t$, with the usual sign for $t<0$. The two time tails can be chosen independently. The same choice of $F$ fixes the target across time zero. With both sector estimates, the fraction of time outside the two sectors tends to zero.

**Corollary 2 (threshold for balance).** For a nondecreasing function $m$ on nonnegative radii, test the intervals satisfying the inequality in (1). A local realization of the target $(1/2,1/2)$ on all tested intervals exists with vanishing error if and only if $m(t)\to\infty$. When $m$ is bounded above, even a single forward oscillatory orbit has an error of at least $1/2$ on arbitrarily long tested intervals at each fixed $d,H,V$.

Indeed, use $F(t)=t/2$ in Theorem 1 for sufficiency. A forward oscillatory motion has unbounded durations between successive zeros. During any one of these flights one of the sectors is absent. If $m$ is bounded above, arbitrarily long subintervals of this kind qualify. The error on the absent side is $1/2$, and the errors of both fractions are always at most $1/2$.

### Arbitrary requests

Let $D$ consist of pairs $(I,c)$ with $I$ as above and $c\in[0,1]$. Multiple targets on one interval are allowed. The error is

$$
\max\{|P_+(I)-c|,\ |P_-(I)-(1-c)|\}.
$$

At cutoff $L$, use the real time axis as a directed graph. Retain requests of length at least $L$ and assign each edge a cost and a weight.

| Edge | Cost | Weight |
|---|---:|---:|
| $u\to v$ for any real $u,v$ | $\max(0,v-u)$ | $0$ |
| $a\to b$ for a retained request | $c\ell$ | $\ell$ |
| $b\to a$ for the same request | $-c\ell$ | $\ell$ |

Write $C(\gamma),W(\gamma)$ for the sums along a finite closed walk $\gamma$. Define

$$
 q_L=\sup\left(\{0\}\cup
    \left\{-C(\gamma)/W(\gamma)\mid W(\gamma)>0\right\}\right),
 \qquad q_*=\inf_{L>0}q_L. \tag{4}
$$

The infimum is the decreasing limit as $L\to\infty$.

**Theorem 3 (optimal error).** If the intervals of $D$ form a proper family, the optimal nonnegative asymptotic error is $q_*\in[0,1/2]$. There is a local realization with errors at most $q_*+o(1)$ over all the requests. For any $q\ge0$, a bound $q+o(1)$ on a single orbit at one fixed date and one fixed pair of cutoffs implies $q\ge q_*$. This lower bound does not require properness.

No fixed number of requests suffices for testing compatibility. For every integer $m\ge1$ there is a proper family in which each collection of at most $m$ requests fits some $F$ satisfying (2) exactly. The best asymptotic physical error on the entire family is $1/(2m)$. We give the example in §5.

## 3. Proof of Theorem 1

### 3.1. Retaining absolute crossing dates

We recall the inputs in [Physical-time profiles, §§2–4](profiles.md) and [Local families](local-families.md). Let $P$ denote the next crossing map with the velocity sign reversed, so its values are again upward launches. Write $\tau$ for flight duration, $\mathcal R(u,w)=(-u,w)$ and $\rho(p,q)=\min(1,\|p-q\|_\infty)$. For the reversed launch the height is the negative of the original height read backwards. Reflection preserves the absolute speed.

Choose the fixed spacing $R$ to be a sufficiently large integer multiple of $2\pi$. Let $W$ be the gate width, here $\pi$, and take $R\ge2W+2$. A nonnegative integer $i$ denotes a duration in $[R(i+1)-W,R(i+1)+W]$. For any two words $v^+,v^-\in\mathbb N^\mathbb N$ there is a launch $p$ realizing them through $p$ and $\mathcal R p$. We need the stronger form of this assertion. With $A_n$ denoting elapsed time to the $n$-th crossing from the corresponding launch,

$$
 \left| A_n - R\sum_{i<n}(v_i+1)\right|\le W\qquad(n\ge0). \tag{5}
$$

The [two-sided theorem](../../lean/ThreeBody/SitnikovTwoSided.lean) places each crossing in a specified translate of the same phase interval. Subtracting the initial date gives (5) for each side. In particular the error in (5) does not grow with $n$.

Use the closure of these realizations as the compact set in the [local prefix construction](local-families.md). The launches lie in a fixed compact box since their first flights are long and returning. If a limit launch reads an infinite word by the duration conditions alone, it still satisfies (5). Indeed every finite list of its return times varies continuously at that launch. The duration intervals are separated, so the approximants eventually have the same finite prefix. This argument also applies after reflection.

The prefix construction gives a compact $Y_0$ in this closure. Each nonempty relative open patch contains a compact piece supporting every continuation of some finite paired prefix. There is a countable list of such pieces, one inside each nonempty basic patch. Lengthen each prefix to an even length by fixing extra digits. We use both signs independently after these prefixes.

For $L\ge0$ take $Y_L$ to be the closure within $Y_0$ of launches whose next flight in either direction, if present, lasts strictly longer than $L$. The [delayed-family result](../../lean/ThreeBody/SitnikovSize/DelayTheorem.lean) gives the assertions about these sets in §1. The strict condition is open. Every nonempty relatively open patch of $Y_L$ therefore contains a nonempty relative open patch of $Y_0$, so the same countable list suffices for all $L$.

### 3.2. A grid slow enough for the observations

For two launches realizing digits $i,j$, the earlier estimates give

$$
 \rho(Pp,Pq)\le\max(a_i,a_j)\rho(p,q),\qquad
 a_i=A(i+1)^{5/3},\quad A\ge1.
$$

Different digits imply $\rho(p,q)=1$ or $\rho(Pp,Pq)=1$. As in [profiles, (10)–(12)](profiles.md), choose $t\in(3/5,1)$, $N$ and $h$ so that with $p_i=a_i^t$,

$$
 \sum_{i<N}\frac1{2p_i}\ge1,\qquad
 p_{2m^2+1}\le 2^{h+4m}\quad(m\ge1).
$$

The finite sum is available by divergence at $t=3/5$ and continuity. The second bound follows by increasing $h$.

For an integer level $m\ge M=h+10N+7$ put

$$
 B_m=(10N+6)m,\qquad S_m=m^2+B_m\le2m^2.
$$

Define a grid $T_0=0$ and $T_{k+1}=T_k+RS_{m_k}$. We can choose $m_k\to\infty$ so slowly that

$$
 \sup_{k: \ T_k\le r(I)} (T_{k+1}-T_k)=o(\ell)\qquad(I\in\mathcal I). \tag{6}
$$

For each $n\ge0$, choose $U_n$ so that $r(I)\ge U_n$ implies $\ell\ge(M+n+1)^3$. Let $m_k=M+j$, with $j$ the least nonnegative integer satisfying $Rk<\max(U_j,Rj)$. This integer exists and tends to infinity. If $j>0$ and $T_k\le r(I)$, minimality gives $U_{j-1}\le Rk\le r(I)$, hence $\ell\ge m_k^3$. Thus the quotient in (6) is at most $2R/m_k$ for large levels. Bounded levels contribute a bounded numerator.

### 3.3. Coding a block and correcting the time

Consider first the forward side with target $F$. For block $k$, abbreviate $m=m_k$ and set

$$
 r_k=\min\left(m^2,\left\lfloor
       \frac{F(T_{k+1})-F(T_k)}R\right\rfloor\right).
$$

Use $2(h+4m)$ ordinary digits from $0,\ldots,N-1$. Follow them by the two **nominal** digits

$$
 r_k+\beta_1,\qquad m^2-r_k+B_m+\beta_2,\qquad \beta_1,\beta_2\in\{0,1\}. \tag{7}
$$

The two long-flight positions are respectively positive and negative in physical space. As one of their assigned lengths may be zero, only one flight need be long. Count time in units of $R$, assigning $i+1$ to digit $i$. Ignore the fixed prefix for this count.

Suppose that the accumulated excess over the planned grid at the start of the block is $e_k\in\{0,1\}$, initially zero. If $Q$ is the total number of units used by the ordinary digits, the nominal excess at the end of the block would be

$$
 b=e_k+Q+2+\beta_1+\beta_2.
$$

Subtract $2\lfloor b/2\rfloor$ from the **last digit only**. Since $Q\le2(h+4m)N$ and $b\le B_m$, the corrected last digit is at least $m^2-r_k$. The new excess is $e_{k+1}=b\bmod2$. In particular the nominal choice $\beta_2$ remains readable from the parity of that digit even when the ordinary digits were different. No digit has increased.

Combining this arithmetic with (5), the physical crossing at the beginning of each block differs from $T_k$ by a bounded amount. The bound includes the length of the fixed prefix in the prescribed units, one extra unit $R$ and the phase tolerance $W$. It is independent of the block and the choices within the code.

### 3.4. Dimension and compactness

We give the decoding details because a time correction that identifies different nominal digits would invalidate the dimension argument. Starting with a parameter in $[0,1)$, an ordinary step uses consecutive intervals of lengths $1/(2p_i)$ clipped to $[0,1)$. Subtract the chosen left endpoint and multiply by $2p_i$. A binary step uses half intervals with rescaling by two. Starting each block with weight one, double the weight at each ordinary step, then divide twice by $2^{h+4m}$. The final weight is one.

Let $b_n$ be the weight before step $n$ and $G_n$ the current distance between two parameters. Each nominal digit $i$ has $p_i\le p_N b_n$. If the nominal digits agree, then

$$
 G_{n+1}\ge2G_n,\qquad p_i b_{n+1}G_n\le b_nG_{n+1}.
$$

On ordinary steps the last inequality is equality. For (7) it follows from the second bound in §3.2. The corrected digit is at most the nominal one. Moreover different nominal digits at any fixed index still imply different corrected digits, by parity at the only step where this needs checking.

For any realizations, let $\delta_n$ be the $t$-th power of their truncated launch distance at step $n$. If $p_N b_n\delta_n<G_n$, the return estimate gives both $\delta_n<1$ and $\delta_{n+1}<1$. Separation forces agreement of the nominal digits, after which the two inequalities above propagate the strict inequality to the next step. Indefinite doubling is impossible. This proves the inverse $t$-Hölder estimate of [profiles, Lemma 6](profiles.md) for the corrected words as well. A fixed prefix changes its constant by a finite factor.

Use independent parameters for the two directions. Reading them from the realized launches gives a $t$-Hölder map onto $[0,1)^2$, hence a lower bound $2t$ on the dimension of each piece of realizations. No unique realization of a word is required.

To obtain compact pieces we keep, inside the chosen compact patch, all launches satisfying the following closed requirements on both tails.

* The return time at each prescribed index is bounded above by a finite bound for that index, obtained from the finite nominal alphabet or the fixed prefix.
* The block crossings obey the bounded timing errors in §3.3.
* At the two marked positions in block $k$, the durations are at least $Rr_k-W$ and $R(m^2-r_k)-W$.

The first condition requires actual returns. The bounds allow passage to limits by induction over each finite prefix, using continuity of return times at returning launches. All coded points survive. The maximum of the two lower bounds tends to infinity. Every retained launch is therefore doubly oscillatory. The [section-to-plane dimension inequality](../../lean/ThreeBody/SitnikovSize/Section.lean) preserves the lower bound at every date. We can decrease $t$ to a common $s>3/5$ to include the earlier delayed-family estimates.

### 3.5. Physical occupation

Each of the two marked flights contributes all but at most a fixed time $2D(H,V)$ to its own sector by [profiles, Lemma 4](profiles.md). The target increment and its complement exceed their corresponding nominal allocations $Rr_k$ and $R(m^2-r_k)$ by at most $R(B_m+1)$. Changing a block boundary by a bounded time changes the count by a bounded amount. Shifting the origin to any fixed observation date does the same, uniformly on the compact patch.

Thus the counts on $(T_k,T_{k+1}]$ have lower bounds given by the two target increments minus $R(B_m+1)+O(1)$. Disjointness gives the matching upper bounds. The relative loss tends to zero since $B_m=O(m)$ and $S_m\ge m^2$.

For the reversed launch use the positive-sector target $t+F(-t)$ on $t\ge0$. This is the complement of the original past count $-F(-t)$, as required by the reversal of height. Use the same grid on the two sides. In each half of a requested interval, sum the complete block estimates. The finitely many early blocks cost a bounded amount. There are at most two partial blocks per half, each of length $o(\ell)$ by (6). Adding the two estimates proves (3).

## 4. Proof of Theorem 3

### 4.1. Difference constraints at one cutoff

For fixed $L$ and $q\ge0$, condition (2) together with

$$
 |F(b)-F(a)-c\ell|\le q\ell\quad(\ell\ge L,\ (I,c)\in D) \tag{8}
$$

is equivalent to $F(v)-F(u)\le C_e+qW_e$ on every edge $e:u\to v$ of §2, with $F(0)=0$. Adding inequalities around a closed walk proves $q\ge q_L$. Walks of weight zero have nonnegative cost. The function $F(t)=t/2$ gives $q_L\le1/2$.

Conversely, if $q\ge q_L$, let $F(v)$ be the infimum of the modified costs of finite walks from $0$ to $v$. The unrestricted edges provide a finite upper bound and, by adding the edge back to zero, a finite lower bound. The empty walk and nonnegativity on closed walks give $F(0)=0$. Appending an edge and taking the infimum proves the required inequalities. This argument works on the whole real axis without a countability assumption.

For any actual motion and fixed cutoffs the signed cumulative count
$F(t)=\int_0^t\mathbf 1_{\{z(u)>H,\ |v(u)|<V\}}\,du$ satisfies (2). An asymptotic error at most $q$ yields (8) with $q+\varepsilon$ for a sufficiently large cutoff. Hence $q_*\le q$.

### 4.2. One count at the limiting value

It remains to attain the infimum over cutoffs by one function. This matters when two nearby endpoints can both be very far from the origin. A cumulative error small compared with the larger endpoint need not be small compared with the interval length.

For $i\ge0$ choose $F_i$ satisfying (2) and (8) at some cutoff $L_i$, with tolerance $q_*+1/((i+1)(i+2))$. Put

$$
 M_j=\frac1{j+1}\sum_{i=0}^j F_i,\qquad
 \Delta_I F=F(b)-F(a).
$$

On intervals with $\ell\ge\max_{i\le j}L_i$, telescoping the tolerances gives
$|\Delta_I M_j-c\ell|\le(q_*+1/(j+2))\ell$ for every corresponding request. On **every** interval, requested or otherwise,

$$
 |\Delta_I M_j-\Delta_I M_{j-1}|\le\frac{\ell}{j+1}\qquad(j\ge1), \tag{9}
$$

since the new mean differs from the previous one by $(F_j-M_{j-1})/(j+1)$.

Take radii $u_0=0$ and $u_{j+1}\ge(j+2)u_j+1$. Increase each $u_j$, $j\ge1$, so that any request reaching radius $u_j$ has length at least $\max_{i\le j}L_i$. This uses properness. On the two intervals $u_j\le |t|\le u_{j+1}$ use $M_j$ up to additive constants, one on each side, chosen for continuity at the joins. The resulting $F$ satisfies (2).

For $u_j\le r(I)<u_{j+1}$ and $j\ge1$, compare $\Delta_I F$ with $\Delta_I M_j$. The part in the preceding pair of intervals costs at most $\ell/(j+1)$ by (9). The central part in $[-u_{j-1},u_{j-1}]$ costs at most its length, by (2). When this part is present,
$\ell\ge u_j-u_{j-1}\ge j u_{j-1}$, so its contribution is at most $2\ell/j$. Therefore

$$
 |\Delta_I F-c\ell|\le
 \left(q_*+\frac1{j+2}+\frac1{j+1}+\frac2j\right)\ell.
$$

As $\ell\to\infty$ we have $r(I)\ge\ell/2\to\infty$ and hence $j\to\infty$. Applying Theorem 1 to this one $F$ proves simultaneous attainment for both sectors.

## 5. An obstruction of every finite size

Fix $m\ge1$. At each scale $R=3^n$ take the whole interval $(mR,2mR]$ with target $1/m$ and its $m$ consecutive tiles of length $R$ with target zero. The scales are disjoint and the family is proper. Add the upper estimates for the $m$ tiles and the lower estimate for their union. This forces $qmR\ge R-qmR$, or $q\ge1/(2m)$. Equivalently, traverse the $m$ tile edges forward and the whole edge backwards in (4). The constant slope $1/(2m)$ meets all the constraints at this tolerance. Theorem 3 gives the same optimum in physical space.

For any collection of at most $m$ requests, one of the $m+1$ types is absent. If the whole type is absent, use slope zero. If tile number $i$ is absent, integrate the indicator of the union of the $i$-th tiles over the scales. Each whole interval then receives exactly $R$ and every other tile receives zero. This also satisfies the entire infinite family obtained by deleting that type. Thus the failure of bounded-size tests already occurs in the elementary approximation problem.

## 6. Scope and earlier work

[Alekseev, Theorem 8](https://www.mathnet.ru/php/getFT.phtml?jrnid=sm&paperid=3540&what=fullteng#page=29) controlled phases and spacings of consecutive zeros along admissible paths. [Theorem 9](https://www.mathnet.ru/php/getFT.phtml?jrnid=sm&paperid=3540&what=fullteng#page=38) treats small positive Sitnikov eccentricity. Even the bounded accumulated dating error is implicit in this earlier construction. Use a single phase label in [Definition 4](https://www.mathnet.ru/php/getFT.phtml?jrnid=sm&paperid=3540&what=fullteng#page=10). For $0<\delta<\pi$ write each zero as $\tau+2\pi k_n+\eta_n$ with $|\eta_n|<\delta/2$. By (171) the difference between $k_{n+1}-k_n$ and the specified integer has absolute value below $\delta/\pi$, hence vanishes. The errors telescope.

For a single orbit, this timing property and the flight estimate from §3.5 already give a short construction. On the slow grid take just two digits per block, $r_k$ and $S_m-2-r_k$, in units with $R$ sufficiently large. Their durations in the code sum to $S_m$ units and their allocations miss each target by $O(B_m+1)$. This deduction applies to the small-eccentricity coding just discussed and, via the two-sided theorem used here, to all $0<e<1$. The ordinary steps and parity correction serve the quantitative dimension conclusion.

For the unrestricted set of doubly oscillatory motions, [Gorodetski and Kaloshin, Theorem 2](https://arxiv.org/pdf/2610.25750#page=7) give full dimension in extended phase space at generic parameters in an open set accumulating at zero. Our bound concerns a prescribed occupation law for each $0<e<1$. We do not assert full dimension or optimality of the dimension exponent.

The [cumulative history theorem](../../lean/ThreeBody/SitnikovSize/HistoryClassification.lean) gives (3) directly by subtraction when $r(I)=O(\ell)$. For $t>0$ the two cumulative amounts are $F(t)$ and $-F(-t)$, so the requested fractions are $F(t)/t$ and $-F(-t)/t$. Errors on bounded time intervals stay bounded. The global two-sided assertions of [square-root tracking, Theorem 1(c)](tracking.md) and [two-rate tracking, Theorem 1(3)](tracking-scales.md) likewise give the moving estimate by subtraction when respectively $\sqrt{r(I)}=o(\ell)$ or $\sqrt{r(I)\log r(I)}=o(\ell)$. Those estimates alone do not reach all of (1). Here we keep the absolute dates in (5), correct the accumulated excess without losing the binary information and estimate the error on each complete block separately. The construction permits a new choice of compact sets when the minimum length function changes. For a fixed forward oscillatory orbit one can find single-sign intervals $I_n$ with $\ell_n\ge n$ and strictly increasing $r(I_n)\to\infty$. Taking $m(t)=n$ for $r(I_{n-1})<t\le r(I_n)$, with $m=1$ up to $r(I_1)$, defeats balance for this orbit even though $m$ diverges.

The classical problem of almost-everywhere convergence for moving averages in a probability-preserving system is studied by [Bellow, Jones and Rosenblatt](https://www.cambridge.org/core/journals/ergodic-theory-and-dynamical-systems/article/convergence-for-moving-averages/595F60100CC4C1B3A8497F26650B222F). Our quantifiers select exceptional sets of physical trajectories for given targets. The finite-graph principle behind §4.1 is classical. See [Dechter, Meiri and Pearl, Theorem 3.1](https://ics.uci.edu/~csp/r10.pdf#page=9) on difference constraints and [Megiddo, §3](https://quintenrosseel.github.io/CG/assets/files/megiddo_earlier.pdf#page=4) on cycle ratios. The arbitrary-set version of the potential criterion is classical as well. Write $c(v,u)$ for the infimum of modified costs on edges $u\to v$. This is finite and $c(u,u)=0$. Nonnegative closed walks say precisely that the diagonal is $c$-cyclically monotone. The difference inequalities give its potential. For the finite-valued theorem of Rochet and Rüschendorf see [Bartz, Bauschke and Gao, Remark 1.10](https://arxiv.org/pdf/2510.05550#page=3). The passage through the limiting tolerance in §4.2 and the realization by actual orbits in §3 are separate steps.

## 7. Formal statements

The namespace is `ThreeBody.SitnikovSize.Twin.Segment`. The proofs also apply to symmetric systems with gates as in [profiles, §2](profiles.md).

| Result | Lean declarations |
|---|---|
| Moving observations on local compact pieces | [`movable_gates`, `kepler_movable`](../../lean/ThreeBody/SitnikovSize/SegmentAbundant.lean) |
| The optimal physical error and the single-orbit lower bound | [`kepler_segments`, `orbit_bound`](../../lean/ThreeBody/SitnikovSize/SegmentCriterion.lean) |
| Balanced threshold and the obstruction on an oscillatory orbit | [`sharp.half_iff`, `half_necessary`](../../lean/ThreeBody/SitnikovSize/SegmentBand.lean) |
| Closed walks and limiting attainment | [`score_iff`](../../lean/ThreeBody/SitnikovSize/SegmentCycles.lean), [`proper.optimal`](../../lean/ThreeBody/SitnikovSize/SegmentOptimum.lean) |
| Arbitrarily high order of the obstruction | [`Tiles.finite_test`, `Tiles.finite_failure`](../../lean/ThreeBody/SitnikovSize/SegmentFinite.lean) |
| Absolute timing and digit correction | [`pinned_carrier`](../../lean/ThreeBody/SitnikovSize/SegmentSupport.lean), [`Grid.adjusted_marks`, `Grid.adjusts_injectively`](../../lean/ThreeBody/SitnikovSize/SegmentAdjust.lean) |
| Dimension and elapsed time | [`dimension_piece`](../../lean/ThreeBody/SitnikovSize/SegmentPatch.lean), [`Grid.faithful_piece`](../../lean/ThreeBody/SitnikovSize/SegmentObserved.lean) |
