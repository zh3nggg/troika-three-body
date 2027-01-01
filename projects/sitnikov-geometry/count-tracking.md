# Optimal discrepancies for counting crossings of the Sitnikov plane

**[zh3nggg](https://github.com/zh3nggg) · Research draft · AI-assisted, no external peer review**

[Verification and attribution](README.md#verification-and-attribution) · [Main theorems](../../lean/ThreeBody/SitnikovSize/CountTrackTheorem.lean) · [Synchronized intervals](../../lean/ThreeBody/SitnikovSize/CountTrackFrontier.lean) · [Two time directions](../../lean/ThreeBody/SitnikovSize/CountTrackJoint.lean)

## Abstract

In the elliptic Sitnikov problem with $0<e<1$, consider oscillatory solutions and let $N(T)$ count all crossings of the plane of the primaries in the elapsed physical time interval $(0,T]$ after a fixed observation date. For any increasing bi-Lipschitz function $F$, the minimum of $\limsup_{T\to\infty}|N(T)-F(\log\log T)|$ over these solutions is $1/2$. Requiring a positive lower occupation of one end raises the optimum to $1$, even if the occupation condition holds for just one pair of cutoffs. The larger value is attained with only $O(\log\log T)$ time outside the preferred end. We give local Hausdorff dimension bounds, results at fixed launch dates and independent prescriptions in both directions of time. For a linear target of slope $\lambda$, the respective local dimension excesses above one have orders $\exp(-1/\lambda)$ and $\exp(-2/\lambda)$ as $\lambda\downarrow0$. Optimal counting also forces long intervals of residence in alternating ends. We determine their sharp range for a linear target.

## 1. Statements

### 1.1. Physical time

Fix a date $d$. From $x=(z(0),v(0))$ solve

$$
 \dot z=v,\qquad \dot v=-z\big(z^2+c(d+t)\big)^{-3/2},
 \qquad 0<m\le c\le M,
 \tag{1}
$$

where $c$ is Lipschitz. Write $O_d$ for the initial states with unbounded absolute height and arbitrarily late zeros in forward time. For $T>0$ put

$$
 N(T)=\#\{0<t\le T\mid z(t)=0\},\qquad L(T)=\log\log T\quad(T>1).
$$

The observation date contributes nothing, even at a crossing. Both crossing directions count. We use $L$ only at large times. All limits and eventual inequalities below concern real cutoffs. All logarithms are natural.

For $a=\pm1$ and $H,V>0$ define

$$
 E_a(H,V)=\{t\mid az(t)>H,\ |v(t)|<V\},
 \qquad A_a(T)=|(0,T]\cap E_a(H,V)|,
$$

where $|\cdot|$ on a time set denotes Lebesgue measure. Let $V_a$ be the class satisfying $\liminf A_a(T)/T>0$ for **some** $H,V>0$. Let $P_a$ be the class satisfying

$$
 T-A_a(T)=O(L(T))\quad\text{for every }H,V>0 .
 \tag{2}
$$

Thus $P_a\subset V_a$. The coefficient and starting time in (2) may depend on the solution, date and cutoffs. Past counts and occupations use $z(-t),v(-t)$ with the same positive elapsed time variable. In particular a past target at the positive end means positive physical height in the past.

A request is a function $F: \mathbb R\to\mathbb R$ with constants $0<q\le Q<\infty$ such that

$$
 q(t-s)\le F(t)-F(s)\le Q(t-s)\qquad(s\le t).
 \tag{3}
$$

The constants need not be best possible. Define

$$
 \Delta_F(x)=\limsup_{T\to\infty}|N(T)-F(L(T))|,
 \qquad b_j(F)=\frac35\exp(-j/q),\qquad j=1,2.
 \tag{4}
$$

There is no choice of an integer intercept in the definition. Any prescribed real constant may be included in $F$.

### 1.2. Optimal tracking

The obstructions and the residence theorem below hold under (1) alone. For the realizations and dimension estimates we additionally require evenness, $2\pi$-periodicity and [gates](../../lean/ThreeBody/SitnikovGates.lean). A pair of gate dates $\alpha<\beta$, with $\beta=-\alpha\bmod 2\pi$, admits a common positive launch speed at which the launch at $\alpha$ returns and that at $\beta$ does not.

These assumptions hold in the [elliptic Sitnikov problem](../../lean/ThreeBody/SitnikovOscillation.lean) for **every** $0<e<1$, with $c(t)=((1-e\cos E(t))/2)^2$ and $E(t)-e\sin E(t)=t$. They also hold for even periodic functions with $M\le7$ and $c(t)\le c(\pi-t)$ on $[0,\pi/2]$, strict somewhere there, by the [critical speed comparison](../../lean/ThreeBody/ShiftGates.lean).

Define the optimal classes

$$
 X_1(F)=\{x\in O_d\mid \Delta_F(x)=1/2\},\qquad
 X_{2,a}(F)=\{x\in O_d\cap P_a\mid \Delta_F(x)=1\}.
$$

Write $X_{1,a}=X_1$ when a redundant sign is convenient. Fix any open $U\subset\mathbb R^2$ meeting $\overline{O_d}$. Dimensions are Hausdorff dimensions.

**Theorem 1 (absolute count).** For every $x\in O_d$ one has $\Delta_F(x)\ge1/2$. If $x\in O_d\cap V_a$, then $\Delta_F(x)\ge1$. Under the realization assumptions, for both signs and both choices of $j$,

$$
 \dim_H(U\cap X_{j,a}(F))\ \ge\ 1+b_j(F).
 \tag{5}
$$

There is also a fixed launch result. At any date $d$ let $u_*(d)$ be the critical upward speed for return from the plane. For every $\eta>0$,

$$
 \dim_H\{v\in(u_*(d)-\eta,u_*(d))\mid v>0,\ (0,v)\in X_{j,+}(F)\}
 \ \ge\ b_j(F).
 \tag{6}
$$

One can independently specify two requests $F,G$ with their own constants in (3), two indices $i,j$ and two signs $a,b$. At every fixed date $d$, the states realizing $X_{i,a}(F)$ in the future and $X_{j,b}(G)$ in the past have dimension at least

$$
 b_i(F)+b_j(G).
 \tag{7}
$$

Both conditions use the very same physical initial state. Estimate (7) is global. It does not assert (7) in every open part of the one-sided oscillatory closure.

### 1.3. Forced intervals and a sharp boundary

**Theorem 2 (residence).** Suppose $x\in O_d$ and $\Delta_F(x)\le A<1$. There is a sign $\sigma$ such that, for every $\epsilon,s\ge0$ with

$$
 A+\epsilon+Qs<1,
 \tag{8}
$$

and each $H,V>0$, all sufficiently large $T$ satisfy the following implication for **every** integer $k\ge0$.

$$
 |F(L(T))-k|\le\epsilon
 \quad\Longrightarrow\quad
 [T^{\exp(-s)},\,T^{\exp(s)}]\subset E_{\sigma(-1)^k}(H,V).
 \tag{9}
$$

The sign is fixed before the choice of the parameters. The threshold may depend on the trajectory and the parameters. The intervals themselves depend only on $T$ and $s$.

For $F(r)=\lambda r+c_0$, $\lambda>0$, and $x\in X_1(F)$, fix the sign $\sigma$ given above. For any $\epsilon,s\ge0$, the property that **for each** $H,V>0$ there is $T_0$ such that (9) holds for all $T\ge T_0$ and all $k$ is equivalent to

$$
 \epsilon+\lambda s<1/2 .
 \tag{10}
$$

In particular the centers $T_k=\exp(\exp((k-c_0)/\lambda))$ are common to every solution in this class. For each fixed $0<s<1/(2\lambda)$ the time missed by the indicated end up to $T_k$ is at most $T_k^{\exp(-s)}$ eventually. Thus on either parity subsequence the occupied fraction tends to one in its assigned end. The sign assignments may be reversed from one trajectory to another.

### 1.4. Dimension at a linear request

**Theorem 3 (exact levels).** Let $F_\lambda(r)=\lambda r$. For $0<\lambda<1/192$,

$$
 \frac35 e^{-j/\lambda}
 \ \le\ \dim_H(U\cap X_{j,a}(F_\lambda))-1
 \ \le\ 384 e^{-j/\lambda}.
 \tag{11}
$$

Consequently $\lambda$ times the logarithm of this excess tends to $-j$ as $\lambda\downarrow0$. The same bounds and limit hold after replacing the discrepancy condition with the ordinary limit $N(T)/L(T)\to\lambda$. In the second case $j=2$ one may, for this frequency statement, also replace $P_a$ by any class between $P_a$ and $V_a$.

The lower bound in (11) applies for all $\lambda>0$. The upper bound compares with all oscillatory trajectories having a sufficiently small lower frequency. Its physical input is the [sparse-return bound](../../lean/ThreeBody/SitnikovSize/RareFlightSpectrum.lean).

## 2. Earlier results and the scope of the claims

There are direct antecedents for prescribing very large gaps. At sufficiently small positive eccentricities, Alekseev's [Theorem 9, p. 38](https://www.mathnet.ru/php/getFT.phtml?jrnid=sm&paperid=3540&what=fullteng#page=38) applies to the elliptic equation in the normalization $z_{\rm A}=2z$, with the same time. In his finite-integral case [Definition 4, pp. 9–10](https://www.mathnet.ru/php/getFT.phtml?jrnid=sm&paperid=3540&what=fullteng#page=10) and [Theorem 8, pp. 29–30, (171)](https://www.mathnet.ru/php/getFT.phtml?jrnid=sm&paperid=3540&what=fullteng#page=29) allow sufficiently large integer labels specifying the lengths between consecutive crossings up to bounded errors. The associated families of section arcs are described in [Theorem 6, pp. 25–26](https://www.mathnet.ru/php/getFT.phtml?jrnid=sm&paperid=3540&what=fullteng#page=25).

For the whole range of eccentricities considered here the earlier [two-sided gate theorem](../../lean/ThreeBody/SitnikovTwoSided.lean) already suffices for **existence** with the discrepancies in Theorem 1. For example, for the unrestricted request, schedule the $n$th late crossing near $\exp(\exp(F^{-1}(n-1/2)))$. Round the successive long gaps to admissible integer years. Consecutive target clocks are separated by at least $1/Q$, so the physical gaps grow rapidly and the rounding error, even summed over all previous flights, disappears on taking two logarithms. For a preferred end, place crossings $n,n+1$ near the single clock $F^{-1}(n)$, with a fixed admissible short flight between them. Choose the parity to keep that flight on the other side. The finitely many early labels can be chosen first, and the crossing count offset from the specified date can be fixed as in §7. This deduction also works with independent prescriptions in the two directions. It does not by itself quantify the Hausdorff dimension.

There is a useful comparison with countable interval systems. In the setting of [Liao and Rams, Lemma 2.3, p. 11](https://arxiv.org/pdf/1905.02547v3#page=11) let $\gamma>1$ be the branch decay exponent. Use the integer digits $a_n$ as holding times. Put $r_n=F^{-1}(n-1/2)$ and $D_n=\exp(\exp r_n)$. Requiring $D_n\le a_n\le 2D_n$ for every sufficiently large $n$ satisfies the lemma's hypotheses with center $3D_n/2$ and half-width $D_n/2$. Since $r_{n+1}-r_n\ge1/Q$, the time of step $n$ has clock $r_n+o(1)$. Counting completed steps therefore gives discrepancy $1/2$. With $S_n=\sum_{i=1}^n\exp r_i$, the lemma gives this digit-restricted family dimension

$$
 \liminf_n\frac{S_n}{\gamma S_n+(\gamma-1)\exp r_{n+1}}
 \ \ge\ \frac{1}{1+(\gamma-1)\exp(1/q)}.
$$

Indeed $S_n/\exp r_{n+1}\ge\sum_{j=1}^n\exp(-j/q)$, and equality holds in the displayed bound for a linear request with slope $q$. See also [Liao and Rams, Theorem 1.2(II), pp. 4–5](https://arxiv.org/pdf/1905.02547v3#page=5) for double-exponential Birkhoff sums and [Fang, Moreira, Wang and Zhang, Corollary 4.3, p. 24](https://arxiv.org/pdf/2506.16291v1#page=24) for fast digit growth. [Li, Theorem C, p. 4](https://arxiv.org/pdf/2611.06416v1#page=4) studies exact return-count asymptotics of power times logarithmic order for systems with stretched-exponential contraction. In celestial mechanics [Gorodetski and Kaloshin, Theorem 2, p. 7](https://arxiv.org/pdf/2610.25750v1#page=7) obtain full dimension for two-sided oscillations in extended phase space at generic eccentricities within an open set accumulating at zero.

The interval calculation is a deduction in a particular geometry. We do not assume an interval partition or unique realization of a digit sequence for (1). We give physical local and launch-line estimates, independent two-sided realizations and a universal relation between optimal counting and residence in an end. The calculation of an upper dimension in (11) also includes orbits outside any chosen coding region.

## 3. Zeros at an arbitrary observation date

Write $p=(b,u)$ for an upward launch from zero at date $b$ with $u>0$, and $\Psi_d p$ for its physical state at $d$. Let $\mathcal R$ be the normalized return map, using the next zero date and the absolute value of the crossing speed. Define $t_n$ by requiring $b+t_n$ to be the date of $\mathcal R^n p$, so $t_0=0$. The flight durations are $\tau_n=t_{n+1}-t_n$. The flight with index $n$ has sign $(-1)^n$ on the trajectory launched at $p$.

No zero of a nonzero solution is tangential, by uniqueness with the constant zero solution. Zeros are isolated and finite in every compact time interval. Every solution in $O_d$ has an upward launch. The [flow and crossing identities](../../lean/ThreeBody/SitnikovConstraintPlane.lean) and [sign change at a landing](../../lean/ThreeBody/SitnikovSize/SectionLand.lean) give

$$
 \Psi_d(\mathcal R^n p)=(-1)^n\Psi_d p
 \tag{12}
$$

even for observation dates before the launch. For $T\ge0$ in the indicated intervals there is a fixed $z_0\in\mathbb Z$ such that

$$
 b-d+t_n\le T<b-d+t_{n+1}
 \quad\Longrightarrow\quad
 N(T)=n+z_0 .
 \tag{13}
$$

For $b\ge d$, the correction is the number of zeros in $(0,b-d]$. For $b<d$ it is minus the number in $(b-d,0]$, all with the original time origin $d$. Both formulas follow by splitting half-open intervals. Under one normalized return $z_0$ increases by one since the zero set is unchanged by (12). The [literal count](../../lean/ThreeBody/SitnikovSize/RareFlightZeros.lean), [offset formula](../../lean/ThreeBody/SitnikovSize/CountTrackOffset.lean) and [change under return](../../lean/ThreeBody/SitnikovSize/CountTrackPin.lean) keep track of these endpoints.

We use two uniform physical estimates.

* There is $\tau_*>0$ with $\tau_n\ge\tau_*$ on every returning flight. The force has size at most $m^{-3/2}|z|$. On a returning positive flight starting with speed $u$, concavity bounds $z(t)$ by $ut$. Before time one its deceleration is therefore at most $um^{-3/2}$. The speed cannot be negative at a return earlier than $\min(1,m^{3/2})$. See [the spacing estimate](../../lean/ThreeBody/SitnikovSize/RareFlightSpacing.lean).
* For any $H,V>0$ there is $D=D(H,V)>0$ such that all but at most $D$ units at each end of a flight are in the corresponding sector $E_a(H,V)$. In detail the interval after the first $D$ and up to the final $D$ is included. This is the [interior flight estimate](../../lean/ThreeBody/SitnikovSize/NeighbourPassage.lean). It uses the uniform bounded time in a fixed slab on ascent and descent, and the comparison of the speed squared with $2/|z|$ at large height on a returning flight. Taking the slab high enough for both $H$ and $2/V^2$ gives the assertion.

For later use put $f(T)=F(L(T))$. For each $C\ge1$,

$$
 \sup_{T\le t\le CT}|f(t)-f(T)|
 \le Q\log\left(1+\frac{\log C}{\log T}\right)\ \longrightarrow\ 0 .
 \tag{14}
$$

In particular fixed additive shifts of large times cost $o(1)$ in the target. They can still change the **integer** correction in (13).

## 4. Lower obstructions and forced residence

### 4.1. The two obstructions

Since $f$ is continuous, strictly increasing and unbounded on a tail, it takes all sufficiently large half-integer values. The distance from any of them to an integer is at least $1/2$. This proves the [first obstruction](../../lean/ThreeBody/SitnikovSize/CountTrackBase.lean).

Suppose now that $A_+(T)\ge\eta T$ eventually for fixed $H,V>0$ and some $\eta>0$. Take successive late crossings $a<b$ bounding a negative flight, in elapsed time from $d$. No positive occupation is added. Therefore

$$
 \eta b\le A_+(b)=A_+(a)\le a.
$$

From $a-\tau_*/2$ to $b$ the count increases by two. By (14) the target changes by $o(1)$. The larger absolute error at those two times is at least $1-o(1)$. There are infinitely many such flights. Reversing the sign of position and velocity proves the same result for $V_-$. This proves the [second obstruction](../../lean/ThreeBody/SitnikovSize/CountTrackObstacle.lean) without hypotheses on the rate of departure from the other end.

### 4.2. Power windows

By (13), if $N(B)=N(A)=k$ with $B\ge A$ sufficiently late, the entire interval $[A,B]$ is contained in the closure of a single flight. Its interior after the two end losses satisfies

$$
 (A+D,B-D]\subset E_{\sigma(-1)^k}(H,V),\qquad \sigma=(-1)^{-z_0}.
 \tag{15}
$$

This is [the constant-count lemma](../../lean/ThreeBody/SitnikovSize/CountTrackQuiet.lean). Fix $\epsilon,s$ satisfying (8), and choose $r>s$ and $A'>A$ with $A'+\epsilon+Qr<1$. Since $L(T^{\exp(\pm r)})=L(T)\pm r$, both endpoint counts at $T^{\exp(-r)}$ and $T^{\exp r}$ are within distance strictly less than one of $k$ whenever $T$ is sufficiently large and $|f(T)-k|\le\epsilon$. Both counts must equal $k$. The gaps between the endpoints of this larger interval and the smaller one in (9) tend to infinity. Hence (15) proves (9). See [the proof for general requests](../../lean/ThreeBody/SitnikovSize/CountTrackLock.lean).

For the converse in (10), take $\epsilon+\lambda s\ge1/2$, let $\theta=\min(\epsilon,1/2)$ and $r=(1/2-\theta)/\lambda\le s$. For arbitrarily large integers $k$ choose $T$ with $f(T)=k+\theta$. Then $B=T^{\exp(2r)}$ satisfies $f(B)=k+1-\theta$. The two windows in (9) centered at $T$ and $B$ both contain

$$
 T^{\exp r}=B^{\exp(-r)} .
$$

At that instant the two prescribed signs are opposite, which is impossible for $H>0$. This includes the equality case and proves [the sharp frontier](../../lean/ThreeBody/SitnikovSize/CountTrackFrontier.lean). The time missed up to $T_k$ is at most the length before the left endpoint in (9). This proves the final assertion of Theorem 2.

## 5. Realization inputs

We give the quantitative inputs for the lower bound. They are consequences of the earlier gate and section results linked below.

Let $\Delta(p,q)=\min(1,\|p-q\|_\infty)$ on launch coordinates. Fix a sufficiently large integer $K_0$, put $R=2\pi K_0$ and $W=\beta-\alpha$, and take $R\ge2W+2$. A digit $i\in\mathbb N$, starting at zero, specifies a returning flight with

$$
 |\tau-R(i+1)|\le W .
 \tag{16}
$$

In particular $i+1\le\tau\le (R+W)(i+1)$. The [return modulus and separation argument](../../lean/ThreeBody/SitnikovSize/Decode.lean) give $B(i)=A_0(i+1)^{5/3}$ with $A_0\ge1$ such that two launches with digits $i,i'$ satisfy

$$
 \Delta(\mathcal R p,\mathcal R q)
 \le \max(B(i),B(i'))\Delta(p,q) .
 \tag{17}
$$

When $i\ne i'$ at least one of the distances before or after the step equals one. Otherwise the two date differences would be strictly less than one, whereas the flight durations differ by at least $R-2W\ge2$. The [window existence result](../../lean/ThreeBody/SitnikovSize/TrackingDimension.lean) allows $K_0$ to be increased before fixing the scheme.

We use two kinds of realization.

1. At a critical launch $p_0=(b_0,u_*(b_0))$, every neighbourhood of $p_0$ admits a common interval of launch dates $b_0+\delta[0,1)$, $\delta>0$. At each date and for each infinite word one can select a launch in the neighbourhood with one entry flight followed by exactly this word in the sense of (16). The entry lasts between a chosen sufficiently large lower bound and a common finite upper bound. In particular on this family
   $\Delta(\mathcal R p,\mathcal R q)\le C_{\rm ent}\|p-q\|_\infty$
   by the [entry construction](../../lean/ThreeBody/SitnikovSize/Patch.lean) and [landing modulus](../../lean/ThreeBody/SitnikovSize/Landing.lean).
2. For any two words one can choose $p=(b,u)$ with $b\in[\alpha,\beta]$ such that $p$ follows the first word and $\bar p=(-b,u)$ follows the second. This is [two-sided realization in duration windows](../../lean/ThreeBody/SitnikovSize/Both.lean). By evenness, if $z_p$ denotes the height measured from launch then $z_{\bar p}(t)=-z_p(-t)$.

These inputs concern every admissible sequence, with no uniqueness requirement. Unbounded digits force unbounded height by the bounded time in a fixed slab. Since the digit sequence gives infinitely many actual returns, the motion is oscillatory.

The map $p\mapsto\Psi_d p$ is locally bi-Lipschitz. Nearby launches have speeds bounded away from zero in a common short interval. Compare their solutions at the same absolute date, first using the finite-time flow bound from $d$, then bounding the difference between their crossing dates by the height difference divided by a speed lower bound. Bounded acceleration also controls the difference of launch speeds. The direct bound follows from the flow estimate and the change of starting time. A countable cover by these neighbourhoods gives

$$
 \dim_H\Psi_d(B)=\dim_H B
 \tag{18}
$$

for any set of launches $B$. The [chart theorem](../../lean/ThreeBody/SitnikovSize/Section.lean) does not require the global map to be injective.

## 6. The prescribed grid and the dimension estimate

### 6.1. Threshold times

Fix $j\in\{1,2\}$ and $0<s<b_j(F)$. We first work at an upward launch, called the reference launch, with a single initial returning flight and then a word of digits. In §7 we insert a finite prefix to make the physical counts agree with the desired indices. Choose a sufficiently large integer $K$ and put

$$
 F(r_i)=K-j/2+ji,\qquad
 m_i=\left\lceil\exp(\exp r_i)\right\rceil,\qquad i=0,1,\ldots .
 \tag{19}
$$

By (3) the inverse exists on the whole real line, $j/Q\le r_{i+1}-r_i\le j/q$ and $r_i\to\infty$. We can start with $r_0\ge1$. All sufficiently large $K$ work. This freedom will be needed for the exact indexing.

For $j=1$ the successive digit widths after the reference flight are $m_1,m_2,\ldots$. For $j=2$ they are

$$
 m_0,m_1,m_0,m_2,m_0,m_3,\ldots .
$$

At width $w$ the permitted digits are $w,w+1,\ldots,2w-1$. The first digit after the initial flight represents a negative flight. Thus in the paired case the negative flights have bounded duration, and the long flights are positive. See [the grid](../../lean/ThreeBody/SitnikovSize/CountTrackGrid.lean) and [digit plan](../../lean/ThreeBody/SitnikovSize/CountTrackPlan.lean).

After the long step at width $m_i$, $i\ge1$, the crossing index from the reference launch is $ji+1$. Include this crossing and all subsequent ones up to but excluding the end of the next long flight. For this group

$$
 ji+1\le n\le ji+j,\qquad
 e^{e^{r_i}}\le t_n\le C r_i e^{e^{r_i}} .
 \tag{20}
$$

Indeed the completed long flight alone gives the lower bound. All preceding widths are at most $m_i$, all digit flights through this group have duration at most $(2R+W)m_i$, and $n=O(r_i)$ by (3). The constant may absorb the initial duration. Therefore

$$
 F(L(t_n))=K-j/2+ji+o(1).
 \tag{21}
$$

The upper error before applying $F$ is at most $\log(1+e^{-r_i}\log(Cr_i))=o(1)$. See [the group bounds](../../lean/ThreeBody/SitnikovSize/CountTrackTime.lean) and [clock comparison](../../lean/ThreeBody/SitnikovSize/CountTrackPrecision.lean).

Let the count correction from (13) at the reference launch be $z_0$. Take

$$
 K=z_0+j .
 \tag{22}
$$

By (14) the estimates in (21) also hold at the crossing times measured from $d$. For $j=1$ the target there is $n+z_0-1/2+o(1)$. For $j=2$ the two crossings have counts $2i+1+z_0$ and $2i+2+z_0$ and target $2i+1+z_0+o(1)$. In both cases the discrepancies immediately before and at each jump have absolute value at most $j/2+o(1)$. Between jumps the count is constant and $f$ is increasing. This proves the upper estimate at **all** real cutoffs. The [translation argument](../../lean/ThreeBody/SitnikovSize/CountTrackUpper.lean) records the uncorrected intercept $j-K$ and adds the actual $z_0$.

For $j=2$, each positive flight loses at most $2D$ relative to its end, and each negative flight has a uniform bound once $K$ is fixed. These bounds apply also to the part of the current flight already completed. Consequently the deficit is at most a constant times one plus the count, up to a bounded initial segment. The upper estimate just proved and $F(L(T))=O(L(T))$ give (2). Equivalently, one can bound the deficit at the end of the current pair and use monotonicity of the deficit. See [the preferred-end estimate](../../lean/ThreeBody/SitnikovSize/CountTrackPreferred.lean). The obstructions in §4 give equality of the limsup in each case.

### 6.2. Controlling the size of the family

The choice of $s$ gives $(5s/3)\exp(j/q)<1$. Uniformly for $i\ge0$ and $a<2m_{i+1}$,

$$
 \log(B(a)^s)
 \le s\log A_0+\frac{5s}{3}\left(\log 4+e^{j/q}e^{r_i}\right)
 \le e^{r_i}\le\log m_i
 \tag{23}
$$

after increasing the initial threshold for $K$. This is the [width estimate](../../lean/ThreeBody/SitnikovSize/CountTrackScale.lean).

Use a parameter $\xi\in[0,1)$. At each step split the current parameter interval into $w$ equal subintervals for the allowed digits. Define $Q_n$ just before digit $n$ to be $m_i$ when $i$ long flights have been completed. If the next step is long, its width is $m_{i+1}$ and $Q_{n+1}=m_{i+1}$. On a short step $Q_{n+1}=Q_n$ and the width is $m_0$. Equation (23) for $i=0$ gives $B(a)^s\le m_0$ for short digits as well. In either case

$$
 B(a)^s\le Q_n,\qquad B(a)^s Q_{n+1}\le Q_n w_n .
 \tag{24}
$$

Take distinct parameters and their first differing digit $n$, which exists since all widths are at least two. Write $b_\ell$ for $B$ of the common digits up to $n-1$, and $b_n$ for the larger value at the differing digit. By separation and (17) the distance $\Delta_0$ at the start of the word satisfies $1\le\Delta_0\prod_{\ell\le n} b_\ell$. Multiplying (24), using its first inequality at the differing digit and its second at each previous one, gives

$$
 |\xi-\xi'|\le\prod_{\ell<n}w_\ell^{-1}\le Q_0\Delta_0^s.
 \tag{25}
$$

A fixed finite prefix before this word changes only the constant by (17), and the entry bound of §5 does the same. We obtain an inverse estimate $|\xi-\xi'|\le C\|p-p'\|_\infty^s$. Neither a forward regularity estimate for the parameter choice nor measurability of that choice is needed. The [abstract schedule](../../lean/ThreeBody/SitnikovSize/Schedule.lean) and [dimension estimate](../../lean/ThreeBody/SitnikovSize/Size.lean) implement this argument.

On one launch line a cover by sets of diameters $\rho_i$ pulls back to a cover of $[0,1)$ by intervals of lengths at most $C\rho_i^s$. This gives dimension at least $s$. In the local family the independent date parameter lies in $[0,1)$ with affine scale $\delta$. Each inverse image lies in a rectangle with side lengths at most $\rho_i/\delta$ and $C\rho_i^s$. Its outer area gives the lower bound $1+s$. Two independent word parameters with exponents $s,t$ give the lower bound $s+t$ by the same area argument.

## 7. Fixing the physical origin

The first-return construction in §5 has its own indexing. We explain why the same choice of (22) can be used on a sufficiently large family even though its launches need not occur at the observation date.

### 7.1. A fixed index on a local family

For $b>d$ and $(\Psi_d p)_1\ne0$, the number of zeros in $(d,b]$ in absolute dates is locally constant as a function of $p=(b,u)$. One way to see this is to reverse time from $p$. If the reversed launch $\bar p$ has no return through the elapsed time $b-d$, its height remains positive through a slightly longer interval. This persists for nearby launches. Indeed positivity for a common initial segment follows from positive initial speed and continuity of the flow, and the rest is compact. In this case the index is one. Otherwise there is a reversed return strictly before $b-d$. By transversality the predecessor depends continuously on $p$. Its index is one less, and the same argument applies to it. Equality at the observation date is excluded by the height hypothesis. The uniform spacing proves termination.

For clarity, the normalized predecessor is $\overline{\mathcal R\bar p}$. The [inverse identity and openness of the return map](../../lean/ThreeBody/SitnikovConstraintOpen.lean) allow a locally fixed index to pass to the next normalized crossing with one added, using (13). This applies also at launches with only finitely many future returns, as an assertion about nearby oscillatory launches. These statements are proved in [the local index lemmas](../../lean/ThreeBody/SitnikovSize/CountTrackPin.lean).

To find a suitable critical launch in $U$, first choose an oscillatory state there of nonzero height. This uses the earlier [local dimension theorem](../../lean/ThreeBody/SitnikovSize/Local.lean), which gives dimension above $8/5$ in $U$, whereas the zero section has dimension one. Represent the state by a future upward launch $p$ with a locally fixed index $z_0$. The dates of upward crossings tend to infinity. Shrink the launch neighbourhood so its image at $d$ lies in $U$ and the index property holds on its interior. By the [late parabolic escape strata](../../lean/ThreeBody/SitnikovBoundary/Boundary.lean), for every sufficiently large even $n$ there is a nearby launch $p'$ with $n$ returns whose normalized state $p_0=\mathcal R^n p'$ is critical. Openness on the domain of these returns gives a neighbourhood of $p_0$ with index $z_0+n$ for its oscillatory launches. Equation (12) keeps $\Psi_d p_0$ in $U$. This is the [indexed critical seed](../../lean/ThreeBody/SitnikovSize/CountTrackSeed.lean).

### 7.2. Prefixes and launch lines

Use the entry construction in this neighbourhood. Let $z$ be its fixed index. At a fixed launch date equal to the observation date, instead use the critical launch on that date and set $z=0$, since the initial crossing is omitted. Prescribe $n$ copies of the digit zero after the entry and before the word of §6. The reference launch is $\mathcal R^n p$ where $p$ is the actual launch chosen by the entry procedure. Thus the reference flight is the entry when $n=0$, and otherwise the last of the $n$ prescribed flights. Its index is $z+n$. Take $n$ even and sufficiently large for $K=z+n+j$ to be allowed. The positive orientation of the reference launch agrees with the physical one by (12). The [prefix estimate](../../lean/ThreeBody/SitnikovSize/CountTrackPad.lean) multiplies the constant in (25) by at most $B(0)^{ns}$ for these $n$ steps.

For (6) take the neighbourhood to require $v>u_*(d)-\eta$ and take the date parameter zero. Returning launches have speed strictly less than the critical speed at their date. For (5) use the whole date interval and transfer the dimension by (18). Letting $s\uparrow b_j(F)$ proves both lower bounds. The choice of prefix and the constants may depend on $s$. For the negative-end version of (5), apply the result for the positive end in $-U$ and use the isometry $x\mapsto-x$. See [the fixed-date estimates](../../lean/ThreeBody/SitnikovSize/CountTrackAbsolute.lean).

### 7.3. Independent past and future

Replace the observation date by $d'=d+2\pi m<\alpha$ with $m\in\mathbb Z$. The physical trajectories from the same state, expressed in elapsed time, coincide at these dates by periodicity and uniqueness. Choose $R$ sufficiently large that $R-W>\beta-d'$. Use the realization at $b\in[\alpha,\beta]$ in §5, beginning both words with a digit zero. The first reversed flight lasts at least $R-W>b-d'$. Therefore $(d',b]$ contains the unique crossing at $b$, and the forward index is one. In reversed time, measured at $-d'$, the launch at $-b$ lies in the past with no return through the observation date, so the index is zero. This argument fixes both indices independently of the two infinite words.

On each side choose the finite padding length of §7.2 independently. Either parity is available by taking the length sufficiently large. An odd padding length changes the sign, leaving the zero count unchanged. In the future use the parity selecting the prescribed physical sign. In reversed time select the opposite of the requested past sign since $z_{\bar p}(t)=-z_p(-t)$. The absolute value of velocity is preserved. The [directional identities](../../lean/ThreeBody/SitnikovSize/CountTrackDirected.lean) give the two claims for one and the same physical state.

Apply (25) to the two parameters with $s<b_i(F)$ and $t<b_j(G)$, both positive. The distance between two launches equals that between their reversed launches. The area argument and (18) therefore give $s+t$ at date $d'$, and the identical elapsed-time dynamics give the same estimate at $d$. Taking both exponents to their limits proves (7). The [independent realization theorem](../../lean/ThreeBody/SitnikovSize/CountTrackJoint.lean) uses no shift of the target as a function of elapsed time.

## 8. Dimension at a sharp linear discrepancy

For $F_\lambda(r)=\lambda r$, finite $\Delta_{F_\lambda}$ implies $N(T)/L(T)\to\lambda$. In general finite error gives

$$
 \frac{N(T)}{L(T)}-\frac{F(L(T))}{L(T)}\longrightarrow0.
$$

The [upper bounds for sparse physical counts](../../lean/ThreeBody/SitnikovSize/RareFlightUpper.lean) say that among all oscillatory states with $\liminf N(T)/L(T)\le\lambda$, dimension is at most $1+384\exp(-1/\lambda)$ for $0<\lambda<1/192$. Restricting to $V_+$ changes the bound to $1+384\exp(-2/\lambda)$. These estimates apply to the larger exact frequency classes in Theorem 3, with the negative version obtained by reflection. The lower bounds hold already in the smaller optimal tracking classes by (5). Subtracting one, taking logarithms and multiplying by $\lambda$ proves the limits. This proves Theorem 3, including the version with intermediate occupation classes. See [the frequency levels](../../lean/ThreeBody/SitnikovSize/CountTrackLinear.lean) and [the sharp levels](../../lean/ThreeBody/SitnikovSize/CountTrackTheorem.lean).

## Verification and attribution

The [entry module](../../lean/ThreeBody/SitnikovSize/CountTrackTheorem.lean) contains `CountTrack.laws`, `CountTrack.kepler_count` and `CountTrack.tilted_count` in the public namespace `ThreeBody.SitnikovSize`. The [error definitions](../../lean/ThreeBody/SitnikovSize/CountTrackBase.lean) express an upper bound by every strictly larger eventual bound and a lower bound by exceeding every strictly smaller number arbitrarily late. The formal preferred-end deficit uses $1+\log(2+\log(1+T))$, asymptotic to $L(T)$. The fixed plane and line theorems use exactly zero count correction. The related `on_plane` and `on_line` in [the auxiliary dimension module](../../lean/ThreeBody/SitnikovSize/CountTrackDimension.lean) allow a fixed integer correction and serve a different purpose.

The universal obstructions are `integer_obstruction` and `paired_obstruction`. The window results are `synchronized` and `linear_frontier`. The formal one-sided preferred-end and occupation obstructions use the positive sign, with the plane reflection argument for the other sign given above. The two-sided theorem treats both signs directly. The formal window property permits all real $H$. This is equivalent to requiring every positive $H$ since an inclusion at a larger height threshold implies the same inclusion at a smaller one. The linear sharp-level dimension theorem uses zero target intercept. The window theorem allows a real intercept. The conversion of window inclusion to the stated occupied fraction and the comparisons with earlier results in §2 are arguments in prose.

The [verification instructions](README.md#verification-and-attribution) specify the pinned Lean and mathlib versions. The main declarations use only `propext`, `Classical.choice` and `Quot.sound`.

[zh3nggg](https://github.com/zh3nggg) set the research direction and standards. GPT (OpenAI, via Codex) developed the present proofs, wrote the new Lean modules and text, and carried out literature searches and verification checks. The proofs use [earlier TROIKA work](https://github.com/zh3nggg/troika-three-body/tree/99378879da15a415eade2b28ef39a3bc2be80600/lean/ThreeBody) developed with assistance from Claude (Anthropic), including the gate and two-sided realization theorems. The [repository's attribution record](../../atlas/README.md) distinguishes those contributions. This work has had no external human peer review.
