# Physical time at the two ends of oscillatory Sitnikov orbits

**zh3nggg · 31 December 2026 · Grade L for Theorem 1 · AI-assisted, no external peer review**

[Verification and attribution](README.md#verification-and-attribution) · [Main Lean statements](../../lean/ThreeBody/SitnikovSize/NeighbourTheorem.lean) · [Return estimates](../../lean/ThreeBody/SitnikovSize/Landing.lean) · [Two-sided realization](../../lean/ThreeBody/SitnikovTwoSided.lean)

## Abstract

An oscillatory Sitnikov orbit returns to the plane infinitely often and makes unbounded excursions. How much time can it spend high above the plane at arbitrarily small speed? For every elliptic eccentricity $0<e<1$, each fraction from zero to one occurs, with the complementary fraction spent far below the plane at small speed. For the set of oscillatory initial conditions with **each prescribed fraction**, we prove Hausdorff dimension strictly above $3/5$ on every upward launch line near critical speed, and strictly above $8/5$ locally in the physical state plane. Independent prescriptions in the two time directions give a global bound strictly above $6/5$ in that plane. The proof combines a first-return estimate with pairs of flights whose combined duration grows quadratically with the block index. Their cumulative duration grows cubically in the number of pairs, while the error in the prescribed time on either side grows at most quadratically. The same results hold for a class of non-Keplerian primary motions.

## 1. Equation and theorem

Let $c\colon\mathbb R\to\mathbb R$ be Lipschitz, even and $2\pi$-periodic, with $0<m\le c\le M$. From an initial state $x=(z(0),v(0))$ at absolute date $d$, consider the unique global solution

$$
\dot z(t)=v(t),\qquad
\dot v(t)=-\frac{z(t)}{(z(t)^2+c(d+t))^{3/2}}.                         \tag{1}
$$

The variable $t$ is elapsed physical time. Here $c$ is the squared primary distance from the centre of mass in the normalized axial equation. The lower bound on $c$ makes the force bounded and uniformly Lipschitz in $z$.

In the elliptic Sitnikov problem the two equal primaries have total mass one, relative semimajor axis one and period $2\pi$. Their squared distance from the centre of mass is

$$
c(u)=\left(\frac{1-e\cos E(u)}{2}\right)^2,\qquad
E(u)-e\sin E(u)=u,\qquad 0<e<1.
$$

The map $E\mapsto E-e\sin E$ is onto, and its derivative is at least $1-e>0$. This gives a unique $E(u)$ at every date. Uniqueness gives $E(-u)=-E(u)$ and $E(u+2\pi)=E(u)+2\pi$, so the elliptic $c$ is even and periodic. The derivative bound makes it Lipschitz, and $((1-e)/2)^2\le c\le((1+e)/2)^2$.

Write $O_d$ for the states for which, for every $T,A>0$, there exist $t_0,t_1>T$ with $z(t_0)=0$ and $|z(t_1)|>A$. Write $O_d^{\pm}$ for the states satisfying this condition both for $z(t)$ and for $z(-t)$ along the same solution.

For the time direction $\delta\in\{+1,-1\}$, the spatial sign $\sigma\in\{+1,-1\}$ and $H,V>0$, define

$$
D_{\delta,\sigma}(x,d,T;H,V)=
 \frac1T\operatorname{Leb}\{u\in(0,T]\mid
      \sigma z(\delta u)>H,\ |v(\delta u)|<V\}.
$$

We say that $x$ has **positive-end fraction** $\theta$ in direction $\delta$ at date $d$ if, for every $H,V>0$,

$$
\lim_{T\to\infty}D_{\delta,+}(x,d,T;H,V)=\theta,\qquad
\lim_{T\to\infty}D_{\delta,-}(x,d,T;H,V)=1-\theta.                    \tag{2}
$$

Both limits are required on the same orbit for every pair of cutoffs. The two sectors are disjoint. Thus (2) forces the fraction of time spent in any bounded height range, or at speed at least any fixed $V>0$, to tend to zero. The observation can stop anywhere during a flight.

Define $P_d(\alpha)$ to be the subset of $O_d$ with forward fraction $\alpha$, and $Q_d(\alpha,\beta)$ the subset of $O_d^{\pm}$ with forward fraction $\alpha$ and backward fraction $\beta$. Both fractions refer to the **positive** spatial end. For an upward crossing at absolute date $a$, set

$$
v_*(a)=\sup\{u>0\mid \text{the solution from }(0,u)\text{ at }a
                          \text{ has a later zero}\}.
$$

The positive returning speeds form $(0,v_*(a))$. The critical launch itself escapes with limiting speed zero.

**Theorem 1.** Suppose $c$ is the elliptic law above. More generally, suppose $c$ has the stated regularity, symmetry and bounds, with $M\le7$ and

$$
c(u)\le c(\pi-u) \quad (0\le u\le\pi/2),
\qquad c(u_0)<c(\pi-u_0)\quad\text{for some }u_0\in[0,\pi/2].          \tag{3}
$$

There exists $s\in(3/5,1)$, chosen for the system before the dates, cutoffs or fractions, with all three properties below.

**1. One launch date.** For every $\alpha\in[0,1]$, every upward crossing date $a\in\mathbb R$ and every $\varepsilon>0$,

$$
\dim_H\{u>0\mid v_*(a)-\varepsilon<u<v_*(a),\
                   (0,u)\in P_a(\alpha)\}\ \ge s .
$$

**2. A local bound at one observation date.** For every $\alpha\in[0,1]$, every observation date $d\in\mathbb R$ and every open $U\subset\mathbb R^2$ meeting $\overline{O_d}$,

$$
\dim_H(U\cap P_d(\alpha))\ \ge 1+s .
$$

**3. Two directions from one state.** For every $d\in\mathbb R$ and every pair $\alpha,\beta\in[0,1]$,

$$
\dim_H Q_d(\alpha,\beta)\ \ge 2s .
$$

In part 1, the starting point must be on the plane and the launch date is fixed. In parts 2 and 3, one evaluates all orbits at a common date, with both state coordinates free. Part 3 is global. It allows the crossing date to vary. For example, $(\alpha,\beta)=(1,0)$ gives a family of two-sided oscillations spending asymptotically all future time near the positive end and all past time near the negative end, at arbitrarily small speed in each case.

The freedom in part 3 depends on the choice of section. For example, at a crossing on the symmetry date $d=0$ or $\pi$ modulo $2\pi$, symmetry and uniqueness give $z(-t)=-z(t)$ and $v(-t)=v(t)$. The past positive-end fraction, if both profiles exist, must then be $1-\alpha$.

We prove the theorem under the more general gate condition in §2. The bounds on $M$ and the tilt in (3) enter only in the verification of this condition. No uniformity of $s$ over systems is asserted.

### Proof strategy

There are two competing requirements. A long flight has a large expansion bound for the return map, so prescribing very long flights can weaken a dimension estimate. Yet long flights must dominate the physical clock if the time fractions are to be independent of what happens on the shorter excursions. We use $O(k)$ ordinary symbols followed by two specially chosen symbols in block $k$. The ordinary symbols provide an exponential factor in the decoding estimate, enough to offset the polynomial cost of both special symbols. The ordinary flights together take time $O(k^2)$ up to block $k$. The special symbols prescribe a total time of order $k^3$, with each individual flight still negligible compared to all preceding time as $k$ grows.

## 2. Crossings, gates and realization of words

### 2.1. The launch section

Use the section $\Sigma=\mathbb R\times(0,\infty)$ with its maximum metric. For $p=(a,u)\in\Sigma$, write $Z_p,W_p$ for the solution of (1) with $d=a$ and initial state $(0,u)$. Whenever the first positive zero $\tau(p)$ exists, put

$$
F(p)=(a+\tau(p),-W_p(\tau(p))),\qquad \mathcal R(a,u)=(-a,u).
$$

The next crossing is transverse by uniqueness for (1), so the second component of $F(p)$ is positive. We keep dates on the real line. All iterates of $F$ used below are preceded by actual returns. The landing convention and the symmetry of the equation give

$$
\begin{aligned}
(Z_p,W_p)(\tau(p)+t)&=-(Z_{F(p)},W_{F(p)})(t),\\
(Z_p,W_p)(-t)&=(-Z_{\mathcal R p}(t),W_{\mathcal R p}(t)).
\end{aligned}                                                         \tag{4}
$$

In the second line the derivative of the reflected height has positive sign. For the actual motion of $p$, flight number $j$, counted from zero, therefore has spatial sign $(-1)^j$. In particular the [section definition of oscillation](../../lean/ThreeBody/SitnikovConstraintMotion.lean) agrees with the condition in §1 for launches.

We recall the launch facts used here, with their sources in [the return theory](../../lean/ThreeBody/SitnikovReturn.lean), [the critical-speed comparison](../../lean/ThreeBody/ShiftGates.lean), [openness of hyperbolic escape](../../lean/ThreeBody/SitnikovConstraintOpen.lean) and [the gate construction](../../lean/ThreeBody/SitnikovGates.lean). Returning launches form an open set on which $\tau$ and $F$ are continuous. At a fixed date, positive speeds below $v_*$ return, the speed $v_*$ gives a positive escape with zero limiting speed, and larger speeds escape with positive limiting speed. The last class is open in $\Sigma$. A positive escape with zero limiting speed will be called a direct parabolic launch. The duration of returning flights tends to infinity as the critical speed is approached from below at a fixed date.

For clarity, the ordering behind these statements comes from comparing heights $z_1,z_2$ at the same launch date with $0<u_1<u_2$. While $0<z_1<z_2$, the derivative of $z_1\dot z_2-z_2\dot z_1$ is

$$
z_1z_2\big((z_1^2+c)^{-3/2}-(z_2^2+c)^{-3/2}\big)>0.
$$

Thus $z_2/z_1$ increases from $u_2/u_1$ until the slower launch returns, if it does. In particular a slower launch returns no later than a returning faster one. Transversality gives continuity at a returning launch. A bounded sequence of return times converging along launches approaching the critical one would give a positive zero there, by continuous dependence. A limit time of zero is excluded by the positive initial speed and bounded acceleration.

A pair of **gates** consists of dates $l<r$ with $r=-l\bmod 2\pi$ and a speed $w>0$ which returns at $l$ and does not return at $r$. Write

$$
W=r-l,\quad \tau_g=\tau(l,w),\quad J_j=[l+2\pi j,r+2\pi j]\quad(j\in\mathbb Z).
$$

The following established results supply gates for both laws of Theorem 1.

* For the elliptic law, [`Kepler.exists_gates`](../../lean/ThreeBody/SitnikovOscillation.lean) gives $l=-\pi/2$, $r=\pi/2$.
* For (3) and $M\le7$, [`Symmetric.speed_lt` and `gates_of_speed_lt`](../../lean/ThreeBody/ShiftGates.lean) give a $\phi\in(0,\pi)$ with $v_*(\phi)<v_*(-\phi)$. Take $l=-\phi$, $r=\phi$ and $w$ between these speeds.

From now on fix a system with gates. The gate rule is particularly useful at a landing. If the landing date is $l+2\pi j$, the reversed flight starts at phase $r$ with the landing speed and returns. Its speed must be less than $w$. Hence the next flight returns within $\tau_g$. If the landing date is $r+2\pi j$ and the flight just completed lasted longer than $\tau_g$, reversing it gives a returning launch at phase $l$ with speed greater than $w$. The next flight at phase $r$ consequently has no return.

### 2.2. Entry at a fixed date

Let $R=2\pi K$, where $K$ is a positive integer sufficiently large that

$$
R>\tau_g+W,\qquad R\ge 2W+2 .
$$

We will impose a further lower bound on $R$ in §3. A launch realizes a word $i_0,i_1,\ldots$ of nonnegative integers when every return exists and

$$
|\tau(F^j p)-R(i_j+1)|\le W\qquad(j\ge0).                            \tag{5}
$$

The letters constrain durations. The proof works with any realization and requires no uniqueness.

**Lemma 2 (entry).** Let $p_*=(a_*,v_*(a_*))$ be a direct parabolic launch, $\mathcal U$ a neighbourhood of $p_*$ in $\Sigma$ and $T_0>0$. There exist $\eta>0$ and $B<\infty$ such that, for every $a\in[a_*,a_*+\eta]$ and every word $i$, some $p\in\mathcal U$ at date $a$ satisfies $T_0\le\tau(p)\le B$ and $F(p)$ realizes $i$.

**Proof.** Choose fixed positive speeds on either side of $v_*(a_*)$ in a small rectangle contained in $\mathcal U$. For $a$ in a short interval as stated, the lower one still returns, with landing date bounded above uniformly, and the upper one still escapes at positive limiting speed. The vertical segment from the lower speed up to the critical speed at date $a$ stays in the rectangle. On its returning part the landing date is continuous and tends to infinity.

Choose one integer $j_0$ so that the left endpoint of $J_{j_0}$ exceeds both the uniform bound on the earlier landing dates and $a_*+\eta+\max(T_0,\tau_g)$. On each segment there is a compact subinterval on which the landing dates cross $J_{j_0}$ from left to right and stay inside it. One may take the first hit of the right endpoint and the last preceding hit of the left endpoint. This bounds the entry duration above by $B=r+2\pi j_0-a_*$.

At the left endpoint of the resulting arc of launches, the gate rule gives a further return within $\tau_g$. At the right endpoint it gives no return. Follow the connected component of returning parameters from the left until its first nonreturning limit. The dates of the further returns tend to infinity there. Indeed, the arc is compact in $\Sigma$, so the speeds stay positive and any bounded subsequence of return times would give a positive zero at the limit. The first of these dates lies below $J_{j_1}$, where $j_1=j_0+K(i_0+1)$. Choose another compact subinterval crossing $J_{j_1}$. On it the flight duration is at least $R-W>\tau_g$, so the gate rule applies again.

Continue with $j_{n+1}=j_n+K(i_n+1)$. The nested compact subintervals of the original speed segment have nonempty intersection. Every parameter in that intersection has all the required returns. Consecutive dates differ from $R(i_n+1)$ by at most $W$. This proves the lemma, including uniformity of the first duration bound. See [`uniform_edges` and `tail_entry`](../../lean/ThreeBody/SitnikovSize/Seed.lean) and [`patch_entry`](../../lean/ThreeBody/SitnikovSize/Patch.lean). $\square$

### 2.3. Two independent words

**Lemma 3.** For all sufficiently large $K$, given any two words $i^+,i^-$, there is a common $p$ such that $p$ realizes $i^+$ and $\mathcal R p$ realizes $i^-$.

**Proof.** By [`Gates.prescribed_two_sided`](../../lean/ThreeBody/SitnikovTwoSided.lean), there is an integer $K_0$ such that any bi-infinite integer sequence with consecutive increments at least $K_0$ admits a chain of successive launches $p_n$, $n\in\mathbb Z$, with $F(p_n)=p_{n+1}$ and launch dates in the corresponding $J_{j_n}$. Take $K\ge K_0$, start at $j_0=0$ and set

$$
j_{n+1}-j_n=K(i_n^++1),\qquad
j_{-n}-j_{-n-1}=K(i_n^-+1)\quad(n\ge0).
$$

The chain gives the required forward durations. Each preceding interval traversed backwards has the same length, and (4) identifies its reflected launch with the corresponding iterate from $\mathcal R p_0$. Thus $p=p_0$ has both words. See [`both_realise`](../../lean/ThreeBody/SitnikovSize/Both.lean). $\square$

## 3. Estimates for one flight

We need two consequences of the equation. The time outside a far, slow sector during each flight is bounded independently of its duration. The possible separation of two launches at their next crossings grows at most polynomially in their durations.

**Lemma 4 (time in a sector).** Given $H,V>0$, there is $L>0$ such that, in every returning positive flight of duration $\tau$,

$$
L<t\le \tau-L \quad\Longrightarrow\quad z(t)>H,\quad |v(t)|<V.         \tag{6}
$$

In a negative flight the same assertion holds with $-z$.

**Proof.** The height is strictly concave during a positive flight and has a single maximum $P$. The quantity

$$
E_m=\tfrac12 v^2-(z^2+m)^{-1/2}
$$

is nondecreasing up to the peak and nonincreasing afterwards, since its derivative is
$vz((z^2+m)^{-3/2}-(z^2+c)^{-3/2})$. It is negative at the peak. Consequently $zv^2\le2$ throughout and $P^{3/2}\le3\tau$, the latter by integrating the derivative of $z^{3/2}$ on the ascent.

For a fixed height $D>0$, every positive segment with $z\le D$ has duration at most

$$
L_D=\pi(D^2+M)^{3/4}.
$$

Indeed, the equation is $\ddot z+qz=0$ with $q\ge\omega^2=(D^2+M)^{-3/2}$ there. If such a segment starting at $b$ were longer than $\pi/\omega$, the function
$z\omega\cos(\omega(t-b))-v\sin(\omega(t-b))$
would have nonnegative derivative on its first half-period and would go from a nonnegative to a negative value. Apply this bound to the initial and final low portions of the flight. If the peak is at most $D$, apply it to the whole flight. Taking $D>\max(H,2/V^2)$ gives (6) by the speed bound. Reflection treats the negative flight.

In Lean [`inside_flight`](../../lean/ThreeBody/SitnikovSize/NeighbourPassage.lean) enlarges the comparison upper bound to $\max(M,H,2/V^2)$, leaving $c$ unchanged, then uses the corresponding slab and the scaled speed estimate in [`split_flight`](../../lean/ThreeBody/SitnikovSize/Split.lean). In either proof the time in the specified sector is at least $\tau-2L$, an inequality valid even for short flights. $\square$

Use the truncated distance $\rho(p,q)=\min(1,\lVert p-q\rVert_\infty)$ on $\Sigma$.

**Lemma 5 (first return).** There are $T_0,L_0\ge1$ depending only on the system such that whenever **both** launches return and $T_0\le\tau(p),\tau(q)\le U$,

$$
\rho(Fp,Fq)\le L_0(3U)^{5/3}\rho(p,q).                              \tag{7}
$$

This is the [first-return modulus](../../lean/ThreeBody/SitnikovSize/Landing.lean). Appendix A gives the estimate, including comparison at a common physical time and the correction for stopping at different zeros.

Choose $K$ large enough for both realization lemmas, for the separation conditions in §2 and for $R-W\ge T_0$. With this choice the gate, the duration windows and their spacing stay fixed. For digits $i,j$ realized by $p,q$ at the current step, put

$$
A=L_0(6R)^{5/3},\qquad a_i=A(i+1)^{5/3}.
$$

Both durations are at most $2R(\max(i,j)+1)$, so (7) gives

$$
\rho(Fp,Fq)\le \max(a_i,a_j)\rho(p,q).                               \tag{8}
$$

If $i\ne j$, the two durations differ by at least $R-2W\ge2$. The absolute launch dates and the absolute landing dates cannot then both differ by less than one. Thus

$$
i\ne j \quad\Longrightarrow\quad \rho(p,q)=1\ \text{or}\ \rho(Fp,Fq)=1. \tag{9}
$$

The second alternative is important when the first disagreement comes at a large symbol. Both estimates hold for arbitrary realizations. No intervening interval of returning launches is assumed.

## 4. A code with two prescribed durations per block

Choose $s\in(3/5,1)$ and a finite $N$ such that, writing $p_i=a_i^s$,

$$
\sum_{i=0}^{N-1}\frac{1}{2p_i}\ \ge 1.                               \tag{10}
$$

At $s=3/5$ the infinite sum is a positive multiple of the harmonic series. Choose a finite partial sum strictly greater than one there, then increase $s$ slightly by continuity. This choice precedes the choice of the fraction $\theta\in[0,1]$.

A parameter $x$ starts in $I=[0,1)$. A step selects a digit and sends its current parameter back into $I$. On each **ordinary step** put consecutive half-open intervals of lengths $1/(2p_i)$, starting at zero, for $0\le i<N$. Intersect them with $I$. Select the digit of the subinterval containing the current parameter, subtract its left endpoint and multiply by $2p_i$. If the last interval was shortened, the scale still uses the original length. By (10) the map is defined everywhere on $I$.

A **binary step** uses the two halves of $I$, rescaled linearly to $I$, with consecutive digits $b,b+1$. The choice of $b$ below depends only on the block and the desired fraction. At either kind of step, equal digits expand the distance between two current parameters by a factor of at least two.

For $k=0,1,\ldots$ set

$$
P_k=(k+1)^3-k^3,\qquad
b_k(\gamma)=\lfloor\gamma P_k\rfloor+1\qquad (0\le\gamma\le1).
$$

Block $k$ consists of

$$
2(h+4k)\ \text{ordinary steps},\quad
\text{a binary step at } b_k(1-\theta),\quad
\text{a binary step at } b_k(\theta).                                \tag{11}
$$

The integer $h$ will be fixed independently of $\theta$. Write $i_n(x)$ for the word so obtained. The index $n$ starts at zero. Each block has even length, and the first binary step in each block has even index. The word will always be applied **after one entry flight**, so this first binary step occurs on a negative flight of the original orbit.

### 4.1. Controlling the cost of the large digits

Write $B_k=2^{h+4k}$. We can choose $h$ so that

$$
p_{b_k(\gamma)+1}\le B_k\qquad (k\ge0,\ 0\le\gamma\le1).               \tag{12}
$$

Indeed $b_k(\gamma)+2\le P_k+3\le6(k+1)^2\le6\cdot 2^{2k}$. As $A\ge1$ and $s<1$, the left side in (12) is bounded by $36A\cdot 2^{4k}$. Take $2^h\ge36A$.

Define a weight $b_n^*$ immediately before step $n$. Start each block at one, double the weight at each ordinary step, then reduce it from $B_k^2$ to $B_k$ and from $B_k$ to one at the two binary steps. This definition agrees at successive block boundaries. Let $G_n$ be the gap between the current parameters of two starting points $x,y$. There is a constant $D=p_N\ge1$ such that

$$
\begin{aligned}
p_{i_n(x)} &\le D b_n^*,\\
i_n(x)=i_n(y)=i
&\ \Longrightarrow\
G_{n+1}\ge2G_n,\qquad
p_i b_{n+1}^*G_n\le b_n^*G_{n+1}.
\end{aligned}                                                         \tag{13}
$$

On ordinary steps the last inequality is an equality by the rescaling. On either binary step $p_i\le B_k$ by (12) and the weight drops by a factor $B_k$. This verifies both lines, including a possible disagreement at the second binary step. The construction and the estimates are in [NeighbourCode](../../lean/ThreeBody/SitnikovSize/NeighbourCode.lean) and [NeighbourPlan](../../lean/ThreeBody/SitnikovSize/NeighbourPlan.lean).

### 4.2. Decoding

**Lemma 6.** If $p_x,p_y$ are any realizations of the two words, then

$$
|x-y|\le D\,\rho(p_x,p_y)^s.                                           \tag{14}
$$

**Proof.** Let $\delta_n=\rho(F^n p_x,F^n p_y)^s$. By (8) the next value is at most $\max(p_{i_n(x)},p_{i_n(y)})\delta_n$. Suppose $D b_n^*\delta_n<G_n$ at some step. Since $G_n\le1$, we have $\delta_n<1$ and, by the first line of (13), $\delta_{n+1}<1$. Thus (9) forces the two digits to agree, say at $i$. Now

$$
D b_{n+1}^*\delta_{n+1}
\le D b_{n+1}^*p_i\delta_n
< \frac{b_{n+1}^*p_i}{b_n^*}G_n\le G_{n+1}.
$$

If (14) failed, this argument would apply starting at step zero and give $G_n\ge2^n|x-y|$ for all $n$, impossible. $\square$

The implication from a discrepancy in dates to the alternative in (9) is what makes this a geometric bound. The existence of many words by itself would give no estimate of their separation in the section. The formal decoding argument is [`Schedule.decode`](../../lean/ThreeBody/SitnikovSize/Schedule.lean) with [`Window.inverse_holder`](../../lean/ThreeBody/SitnikovSize/Decode.lean).

## 5. From durations to physical time

**Lemma 7.** If the launch $p$ has an entry flight and $F(p)$ realizes a word from (11) for $\theta$, then $p$ gives forward oscillation with positive-end fraction $\theta$. This holds for every realization.

**Proof.** By (5), an ordinary flight lasts at most $RN+W$. A binary flight assigned the fraction $\gamma$ in block $k$ has duration $\tau_\gamma$ satisfying

$$
\gamma R P_k\le\tau_\gamma\le\gamma R P_k+4R.                          \tag{15}
$$

In fact the digit is either $\lfloor\gamma P_k\rfloor+1$ or $\lfloor\gamma P_k\rfloor+2$, the centre of its window is $R$ times the digit plus $R$, and $W\le R$. The extra unit compensates for rounding and the dating error, including when $\gamma=0$.

Let $T_0'$ be the end of the entry flight in elapsed time, and $T_k'$ the end of the first $k$ complete blocks after entry. Since the initial flight has positive height in its interior, (4) and the parity in (11) put $\gamma=1-\theta$ on the negative side and $\gamma=\theta$ on the positive side. Summing (15) within the block gives

$$
RP_k\le T_{k+1}'-T_k'
   \le RP_k+2(h+4k)(RN+W)+8R .
$$

In particular,

$$
Rk^3\le T_k'\le Rk^3+C(k+1)^2,\qquad
T_{k+1}'-T_k'=O((k+1)^2).                                              \tag{16}
$$

The entry duration is absorbed in $C$. At least one of $\theta,1-\theta$ is at least $1/2$. Thus arbitrarily late flights have unbounded durations, so their heights are unbounded by the slab bound in Lemma 4. All the indicated returns are actual zeros and (16) gives arbitrarily late ones.

Fix $H,V>0$ and let $A_\sigma(T)$ be the time spent up to $T$ in the sector of (2) for $\delta=+1$. During the special flight on side $\sigma$ one can discard at most $2L$ from its duration in obtaining a lower bound for occupation. With $\gamma_+=\theta$, $\gamma_-=1-\theta$, we obtain

$$
A_\sigma(T_k')\ \ge\ \gamma_\sigma Rk^3-2kL .
$$

An observation time $T_k'\le T<T_{k+1}'$ has $T-Rk^3=O((k+1)^2)$ by (16). Monotonicity then gives $A_\sigma(T)\ge\gamma_\sigma T-O((k+1)^2)$. The sectors are disjoint, hence $A_+(T)+A_-(T)\le T$. Applying the other lower bound gives $A_\sigma(T)\le\gamma_\sigma T+O((k+1)^2)$. Division by $T\ge Rk^3$ proves both limits. The word and the realization were chosen before $H,V$, so the argument holds for every pair of cutoffs on that orbit. $\square$

Estimates at the ends of complete blocks alone would leave observations partway through a block uncontrolled. The second bound in (16) supplies the missing estimate. See the [clock estimates](../../lean/ThreeBody/SitnikovSize/NeighbourTime.lean) and [density argument](../../lean/ThreeBody/SitnikovSize/NeighbourDensity.lean).

### Changing the date of observation

Denote by $\Psi_d(p)$ the state of the launch $p=(a,u)$ at absolute date $d$. For a measurable set $E$ of times and any $c_0\in\mathbb R$, the intervals $(0,T]$ and $(c_0,c_0+T]$ have symmetric difference of length at most $2|c_0|$. Translation therefore changes the occupation time by at most $2|c_0|$ and preserves its limiting fraction. This comparison is made separately on each orbit, so the shifts need not be uniformly bounded over the constructed family.

In forward time the solution from $\Psi_d(p)$ is $(Z_p,W_p)(d-a+t)$. At past elapsed time $-t$, (4) gives

$$
(Z_p,W_p)(d-a-t)=
\big(-Z_{\mathcal R p}(a-d+t),\,W_{\mathcal R p}(a-d+t)\big).
$$

Thus the forward time shift is $d-a$, whereas the reversed launch uses $a-d$. For a desired past positive-end fraction $\beta$, the word for $\mathcal R p$ must prescribe $1-\beta$. A finite time shift also preserves oscillation in either direction by its definition on every time tail. These facts are recorded in [NeighbourTranslate](../../lean/ThreeBody/SitnikovSize/NeighbourTranslate.lean) and [NeighbourPlane](../../lean/ThreeBody/SitnikovSize/NeighbourPlane.lean).

## 6. Dimension on the speed line and the state plane

We give two elementary dimension comparisons before proving the three assertions.

**Lemma 8 (a parameter rectangle).** Let $f\colon I^m\to X$ be any map to a metric space, with $m=1$ or $2$. Suppose

$$
|x_j-y_j|\le C_j\,\operatorname{dist}(f(x),f(y))^{s_j}
\qquad (x,y\in I^m,\ 1\le j\le m)
$$

for positive constants $C_j,s_j$. Then $\dim_H f(I^m)\ge\sum_j s_j$.

**Proof.** The preimage of a covering set of diameter $\ell$ is contained, when nonempty, in a closed rectangle of side lengths at most $C_j\ell^{s_j}$, by taking the coordinate infima and suprema. The rectangles of a countable cover must cover the unit parameter cube. Adding their volumes gives $1\le(\prod_j C_j)\sum \ell^{\sum_j s_j}$. This also covers zero-diameter pieces. No measurability of $f$ or of its preimages is needed. See [the covering lemmas](../../lean/ThreeBody/SitnikovSize/Size.lean). $\square$

**Lemma 9 (evaluation at a fixed date).** For every $d$ and $E\subset\Sigma$ we have $\dim_H \Psi_d(E)\ge\dim_H E$.

**Proof.** Near a given launch $p$ all launch speeds are bounded below by some $u_0>0$. Shrink the neighbourhood so that, between any two launch dates $a,b$ in it, the velocity of the second orbit is at least $u_0/2$. This follows from the uniform acceleration bound. Evaluate both orbits at $a$. The state difference there is at most $C\|\Psi_d(q)-\Psi_d(q')\|_\infty$ for the two nearby launches $q=(a,u),q'=(b,u')$, by finite-time dependence for (1) at a common absolute date. Here $|a-d|$ is locally bounded. The difference in heights is at least $(u_0/2)|a-b|$. Comparing the velocities at $a$ and using bounded acceleration once more bounds $|u-u'|$ by the state difference at $a$ plus a constant times $|a-b|$.

This gives a Lipschitz inverse on the image of each such neighbourhood. The section has a countable subcover by these neighbourhoods. Countable stability of Hausdorff dimension proves the claim without requiring global injectivity. See [`stateAt_local_lower` and `dimH_stateAt`](../../lean/ThreeBody/SitnikovSize/Section.lean). $\square$

### 6.1. A two-parameter family near a direct parabolic launch

Fix $\alpha\in[0,1]$ and a direct parabolic launch $p_*=(a_*,v_*(a_*))$. In any neighbourhood $\mathcal U$ of $p_*$, use Lemma 2 with the threshold $T_0$ of Lemma 5. For each $(y,x)\in I^2$ choose a launch $p(y,x)\in\mathcal U$ at date $a_*+\eta y$ whose first landing realizes the word for $x$ with $\theta=\alpha$. By Lemma 7 each such launch is oscillatory with the prescribed fraction.

The entry duration is always in $[T_0,B]$, so (7) and (14), applied to two of these launches $p,p'$, give

$$
|x-x'|
 \le D\,\rho(Fp,Fp')^s
 \le D\big(L_0(3B)^{5/3}\big)^s\|p-p'\|_\infty^s,\qquad
|y-y'|\le\eta^{-1}\|p-p'\|_\infty .                                    \tag{17}
$$

This gives dimension at least $1+s$ for the family in the section. The constants $\eta,B$ may depend on the neighbourhood. The exponent does not.

For part 1 take $a_*=a$, $\mathcal U=\{(b,u)\in\Sigma\mid u>v_*(a)-\varepsilon\}$ and $y=0$. Every chosen launch returns, hence its speed is strictly less than $v_*(a)$. The section distance between two such launches equals the absolute difference of their speeds. Apply the one-dimensional version of Lemma 8 to (17). This is [`profile_dimension`](../../lean/ThreeBody/SitnikovSize/NeighbourDimension.lean).

### 6.2. A prescribed forward fraction in every relevant open set

Here we use one result on the topology of escape. In the launch section let $\mathcal O$ be the set of upward launches with forward oscillation. The [late-count theorem `all_late_counts`](../../lean/ThreeBody/SitnikovBoundary/Boundary.lean) for systems with symmetric forcing and gates says that every neighbourhood of a point in $\overline{\mathcal O}$ contains, for every sufficiently large integer $n$, a launch making exactly $n$ further crossings and then escaping parabolically. Equivalently, on this launch all $n$ iterates are genuine and the $n$th iterate is a direct parabolic launch. Only the even counts will be used here.

For completeness, this part of the late-count theorem can be deduced as follows. In the neighbourhood take an open ball $B$ containing an oscillatory launch. By the [escape approximation theorem](../../lean/ThreeBody/SitnikovConstraint.lean), some launch in $B$ makes only finitely many further crossings. Let $n$ be the least such number. All launches in $B$ make at least $n$ crossings, so $F^n$ is defined and continuous there. Its image is connected, contains a returning launch and contains a nonreturning launch. It must contain a direct parabolic launch, since the returning and the positive-speed escaping classes are disjoint open sets and exhaust the other possibilities.

Suppose now that a launch in $B$ makes exactly $j$ crossings before a direct parabolic escape. On the open subset of $B$ making at least $j$ crossings, $F^j$ maps a neighbourhood of this launch onto a neighbourhood of its direct parabolic image. Indeed the inverse at each genuine return is $\mathcal R F\mathcal R$ by time reversal, and is defined continuously nearby. In that image neighbourhood take a vertical segment of slightly slower returning speeds. The landing date tends to infinity at the parabolic endpoint. As in Lemma 2, the segment contains a compact subinterval whose landing dates cross a sufficiently late $J_k$ and whose flight times exceed $\tau_g$. By the gate rule the new image arc contains a returning launch and a nonreturning one, hence a direct parabolic launch. Lifting back gives exactly $j+1$ crossings in $B$ before parabolic escape. This proves the required assertion by induction.

Fix an open $U$ meeting $\overline{O_d}$. Choose an oscillatory state in $U$. Its orbit has an upward crossing, since every crossing is simple on a nonzero solution and consecutive crossings alternate direction. Thus the state equals $\Psi_d(p)$ for some $p\in\mathcal O$. The inverse image $\Psi_d^{-1}U$ is open by continuous dependence. Choose a launch $q$ there with a direct parabolic tail after an even number $2n$ of crossings. By (4), for every returning launch,

$$
\Psi_d(Fq)=-\Psi_d(q).
$$

Hence $p_*=F^{2n}q$ is a direct parabolic launch still in $\Psi_d^{-1}U$. This use of even counts keeps the spatial sign specified by the fraction $\alpha$.

Apply §6.1 with $\mathcal U=\Psi_d^{-1}U$ and use Lemma 9. The time translation in §5 preserves the fraction, so the resulting image is contained in $U\cap P_d(\alpha)$ and has dimension at least $1+s$. This proves part 2. See [`physical_seed` and `local_profile_dimension`](../../lean/ThreeBody/SitnikovSize/NeighbourLocal.lean).

### 6.3. Independent fractions on one orbit

Fix $\alpha,\beta\in[0,1]$. For each $(x,y)\in I^2$, apply Lemma 3 to the word for $x$ with $\theta=\alpha$ and the word for $y$ with $\theta=1-\beta$, **prepending a single digit zero to each word**. In each direction this provides the entry flight needed in Lemma 7. Let the resulting common launch be $p=p(x,y)$.

For another pair producing $p'$, (8) at the initial digit gives $\rho(Fp,Fp')\le a_0\rho(p,p')$. The same bound holds for the two reversed launches, and $\mathcal R$ is an isometry. By (14),

$$
|x-x'|\le D a_0^s\rho(p,p')^s,\qquad
|y-y'|\le D a_0^s\rho(p,p')^s .
$$

Lemma 8 now gives dimension at least $2s$ in the section. Lemma 9 transports it to date $d$. Both directions are oscillatory by Lemma 7 and (4). The reflected fraction is complemented exactly once as shown in §5. Thus the image lies in $Q_d(\alpha,\beta)$, proving part 3. See [`paired_dimension`](../../lean/ThreeBody/SitnikovSize/NeighbourJoint.lean) and [`two_profiles_dimension`](../../lean/ThreeBody/SitnikovSize/NeighbourPlane.lean).

The proof above chose $K$ large enough for both constructions before fixing $s$. The formal proof allows distinct choices. If the three dimension bounds obtained separately are $a>3/5$, $b>8/5$ and $c_1>6/5$, with $a<1$, their common exponent is

$$
s=\min\{a,b-1,c_1/2\}>3/5 .
$$

This completes the proof of Theorem 1. $\square$

## 7. Interpretation, related results and scope

The estimates concern prescribed **physical-time** fractions. Counting signs of flights at returns would assign asymptotic frequency $1/2$ to each sign on every orbit in the construction. The duration bound (15) permits an arbitrary time fraction despite that alternation.

There is also a distinction between dimension and Baire category in this example. For $D>0$ the observable $\max(-1,\min(1,z/D))$ has forward time average $2\alpha-1$ on $P_d(\alpha)$. Indeed it equals $+1$ and $-1$ on the two sectors for $H=D$, and the complement has density zero. In the elliptic case the [physical-time boundary theorem](../../lean/ThreeBody/SitnikovBoundary/ParabolicEnvelope.lean) gives a residual subset of $\overline{O_d}$ on which this average has the whole interval $[-1,1]$ as its cluster set. Thus the union of the prescribed forward profiles is meagre relative to $\overline{O_d}$, even though each individual profile is dense there and has the local dimension bound of Theorem 1. This observation follows from the two theorems. The formal statement of Theorem 1 concerns dimension only.

There is a short route to **existence alone** when the crossing date can vary. Alekseev's [*Quasirandom dynamical systems III*](https://www.mathnet.ru/eng/sm3540), Theorem 8, formula (171), provides a timing description applied to small positive eccentricities in Theorem 9. For the whole elliptic range the earlier TROIKA result [exists_two_sided](https://github.com/zh3nggg/troika-three-body/blob/99378879da15a415eade2b28ef39a3bc2be80600/lean/ThreeBody/SitnikovTwoSided.lean#L306-L321) supplies sufficiently separated crossing years. These results constrain crossings to windows.

Here is the deduction from such timing control and Lemma 4. In pair $k$, take a sufficiently large fixed base gap and add $\lfloor\alpha k\rfloor$ years to the positive flight and $\lfloor(1-\alpha)k\rfloor$ to the negative one. The timing error per flight is bounded. After $n$ pairs the elapsed time is $\pi n^2+O(n)$ and the time in the prescribed positive sector is $\alpha\pi n^2+O_{H,V}(n)$. A partial pair costs $O(n)$. This gives the fraction, including the endpoints, with unbounded excursions in at least one direction. Use the same rule backwards with the desired past fraction and the actual spatial signs. This deduction does not fix a crossing to an exact date or bound the dimension of any level set. Those are the additional tasks in Theorem 1.

* A. Gorodetski and V. Kaloshin, [*On the Hausdorff dimension of oscillatory motions in three-body problems*, Theorem 2](https://arxiv.org/pdf/2610.25750v1#page=7), obtain full dimension of the two-sided oscillatory set for a residual subset of an open set of eccentricities accumulating at zero. [Section 8.4](https://arxiv.org/pdf/2610.25750v1#page=76) includes dimension two in the fixed-date section. Their [§7.1](https://arxiv.org/pdf/2610.25750v1#page=50) already uses sparse excursions in a hyperbolic homoclinic class. The full-dimension result concerns the oscillatory set for those parameters. The bounds here concern every specified fraction, all elliptic eccentricities, and in part 1 every fixed launch date. A dimension estimate for a union alone gives no such estimate for each of its level sets.
* The power $5/3$ already occurs in local passage estimates for parabolic saddles. See M. Garrido, P. Martín and J. Paradela, [*Parabolic Saddles and Newhouse Domains in Celestial Mechanics*](https://doi.org/10.1007/s00220-025-05299-1), Proposition 2.4 and Lemma 2.8, and [the preprint, p. 16](https://arxiv.org/pdf/2411.02761v1#page=16). In this proof the needed input is the upper bound (7) for two complete physical flights, including comparison of their distinct landing dates.
* Time fractions as quotients of sums are a standard question in multifractal analysis. G. Iommi and T. Jordan, [*Multifractal analysis for quotients of Birkhoff sums for countable Markov maps*, §7](https://arxiv.org/pdf/1303.2596#page=20), study suspension semiflows over expanding countable-branch interval maps. D. Coates and K. Gelfert, [*Hausdorff Dimension of Sets of Generic Points for Non-statistical Dynamical Systems*, Theorem A and Corollary 2.5](https://arxiv.org/pdf/2509.00241v2#page=5), give full Hausdorff dimension for prescribed limiting mixtures and closed connected sets of accumulation measures in the simplex of mixtures. They treat one-dimensional maps with several neutral fixed points under assumptions on the induced map and the return-time tails. In the present system we use realizability of windows and the estimate for all realizations in Lemma 6. The proof requires no identification of the physical return map with an interval map.

The bottleneck for the elementary dimension estimate is (10). The exponent $3/5$ is the reciprocal of the return-growth exponent in (7). The logarithmic divergence at that threshold permits a strict excess for a finite alphabet. The extra steps in (11) preserve that excess while controlling the time statistics. This method provides lower bounds only. It gives neither the exact dimension of a profile nor information on the Lebesgue area of the full oscillatory set.

## 8. Formal statements

The namespace is `ThreeBody.SitnikovSize.Neighbour`. The [combined statement `ProfileBounds`](../../lean/ThreeBody/SitnikovSize/NeighbourTheorem.lean) is obtained from `profile_bounds` under symmetry and gates, from `tilted_profiles` under (3) and $M\le7$, and from `kepler_profiles` for the elliptic law. The [Kepler equation](../../lean/ThreeBody/Sitnikov.lean) provides the required $E$ for every $0<e<1$.

| Mathematical object | Lean source |
|---|---|
| Time in a measurable sector and the limiting fraction | [`occupation`, `density`, `density_pair`](../../lean/ThreeBody/SitnikovSize/NeighbourDensity.lean) |
| Sign, velocity and the discarded time at each return | [`sector`, `occupied_flight`](../../lean/ThreeBody/SitnikovSize/NeighbourPassage.lean) |
| Two prescribed long flights and the direction of each | [`Plan`, `plans`](../../lean/ThreeBody/SitnikovSize/NeighbourPlan.lean) and [`block_info`, `guided_density`](../../lean/ThreeBody/SitnikovSize/NeighbourTime.lean) |
| A positive speed at an exact crossing date | [`profileSpeeds`, `profile_dimension`](../../lean/ThreeBody/SitnikovSize/NeighbourDimension.lean) |
| Local forward profile in the physical plane | [`oneProfile`, `local_profile_dimension`](../../lean/ThreeBody/SitnikovSize/NeighbourLocal.lean) |
| Two directions from the same state | [`statistics`, `twoProfiles`, `two_profiles_dimension`](../../lean/ThreeBody/SitnikovSize/NeighbourPlane.lean) |

## Appendix A. A finite-difference proof of the return estimate

Here we give the estimates behind Lemma 5. This is the quantitative ingredient determining which exponent can be used in (10). All constants in this appendix depend at most on the system. We write $X\lesssim Y$ for $X\le C_0Y$ with such a positive constant, which may change between occurrences.

### A.1. Synchronization and the high part of a returning flight

Take $C=6(M+2)$ and $T_0>\max(1,L_{C+1})$ in the notation of Lemma 4. Every returning flight of duration at least $T_0$ rises above $C+1$. Its speed at launch and absolute speed at landing are bounded above by $\sqrt{2/\sqrt m}$ from the comparison with $E_m$. They also have a positive lower bound $\nu$. To see this, replace $m$ in the energy by $M$. The derivative then has the opposite weak sign on each leg. The energy at either endpoint is at least the energy at the peak, so the endpoint speed $u$ satisfies

$$
\tfrac12 u^2\ge M^{-1/2}-(P^2+M)^{-1/2}
 \ge M^{-1/2}-((C+1)^2+M)^{-1/2}>0 .
$$

The formal proof obtains the landing bound by reversing a long flight and using a uniform bound on the return times of slow launches.

Order the two launches so that the first lands no later in **absolute date** than the second. If their section distance is at least one, (7) is immediate. Otherwise let $\Delta=\|p-q\|_\infty<1$. Use elapsed time from the launch of $p$ for both motions, denoted $(z,v)$ and $(\widetilde z,\widetilde v)$. The second is evaluated at the corresponding absolute date, even if this means going backwards a short time. At the launch of $p$ the state distance is $O(\Delta)$ by the endpoint speed bound, bounded acceleration and the difference of the launch dates.

On the reference flight of $p$ let $[t_-,t_+]$ be the interval where $z\ge C+1$. Both complementary low segments have length at most $L_{C+1}$ by Lemma 4. Ordinary finite-time dependence thus bounds the state error at $t_-$ by a constant times $\Delta$. On this high interval use

$$
r=z-1,\qquad b=\sqrt{r/2},\qquad \lambda=rb,\qquad u=bv,
\qquad X=z-\widetilde z,\quad Y=\lambda(v-\widetilde v),\quad Q=X^2+Y^2 .
$$

Here $r\ge C$ and $|u|\le1$ by Lemma 4. As long as $|X|\le1$ both heights are at least $r$. At a common date the derivative in height of the force has absolute value at most $2/r^3$ on the interval between them. Consequently

$$
|\dot v-\dot{\widetilde v}|\le 2|X|/r^3,\qquad
\lambda^2=r^3/2,\qquad \dot\lambda=3u/2 .
$$

Differentiation gives

$$
\lambda\dot Q\le4|X||Y|+3uY^2\le\tfrac12(5+3u)Q.                      \tag{18}
$$

After bringing the middle expression to the right, the difference is the sum of $(2|X|-|Y|)^2$ and $(|X|-2|Y|)^2$ with weights $(1+u)/2$ and $(1-u)/2$.

### A.2. The different growth rates on the two legs

Write $f=-\dot v>0$ on the reference flight. Since $z=r+1$,

$$
r^2f=(r/z)^2(1+c/z^2)^{-3/2}\ge1-C/(2r).
$$

Indeed, the two factors are at least $1-2/r$ and $1-3M/(2r^2)$, both nonnegative for $r\ge C$. Also $\lambda\dot u=(u^2-r^2f)/2$. For $\kappa=1$ on ascent and $\kappa=-1$ on descent, define

$$
B_\kappa=\left(\tfrac32+\tfrac52\kappa\right)\log r
             -\frac{5\kappa C}{2r}-10u .
$$

Then

$$
\lambda\dot B_\kappa
 =\left(\tfrac32+\tfrac52\kappa(1+C/r)\right)u+5(r^2 f-u^2)
 \ge \tfrac12(5+3u).
$$

For the inequality use $\kappa u=|u|$. After substituting the lower bound on $r^2f$, the excess over the desired right side is at least $\frac52(1-|u|)(1+2|u|-C/r)\ge0$.

By (18), $Q\exp(-B_\kappa)$ is nonincreasing on each leg, including where $Q=0$. The nonlogarithmic terms in $B_\kappa$ are uniformly bounded. On ascent the factor for $Q$ is at most a constant times $P^4$. On descent, beginning at the peak, it is at most a constant times $P$. The bound for any initial portion of the high passage is therefore

$$
Q(t)^{1/2}\lesssim P^{5/2}\Delta\lesssim U^{5/3}\Delta,               \tag{19}
$$

where $P^{3/2}\le3\tau(p)$ was proved in Lemma 4. The comparison with the unweighted initial error uses $r(t_-)=C$. The smaller exponent on descent relies on retaining the sign of $u$ in (18).

Fix a small positive threshold for $U^{5/3}\Delta$. Above this threshold, truncation at one proves (7) after enlarging its constant. Below or at it, the initial error and the upper bound in (19) can both be made less than $1/2$ by the choice of threshold. A first contact with $|X|=1$ would contradict (19), which was derived up to and including that contact. Hence the estimate holds up to $t_+$. At this endpoint $r=C$ again and $Q^{1/2}$ controls the ordinary state distance with a uniform constant.

### A.3. Stopping at different zeros

Propagate the error by finite-time dependence over the reference flight's final low segment. At its landing date the state discrepancy is $O(U^{5/3}\Delta)$. The second orbit has started, since the launch dates differ by less than one and the first duration exceeds one. By the ordering of landing dates it has yet to land or lands at the same instant.

Shrink the small-error threshold once more, so that the second velocity here is at most $-\nu/2$. Its remaining height is nonnegative and at most a constant times $U^{5/3}\Delta$. Concavity bounds the remaining flight time by this height times $2/\nu$. Bounded acceleration gives the same order of error in the final velocity. This controls both coordinates of $Fp-Fq$, proving (7). No return assumption on points between $p$ and $q$ was used. $\square$

The quantitative proof is formalized in [Clock](../../lean/ThreeBody/SitnikovSize/Clock.lean), [Energy](../../lean/ThreeBody/SitnikovSize/Energy.lean), [Flight](../../lean/ThreeBody/SitnikovSize/Flight.lean), [Split](../../lean/ThreeBody/SitnikovSize/Split.lean), [Growth](../../lean/ThreeBody/SitnikovSize/Growth.lean) and [Landing](../../lean/ThreeBody/SitnikovSize/Landing.lean).
