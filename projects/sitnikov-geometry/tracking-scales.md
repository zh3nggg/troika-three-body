# Two rates of occupation discrepancy for oscillatory Sitnikov motion

**[zh3nggg](https://github.com/zh3nggg) · Research draft · AI-assisted, no external peer review**

[Verification and attribution](README.md#verification-and-attribution) · [Physical conclusions](../../lean/ThreeBody/SitnikovSize/EdgeTrackTheorem.lean) · [Two error scales](../../lean/ThreeBody/SitnikovSize/EdgeTrackGoal.lean) · [Restriction on the coding method](../../lean/ThreeBody/SitnikovSize/TrackCostArrival.lean)

## Abstract

Fix any elliptic Sitnikov eccentricity $0<e<1$. We prescribe how much time an oscillatory solution spends high above and far below the plane at small speed. For any pair of complementary nondecreasing cumulative targets the two errors are $O(\sqrt{T\log T})$. If one end is assigned all the time, we can instead impose $O(\log T)$. On each family the time spent outside both sectors has the corresponding order from above and below at **every sufficiently late real time**. Each prescription admits the same Hausdorff dimension lower bound $s>3/5$ on every launch line arbitrarily near the critical velocity. The local bound on the state plane is $1+s$. With independent prescriptions on the two tails of a single orbit the global bound is $2s$. We give a restriction on improvements by one method of estimating dimension. For parameter measures satisfying a power bound on cylinders with exponent greater than one, the first rate is unavoidable infinitely often for the half-time target and the second is unavoidable eventually for a single preferred end, almost everywhere in the parameter space. A product inequality relates the worst discrepancy so far to the current missing time, uniformly over targets whose two components increase at positive rates up to bounded errors. We construct counterexamples to both obstructions when the cylinder exponent is one.

## 1. Statement

Consider the axial equation from a state $x=(z(0),v(0))$ at absolute date $d$,

$$
\dot z(t)=v(t),\qquad \dot v(t)=-\frac{z(t)}{(z(t)^2+c(d+t))^{3/2}} .
$$

Assume that $c$ is even, $2\pi$-periodic and Lipschitz, with $0<m\le c\le M$. We require two phases $l<r$ with $r=-l\bmod 2\pi$ and a positive launch speed at height zero which gives a return at $l$ and no return at $r$. We call such phases **gates**. The hypothesis holds in particular for the following laws.

* The elliptic Sitnikov law $c(u)=((1-e\cos E(u))/2)^2$ with $E(u)-e\sin E(u)=u$ and $0<e<1$, by [the Kepler gate theorem](../../lean/ThreeBody/SitnikovOscillation.lean).
* Any law as above with $M\le7$ and $c(u)\le c(\pi-u)$ for $0\le u\le\pi/2$, strict at some point of that interval, by [the comparison of critical speeds](../../lean/ThreeBody/ShiftGates.lean).

A **target** is a function on $[0,\infty)$ satisfying

$$
F(0)=0,\qquad 0\le F(t)-F(u)\le t-u \quad(0\le u\le t).
$$

Write $\bar F(t)=t-F(t)$. Both functions are 1-Lipschitz. For instance, $F(t)$ may be the measure of the part of any measurable set of times up to $t$, with no density assumption. [The formal extension](../../lean/ThreeBody/SitnikovSize/TrackingTarget.lean) sets $F$ equal to zero on negative arguments when needed.

Fix the time direction $\delta\in\{+1,-1\}$. For $H,V>0$ define

$$
A_\pm(T)=\operatorname{Leb}\{t\in(0,T]\mid \pm z(\delta t)>H,\ |v(\delta t)|<V\}.
$$

We suppress $x,d,\delta,H,V$ in the notation. We measure the maximum of the two discrepancies and the time outside both sectors by

$$
e_F(T)=\max\{|A_+(T)-F(T)|,\ |A_-(T)-\bar F(T)|\},\qquad
M_0(T)=T-A_+(T)-A_-(T).
$$

The distinction matters because errors of opposite signs can cancel in $M_0$. Introduce

$$
\ell(T)=1+\log(1+T),\qquad \sigma(T)=\sqrt{T\,\ell(T)} .
$$

A prescription $Q=(F,g)$ is allowed when $g=\sigma$ for any target $F$, or when $g=\ell$ and $F$ is either $0$ or the identity. Write $\bar Q=(\bar F,g)$. A solution **realizes** $Q$ in direction $\delta$ if for each $H,V>0$ there are $c_1,C_1>0$ such that

$$
 c_1g(T)\ \le\ M_0(T)\ \le\ 2e_F(T)\ \le\ 2C_1 g(T) \tag{1}
$$

for all sufficiently large real $T$. The solution is chosen before the cutoffs. The constants and starting time may depend on the solution, date, direction, prescription and cutoffs. The middle inequality is automatic. In particular (1) gives a lower bound for the larger error at each time, allowing the responsible sign to vary.

Let $O_d$ be the states with arbitrarily late zeros and unbounded absolute height on every forward tail. Define $P_d(Q)$ to be the states in $O_d$ realizing $Q$ forward. Define $J_d(Q,Q')$ to be the states oscillating in both directions and realizing $Q$ forward and $Q'$ backward. Write $v_*(a)$ for the supremum of positive velocities at $z=0$ at date $a$ giving a later zero.

**Theorem 1.** There is $s\in(3/5,1)$ depending only on the system with the following properties for **every** pair $Q,Q'$ of allowed prescriptions.

1. For every $a\in\mathbb R$ and $\varepsilon>0$,
   $$
   \dim_H\{v>0\mid v_*(a)-\varepsilon<v<v_*(a),\ (0,v)\in P_a(Q)\}\ \ge s .
   $$
2. For every $d\in\mathbb R$ and every open $U$ meeting $\overline{O_d}$,
   $$
   \dim_H(U\cap P_d(Q))\ \ge 1+s .
   $$
3. For every $d\in\mathbb R$,
   $$
   \dim_H J_d(Q,Q')\ \ge 2s .
   $$

In part 1 the date of the upward zero is fixed. Parts 2 and 3 give dimensions on the plane of physical states at one fixed observation date. Part 3 is global and permits different rates in the two directions.

A consequence is that even the prescription of full limiting occupation at one end admits disjoint subsets of these sizes with two distinct orders of missing time. Indeed, take $F(T)=T$ first with $g=\ell$ and then with $g=\sigma$. Their quotient $\ell(T)/\sigma(T)$ tends to zero. The same separation holds for $F=0$. The value of the limiting fraction alone does not distinguish these subsets.

The [square-root tracking result](../../lean/ThreeBody/SitnikovSize/TrackingTheorem.lean) gives $e_F(T)=O(\sqrt T)$ for every target, with dimension bounds $3/5,8/5,6/5$. It also gives a universal lower bound of order $\sqrt T$ infinitely often for $F(T)=T/2$. Here the larger admissible error for general targets allows all three dimension lower bounds to increase strictly. Theorems 2–4 concern the scope for further improvement under a specified cylinder estimate. Those statements concern parameter families. We leave open the actual dimensions of the physical sets with a given discrepancy bound.

## 2. Geometry and time accounting

A launch $p=(a,u)$ with $u>0$ starts at $(0,u)$ at absolute date $a$. Write $Z_p,W_p$ for its solution, $\tau(p)$ for its first return time, and

$$
L(p)=(a+\tau(p),-W_p(\tau(p))),\quad
\mathcal R(a,u)=(-a,u),\quad
\rho(p,q)=\min(1,\|p-q\|_\infty).
$$

Each use of $L$ requires a genuine return. With this choice the velocity coordinate of $L(p)$ is positive and the signs of successive **physical** flights alternate. Reversal gives

$$
 Z_p(-t)=-Z_{\mathcal R p}(t),\qquad W_p(-t)=W_{\mathcal R p}(t). \tag{2}
$$

We summarize the inputs proved in earlier modules. Take $W=r-l$ and a sufficiently large multiple $R$ of $2\pi$ with $R\ge2W+2$. A launch reads a sequence $i=(i_n)_{n\ge0}$ in nonnegative integers when all the indicated crossings exist and

$$
|\tau(L^n p)-R(i_n+1)|\le W .
\tag{3}
$$

Thus every such duration lies in $[i_n+1,(R+W)(i_n+1)]$.

* **Return estimate.** By [the landing modulus](../../lean/ThreeBody/SitnikovSize/Landing.lean), for constants $T_*,L_0\ge1$ a pair of returns of durations in $[T_*,B]$ satisfies $\rho(Lp,Lq)\le L_0(3B)^{5/3}\rho(p,q)$. Take $R-W\ge T_*$. If the current digits are $i,j$, take $B=2R(\max(i,j)+1)$. With $a_i=A(i+1)^{5/3}$ and $A=L_0(6R)^{5/3}$ this gives
  $$
  \rho(Lp,Lq)\le\max(a_i,a_j)\rho(p,q). \tag{4}
  $$
  Different digits force $\rho(p,q)=1$ or $\rho(Lp,Lq)=1$, since the duration difference is at least two and is the difference of the two date differences. See [the window estimates](../../lean/ThreeBody/SitnikovSize/Decode.lean).
* **Realization.** In any neighbourhood of $(a_*,v_*(a_*))$ there exist $\eta>0$ and $B<\infty$ such that at every $a\in[a_*,a_*+\eta)$ and for every word $i$ there is a launch $p$ there at $a$ with $\tau(p)\in[T_*,B]$ and $L(p)$ reading $i$. See [the entry lemma](../../lean/ThreeBody/SitnikovSize/Patch.lean). Also, for any two words $i,j$ a single $p$ exists with $p$ reading $i$ and $\mathcal R p$ reading $j$, by [the two-sided construction](../../lean/ThreeBody/SitnikovSize/Both.lean). The same $R,W$ work for both inputs.
* **Transfer to a fixed date.** The evaluation $\Psi_d(p)=(Z_p(d-a),W_p(d-a))$ preserves Hausdorff dimension on subsets of the launch section. Finite-time flow estimates and transversality give countably many charts on which the inverse is Lipschitz. See [the section theorem](../../lean/ThreeBody/SitnikovSize/Section.lean). Every open set meeting $\overline{O_d}$ contains $\Psi_d(p_*)$ for some direct parabolic launch $p_*=(a_*,v_*(a_*))$, by [the local approximation lemma](../../lean/ThreeBody/SitnikovSize/NeighbourLocal.lean).
* **Time per return.** For given $H,V>0$ a returning flight of duration $\tau$ spends at least $\tau-2D$ in the sector of its sign, with $D$ independent of the launch. Indeed, on a positive flight one has $zv^2\le2$ by comparison with the energy in the potential $-1/\sqrt{z^2+m}$. This comparison energy attains its maximum at the peak, where it is negative. Above height $\max(H,2/V^2)$ both sector conditions hold. Each low leg takes bounded time by harmonic comparison in the fixed slab. See [the one-flight estimate](../../lean/ThreeBody/SitnikovSize/NeighbourPassage.lean). The slab estimate also gives unbounded absolute heights on every tail if the flight durations are unbounded there.

There is a converse bound on the loss from each flight in (3). Set

$$
\Delta=\min(1,H/(V+1/m))>0.
$$

If $z(a')=0$ in elapsed time, the interval $(a',a'+\Delta]$ misses both sectors. Indeed, if $|v(t)|<V$ there, the acceleration bound $|\dot v|\le1/m$ gives $|v(u)|\le V+1/m$ for every $u\in[a',t]$. Thus $|z(t)|\le H$. Since (3) gives durations at least one, these subintervals are disjoint, and after $n$ such flights we have

$$
M_0(T)\ge n\Delta . \tag{5}
$$

This remains true after an arbitrary initial return preceding the $n$ flights. See [the crossing estimate](../../lean/ThreeBody/SitnikovSize/TrackCostPassage.lean) and [the version with entry](../../lean/ThreeBody/SitnikovSize/TrackLossFlights.lean).

## 3. A common exponent and an inverse estimate

The starting point is that for some $s\in(3/5,1)$ and finite $N$,

$$
 P_i=a_i^s,\qquad \sum_{i<N}\frac1{2P_i}\ge1 . \tag{6}
$$

At $s=3/5$ a constant multiple of the harmonic sum exceeds one for some finite $N$. Keep $N$ fixed and increase $s$ slightly by continuity. The same choice will work for all prescriptions. See [the finite sum lemma](../../lean/ThreeBody/SitnikovSize/Alphabet.lean).

At a regular step, divide the auxiliary interval $[0,1)$ into consecutive half-open pieces of lengths $1/(2P_i)$, stopping at 1 and cutting the final piece there if necessary. Output $i$ on the corresponding piece and update the coordinate by subtracting its left endpoint and multiplying by $2P_i$. At a special step, use the two half intervals with digits $b,b+1$ for a chosen base $b$, and multiplier 2. Let $G_n$ denote the distance between two auxiliary coordinates after $n$ steps. Equal current digits give $G_{n+1}\ge2G_n$.

Each block $k\ge0$ consists of $2r_k$ regular digits followed by a special pair. We will arrange that both special digits, for either binary choice, satisfy

$$
 P_i\le 2^{r_k}. \tag{7}
$$

Set $B_n=1$ at the start of the block. Double $B_n$ at each regular digit. Across the two special digits the successive values are $2^{2r_k},2^{r_k},1$. For any digit at step $n$ and for a common digit of two auxiliary points respectively we have

$$
 P_i\le P_N B_n,\qquad P_i B_{n+1}G_n\le B_nG_{n+1}. \tag{8}
$$

The first follows from monotonicity on the finite alphabet and (7). The second is equality at a regular step and follows from (7) at the remaining steps.

Suppose two launches $p,q$ read the words of $x,y\in[0,1)$. Write $\delta_n=\rho(L^n p,L^n q)^s$. If $G_n>P_NB_n\delta_n$, then $\delta_n<1$ and by (4) and (8) also $\delta_{n+1}\le\max(P_i,P_j)\delta_n<1$. Separation forces the digits to agree. Equations (4) and (8) propagate the strict inequality to $n+1$, while $G_n$ at least doubles. Since $G_n\le1$, this is impossible. In particular

$$
 |x-y|\le P_N\rho(p,q)^s . \tag{9}
$$

This argument works for every realization of the two words. It uses no continuity or measurability of a selection of launches. The general [schedule lemma](../../lean/ThreeBody/SitnikovSize/Schedule.lean) allows $B_0\ge1$ and any finite constant $D_0\ge1$ in place of $P_N$ in (8), giving multiplier $D_0B_0$ in (9).

In the one-sided construction the word starts at $L(p)$, after one initial positive flight from $p$. Thus the first coded flight has negative physical sign. All blocks have even length. The special pair always consists of a negative followed by a positive flight. Let $n_k=\sum_{j<k}(2r_j+2)$ and let $t_k$ denote the elapsed time **from $p$** at the start of block $k$. We have $t_0=\tau(p)$ and $M_0(t_k)\ge n_k\Delta$.

## 4. General targets

For $Q=(F,\sigma)$ let

$$
u_k=R k^2\ell(k),\qquad d_k=(k+1)\ell(k),\qquad
r_k=h+8\lfloor\ell(k)\rfloor ,
$$

where $h$ is a fixed nonnegative integer with $2^h\ge81A$. Denote by $I_k(f)=f(u_{k+1})-f(u_k)$ the nominal increment for either $f=F$ or $f=\bar F$. Use the special bases

$$
 b_k(\bar F),\ b_k(F),\qquad
 b_k(f)=\left\lfloor I_k(f)/R\right\rfloor+1
$$

in that order. The extra unit compensates for the possible shortfall in (3). For either binary choice of a digit with base $b_k(f)$ the duration lies in

$$
 [I_k(f),\, I_k(f)+4R]. \tag{10}
$$

In fact $I_k(f)/R<b_k(f)\le I_k(f)/R+1$, and $W\le R$. The two nominal increments sum to $u_{k+1}-u_k$.

The inequality $0\le\ell(k+1)-\ell(k)\le1/(k+1)$ gives

$$
\begin{aligned}
 2k+1&\le (u_{k+1}-u_k)/R\le6d_k,\\
 \ell(k)&\le d_{k+1}-d_k\le3\ell(k),\qquad d_{k+1}\le4d_k .
\end{aligned} \tag{11}
$$

Indeed, expand the first difference as $(2k+1)\ell(k)+(k+1)^2(\ell(k+1)-\ell(k))$ and the second as $\ell(k)+(k+2)(\ell(k+1)-\ell(k))$. At least one of the special bases is at least $k$. Both satisfy $b_k(f)+2\le6d_k+3\le9(k+1)^2$. As $s\le1$ and $a_i\ge1$,

$$
 P_{b_k(f)+1}\le A(b_k(f)+2)^2\le 81A(k+1)^4\le 2^{r_k}.
$$

The last step uses $\lfloor\ell(k)\rfloor\ge\log(k+1)$ and $2\log 2\ge1$. Thus (7) holds. See [the growth estimates](../../lean/ThreeBody/SitnikovSize/LogTrackClock.lean), [the digit choices](../../lean/ThreeBody/SitnikovSize/LogTrackTargets.lean) and [the schedule](../../lean/ThreeBody/SitnikovSize/LogTrackPlan.lean).

Every regular flight lasts at most $(R+W)N$. Since $r_k\le(h+8)\ell(k)$, (10) gives a constant $C$ such that

$$
u_{k+1}-u_k\le t_{k+1}-t_k\le u_{k+1}-u_k+C\ell(k).
$$

The sector of the special flight assigned to $f$ gains at least $I_k(f)-2D$ during the block by §2. Write $A_f$ for the assigned occupation, using $+$ for the first target $F$ and $-$ for its complement even when the two functions coincide. Sum over the blocks and use (11). With $D_1=t_0+C+2D$,

$$
 u_k\le t_k\le u_k+D_1d_k,\qquad
 f(u_k)-A_f(t_k)\le D_1 d_k . \tag{12}
$$

For $t_k\le T<t_{k+1}$ with $k\ge1$, monotonicity of the occupations and the Lipschitz bound for $f$ yield

$$
 f(T)-A_f(T)\le T-u_k+D_1d_k\le(6R+5D_1)d_k .
$$

Since $T\ge k^2\ell(k)\ge k$, we have $d_k\le2\sigma(T)$. Each upper error $A_f(T)-f(T)$ is bounded by the other sector's deficit because the two occupations sum to at most $T$. This proves $e_F(T)=O(\sigma(T))$ at all such times. See [the block estimates](../../lean/ThreeBody/SitnikovSize/LogTrackFlights.lean) and [the interpolation argument](../../lean/ThreeBody/SitnikovSize/LogTrackObservation.lean).

To prove the other side of (1), observe that $2r_k\ge3\ell(k)$, so (11) gives $n_k+1\ge d_k$. Also (12) gives, with $C'=2R+4D_1$,

$$
 T\le C'(k+1)^2\ell(k),\qquad
 \ell(T)\le (C'+4)\ell(k).
$$

For the second inequality use $T+1\le(C'+1)(k+1)^3$ and $\log(C'+1)\le C'$. Consequently $\sigma(T)\le (C'+4)d_k$. Applying (5) at $t_k$ gives

$$
 M_0(T)\ge\Delta n_k\ge \tfrac12\Delta d_k\ge
 \frac{\Delta}{2(C'+4)}\,\sigma(T)
$$

for $k\ge1$. See [the count comparison](../../lean/ThreeBody/SitnikovSize/TrackLossScale.lean) and [the physical lower bound](../../lean/ThreeBody/SitnikovSize/TrackLossFlights.lean). This proves (1) for every realization of this schedule.

## 5. A single preferred end

Now consider $Q=(F,\ell)$ with $F(T)=T$ or $F=0$. The preferred sign is respectively positive or negative. Let

$$
 m_k=2^k,\qquad q_k=2^{m_k},\qquad r_k=h+2m_k
$$

with $2^h\ge9A$. Of the final negative and positive digits, assign base $q_k$ to the preferred sign and base zero to the other. The largest possible cost is at most $A(q_k+2)^2\le9Aq_k^2\le2^{r_k}$, as required by (7). The selected long digit grows to infinity. See [the two scales](../../lean/ThreeBody/SitnikovSize/EdgeTrackClock.lean) and [the schedule](../../lean/ThreeBody/SitnikovSize/EdgeTrackPlan.lean).

Write $A_*$ for the occupation of the preferred sector and $D_*(T)=T-A_*(T)$, a nondecreasing function. The preferred flight lasts at least $q_k$ and at most $(R+W)(q_k+2)$. It adds at most $2D$ to $D_*$. The short special flight lasts at most $2(R+W)$, and the regular flights together last at most $(2h+4)(R+W)N m_k$. Since $m_k\le q_k$, there is $D_2>0$ with

$$
 q_k\le t_{k+1},\qquad t_{k+1}-t_k\le D_2 q_k,\qquad
 D_*(t_{k+1})-D_*(t_k)\le D_2m_k . \tag{13}
$$

Set $C=t_0+D_2$. Since $m_{k+1}=2m_k$ and $q_{k+1}=q_k^2\ge2q_k$, induction gives

$$
 t_k\le Cq_k,\qquad D_*(t_k)\le Cm_k .
$$

If $t_k\le T<t_{k+1}$ and $k\ge1$, then $q_{k-1}\le T\le Cq_{k+1}$. In particular

$$
 m_k\le4\ell(T),\qquad \ell(T)\le(C+3)m_k .
$$

For the first inequality use $\log q_{k-1}=m_k(\log 2)/2$. For the second use $T+1\le(C+1)q_{k+1}$. Thus $D_*(T)\le Cm_{k+1}\le8C\ell(T)$. The opposite occupation is at most $D_*(T)$, so this bounds both errors even inside the long flight. Finally $n_k\ge m_k$ for $k\ge1$ from the regular steps of the preceding block alone. By (5),

$$
 M_0(T)\ge\Delta m_k\ge\frac{\Delta}{C+3}\ell(T).
$$

This proves (1). See [the flight estimates](../../lean/ThreeBody/SitnikovSize/EdgeTrackFlights.lean), [the comparison with elapsed time](../../lean/ThreeBody/SitnikovSize/EdgeTrackObservation.lean) and [the endpoint theorem](../../lean/ThreeBody/SitnikovSize/EdgeTrackAccuracy.lean).

The choice of two different exponential scales serves two purposes. There are enough regular digits to satisfy (7) for a flight of length comparable to $q_k$. Their number is still comparable to the logarithm of the **previous** long duration. This last property controls the error at the beginning of the next block.

## 6. Dimension on the section and on the state plane

In each construction the digits become arbitrarily large on every tail. By §2 this gives oscillation, since all the indicated crossings exist, their times diverge and a bounded slab would bound each flight duration. Equations (7)–(9) use one common $s$ for both constructions. This is [the common choice of programs](../../lean/ThreeBody/SitnikovSize/EdgeTrackProgram.lean).

A change of the observation date by a fixed offset $a'$ changes each occupation by at most $2|a'|$. Indeed, integrating a fixed indicator over two translates of $(0,T]$ costs at most the length of their symmetric difference. This applies to the complement of the union of the two sectors as well, even if the offset is negative. Since both gauges diverge, (1) is preserved after changing the constants. The target is still evaluated at elapsed time $T$.

We use the following elementary dimension estimate. Let a map from $[0,1)^m$ into a metric space assign a point $p(x)$ to each parameter. Suppose

$$
 |x_j-y_j|\le C_j\,\operatorname{dist}(p(x),p(y))^{\alpha_j},
 \qquad 1\le j\le m ,
$$

where $C_j,\alpha_j>0$. The inverse image of a set of diameter $b$ fits in a rectangle of side lengths at most $2C_j b^{\alpha_j}$ by choosing a single preimage point as center when the inverse image is nonempty. Countable covers of the image thus induce covers of the unit cube of total volume at least one. This proves dimension at least $\sum_j\alpha_j$ even for arbitrary selections.

At $(a_*,v_*(a_*))$ choose the neighbourhood in the entry lemma, and for each $(z,x)\in[0,1)^2$ select an eligible $p(z,x)$ at date $a_*+\eta z$ whose landing reads the word of $x$. The letter $z$ here is only a date parameter. By (9) after landing and the uniform entry duration bound,

$$
 |x-x'|\le P_N (L_0(3B)^{5/3})^s\,\operatorname{dist}(p,p')^s,\qquad
 |z-z'|\le\eta^{-1}\operatorname{dist}(p,p') .
$$

Fix $z=0$ and take the neighbourhood inside the speeds greater than $v_*(a_*)-\varepsilon$. Returning speeds at that date are strictly below $v_*(a_*)$. On the fixed line launch distance equals the absolute speed difference, proving part 1. For part 2 use the parabolic launch with $\Psi_d(p_*)\in U$ and take the neighbourhood inside $\Psi_d^{-1}(U)$. Use both parameters, then transfer dimension by §2 and occupation by the observation-date estimate. See [the launch and local bounds](../../lean/ThreeBody/SitnikovSize/EdgeTrackDimension.lean).

For part 3, use the word of $x$ for $Q$ and that of $y$ for $\bar Q'$. Prepend the digit zero to each, supplying the initial positive flight required by the sign convention in §§3–5. Choose a simultaneous realization $p$ forward and $\mathcal R p$ backward as in §2. For two such selections $p,\tilde p$ the initial step costs at most $a_0$ in (4). Since reversal preserves launch distance,

$$
 |x-\tilde x|\le P_N a_0^s\rho(p,\tilde p)^s,\qquad
 |y-\tilde y|\le P_N a_0^s\rho(p,\tilde p)^s .
$$

The dimension bound is $2s$. The reversed launch realizes $\bar Q'$. Its negative sector becomes the physical positive sector in the past by (2), and the missing time is unchanged under this interchange. Transfer to the date $d$ as before. This completes the proof of [Theorem 1](../../lean/ThreeBody/SitnikovSize/EdgeTrackTheorem.lean).

## 7. A restriction on methods using cylinder estimates

We next give quantitative conditions under which neither of our two orders can be improved for all the parameters. Let $(X,\mu)$ be a measure space, $E\subset X$ any set, and $i$ an assignment of an infinite word to each $x\in X$. Write $[u]$ for the points of $E$ whose first $n$ digits are a given word $u=(u_0,\ldots,u_{n-1})$. Assume that there are constants $p>1$ and $0\le C<\infty$ such that

$$
 \mu^*([u])\le C \prod_{j<n}(1+u_j)^{-p} \tag{14}
$$

for every $n$ and $u$, where $\mu^*$ denotes outer measure. No measurability of $E$ or of the assignment is required. The conclusions have content for families of positive outer measure with physical realizations.

From this point through §9 take $\delta=+1$. The occupations are measured **forward from the stated launch**, with its absolute date as $d$ and elapsed time starting at zero. If the word begins after one or more returns, those earlier flights are included in the observed occupations. A statement about the past would require the corresponding reversed launch and its own word.

**Theorem 2.** Fix the windows (3) and cutoffs $H,V>0$. Under (14) there are constants $c_2,c_3>0$ such that for $\mu$-almost every $x$ belonging to $E$ both of the following hold.

1. For **every** launch reading $i(x)$, let $T_n$ be its $n$-th crossing time measured from the launch, with $T_0=0$. For infinitely many $n$,
   $$
   e_{T/2}(T_n)\ \ge\ c_2\sigma(T_n).
   $$
   Here $e_{T/2}$ denotes the error for $F(t)=t/2$.
2. For **every** returning launch whose landing reads $i(x)$, for all sufficiently late real $T$,
   $$
   M_0(T)\ \ge\ c_3\ell(T).
   $$

Thus the balanced prescription meets the first obstruction in order, and any single preferred end meets the second. The first statement starts the word at the launch. The second explicitly permits a first return of arbitrary duration. For the balanced error a first return merely shifts the time origin and interchanges signs, which changes the error by a bounded amount at corresponding crossing epochs. This elementary extension is a consequence of part 1.

### 7.1. Bounded average logarithmic digit size

Let $L(u)=\sum_{j<n}\log(1+u_j)$. Pick $q\in(1,p)$ and $r>0$ large enough that $e^{-r}\sum_{d\ge1}d^{-q}\le1/2$. Put $\Lambda=r/(p-q)$. If $L(u)\ge\Lambda n$, then

$$
 e^{-pL(u)}\le e^{-rn} e^{-qL(u)} .
$$

By (14) and countable subadditivity, the outer measure of points with such a prefix at length $n$ is at most

$$
 C\left(e^{-r}\sum_{d\ge1}d^{-q}\right)^n\le C2^{-n}.
$$

The tails of this series tend to zero. Outside a null set, every $x\in E$ therefore satisfies

$$
 L_n=\sum_{j<n}\log(1+i_j(x))<\Lambda n \quad\text{for all sufficiently large }n. \tag{15}
$$

The exceptional set is independent of the choice of physical realization. See [the countable sum](../../lean/ThreeBody/SitnikovSize/TrackCostSum.lean) and [the outer-measure proof](../../lean/ThreeBody/SitnikovSize/TrackCostCover.lean).

### 7.2. The balanced target

Fix a word satisfying (15), and write $d_j=1+i_j$, $K=R+W$ and $E_j=e_{T/2}(T_j)$. Equations (3) and (5) imply

$$
 j\Delta\le2E_j,\qquad
 d_j\le T_{j+1}-T_j\le Kd_j,\qquad
 T_{j+1}-T_j\le2(E_j+E_{j+1}). \tag{16}
$$

The last inequality holds because the occupation of the opposite sector is constant over a flight whereas its target rises by half the flight duration.

Take $b>0$ with $4K(\Lambda+1)b^2<1$ and $c_2=\Delta b/4$. Suppose $E_j<c_2\sigma(T_j)$ for all sufficiently late $j$. For all sufficiently large $n$ this also gives $\max_{j\le n}E_j\le c_2\sigma(T_n)$ because $\sigma$ is increasing and unbounded. With $B=b\sigma(T_n)$, (16) gives $n\le B$ and $1\le d_j\le B$ for $j<n$, using $\Delta\le1$. For $1\le d\le B$,

$$
 d\log B=d\log d+d\log(B/d)\le B(\log d+1).
$$

For all large $n$, $\log B\ge\ell(T_n)/4$. Indeed $b^2\ell(T_n)\ge1$ eventually, so $B\ge\sqrt{T_n}$, and $\ell(t)\le2\log t$ for all large $t$. It follows that

$$
 \tfrac14 T_n\ell(T_n)
 \le T_n\log B
 \le K B(L_n+n)
 \le K(\Lambda+1)b^2T_n\ell(T_n),
$$

contradicting the choice of $b$. See [the scalar inequality](../../lean/ThreeBody/SitnikovSize/TrackCostTime.lean) and [the application at crossings](../../lean/ThreeBody/SitnikovSize/TrackCostArrival.lean).

### 7.3. Loss of at least logarithmic order

Now let $t_0$ be the time of the initial return and $t_n$ the time after $n$ further coded flights. Since $t_{j+1}-t_j\le Kd_j$,

$$
 1+t_{j+1}\le(1+t_j)(1+K)d_j,\qquad
 \ell(t_{n+1})\le\ell(t_0)+(n+1)\log(1+K)+L_{n+1}.
$$

For $t_n\le T<t_{n+1}$ and all sufficiently large $n$, (15) bounds $\ell(T)$ by $2[1+\log(1+K)+\Lambda]n$, absorbing the fixed $\ell(t_0)$ into $n$. Meanwhile $M_0(T)\ge n\Delta$ by (5). This proves part 2 with a constant independent of the initial return. See [the logarithmic obstruction](../../lean/ThreeBody/SitnikovSize/TrackLossLog.lean).

### 7.4. Why the restriction applies here

Consider any schedule with the inequality on common digits in (8), using $P_i=(A(i+1)^{5/3})^s$, $s>3/5$, $A\ge1$ and $B_n\ge1$. If $x,y$ have the same prefix $u$ of length $n$, iteration gives

$$
 |x-y|\le\frac{B_0\,G_n}{B_n\prod_{j<n}P_{u_j}}
 \le B_0\exp\bigl(-(5s/3)L(u)\bigr).
$$

A nonempty cylinder lies in an interval centered at any one of its members with radius equal to the last bound. Therefore (14) holds on $[0,1)$ for Lebesgue outer measure with $p=5s/3>1$ and $C=2B_0$. This includes the schedules used for both scale constructions in Theorem 1. See [the schedule obstruction](../../lean/ThreeBody/SitnikovSize/TrackCostSchedule.lean).

The restriction is on the auxiliary interval, or more generally on a family satisfying (14). Its exceptional null set could still map to a set of substantial Hausdorff dimension, and other ways of estimating dimension may avoid (14). Neither part of Theorem 2 yields an upper bound on the dimension of physical states.

## 8. A product inequality at every observation time

The worst error so far is

$$
 B_F(T)=\sup_{0\le t\le T} e_F(t).
$$

It is finite since $e_F(t)\le t$. We consider targets satisfying, for some $0<a\le1$ and $b\ge0$,

$$
 \min\{F(v)-F(u),\ \bar F(v)-\bar F(u)\}\ \ge\ a(v-u)-b
 \quad(0\le u\le v). \tag{17}
$$

Every linear target of slope $\theta\in(0,1)$ satisfies (17) with $a=\min(\theta,1-\theta)$ and $b=0$. Bounded perturbations preserving the target conditions also satisfy (17), with a possibly larger $b$.

**Theorem 3.** Fix the windows (3) and $H,V>0$. Under (14) there is $c_4>0$ such that, outside one null set of parameters, every $x\in E$ has the following property. Take any launch with $r\ge0$ initial returning flights, with $r$ an integer, followed by the word $i(x)$. For every $F,a,b$ satisfying (17), at every sufficiently large real $T$,

$$
 B_F(T)M_0(T)\ \ge\ c_4 a\,T\ell(T). \tag{18}
$$

The constant is uniform in the word, launch, prefix length, target and defect $b$. The starting time may depend on all of them. The almost-everywhere qualification concerns only (15). For any individual word satisfying (15), the conclusion holds deterministically with $c_4$ depending on $\Lambda$ and the fixed windows and cutoffs.

Two consequences clarify the role of the running supremum.

* At arbitrarily late real times, $e_F(T)\ge\sqrt{c_4a}\,\sigma(T)/2$. Indeed, otherwise $B_F(T)\le\sqrt{c_4a}\,\sigma(T)/2$ eventually, by monotonicity and divergence of $\sigma$. Since $M_0(T)\le2e_F(T)$, this would violate (18).
* If $e_F(T)\le C\sigma(T)$ for some $C>0$ eventually, then $B_F(T)\le C\sigma(T)$ eventually and hence $M_0(T)\ge (c_4a/C)\sigma(T)$ at **all** sufficiently late real times. Thus the upper error bound alone forces (1) on these realizations. Without an upper bound, (18) alone does not force a lower bound of order $\sigma(T)$ for the current error at every sufficiently large $T$. It does give $e_F(T)\ge c_4 a\,\ell(T)/2$ eventually because $B_F(T)\le T$.

Here is an example of a return to logarithmic discrepancy along a subsequence for the balanced target. In §5 give **both** special digits the same base $q_k$. This still satisfies (7) and (14). The two special flight durations in each block differ by at most $R+2W$, and each contributes at most $2D$ loss to its assigned sector. Through block $k$ the total time of the regular flights is $O(\sum_{j\le k}m_j)=O(m_k)$. Thus both sector errors at $t_{k+1}$ are $O(m_k)=O(\ell(t_{k+1}))$, using $t_{k+1}\ge q_k$. The large intermediate discrepancies persist in $B_F(t_{k+1})$.

### Proof

Let $\tau_0$ be the time of the $r$-th return, with $\tau_0=0$ when $r=0$, and let $\tau_j$ denote the time after $j$ further coded flights. Fix $T$ with $\tau_n\le T<\tau_{n+1}$. Write $x_j=\tau_{j+1}-\tau_j$ for $j<n$ and $x_n=T-\tau_n$. As before $K=R+W$ and $d_j=1+i_j$. Then

$$
 \sum_{j=0}^n x_j=T-\tau_0,\qquad
 0\le x_j\le Kd_j,\qquad a x_j\le 2B_F(T)+b . \tag{19}
$$

To see the last inequality, over a full or partial flight one of the two occupations stays constant. Its target increases by at least $a x_j-b$ and the endpoint errors of this interval are at most $B_F(T)$. This uses the actual sign of each flight, with either parity of $r$.

Abbreviate $B=B_F(T)$ and $M'=M_0(T)$. By (5), $n\Delta\le M'\le2B$. Thus eventually $n\ge1$, $B\ge b$, $T\ge2\tau_0$ and $L_{n+1}<\Lambda(n+1)$. Put $D=8B/(a\Delta)$. Since $a,\Delta\le1$, we obtain

$$
 x_j\le D,\qquad 2(n+1)\le D,\qquad
 T\le 2(T-\tau_0)\le 2(n+1)D\le D^2 .
$$

Consequently $\ell(T)\le4\log D$ eventually. The final partial flight causes no singularity, even if $x_n=0$. Since $\log(D/d_j)\le D/d_j$ and $\log d_j\ge0$,

$$
 x_j\log D
 \le D\log d_j+x_j D/d_j
 \le D(\log d_j+K).
$$

Summing through $j=n$ and using $(n+1)\Delta\le 2M'$ gives

$$
\begin{aligned}
 T\ell(T)
 &\le 8(T-\tau_0)\log D\\
 &\le 8D(L_{n+1}+K(n+1))\\
 &\le 8D(\Lambda+K)(n+1)
 \le \frac{128(\Lambda+K)}{a\Delta^2} B M' .
\end{aligned}
$$

This proves (18) with $c_4=\Delta^2/[128(\Lambda+K)]$. See [the scalar estimate](../../lean/ThreeBody/SitnikovSize/TrackProductScalar.lean), [the running supremum](../../lean/ThreeBody/SitnikovSize/TrackProductError.lean), [arbitrary entry and partial flights](../../lean/ThreeBody/SitnikovSize/TrackProductFlights.lean), [the deterministic inequality](../../lean/ThreeBody/SitnikovSize/TrackProductTime.lean) and [the almost-everywhere theorem and consequences](../../lean/ThreeBody/SitnikovSize/TrackProductTheorem.lean).

## 9. The exponent in the cylinder estimate

**Theorem 4.** For a system as in §1 choose windows (3) admitting all words. With the whole parameter interval $[0,1)$ and Lebesgue outer measure, both of the following families exist with (14) at $p=1$ and $C=1$.

1. For each target $F$ there is an assignment such that **each** parameter has an oscillatory launch reading its word directly with $e_F(T)=O(\sqrt T)$ for every $H,V>0$.
2. Given any function $h(T)\to\infty$ there is an assignment such that **each** parameter has an oscillatory launch whose landing reads its word and for which $T-A_+(T)=o(h(T))$ for every $H,V>0$.

The assignment can depend on $F$ or $h$. Each launch works before the cutoffs are chosen. No regularity or monotonicity of $h$ is required. Taking $F(T)=T/2$ in part 1 contradicts the first conclusion of Theorem 2 at $p=1$ and also contradicts (18), since $B_F(T)=O(\sqrt T)$ and $M_0(T)\le2e_F(T)$. Taking $h=\ell$ in part 2 contradicts the second conclusion of Theorem 2 there, since $M_0(T)\le T-A_+(T)$. The theorem concerns the cylinder estimate. The physical dimension of the second family is left open.

### Proof

We use a simple sufficient condition for the estimate at $p=1$. Suppose the auxiliary coordinates start at $x,y$ and their gaps $G_n$ satisfy $G_{n+1}\ge(1+i_n)G_n$ whenever the words agree through digit $n$. As $G_n\le1$, a cylinder with prefix $u$ has diameter at most $\prod_{j<n}(1+u_j)^{-1}$. On the real line the Lebesgue outer measure of a set is at most its diameter, proving (14) with $C=1$. See [the expanding-coordinate criterion](../../lean/ThreeBody/SitnikovSize/TrackThreshold.lean).

For part 1 use the [square-root feedback construction](../../lean/ThreeBody/SitnikovSize/TrackingWords.lean) with target $\bar F$. Its auxiliary coordinates expand by at least $2A^{3/5}(1+i_n)$ on a common step. The previous digits determine the current choice of alphabet, so the criterion applies. Prepend the digit zero and realize this word at a launch $p$. By [the tracking estimate after an initial return](../../lean/ThreeBody/SitnikovSize/TrackingDimension.lean), $p$ oscillates and tracks $\bar F$ with error $O(\sqrt T)$. Now take $q=L(p)$. It reads the requested word directly. Its positive and negative sectors correspond to the negative and positive sectors of $p$ translated by $\tau(p)$. Hence $q$ tracks $F$ with the same error order.

For part 2 use the [critical alphabets](../../lean/ThreeBody/SitnikovSize/TrackingAlphabet.lean) with auxiliary constant one. At any scale $J\ge0$ they give digits $i$ with $J\le i$ and $i+1\le C_0(J+1)$ for a uniform finite $C_0$, expanding gaps by at least $2(1+i)$ on common digits. Such alphabets follow by covering the interval with successive pieces of lengths $1/[2(1+i)]$, since summing over a fixed sufficiently large number of dyadic ranges starting at $J+1$ gives at least one.

At every even $n$ use $J_n=0$. At each odd $n$ take an integer $J_n\ge n$ large enough that

$$
  T\ge J_n\ \Longrightarrow\ h(T)\ge(n+3)^2 .
$$

This gives (14) by the same criterion. Prepend an initial digit zero so that the even coded flights have negative sign, the odd ones positive. The latter have unbounded durations, proving oscillation. The deficit $D_*(T)=T-A_+(T)$ is nondecreasing. Over each negative flight it grows by at most $KC_0$, and over each positive flight by at most $2D$. Write $\tau_n$ for the start of the $n$-th coded flight after the entry at $\tau_0$. For $\tau_n\le T<\tau_{n+1}$ we have

$$
 D_*(T)\le \tau_0+(KC_0+2D)(n+1).
$$

For $n\ge2$ an odd $j$ lies among $n-2,n-1$. Its completed flight had duration at least $J_j$, so $T\ge J_j$ and $h(T)\ge(j+3)^2\ge(n+1)^2$. Division and passage to the limit prove part 2. See [the sparse plan](../../lean/ThreeBody/SitnikovSize/TrackThresholdPlan.lean), [the deficit estimate](../../lean/ThreeBody/SitnikovSize/TrackThresholdSlow.lean) and [the two examples](../../lean/ThreeBody/SitnikovSize/TrackThresholdTheorem.lean).

### Size of the exceptional parameters

One can sharpen the null-set qualification for the schedules in §7.4 by a covering argument. Write $p=5s/3>1$. The set of parameters with $\limsup L_n/n=\infty$ has Hausdorff dimension at most $1/p=3/(5s)$ in the auxiliary interval. Indeed, for $\theta>1/p$ choose $q\in(1,p\theta)$ and $D>0$ large enough that $e^{-(p\theta-q)D}\sum_{d\ge1}d^{-q}<1$. The cylinders with $L(u)\ge Dn$ at length $n$ have diameters at most $B_0e^{-pDn}$ by §7.4. The sum of their $\theta$-powers is bounded by

$$
 B_0^\theta\left(e^{-(p\theta-q)D}\sum_{d\ge1}d^{-q}\right)^n .
$$

The tails of this series cover the indicated limsup set at arbitrarily small scales with arbitrarily small cost. Outside that set each word satisfies (15) for some $\Lambda$, so the deterministic proofs apply with word-dependent constants. This argument uses a cylinder **diameter** bound. The measure hypothesis (14) alone would not give the same dimension conclusion. The direction of the estimate (9) gives no corresponding upper bound on the physical image.

## 10. Scope and comparisons

**Earlier timing prescriptions.** The underlying [two-sided prescription of crossing years](https://github.com/zh3nggg/troika-three-body/blob/99378879da15a415eade2b28ef39a3bc2be80600/lean/ThreeBody/SitnikovTwoSided.lean#L141-L146) already gives a trajectory once the two sequences of year gaps have been fixed. For sufficiently small positive eccentricities, a corresponding timing input follows from V. M. Alekseev's [Theorem 8, formula (171), p. 29](https://www.mathnet.ru/php/getFT.phtml?jrnid=sm&paperid=3540&what=fullteng#page=29) and [Theorem 9, p. 38](https://www.mathnet.ru/php/getFT.phtml?jrnid=sm&paperid=3540&what=fullteng#page=38) in [*Quasirandom dynamical systems III*](https://www.mathnet.ru/eng/sm3540). Keeping one phase index in the graph of [Definition 4, p. 10](https://www.mathnet.ru/php/getFT.phtml?jrnid=sm&paperid=3540&what=fullteng#page=10) allows arbitrary sufficiently large integer labels. The change to our units divides both position and velocity by two, leaving time unchanged. The two rates in Theorem 1 can be attained on individual trajectories by taking any one admissible sequence from each construction together with the time estimates in §2. The dimension claims require simultaneous quantitative control of a family of choices.

An elementary version of the single-end construction in §9 suffices if one asks only for an oscillatory example. Let $h(T)\to\infty$ be given. Take pairs of flights, one short flight of fixed digit on the other side and one long flight on the preferred side, ordered according to the current sign. Choose the $k$-th long digit large enough that by its completion $h(T)\ge k^2$ for all remaining $T$. This is possible by the lower duration bound in (3). Require these digits to tend to infinity. During pair $k+1$ the total deficit of the preferred end is bounded by $(k+1)(2D+R+W)$ if the short digit is zero. Indeed even a partial preferred flight loses at most its full-flight loss. Thus the error is $o(h(T))$ for every fixed $H,V>0$. This deduction from the timing theorem explains the role of (14) in Theorem 2.

**Related cylinder estimates.** The summability argument of §7.1 has direct antecedents. For Markov–Rényi maps [Fang, Moreira, Wang and Zhang, Lemma 3.1, equations (28)–(29)](https://arxiv.org/pdf/2506.16291v1#page=15) prove almost-everywhere bounded upper averages of logarithmic digits by an exponential tail bound. [Li, Theorem 4.1 and Remark 4.2](https://arxiv.org/pdf/2611.06416v1#page=16) uses a related weighted cylinder cover to study sets with large cumulative return costs. We use the elementary product estimate directly with an arbitrary outer-measure bound and a summable exponent $q$ between 1 and $p$. The additional estimates in §§7.2–7.3 connect that restriction to errors in the two physical occupations.

**Large digits and dimension.** For polynomially decaying interval systems [Liao and Rams, equation (2.1) and Lemma 2.2](https://arxiv.org/pdf/1905.02547v3#page=8) treat insertions with sublinear accumulated logarithmic cost. [Li, Lemma 3.2](https://arxiv.org/pdf/2611.06416v1#page=12) allows the inserted words to depend on preceding free blocks under a uniform sublinear cost condition. In the constructions here the total logarithmic cost of the special digits through complete blocks is comparable to the number of regular steps. In §4 this follows from at least one base $\ge k$ per block, the polynomial upper bound, and $r_k\asymp\ell(k)$. In §5 it follows from $\log q_k=m_k\log2$ and $r_k\asymp m_k$. [Fang, Moreira and Zhang, Theorem A](https://arxiv.org/pdf/2409.00521v1#page=8) give continued-fraction dimension formulas allowing positive normalized logarithmic costs. Their [hypothesis (H2)](https://arxiv.org/pdf/2409.00521v1#page=7) compares the logarithm of the number of exceptional choices with the logarithm of their size. Each special step here has only two adjacent choices, including at the largest sizes. We obtain a lower bound from (9), without assuming a contracting inverse branch for each flight.

For broader context, [Iommi and Jordan, §7](https://arxiv.org/pdf/1303.2596#page=20) study time averages for suspension semiflows over countable-branch interval maps. In the Sitnikov problem [Gorodetski and Kaloshin, §§7.1 and 8.4](https://arxiv.org/pdf/2610.25750v1#page=76) obtain full dimension of the two-sided oscillatory set for a residual subset of an open set of eccentricities accumulating at zero. The constraints here concern cumulative errors at every sufficiently large physical time on each prescribed family, for every elliptic eccentricity.

## Verification and attribution

The formal entry points for Theorem 1 are `bounds`, `tilted_bounds` and `kepler_bounds` in [the EdgeTrack namespace](../../lean/ThreeBody/SitnikovSize/EdgeTrackTheorem.lean). The equivalent explicit inequalities follow by [Record.estimates](../../lean/ThreeBody/SitnikovSize/EdgeTrackGoal.lean) for the disjoint measurable physical sectors. Theorem 2 uses [TrackCost.balanced_obstruction](../../lean/ThreeBody/SitnikovSize/TrackCostArrival.lean) and [TrackLoss.log_obstruction](../../lean/ThreeBody/SitnikovSize/TrackLossLog.lean). Their respective almost-everywhere statements can be intersected for each fixed choice of cutoffs. The [general-target upper bounds](../../lean/ThreeBody/SitnikovSize/LogTrackTheorem.lean) and [the obstruction for schedules](../../lean/ThreeBody/SitnikovSize/TrackCostSchedule.lean) also have separate entry points.

Theorem 3 uses [TrackProduct.Tail.product](../../lean/ThreeBody/SitnikovSize/TrackProductTime.lean) for a word satisfying (15), and [TrackProduct.paid_product, Product.missing, Product.record and Product.frequently](../../lean/ThreeBody/SitnikovSize/TrackProductTheorem.lean) for the parameter statement and its two consequences. Theorem 4 uses [TrackThreshold.critical and critical_examples](../../lean/ThreeBody/SitnikovSize/TrackThresholdTheorem.lean). The second construction uses [Sparse.slow](../../lean/ThreeBody/SitnikovSize/TrackThresholdSlow.lean), stated as an eventual upper bound by every positive multiple of the requested function. The explicit contradictions obtained at exponent one are explanatory deductions from the two formal examples.

The [verification instructions](README.md#verification-and-attribution) specify the pinned Lean and mathlib versions. The listed main declarations use only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. The disjointness observation in §1, the first-return extension of the balanced crossing result in §7, the balanced subsequence example in §8, the parameter dimension bound in §9, and the historical comparisons and elementary single-orbit example in §10 are deductions in prose.

[zh3nggg](https://github.com/zh3nggg) set the research direction and standards. GPT (OpenAI, via Codex) developed the present arguments, wrote the new Lean modules and text, and carried out literature searches and verification checks. The proof uses [earlier TROIKA work](https://github.com/zh3nggg/troika-three-body/tree/99378879da15a415eade2b28ef39a3bc2be80600/lean/ThreeBody) developed with assistance from Claude (Anthropic), including the gate construction and two-sided realization. The [repository's attribution record](../../atlas/README.md) distinguishes those contributions. This work has had no external human peer review.
