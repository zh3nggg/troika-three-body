# Tracking prescribed occupation times on oscillatory Sitnikov orbits

**[zh3nggg](https://github.com/zh3nggg) · 31 December 2026 · Grade L for Theorems 1, 2 and A · AI-assisted, no external peer review**

[Verification and attribution](README.md#verification-and-attribution) · [Main statements](../../lean/ThreeBody/SitnikovSize/TrackingTheorem.lean) · [Sharpness](../../lean/ThreeBody/SitnikovSize/TrackingLower.lean) · [Construction](../../lean/ThreeBody/SitnikovSize/TrackingControl.lean)

## Abstract

Fix any nondecreasing function $F$ with $F(0)=0$ and Lipschitz constant at most one. For every elliptic Sitnikov eccentricity $0<e<1$ we construct oscillatory orbits on which the cumulative time spent far above the plane at small speed is $F(T)+O(\sqrt T)$. On the same orbits, the time spent far below the plane at small speed is $T-F(T)+O(\sqrt T)$. Every fixed pair of positive height and speed cutoffs works. Earlier crossing prescriptions and a bounded loss per flight already yield individual orbits with this accuracy. For each prescribed target we obtain Hausdorff dimension at least $3/5$ in arbitrarily short intervals below the critical launch speed at each date, at least $8/5$ locally on the physical state plane, and at least $6/5$ for independent prescriptions in both time directions on that plane. At each of these three lower-bound exponents the restricted Hausdorff measure fails to be $\sigma$-finite. The order $\sqrt T$ is optimal for the balanced target $F(T)=T/2$. For that target a uniform lower bound occurs at arbitrarily late square times for every initial state.

## 1. Statement

Consider the axial equation at initial date $d$,

$$
\dot z(t)=v(t),\qquad \dot v(t)=-\frac{z(t)}{(z(t)^2+c(d+t))^{3/2}} .
$$

Assume $c$ is even, $2\pi$-periodic and Lipschitz, with $0<m\le c\le M$. Two classes covered by the theorem are the following.

* The elliptic Sitnikov law $c(u)=((1-e\cos E(u))/2)^2$ with $E(u)-e\sin E(u)=u$ and $0<e<1$.
* Any such $c$ with $M\le7$ and $c(u)\le c(\pi-u)$ for $0\le u\le\pi/2$, with strict inequality somewhere on that interval.

A **target** is a function $F$ on the nonnegative half-line satisfying

$$
F(0)=0,\qquad 0\le F(t)-F(s)\le t-s\quad(0\le s\le t).
$$

For example, given any Lebesgue measurable set $B$ of times, $F(T)=\operatorname{Leb}(B\cap(0,T])$ is a target. No asymptotic density of $B$ is required. Write $\bar F(T)=T-F(T)$. The formal [target type](../../lean/ThreeBody/SitnikovSize/TrackingControl.lean) uses real arguments. [`Target.extend`](../../lean/ThreeBody/SitnikovSize/TrackingTarget.lean) extends any half-line target by zero on the negative axis. The direct construction `Target.ofSet` uses a Borel set. A Lebesgue measurable set can be replaced by a Borel representative modulo a null set, leaving its cumulative occupation unchanged at every time.

For a solution from $x=(z(0),v(0))$ at $d$, define

$$
A_{\delta,\sigma}(T;H,V)=
 \operatorname{Leb}\{t\in(0,T]\mid \sigma z(\delta t)>H,\ |v(\delta t)|<V\}
$$

for time direction $\delta\in\{1,-1\}$, spatial sign $\sigma\in\{1,-1\}$ and $H,V>0$. Say that $x$ **tracks** $F$ in direction $\delta$ if, for every $H,V>0$,

$$
A_{\delta,+}(T;H,V)=F(T)+O(\sqrt T),\qquad
A_{\delta,-}(T;H,V)=\bar F(T)+O(\sqrt T) .                             \tag{1}
$$

The bounds hold at all sufficiently large real $T$. The constants may depend on the target, orbit, date, time direction and cutoffs. The orbit is chosen before the cutoffs. Equation (1) controls cumulative time. It does not specify the individual times of visits.

Write $O_d$ for states with arbitrarily late zeros and unbounded absolute height on every forward tail. Define $P_d(F)$ to be the states in $O_d$ tracking $F$ forward, and $Q_d(F,G)$ to be those which oscillate in both directions and track $F$ forward and $G$ backward. These are conditions on one solution. Let $v_*(a)$ be the supremum of the positive velocities at $z=0$ at date $a$ for which a later zero exists.

**Theorem 1.** For either class listed above, or more generally for a symmetric system with gates as in §2, the following three bounds hold for every target $F$.

**(a) Every launch date.** For every real $a$ and $\varepsilon>0$,

$$
\dim_H\{v>0\mid v_*(a)-\varepsilon<v<v_*(a),\ (0,v)\in P_a(F)\}\ \ge 3/5.
$$

**(b) Every relevant region of the state plane.** For every real $d$ and open $U\subset\mathbb R^2$ meeting $\overline{O_d}$,

$$
\dim_H(U\cap P_d(F))\ \ge 8/5 .
$$

**(c) Independent targets on the two time tails.** For every real $d$ and every target $G$,

$$
\dim_H Q_d(F,G)\ \ge 6/5 .
$$

Part (a) fixes the instant of an upward crossing. Parts (b) and (c) give dimensions in the plane of height and velocity at a common observation date. Part (c) is global. No restriction is imposed on the crossing date there.

**Theorem 2.** For every $H,V>0$ there is $c_0>0$ depending only on the system and these cutoffs such that for every date $d$, state $x$ and direction $\delta$, infinitely many positive integers $n$ satisfy

$$
\max_{\sigma=\pm1}\big|A_{\delta,\sigma}(n^2;H,V)-n^2/2\big|\ \ge c_0 n . \tag{2}
$$

This theorem only uses the positive lower bound on $c$ and the regularity needed for the flow. In particular (1) cannot hold with $o(\sqrt T)$ in both estimates for the balanced target $T/2$, even if the dimension requirement is dropped. Sharpness here concerns the error order. We make no optimality claim about the three dimension bounds.

## 2. First-return inputs

We state the previously proved geometric inputs in the form needed here. A launch $p=(a,u)$ has $u>0$ and starts at $(0,u)$ at absolute date $a$. The section has the maximum metric. Write $Z_p,W_p$ for its solution, $\tau(p)$ for its first return time, and

$$
L(p)=(a+\tau(p),-W_p(\tau(p))),\qquad \mathcal R(a,u)=(-a,u),
\qquad \rho(p,q)=\min(1,\|p-q\|_\infty).
$$

All uses of $L$ require actual returns. The sign convention makes each successive launch velocity positive. In physical coordinates the signs of successive flights alternate, and reversal gives

$$
Z_p(-t)=-Z_{\mathcal R p}(t),\qquad W_p(-t)=W_{\mathcal R p}(t).         \tag{3}
$$

The inputs hold for any symmetric system with a pair of gates. These are phases $l<r$ with $r=-l\bmod 2\pi$ and a positive speed that returns at $l$ and does not return at $r$. The elliptic case uses [`Kepler.exists_gates`](../../lean/ThreeBody/SitnikovOscillation.lean), while the second class in §1 uses [`Symmetric.speed_lt` and `gates_of_speed_lt`](../../lean/ThreeBody/ShiftGates.lean).

Choose a sufficiently large multiple $R$ of $2\pi$ and $W=r-l$, with $R\ge2W+2$. A launch reads a word $i$ in nonnegative integers when all the indicated crossings exist and

$$
|\tau(L^n p)-R(i_n+1)|\le W\qquad(n\ge0).                             \tag{4}
$$

We use the following inputs.

1. **Quantitative return.** For constants $T_{\min},L_0\ge1$ depending only on the system, if both launches return with durations in $[T_{\min},B]$, then $\rho(Lp,Lq)\le L_0(3B)^{5/3}\rho(p,q)$. See [`landing_modulus`](../../lean/ThreeBody/SitnikovSize/Landing.lean). Take $R-W\ge T_{\min}$. With $a_i=A(i+1)^{5/3}$ and $A=L_0(6R)^{5/3}$, two launches reading digits $i,j$ satisfy $\rho(Lp,Lq)\le\max(a_i,a_j)\rho(p,q)$. Indeed both durations are at most $2R(\max(i,j)+1)$. If $i\ne j$, the durations differ by at least two. Consequently $\rho(p,q)=1$ or $\rho(Lp,Lq)=1$, since the two differences of dates cannot both have absolute value less than one. See [the window estimates](../../lean/ThreeBody/SitnikovSize/Decode.lean).
2. **Entry.** In any neighbourhood of the direct parabolic launch $(a_*,v_*(a_*))$ there are $\eta>0$ and $B<\infty$ such that, for every date in $[a_*,a_*+\eta]$ and every word $i$, some launch $p$ there at that date has $\tau(p)\in[T_{\min},B]$ and $L(p)$ reads $i$. This is [`patch_entry`](../../lean/ThreeBody/SitnikovSize/Patch.lean). Its uniformity comes from using one fixed late entry year across a short interval of dates. All returning launches at date $a$ have speed below $v_*(a)$.
3. **Two words.** For any words $i,j$ there is a single $p$ such that $p$ reads $i$ and $\mathcal R p$ reads $j$. This is [`both_realise`](../../lean/ThreeBody/SitnikovSize/Both.lean), obtained by prescribing the successive years of the crossings in both directions. The choice of $R$ can meet both this requirement and the entry requirement.
4. **Occupation on one flight.** For any $H,V>0$ there is $D>0$ independent of the launch such that a returning flight of duration $\tau$ spends at least $\tau-2D$ in the sector of its sign. See [`occupied_flight`](../../lean/ThreeBody/SitnikovSize/NeighbourPassage.lean). On a positive returning flight $zv^2\le2$ by comparison with the energy in the potential $-1/\sqrt{z^2+m}$. The comparison energy attains its maximum at the peak, where it is negative. Above height $\max(H,2/V^2)$ the desired conditions therefore hold. Each low leg takes bounded time by comparison with a harmonic oscillator in the fixed slab. The same slab estimate forces unbounded heights whenever the flight durations are unbounded.
5. **Observation date.** The evaluation $\Psi_d(p)=(Z_p(d-a),W_p(d-a))$ preserves Hausdorff dimension on subsets of the launch section. Its inverse is Lipschitz locally on each crossing chart by transversality and finite-time flow estimates. A countable cover suffices. See [`dimH_stateAt_eq`](../../lean/ThreeBody/SitnikovSize/Section.lean). Every open set meeting $\overline{O_d}$ contains $\Psi_d(p_*)$ for some direct parabolic launch $p_*$. This is [`physical_seed`](../../lean/ThreeBody/SitnikovSize/NeighbourLocal.lean), using an even number of crossings in the [late-count theorem](../../lean/ThreeBody/SitnikovBoundary/Boundary.lean) so that the physical sign is preserved.

### What follows from earlier crossing prescriptions

For **existence alone**, earlier prescriptions of crossing times and the one-flight estimate above already suffice to give the square-root error. For symmetric systems with gates, TROIKA's [two-sided prescription of crossing years](https://github.com/zh3nggg/troika-three-body/blob/99378879da15a415eade2b28ef39a3bc2be80600/lean/ThreeBody/SitnikovTwoSided.lean#L141-L146) applies, including [every elliptic eccentricity $0<e<1$](https://github.com/zh3nggg/troika-three-body/blob/99378879da15a415eade2b28ef39a3bc2be80600/lean/ThreeBody/SitnikovTwoSided.lean#L310-L320).

For sufficiently small positive eccentricities the required timing input also follows from V. M. Alekseev's [*Quasirandom dynamical systems III* (1969)](https://www.mathnet.ru/eng/sm3540). Fixing the phase index in the graph of [Definition 4, p. 10](https://www.mathnet.ru/php/getFT.phtml?jrnid=sm&paperid=3540&what=fullteng#page=10) allows arbitrary bi-infinite sequences of sufficiently large integers. [Theorem 8, formula (171), p. 29](https://www.mathnet.ru/php/getFT.phtml?jrnid=sm&paperid=3540&what=fullteng#page=29) gives consecutive zero spacings $2\pi m+O(1)$ for those labels $m$. [Theorem 9, p. 38](https://www.mathnet.ru/php/getFT.phtml?jrnid=sm&paperid=3540&what=fullteng#page=38) applies this case to elliptic motion. Dividing position and velocity in that normalization by two gives our units with time unchanged.

Here is the deduction using the TROIKA windows. Let $K_0\ge1$ be an admissible minimum year gap. Set $s_0=0$ and $s_{k+1}=s_k+2\pi(k+2K_0)$. For the forward pair of flights numbered $2k,2k+1$ from an upward crossing, prescribe the positive flight's gap in years by rounding down

$$
\frac{F(s_{k+1})-F(s_k)}{2\pi}
$$

and clipping the resulting integer to $[K_0,k+K_0]$. Give the negative flight the remaining years in the pair. Both gaps are at least $K_0$. Since the unrounded number lies in $[0,k+2K_0]$, each nominal duration differs from the corresponding target increment by at most $2\pi(K_0+1)$. For the reversed launch make the same choices with $\bar G$ and prescribe the years backwards from the same crossing. The earlier theorem realizes this bi-infinite sequence, with the successive crossing dates each lying in the prescribed year interval of width $W$. Every duration therefore differs from its nominal value by at most $W$. The longer flight of pair $k$ lasts at least $\pi(k+2K_0)-W$, so the slab estimate forces unbounded excursions in absolute height in both time directions, even for the targets $0$ and $T$.

Through $n$ pairs the accumulated errors in each side's duration and the time discarded by the cutoffs are $O(n)$. The elapsed time at the end of those pairs differs from $s_n$ by at most $W$ by the absolute crossing windows. Even an $O(n)$ error there suffices. A cut inside the next pair adds $O(n+1)$, while $s_n$ grows quadratically. The targets are 1-Lipschitz, so these estimates give (1) in both directions. Equation (3) and translation of the time origin give the stated signs at any observation date. This deduction uses one prescribed sequence. The question addressed by Theorem 1 is how much dimension survives for **each** target, including on each fixed launch line. The proof below allows many choices of durations after every prefix while retaining the same discrepancy order. Theorem 2 gives the obstruction to a smaller order for half time.

## 3. Selecting the flight scales by feedback

After one positive entry flight, number the remaining flights $n=0,1,\ldots$. Flight $n$ is negative for even $n$ and positive for odd $n$. Keep two quantities calculated from the word alone. At step $n$ let $t_n$ be the sum of the **nominal** durations $\ell_j=R(i_j+1)$ for $j<n$, and $m_n$ the sum of those with positive sign. Thus $t_0=m_0=0$.

Use scale $k_n=n$ if either

* $n$ is even and $m_n\ge F(t_n)$, or
* $n$ is odd and $m_n\le F(t_n)$.

In the other cases use scale $k_n=0$. Given a fixed large integer $C$, allow any digit satisfying

$$
k_n\le i_n,\qquad i_n+1\le C(k_n+1).                                 \tag{5}
$$

Only the nominal times enter the choice, so each finite prefix determines which alphabet to use next. The rule imposes no condition on the unknown realization errors in (4).

**Lemma 3.** Every word obeying (5) satisfies

$$
|m_n-F(t_n)|\le RCn,\qquad i_n+i_{n+1}\ge n.                          \tag{6}
$$

**Proof.** Write $e_n=m_n-F(t_n)$. During a negative flight $e_{n+1}$ lies in $[e_n-\ell_n,e_n]$, and during a positive flight it lies in $[e_n,e_n+\ell_n]$, by admissibility of $F$. When the rule selects the large scale, $|e_{n+1}|\le\max(|e_n|,\ell_n)$ and $\ell_n\le RC(n+1)$. Otherwise $|e_{n+1}|\le |e_n|+RC$. This proves the first assertion by induction. In the latter case the strict sign of the discrepancy persists, and the next flight has the opposite spatial sign. The large scale is therefore selected at the next step. This proves the second assertion. See [`Valid.error` and `Valid.pair`](../../lean/ThreeBody/SitnikovSize/TrackingControl.lean). $\square$

## 4. Inverse Hölder control at the coding exponent

Put $s=3/5$ and $p_i=a_i^s=A^s(i+1)$. There is an integer $C$ such that **at every scale** $k$ one can select a consecutive finite alphabet satisfying (5) and

$$
\sum_i \frac{1}{2p_i}\ \ge1 .                                         \tag{7}
$$

Indeed, write $i=k+j$ and take $0\le j<(k+1)2^b$. For $h=0,\ldots,b-1$ the indices $(k+1)2^h\le j<(k+1)2^{h+1}$ contribute at least $1/(6A^s)$ each as a block, since $i+1\le3(k+1)2^h$ there. Take $b\ge6A^s$ and $C=2^b+1$. This uniform tail estimate is [`family`](../../lean/ThreeBody/SitnikovSize/TrackingAlphabet.lean).

A parameter $x\in I=[0,1)$ selects a word recursively. For the chosen scale at a step, place consecutive half-open intervals of lengths $1/(2p_i)$ starting at zero, intersect with $I$, and choose the digit containing the current parameter. Subtract the left endpoint and multiply by $2p_i$ to get the next parameter. The scale of a truncated interval is still its original one. By (7) the map is well-defined.

**Lemma 4.** For any two realizations $q_x,q_y$ of the words produced in this way,

$$
|x-y|\le A^s C\,\rho(q_x,q_y)^s .                                     \tag{8}
$$

**Proof.** Set $\delta_n=\rho(L^n q_x,L^n q_y)^s$ and let $G_n$ be the distance between the current rescaled parameters. Write $D_0=A^s C$. All possible weights at step $n$ are bounded by $D_0(n+1)\le D_0 2^n$. By the return estimate, $\delta_{n+1}\le\max(p_i,p_j)\delta_n$ for the current digits.

If (8) fails, then $D_0 2^n\delta_n<G_n$ initially at $n=0$. Whenever this inequality holds, both $\delta_n$ and $\delta_{n+1}$ are below one, so the two digits must coincide. Inductively the preceding words coincide, hence the two nominal records agree and the same alphabet has been used. With common digit $i$,

$$
D_0 2^{n+1}\delta_{n+1}
 \le 2p_i D_0 2^n\delta_n < 2p_i G_n=G_{n+1}.
$$

Thus every step would expand the gap by at least a factor of two while $G_n\le1$. This proves the claim. See [the common-prefix argument](../../lean/ThreeBody/SitnikovSize/TrackingWords.lean) and [the geometric estimate](../../lean/ThreeBody/SitnikovSize/TrackingInverse.lean). $\square$

The precise exponent matters for this construction. For $s>3/5$ the tail $\sum_{i\ge k}a_i^{-s}$ tends to zero, so (7) fails for large $k$ even with no upper cutoff. This is a restriction on this choice of alphabets. It gives no upper bound for the physical level sets.

## 5. From nominal to actual occupation

Let $T_n$ be the physical time elapsed from the original launch through the entry flight and the first $n$ letters. For every $n$,

$$
|T_n-t_n|\le \tau_*+Wn,\qquad
T_{n+1}-T_n\le RC(n+1)+W ,
$$

where $\tau_*=T_0$ denotes the actual entry duration. Each flight after entry lasts at least $i_n+1$, since $R\ge2W+2$. From (6),

$$
T_{n+2}-T_n\ge n+2,\qquad T_n\ge n^2/4.                               \tag{9}
$$

The second bound follows by induction separately on even and odd indices, with $T_0\ge0$ and $T_1\ge1$. There are infinitely many late returns, and (6) also forces arbitrarily large durations, hence oscillation.

Fix $H,V>0$ and abbreviate the forward occupations by $A_+,A_-$. The per-flight estimate of §2 gives

$$
A_+(T_n)\ge m_n-(W+2D)n,\qquad
A_-(T_n)\ge t_n-m_n-(W+2D)n .
$$

Since both $F$ and $\bar F$ are 1-Lipschitz, (6) and the clock error imply

$$
F(T_n)-A_+(T_n)\le \tau_*+(RC+2W+2D)n,
\qquad
\bar F(T_n)-A_-(T_n)\le \tau_*+(RC+2W+2D)n .
$$

For $T_n\le T<T_{n+1}$, the occupations are nondecreasing and each target can grow by at most $RC(n+1)+W$. By (9), $n+1\le3\sqrt T$ once $T\ge1$. Both displayed one-sided errors are therefore $O(\sqrt T)$ from above at **every** sufficiently late time. The sectors are disjoint, so $A_+(T)+A_-(T)\le T=F(T)+\bar F(T)$. Each lower bound for occupation implies the other upper bound. This proves (1), with the same word for every pair of cutoffs. The details are in [TrackingFlights](../../lean/ThreeBody/SitnikovSize/TrackingFlights.lean) and [TrackingObservation](../../lean/ThreeBody/SitnikovSize/TrackingObservation.lean).

A shift of the time origin by $b$ changes occupation on an interval of length $T$ by at most $2|b|$, by the length of the symmetric difference of the two observation intervals. Thus (1) is preserved with the same target evaluated at $T$. When the launch date is $a$, the forward shift for observation at $d$ is $d-a$. By (3) the backward shift is $a-d$ in the reversed launch, with the spatial sign interchanged.

## 6. Dimension estimates

We use a covering observation. Suppose an arbitrary family of points is indexed by a unit interval or square and the gap in parameter coordinate $j$ is at most $C_j$ times the point distance to the power $s_j$. The preimage of a covering set of diameter $r$ lies in a rectangle with side lengths at most $C_j r^{s_j}$. The volumes of the rectangles for a countable cover must sum to at least one. Thus the image has dimension at least $\sum_j s_j$. This argument [requires no measurable choice](../../lean/ThreeBody/SitnikovSize/Size.lean).

For an entry neighbourhood as in §2 choose the launch date $a_*+\eta y$, $y\in I$, and the word of $x\in I$. Choose any corresponding launch $p(y,x)$. By (8) and the return modulus through the entry flight, the $x$-gap for any two choices is bounded by

$$
A^s C\big(L_0(3B)^{5/3}\big)^s \|p-p'\|_\infty^s .
$$

The $y$-gap is at most $\eta^{-1}\|p-p'\|_\infty$. The entire family gives oscillation and the required forward tracking by §5.

For part (a), use $a_*=a$, choose the neighbourhood above the lower speed threshold $v_*(a)-\varepsilon$ and set $y=0$. All selected speeds are strictly below critical since every entry flight returns. On this slice the distance is exactly the speed difference, giving the bound $s$. For part (b), choose a direct parabolic launch with state in $U$ at $d$ and take the entry neighbourhood inside $\Psi_d^{-1}U$. Both parameters now vary. The bound $1+s$ passes to the physical image by dimension preservation and time translation. See [TrackingDimension](../../lean/ThreeBody/SitnikovSize/TrackingDimension.lean).

For part (c), give the forward launch a word for $F$ and the reversed launch an independent word for $\bar G$. In each direction prepend a single zero digit. It provides the entry flight needed for the signs in §3. Choose the simultaneous realization given by §2. The initial zero digit costs at most the factor $a_0^s$ in (8) and $\mathcal R$ is an isometry. Both coordinates of the parameter square therefore have exponent $s$, giving dimension at least $2s$. Evaluate at $d$, apply (3) and use the shift estimate from §5. The reversed launch tracks $\bar G$. Its negative-end occupation is therefore $G(T)+O(\sqrt T)$, as required for the positive end in the past. This proves Theorem 1. See [TrackingJoint](../../lean/ThreeBody/SitnikovSize/TrackingJoint.lean). $\square$

## 7. A universal obstruction at square times

Let $E,G$ be two measurable subsets of time separated by a distance at least $\Delta>0$. Put $B_E(T)=\operatorname{Leb}((0,T]\cap E)$ and define $B_G$ similarly. We show that, with

$$
c_0=\min(1/4,\Delta/8),
$$

there are infinitely many positive integers $n$ for which

$$
\max\{|B_E(n^2)-n^2/2|,\ |B_G(n^2)-n^2/2|\}\ \ge c_0 n.                \tag{10}
$$

Otherwise both strict reverse inequalities would hold from some integer $N$ onwards. For $n\ge N$, the increase of each occupation over $(n^2,(n+1)^2]$ would be greater than $(2n+1)(1/2-c_0)>0$. Each block therefore contains a point from each set.

Every such block contains an interval of length $\Delta/2$ missing both sets. Indeed, after interchanging $E,G$ if necessary, take $x<y$ in the block with $x\in E$, $y\in G$. Set $r=\sup(E\cap[x,y])$. Then $r\le y-\Delta$ and $(r,r+\Delta/2]$ misses $E$ by definition. It misses $G$ by separation and approximation of the supremum by points of $E$. Hence for $k>N$ the total missed time through $k^2$ is at least $(k-N)\Delta/2$. By the supposed two error bounds it is less than $2c_0 k\le\Delta k/4$. Taking $k=2N+1$ gives a contradiction. This is [`square_obstruction`](../../lean/ThreeBody/SitnikovSize/TrackingGaps.lean).

Apply (10) to the two sectors for fixed $H,V>0$ in either time direction. The axial acceleration has absolute value at most $1/m$. From a point in the positive sector, in either elapsed time direction a displacement over an interval of length $h$ is at most $(V+h/m)h$. Thus the sectors are separated in time by at least

$$
\Delta=\min\{1,H/(V+1/m)\}.
$$

Indeed any smaller interval would have displacement less than $H$, while the two heights differ by more than $2H$. The time sets are measurable by continuity. The bound is uniform over the entire physical plane, which proves Theorem 2. See [`physical_obstruction`](../../lean/ThreeBody/SitnikovSize/TrackingLower.lean) and [`sharp_half`](../../lean/ThreeBody/SitnikovSize/TrackingTheorem.lean). $\square$

## 8. Consequences and comparison

The following observations are consequences of the estimates. The formal theorems use the targets in §1 and the balanced obstruction in §7.

**Equivalence of targets.** Targets with $F(T)-G(T)=O(\sqrt T)$ give the same tracking condition by the triangle inequality. Conversely, if a single orbit tracks both in the same time direction, subtraction of the two estimates at any fixed pair of cutoffs gives this bound. Every target is equivalent even up to bounded error to the occupation of a Borel set. Take

$$
B=\bigcup_{n\ge0}(n,n+F(n+1)-F(n)] .
$$

Its occupation agrees with $F$ at each integer and differs from $F$ by at most one everywhere, since both functions are nondecreasing and can increase by at most one within a unit interval.

**Other lower bounds.** If the increments of $F$ and $\bar F$ over $(n^2,(n+1)^2]$ are each at least $\eta(2n+1)$ for some fixed $\eta>0$ and all sufficiently large $n$, the proof of (10) applies with $c_0=\min(\eta/2,\Delta/8)$. Under the contrary assumption, both occupations would increase by more than $(\eta-c_0)(2n+1)$ in every late block. The same missed-time contradiction follows since the two targets sum to $T$. This covers all linear targets with slope strictly between zero and one.

**Convergence and nonconvergence.** For $F(T)=\alpha T$, (1) gives an $O(T^{-1/2})$ error for both fractions. If only convergence of the fractions is prescribed, [the constant-profile theorem](../../lean/ThreeBody/SitnikovSize/NeighbourTheorem.lean) gives strictly larger lower bounds. The rate and the ability to prescribe an entire time record are the extra constraints here.

For a nonconvergent example, take $B$ to be the union of $(2^{2^j},2^{2^{j+1}}]$ over even $j\ge0$. At successive endpoints the ratio $\operatorname{Leb}((0,T]\cap B)/T$ tends alternately to one and zero. By (1), all the corresponding positive-end fractions have these same two limiting subsequences. Continuity of the occupations as functions of $T>0$ then gives every intermediate limit. The construction fixes the times of the prescribed changes in the target before any orbit is chosen.

The broader question of the size of sets with prescribed time statistics has several antecedents. [Li, Lemma 3.2](https://arxiv.org/pdf/2611.06416v1#page=12) bounds dimension for insertions into a finite family of free blocks when the cumulative cost of the inserted symbols grows sublinearly in the number of blocks. In (6) at least one digit in every consecutive pair is at least half the index of the first digit. [Iommi and Jordan, §7](https://arxiv.org/pdf/1303.2596#page=20) study time averages for suspension semiflows over countable-branch interval maps. [Coates and Gelfert, Theorem A and Corollary 2.5](https://arxiv.org/pdf/2509.00241v2#page=5) obtain full Hausdorff dimension for a class of one-dimensional maps with several neutral fixed points, both for prescribed limiting mixtures and for prescribed closed connected sets of accumulation measures within the corresponding simplex. In celestial mechanics [Gorodetski and Kaloshin, §§7.1 and 8.4](https://arxiv.org/pdf/2610.25750v1#page=76) obtain full dimension of the two-sided oscillatory set for a residual subset of an open set of eccentricities accumulating at zero. Their [sparse-excursion argument](https://arxiv.org/pdf/2610.25750v1#page=50) concerns oscillation. Here the dimension bounds hold under a prescribed cumulative discrepancy for every admissible target and every elliptic eccentricity, with a matching obstruction for half time. No full-dimension or positive-area assertion is made.

## Appendix A. Non-σ-finiteness at the three lower-bound exponents

**Theorem A.** Under the hypotheses of Theorem 1, each set there has the following property at its indicated exponent $d_*$.

| Set being covered | $d_*$ |
| --- | --- |
| The launch speeds in part (a), for each $a$ and $\varepsilon>0$ | $3/5$ |
| $U\cap P_d(F)$ in part (b), for each allowed $U$ | $8/5$ |
| $Q_d(F,G)$ in part (c), for each pair of targets | $6/5$ |

In every countable cover of the set, some member has infinite $d_*$-dimensional Hausdorff outer measure. In particular the restriction of $\mathcal H^{d_*}$ to the set fails to be $\sigma$-finite. These conclusions concern the exponents in the lower bounds. The exact dimensions remain undetermined here.

The improvement comes from keeping the factor two in each parameter subdivision of §4. The tracking accuracy, admissible targets and orbits used in the proof of Theorem 1 stay the same.

### A.1. A vanishing inverse coefficient

Use the notation of Lemma 4, in particular $s=3/5$, $D_0=A^s C\ge1$, $\delta_n=\rho(L^n q_x,L^n q_y)^s$ and $G_n$ for the current parameter gap. We claim that for every $\epsilon>0$ there is $r_0>0$ such that

$$
 \rho(q_x,q_y)\le r_0
 \quad\Longrightarrow\quad
 |x-y|\le\epsilon\,\rho(q_x,q_y)^s.                                   \tag{A1}
$$

This holds uniformly over all parameters and all realizations of the corresponding words. At every step, including steps with different digits,

$$
 \delta_{n+1}\le D_0(n+1)\delta_n .
$$

Choose $N\ge1$ so that $D_0(n+1)\le\epsilon 2^n$ for every $n\ge N$. Taking $r_0^s<1/(D_0^N N!)$ makes $\delta_0,\ldots,\delta_N$ strictly smaller than one. The window separation in §2 forces the first $N$ digits to agree.

If (A1) failed, $G_0>\epsilon\delta_0$. As long as the preceding digits agree, both parameters have the same nominal history and use the same alphabet. For a common current digit $i$ we have

$$
 G_{n+1}=2p_i G_n,\qquad \delta_{n+1}\le p_i\delta_n .
$$

It follows inductively that $G_n>\epsilon 2^n\delta_n$ through step $N$. At any $n\ge N$ where this inequality holds, a disagreement would give $1\le\delta_n$ or $1\le\delta_{n+1}$. Either implies

$$
 1\le D_0(n+1)\delta_n\le\epsilon 2^n\delta_n<G_n\le1 .
$$

Thus the digits always agree, and the same strict inequality persists. But $G_n\ge2^n G_0$ with $G_0>0$, contradicting $G_n\le1$. This proves (A1). The [finite-prefix and induction estimates](../../lean/ThreeBody/SitnikovSize/FineTrackDecode.lean) and [geometric inverse estimate](../../lean/ThreeBody/SitnikovSize/FineTrackInverse.lean) apply to arbitrary realizations.

### A.2. Small preimages of covering sets

Let $I=[0,1)$, let $J=I$ or $I^2$ as appropriate, and choose a realization $f(u)$ for each $u\in J$ as in §6. For (a) the values of $f$ are speeds. For (b) and (c) work first in the launch section. Write $r$ for the distance between two selected values. The following estimates hold uniformly as $r\downarrow0$.

* On the fixed-date launch slice, where speed varies, the parameter gap is $o(r^s)$.
* In the entry family with varying date, the date parameter gap is at most $r/\eta$, and the word parameter gap is $o(r^s)$.
* For two independent words the forward parameter gap is $O(r^s)$ and the reversed parameter gap is $o(r^s)$.

Indeed, where the entry duration is bounded by $B$, the two landed points have truncated distance at most $L_0(3B)^{5/3}r$. In the two-word family the prepended zero digit gives the bound $a_0r$ in each direction since reversal is an isometry. In either case a bound $Kr$ permits the use of (A1) with coefficient $\epsilon/K^s$ for $r\le r_0/K$. The first coordinate of the two-word family already has the fixed coefficient of Lemma 4 after the entry step.

Consequently, for every $\epsilon>0$ there is $\delta>0$ such that any set $V$ of diameter $r\le\delta$ satisfies

$$
 \lambda^*(f^{-1}V)\le\epsilon r^{d_*},                               \tag{A2}
$$

where $\lambda^*$ denotes Lebesgue outer measure in the parameter space. If the preimage is nonempty, use any one of its points as center. For (a) an interval of radius $\epsilon r^s/2$ suffices. For (b) take a rectangle with half-widths $r/\eta$ and $\epsilon\eta r^s/4$. For (c) let $K_1>0$ be the fixed forward coefficient and use half-widths $K_1r^s$ and $\epsilon r^s/(4K_1)$. These choices also handle sets of diameter zero. See the [interval and rectangle estimates](../../lean/ThreeBody/SitnikovSize/FineTrackRectangle.lean).

If $\mathcal H^{d_*}(B)<\infty$, cover $B$ by countably many sets of diameter at most $\delta$. Sum (A2) and take the infimum over these covers. With the diameter-power convention for Hausdorff outer measure used in the formalization this yields

$$
 \lambda^*(f^{-1}B)\le\epsilon\,\mathcal H^{d_*}(B).
$$

Since $\epsilon$ was arbitrary, the preimage has zero outer measure. A countable cover of $f(J)$ by such sets would imply $\lambda^*(J)=0$, whereas $\lambda^*(J)=1$. This [cover argument](../../lean/ThreeBody/SitnikovSize/FineTrackCover.lean) needs no measurability of $f$ or of the covering sets. The lemma [`NonSigmaFinite.not_sigmaFinite`](../../lean/ThreeBody/SitnikovSize/FineTrackCover.lean) also rules out $\sigma$-finiteness of the restricted measure. Indeed, intersecting a countable measurable exhaustion of finite restricted measure with the set itself would give the excluded cover.

### A.3. Physical initial states

For parts (b) and (c), cover the launch section by countably many neighbourhoods $U_j$ on which evaluation $\Psi_d$ admits a Lipschitz inverse onto the section chart, with constant $K_j$. Such a cover exists by transversality and second countability as in §2. For every physical set $B$,

$$
 \mathcal H^{d_*}(U_j\cap\Psi_d^{-1}B)
 \le K_j^{d_*}\,\mathcal H^{d_*}(B).
$$

Indeed the inverse is applied only on $B\cap\Psi_d(U_j)$. A countable cover of the physical image by sets of finite measure would thus give a countable cover of the section family by sets of finite measure, contradicting §A.2. This [local argument](../../lean/ThreeBody/SitnikovSize/FineTrackChart.lean) allows distinct visits by the same solution. The observation-date and sign identities in §6 put the resulting families inside the required physical sets. This proves Theorem A. $\square$

The [speed and open-set proofs](../../lean/ThreeBody/SitnikovSize/FineTrackLocal.lean) and [two-word proof and combined statements](../../lean/ThreeBody/SitnikovSize/FineTrackTheorem.lean) concern exactly the sets of Theorem 1. The combined declarations are `critical_measures`, `tilted_measures` and `kepler_measures` in `ThreeBody.SitnikovSize.FineTrack`.

## Verification and attribution

The combined Lean declarations are `tracking_bounds`, `tilted_tracking`, `kepler_tracking` and `sharp_half` in [`ThreeBody.SitnikovSize.Tracking`](../../lean/ThreeBody/SitnikovSize/TrackingTheorem.lean).

The [verification instructions](README.md#verification-and-attribution) use the repository's pinned Lean 4.37.1 and mathlib versions. These four declarations and the three combined declarations of Theorem A depend only on `propext`, `Classical.choice` and `Quot.sound`. The historical comparisons and the additional deductions identified as such are arguments in prose.

[zh3nggg](https://github.com/zh3nggg) set the research direction and standards. GPT (OpenAI, via Codex) developed the tracking argument, wrote the new Lean modules and text, and carried out literature searches and verification checks. The proof uses [earlier TROIKA work](https://github.com/zh3nggg/troika-three-body/tree/99378879da15a415eade2b28ef39a3bc2be80600/lean/ThreeBody) developed with assistance from Claude (Anthropic), including the gate construction and two-sided realization. The [repository's attribution record](../../atlas/README.md) distinguishes those contributions. This work has had no external human peer review.
