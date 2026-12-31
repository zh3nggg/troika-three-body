# Past and future on one compact family of Sitnikov motions

**[zh3nggg](https://github.com/zh3nggg) · 31 December 2026 · Grade L for Theorems 1 and 2 · AI-assisted, no external peer review**

[Verification and attribution](README.md#verification-and-attribution) · [Local families in Lean](../../lean/ThreeBody/SitnikovSize/TwinTheorem.lean) · [Observation windows in Lean](../../lean/ThreeBody/SitnikovSize/TwinCalendar.lean) · [Physical-time estimates](profiles.md)

## Abstract

For every elliptic eccentricity $0<e<1$ we construct a compact family of Sitnikov motions on which past and future can be prescribed independently in every nonempty relatively open set. Within each such set, specifying both positive-end time fractions on doubly oscillatory motions leaves Hausdorff dimension greater than $6/5$. Specifying one fraction and parabolic escape of either sign in the other direction leaves dimension greater than $3/5$. All four sign pairs of double parabolic escape occur. We can also prescribe the exact numbers of crossings before escape once these numbers are sufficiently large. On the same family a typical motion in the sense of Baire category exhibits every pair of fractions along subsequences of arbitrarily long prescribed observation windows. The proof localizes the earlier two-sided timing construction by compactness, without assuming a unique realization for each itinerary.

## 1. The compact family

At absolute date $d$, write $z(t),v(t)$ for height and velocity at elapsed time $t$. We use the normalized elliptic Sitnikov equation

$$
\dot z=v,\qquad \dot v=-\frac{z}{(z^2+c(d+t))^{3/2}},\qquad
c(u)=\left(\frac{1-e\cos E(u)}{2}\right)^2,\quad E(u)-e\sin E(u)=u.
$$

A marked upward crossing $p=(a,u)\in\Sigma=\mathbb R\times(0,\infty)$ means height zero and speed $u$ at absolute date $a$. Write $\Psi_d p$ for its state at date $d$, and $v_*(a)$ for the critical speed separating return from escape. At $v_*(a)$ the motion escapes upwards with limiting speed zero.

Given the state $x$ at date $d$, a time direction $\delta\in\{+1,-1\}$, a spatial sign $\sigma\in\{+1,-1\}$ and $H,V,T>0$, set

$$
D_{\delta,\sigma}(T)=\frac{1}{T}\operatorname{Leb}
\{t\in(0,T]\mid \sigma z(\delta t)>H,\ |v(\delta t)|<V\}.
$$

We suppress $x,d,H,V$ in this notation. In each time direction use the following two conditions.

* $P_\sigma$ means $\sigma z(\delta t)\to+\infty$ and $v(\delta t)\to0$.
* $O_\theta$, $0\le\theta\le1$, means there are arbitrarily late zeros and unbounded excursions in absolute height in that direction, and for every $H,V>0$ the two fractions $D_{\delta,+}(T),D_{\delta,-}(T)$ tend to $\theta,1-\theta$ as $T\to\infty$.

The spatial signs refer to the original height even when looking into the past. Endpoint fractions still require oscillation.

**Theorem 1.** Fix $0<e<1$ and a lower bound $L>0$. There exist a nonempty compact $Y\subset[-\pi/2,\pi/2]\times(0,\infty)$ and $3/5<s<1$ with the following properties.

1. For each marked crossing in $Y$, the next zero in either time direction, if present, is at least $L$ units of time away. Some $p=(a,u)\in Y$ has no other zero and is parabolic in both directions, with $u=v_*(a)=v_*(-a)$.
2. At every absolute date $d$, $\Psi_d$ is one-to-one on $Y$. Put $X_d=\Psi_d(Y)$. In **every nonempty relatively open subset** $U$ of $X_d$, the sets of states satisfying the indicated pair of conditions obey the following bounds for every independent choice of $\sigma,\tau\in\{+1,-1\}$ and $\alpha,\beta\in[0,1]$.

| Future | Past | Within $U$ |
|---|---|---|
| $P_\sigma$ | $P_\tau$ | Nonempty |
| $O_\alpha$ | $P_\tau$ | $\dim_H\ge s$ |
| $P_\sigma$ | $O_\beta$ | $\dim_H\ge s$ |
| $O_\alpha$ | $O_\beta$ | $\dim_H\ge 2s$ |

3. Count zeros from the marked crossing, excluding the crossing itself. In each nonempty relatively open part of $Y$ there is $k\ge0$ such that in every parabolic direction one may prescribe any exact count at least $k$. The two counts may be chosen independently, and the same bounds hold with the signs fixed by those counts. The future sign for $m$ zeros is $(-1)^m$, the past sign for $n$ zeros is $-(-1)^n$. On all of $Y$ one can take $k=0$.

The count refinement transfers to a physical patch by using its marked crossings. Both $Y$ and $s$ may depend on $e,L$. The relative topology matters. For example, at a crossing fixed at date zero, symmetry forces $\beta=1-\alpha$ whenever the future condition $O_\alpha$ and the past condition $O_\beta$ both hold. Indeed $D_{-,+}(T)=D_{+,-}(T)$ at such a crossing. Here $a$ varies within one marked interval while $d$ is arbitrary and fixed for the whole family.

The proof also works for a Lipschitz, even, $2\pi$-periodic $c$ satisfying $0<m\le c\le M$ with a [pair of gates](../../lean/ThreeBody/SitnikovGates.lean). These are dates $a_-<a_+$ with $a_+\equiv-a_-\pmod{2\pi}$ and a common upward speed which returns at $a_-$ and escapes at $a_+$. Replace the marked interval by $J=[a_-,a_+]$. The [Kepler gates](../../lean/ThreeBody/SitnikovOscillation.lean) give $J=[-\pi/2,\pi/2]$ throughout the elliptic range.

## 2. A typical motion on this family

Write $\mathbf D(T)=(D_{+,+},D_{+,-},D_{-,+},D_{-,-})(T)$. The limits in Theorem 1 concern specified subsets of $X_d$. The following statement describes a dense $G_\delta$ of motions in $Y$.

**Theorem 2.** After choosing the family in Theorem 1, prescribe countably many sequences of closed intervals of observation lengths

$$
[A_{i,n},B_{i,n}],\qquad A_{i,n}\le B_{i,n},\qquad
A_{i,n}\longrightarrow+\infty\quad(n\to\infty)
$$

for each $i$. There is a dense $G_\delta$ subset of $Y$ consisting of motions oscillatory in both directions with the following property. For each such motion, each $i$ and each $(\alpha,\beta)\in[0,1]^2$, some strictly increasing sequence $n_j$ satisfies

$$
\sup_{A_{i,n_j}\le T\le B_{i,n_j}}
\left\|\mathbf D(T)-(\alpha,1-\alpha,\beta,1-\beta)\right\|_\infty
\longrightarrow 0.
$$

The limit is taken as $j\to\infty$. The same $n_j$ works for every fixed observation date $d$ and every fixed $H,V>0$. The convergence need not be uniform in these three parameters. Since $\Psi_d|_Y$ is a continuous injection from a compact set to the plane, the image of this dense $G_\delta$ is a dense $G_\delta$ in $X_d$.

For example, one can take $[n,\exp(\exp n)]$. Every length in a selected interval must pass the four tests. These intervals specify possible **durations** of an observation based at $d$. Taking singleton intervals $[n,n]$ gives the full square of joint accumulation values for the two positive-end fractions, since both lie in $[0,1]$. Thus the union of all convergent two-sided profiles is meagre relative to $X_d$ even though each profile has the dimension bound of Theorem 1 in every patch.

## 3. Localizing the two-sided code

Let $\tau(p)$ be the first return time, $F(p)$ the next upward launch after reflecting the physical state, and $\mathcal R(a,u)=(-a,u)$. If $Z_p,W_p$ are height and velocity measured from the launch, then

$$
(Z_p,W_p)(\tau(p)+t)=-(Z_{Fp},W_{Fp})(t),\qquad
(Z_p,W_p)(-t)=(-Z_{\mathcal R p}(t),W_{\mathcal R p}(t)).
$$

Every iterate below requires actual returns up to that iterate. Put $W=|J|$ and $R=2\pi K$ for a sufficiently large integer $K$. A digit $i\in\mathbb N$ means that the launch returns and

$$
|\tau(p)-R(i+1)|\le W. \tag{1}
$$

The symbol at step $j$ concerns $F^j p$. A paired word $w\in(\mathbb N^2)^{\mathbb N}$ is read at $p$ when the first coordinates are read at $p$ and the second at $\mathcal R p$.

We use two existing inputs.

* Every paired word has a realization with marked date in $J$ by [two-sided realization](../../lean/ThreeBody/SitnikovSize/Both.lean), using sufficiently separated crossing years. Choose $K$ large enough that $R-W>L$, $R\ge2W+2$, and the return and coding estimates below apply. [Slow launches](../../lean/ThreeBody/SitnikovTwoSided.lean) below a fixed positive speed have a uniform upper bound on return time. Take $R-W$ larger than that bound. Since returning speeds have a [uniform upper bound](../../lean/ThreeBody/SitnikovConstraint.lean), a compact box $C\subset\Sigma$ contains realizations of all paired words.
* If $p_j\to p$ and the paired words read at $p_j$ agree eventually with $w$ in each fixed digit, then $p$ reads $w$. Indeed (1) bounds the return time for each fixed digit. A bounded sequence of return times cannot converge to a nonreturning launch. Continuity of the first return on its domain passes that digit to the limit, and induction gives the assertion in both directions. See [the limit lemma](../../lean/ThreeBody/SitnikovSize/CrossEntry.lean).

A cylinder consists of all words with one fixed finite prefix. Say that a set of launches carries a cylinder if every word in it has some realization in the set.

**Compact localization lemma.** There is a compact $Y\subset C$ which realizes every paired word and whose every nonempty relatively open subset carries a cylinder.

**Proof.** For a compact $A\subset C$, the words realized in $A$ form a closed set in the product of the discrete alphabets. If every finite prefix of $w$ occurs in $A$, choose a realization for each prefix and use a convergent subsequence and the limit lemma. Consequently, if $A\cup B$ carries a cylinder, either $A$ carries it or $B$ carries a subcylinder. In the latter case choose a word missed by $A$ and shrink the cylinder around that word. This argument iterates over finite compact covers.

Let $Y$ consist of the points of $C$ whose every relative neighbourhood in $C$ carries some cylinder. It is closed. For any compact $A\subset C$ carrying a cylinder and any word $w$ in that cylinder, we claim that $w$ has a realization in $A\cap Y$. Otherwise its compact set of realizations in $A$ admits a finite cover by relatively open sets in $C$ whose closures carry no cylinder. Their complement in $A$ is compact and misses $w$, so it misses a subcylinder about $w$. The finitely many closures must carry that subcylinder between them, a contradiction. Taking $A=C$ proves full realization in $Y$. For $p\in Y$ take a compact relative neighbourhood $A$ in $C$ inside the given neighbourhood of $p$. It carries a cylinder by definition, and the claim puts every word of that cylinder in $A\cap Y$. $\square$

The [formal proof](../../lean/ThreeBody/SitnikovSize/TwinLocal.lean) uses compact induction along successively longer prefixes. This is a general compactness argument. It requires neither uniqueness of realization nor shrinking of the sets of launches with a common prefix.

Each $p\in Y$ can be approximated by launches reading paired words. Hence any first return at $p$ or $\mathcal R p$ takes at least $R-W$ by continuity. Since $R-W>W$, two different dates in $J$ cannot both mark zeros of one such motion. Equal states at date $d$ give the same physical solution by uniqueness. Their marked dates and speeds then agree, proving injectivity on $Y$.

## 4. Stopping either itinerary and retaining dimension

Fix a nonempty relative patch of $Y$. Inside it choose a compact subset carrying a cylinder, by first shrinking the patch about one point and taking its relative closure. Write $k$ for the prefix length. For $Y$ itself choose the empty prefix.

**Finite stops.** On either side choose an infinite continuation or a stop after any specified number $m\ge k$ of returns. For a finite stop keep the first $m$ digits fixed and let digit $m$ tend to infinity. Do this independently on the two sides, taking one convergent subsequence in the chosen compact set. All fixed digits preceding a stop pass to the limit as above. At the stop the next flight durations diverge. Continuity excludes a finite return, and [openness of hyperbolic escape](../../lean/ThreeBody/SitnikovConstraintOpen.lean) excludes a nonzero terminal speed. Thus the stop is parabolic. On any side left infinite the entire prescribed word passes to the limit. See [the independent cuts](../../lean/ThreeBody/SitnikovSize/TwinLimit.lean).

The two reflection formulas give the signs in Theorem 1. Stopping both sides at zero on $Y$ gives the asserted critical launch, since the nonreturning, zero-terminal-speed launch at a given date is exactly the critical one. This argument does not locate its date more precisely within $J$.

**Infinite continuations.** Here we invoke the quantitative parts of the [physical-time construction](profiles.md), specifically Lemmas 5–9. We recall what the estimates supply, since an estimate on a global level set alone would not give the local assertion.

1. For $\rho(p,q)=\min(1,\|p-q\|_\infty)$ and two returns with the same digit $i$ there is an $A\ge1$ independent of $i$ such that
   $$
   \rho(Fp,Fq)\le A(i+1)^{5/3}\rho(p,q).
   $$
2. There is one $s\in(3/5,1)$ for this choice of windows. For each $\theta\in[0,1]$ there is a family of words indexed by $x\in[0,1)$, with an initial digit zero included, such that every realization $p_x$ gives $O_\theta$. For any two realizations,
   $$
   |x-x'|\le C_\theta\,\rho(p_x,p_{x'})^s .
   $$
   This is the [profile code with the entry flight](../../lean/ThreeBody/SitnikovSize/NeighbourJoint.lean). The initial zero denotes a flight in the first time window.
3. For every $E\subset\Sigma$ the [evaluation estimate](../../lean/ThreeBody/SitnikovSize/Section.lean) gives $\dim_H\Psi_d(E)\ge\dim_H E$.

On each infinite side extend its fixed prefix to an even length $\ell\ge k$ and append the family in item 2. A finite change of the time origin leaves the limiting fractions unchanged. Even parity preserves the sign. Use $\theta=\alpha$ on the forward side and $\theta=1-\beta$ on the reversed side, because reversal changes the sign of height.

By item 1 the finite prefix costs at most the factor

$$
\left(\prod_{j<\ell}A(i_j+1)^{5/3}\right)^s
$$

in the inverse estimate of item 2. Reversal is an isometry. With one infinite side and one stop we may therefore choose a realization for each $x$ in the prescribed patch and recover $x$ by an $s$-Hölder map on the chosen set. With two infinite sides we recover $(x,y)$ by such a map onto $[0,1)^2$. The Hausdorff dimension inequality for Hölder images gives $s$ and $2s$ respectively as lower bounds. For the mixed case we apply this estimate **after** taking the stop, so no semicontinuity of dimension under limits of sets is needed. See [finite prefixes](../../lean/ThreeBody/SitnikovSize/TwinProfile.lean) and [mixed families](../../lean/ThreeBody/SitnikovSize/TwinMixed.lean).

Finally pull a relatively open patch of $X_d$ back to $Y$ and apply item 3. Each sign is available by choosing a sufficiently large count of the required parity. This proves Theorem 1. $\square$

## 5. Proof of Theorem 2

We first use the observation date $d=0$. Fix two target fractions and fixed $H,V,\varepsilon>0$. Put $\theta_+=\alpha$ and $\theta_-=\beta$. For each direction require the two strict lower bounds

$$
D_{\delta,+}(T)>\theta_\delta-\varepsilon,\qquad
D_{\delta,-}(T)>1-\theta_\delta-\varepsilon. \tag{2}
$$

The fractions sum to at most one in each direction. Thus (2) also gives the upper bounds with error $\varepsilon$.

**Openness for an entire interval.** For fixed $T>0$, time spent in an open sector is lower semicontinuous in the initial state. If the time exceeds a given bound, take a compact subset of the visiting times with measure still exceeding it. Joint continuity of the flow keeps this compact set of times inside the sector for all sufficiently close initial states. Changing $T$ to $T'$ changes the unnormalized time by at most $|T-T'|$. Consequently (2) defines an open condition on the state and $T>0$ jointly. By compactness, requiring it at every $T$ in a fixed closed interval of positive lengths gives an open condition on the state. The [fixed-time estimate](../../lean/ThreeBody/SitnikovSize/TwinOpen.lean) and [extension to compact intervals](../../lean/ThreeBody/SitnikovSize/TwinWindows.lean) avoid any regularity assumption on visits to the boundary of the sector.

Fix a schedule $i$ and a lower bound $N$ on the index. The union over $n\ge N$ with $A_{i,n}>0$ of the conditions (2) throughout $[A_{i,n},B_{i,n}]$ is [open and dense](../../lean/ThreeBody/SitnikovSize/TwinWindows.lean) on $Y$. Indeed the motions with the specified pair of limiting fractions are dense by Theorem 1. Each such motion satisfies (2) at every sufficiently large observation length, so it belongs to the union however fast $B_{i,n}$ grows.

**Simultaneous choices.** Intersect these open dense sets over the schedules, over a countable dense set of target pairs and over integers $j\ge1$ with $N=H=j$ and $V=\varepsilon=1/j$. For each point of this intersection, fix a schedule and a target pair. At stage $j$ choose a pair within $1/j$ and a successful index $n\ge j$. Extract a strictly increasing subsequence. For each fixed $H,V>0$ the two sectors in each direction eventually contain their stage-$j$ counterparts. Their lower bounds therefore persist, and the sum bound gives errors at most $2/j$ for all observation lengths in the selected intervals. This proves [simultaneous approximation](../../lean/ThreeBody/SitnikovSize/TwinBaire.lean) at date zero.

We may also impose oscillation in both directions on a dense $G_\delta$. For each integer $k$ require a flight of index at least $k$ and duration greater than $k$. This is open on the launch section, since it is a union of strict tests on actual finite returns. It is dense in $Y$ by Theorem 1. Impose it also at the reversed launch and intersect over $k$. The [return characterization](../../lean/ThreeBody/SitnikovConstraintMotion.lean) gives oscillation in both directions.

Moving the observation date from zero to $d$ translates each time interval of integration. Its symmetric difference with the original interval has length at most $2|d|$. Hence the change of any fraction is at most $2|d|/T$, uniformly on a selected window with $T\ge A_{i,n_j}>0$. The same subsequence works at every fixed date. The Baire theorem on the compact metric space $Y$ makes the [countable intersection](../../lean/ThreeBody/SitnikovSize/TwinHistory.lean) dense. $\square$

## 6. Relation to earlier results

The coexistence of different final motions has classical antecedents. For sufficiently small positive eccentricities, Alekseev's *Quasirandom dynamical systems III* gives intersections of past and future classes, controlled zero times and density of combinations on the indicated part of a symbolic image. See [Corollary 6](https://www.mathnet.ru/php/getFT.phtml?jrnid=sm&paperid=3540&what=fullteng#page=25), [Theorem 8, formula (171)](https://www.mathnet.ru/php/getFT.phtml?jrnid=sm&paperid=3540&what=fullteng#page=29), [Corollary 11](https://www.mathnet.ru/php/getFT.phtml?jrnid=sm&paperid=3540&what=fullteng#page=33) and the [Sitnikov application in Theorem 9](https://www.mathnet.ru/php/getFT.phtml?jrnid=sm&paperid=3540&what=fullteng#page=38). In particular, past and future parabolic stops and the density of mixed behaviours have precedents in this setting.

For the full range $0<e<1$, TROIKA's [earlier proof of the sixteen combinations of final motions](../../lean/ThreeBody/ShiftMotions.lean) already contains the compactness argument for a first flight tending to infinity with a prescribed recurrent opposite side. It also gives a doubly parabolic orbit by launching at the critical speed at date zero. Here the two cuts can occur at independently chosen indices in a local cylinder, and each infinite continuation survives the cut.

The [earlier timing construction](../../lean/ThreeBody/SitnikovTwoSided.lean) supplies paired words for every elliptic eccentricity. The [profile theorem](profiles.md) already gives a global dimension bound above $6/5$ for each prescribed pair, along with stronger one-direction estimates. We use its coding estimates to put the two-sided bounds and the mixed parabolic bounds in **every relative patch of a common compact family**. The exponent comes from that earlier work. Full dimension of the entire doubly oscillatory set for a Baire generic eccentricity in an open set accumulating at zero is a different result of [Gorodetski and Kaloshin, Theorem 2](https://arxiv.org/pdf/2610.25750v1#page=7).

The category argument has a general precedent in the accumulation criterion for sequences of continuous maps in [Winkler, §2](https://pcwww.liv.ac.uk/~karpenk/JournalUDT/vol05/no1/92Winkler10-1.pdf#page=2). For generic irregularity from dense sets with different limiting behaviour see [Carvalho and Varandas, Theorem A](https://arxiv.org/pdf/2107.01200#page=3). Here dense convergence for every target and semicontinuity of the four physical sector tests give simultaneous control over whole prescribed intervals of observation lengths. The argument requires no invariant measure on $Y$. For a continuous-time comparison, [Huang, Tian, Wang and Zhao, §4.2](https://arxiv.org/pdf/2610.18148#page=21) control empirical measures on whole time intervals in their construction of saturated sets for flows. Their intervals are part of the construction. In Theorem 2 the observer specifies the sequences of intervals in advance.

The family is selected inside the launch section. We do not assert invariance, a product decomposition, uniqueness of coding, or a corresponding estimate on every open set meeting both the forward and backward oscillation boundaries. These arguments do not determine the exact dimensions of the mixed sets or of the typical set in Theorem 2.

## 7. Formal statements

The namespace is `ThreeBody.SitnikovSize.Twin`. The two stages can be checked separately.

| Statement | Lean source |
|---|---|
| Theorem 1 for symmetric systems with gates and for the elliptic law | [`twin_families`, `kepler_twin`](../../lean/ThreeBody/SitnikovSize/TwinTheorem.lean) |
| The launch family, exact counts and physical signs | [`carrier`](../../lean/ThreeBody/SitnikovSize/TwinCarrier.lean), [`Carrier.bounds`](../../lean/ThreeBody/SitnikovSize/TwinMixed.lean), [`spectrum.physical`](../../lean/ThreeBody/SitnikovSize/TwinPlane.lean) |
| Theorem 2 for any family satisfying the local bound | [`history_schedules`](../../lean/ThreeBody/SitnikovSize/TwinHistory.lean), [`spectrum_calendars`](../../lean/ThreeBody/SitnikovSize/TwinCalendar.lean) |
| Both theorems with one choice of $Y,s$ | [`twin_history`, `kepler_history`](../../lean/ThreeBody/SitnikovSize/TwinCalendar.lean) |

The count refinement on physical patches follows from the launch count statements, injectivity and the evaluation estimate. The formal category statement gives a dense $G_\delta$ on the launch family. Its transport by the compact homeomorphism and the meagreness observation in §2 are deductions in the text.

[zh3nggg](https://github.com/zh3nggg) set the direction and research standards. GPT (OpenAI, via Codex) developed the localization and window arguments, the new Lean modules and this text, and carried out literature searches and verification checks. The [earlier code](https://github.com/zh3nggg/troika-three-body/tree/99378879da15a415eade2b28ef39a3bc2be80600/lean/ThreeBody) developed with assistance from Claude (Anthropic) provides the gates and two-sided realization. The [attribution record](../../atlas/README.md) describes the contributions. This work has had no external human peer review.
