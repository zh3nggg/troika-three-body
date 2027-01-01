# Weighted occupation in the elliptic Sitnikov problem

**[zh3nggg](https://github.com/zh3nggg) · Research draft · AI-assisted, no external peer review**

[Verification and attribution](README.md#verification-and-attribution) · [Lean statement](../../lean/ThreeBody/SitnikovSize/KernelInterpolation.lean) · [Optimal error](../../lean/ThreeBody/SitnikovSize/KernelTheorem.lean) · [Binary tests](../../lean/ThreeBody/SitnikovSize/KernelCriterion.lean)

## Abstract

At each observation, an observer assigns nonnegative weights of total mass one to finitely many unit cells of elapsed time. Which sequences of observations allow arbitrary row-by-row prescriptions of complementary occupation fractions in the two far, slow sectors? When the weights change little under a one-step translation, the answer is exactly that **almost all of each row's mass can be assigned to disjoint sets of cells**. Pairwise small overlaps do not suffice. For any requested sequence we compute the optimal asymptotic error from finite signed combinations of the rows. A Baire typical binary sequence has the largest possible error. We also characterize the translation hypothesis itself by testing just two neighboring readings of binary time signals. For every $0<e<1$ the realizations lie on local compact sets of doubly oscillatory motions of Hausdorff dimension greater than $6/5$.

## 1. Two ways to prescribe an observation

At date $d$ the Sitnikov motion with state $x$ has height and velocity $z(t),v(t)$ at elapsed time $t\in\mathbb R$. Thus $(z(0),v(0))=x$ and

$$
\dot z=v,\qquad \dot v=-\frac{z}{(z^2+c(d+t))^{3/2}},\qquad
c(u)=\left(\frac{1-e\cos E(u)}{2}\right)^2,\quad E(u)-e\sin E(u)=u.
$$

Write $m=((1-e)/2)^2$. For fixed $H,V>0$ the two signals are

$$
g_\pm(k)=\operatorname{Leb}\{t\in(k,k+1]\mid \pm z(t)>H,\ |v(t)|<V\},
\qquad k\in\mathbb Z.
$$

The data are rows $w_n\colon\mathbb Z\to[0,1]$ of finite support and total mass one, indexed by $n\in\mathbb N$. Define

$$
L_n^i(f)=\sum_k w_n(k)f(k+i),\qquad L_n=L_n^0,\qquad
v_n=\frac12\sum_k |w_n(k-1)-w_n(k)|.
$$

We call $v_n\to0$ the **Reiter condition**. Uniform weights on consecutive cells of length $a_n$ have $v_n=1/a_n$ regardless of their location. Neither nestedness nor monotone growth of support is required.

* A **row prescription** $b_n\in[0,1]$ asks for the values $b_n,1-b_n$ at observation $n$.
* A **time signal** $f\colon\mathbb Z\to[0,1]$ asks for the values $L_n^i(f),L_n^i(1-f)$ when the row is translated by $i$ cells.

In each case measure the larger of the two absolute errors of $L_n^i(g_+),L_n^i(g_-)$. An error bound $q$ means at most $q+\varepsilon$ for every $\varepsilon>0$ and all sufficiently large $n$. An exact prescription has $q=0$. In particular the weighted time outside the two sectors then tends to zero.

We use the [local realizations of the moving interval theorem](moving-windows.md). For each $0<e<1$ fix an exponent $3/5<s<1$ and nested nonempty compact sets $Y_L$ of upward launches, marked by their dates and speeds. The first return in either time direction, when present, takes at least $L$ on $Y_L$. A realization consists of compact sets $C_j\subset Y_0$ of doubly oscillatory launches with $\dim_H C_j\ge2s$. Their images under the map $\Psi_d$ taking a launch to its state at date $d$ also have dimension at least $2s$. Every nonempty relatively open part of each $Y_L$ contains an entire $C_j$, and likewise for the images at each date. The $C_j$ may depend on the weights and prescription. They work for **every** $d,H,V$ and fixed $i\in\mathbb Z$, uniformly over $x=\Psi_d p$ for $p$ in each fixed $C_j$. The cutoff in $n$ may depend on $j,d,H,V,i,\varepsilon$.

## 2. Results

**Theorem 1 (independent prescriptions).** Assume $v_n\to0$. The following three conditions are equivalent.

1. For every $b\in[0,1]^\mathbb N$ there is an exact local realization of the row prescription $b$.
2. For every binary $b$ there is one orbit and one choice of $d,H,V,i$ with $L_n^i(g_+)-b_n\to0$.
3. There exist pairwise disjoint sets $E_n\subset\mathbb Z$ such that $w_n(E_n)\to1$.

Here $w_n(E)=\sum_{k\in E}w_n(k)$. A fixed collection of sets in condition 3 works for all prescriptions. Condition 2 implies condition 3 for arbitrary rows.

**Theorem 2 (optimal error).** Assume $v_n\to0$. Let $\Lambda_N$ be the set of real sequences $\lambda$ supported on a finite subset of $[N,\infty)\cap\mathbb N$, with $\sum_n|\lambda_n|\le1$. The optimal error of a row prescription $b$ is

$$
q(b)=\lim_{N\to\infty}\ \sup_{\lambda\in\Lambda_N}
\left\{\sum_n\lambda_n b_n
-\sum_k\left(\sum_n\lambda_n w_n(k)\right)_+\right\}.
\tag{1}
$$

There is a local realization attaining $q(b)\in[0,1/2]$. Even a bound $q\ge0$ on the positive-sector error alone for one orbit and one choice of $d,H,V,i$ implies $q\ge q(b)$. The largest possible value is

$$
Q=\frac12\left(1-\lim_{N\to\infty}
\inf_{\lambda\in\Lambda_N,\ \|\lambda\|_1=1}\left\|\sum_n\lambda_n w_n\right\|_1\right).
\tag{2}
$$

In fact $q(b)=Q$ for a residual set of $b$ in the product space $\{0,1\}^{\mathbb N}$. The formula for $Q$ and this Baire category assertion hold for the numerical quantity (1) without the Reiter hypothesis. The proof of Theorem 1 will show that condition 3 is equivalent to $Q=0$.

**Theorem 3 (two adjacent readings).** For arbitrary rows the following conditions are equivalent.

1. $v_n\to0$.
2. Every time signal $f$ has an exact local realization.
3. For each binary time signal $f$ and $\varepsilon>0$, for every sufficiently large $n$ one can fit both readings $i=0,1$ of both sectors within $\varepsilon$ at observation $n$ on a common orbit, at a common date and with common cutoffs satisfying $V>0$ and $H\ge V+2/m$.

In condition 3 the orbit, date and cutoffs can be selected afresh at every $n$. Thus failure of the Reiter condition gives one fixed binary signal and a positive error on infinitely many rows, even with this freedom.

### A sequence defeating every test of bounded size

Here is a consequence of the formulas. In batch $r=1,2,\ldots$, take $r$ consecutive disjoint intervals of $r$ cells each and one more interval equal to their union. Use one uniform row on each interval, and place distinct batches on disjoint cells. These are Reiter rows. The overlap $\sum_k\min(w_i(k),w_j(k))$ of any two distinct rows in a late batch is at most $1/r$.

For any fixed $p$, arbitrary prescriptions on at most $p$ rows from a batch admit a signal with error at most $p/r$. Give each selected small interval its prescribed value and set the unused cells to the value requested on the union, if selected. But putting zero on every small interval and one on every union forces error at least $1/2$, because the union reading is the mean of the small readings. The constant signal $1/2$ attains the upper bound. This illustrates the difference between independent finite tests and a single asymptotic prescription. The example is an elementary deduction.

## 3. From moving intervals to weighted observations

### 3.1 Sufficiency in Theorem 3

For $0\le f\le1$ let $F(t)$ be the signed cumulative length from $0$ to $t$ of the set $\bigcup_k(k,k+f(k)]$. It is nondecreasing and $1$-Lipschitz. Its increment on cell $k$ equals $f(k)$. Choose integers $a_n\to\infty$ with $a_nv_n\to0$. Apply [the moving interval theorem](moving-windows.md) to $F$ and the family

$$
(k,k+a_n],\qquad k\in\operatorname{supp}w_n,\quad n\in\mathbb N.
$$

Only finitely many of these intervals have length below any fixed bound. On the resulting local realization the mean of $g_+-f$ on each such group of $a_n$ cells tends uniformly to zero. The same holds for $g_--(1-f)$. All uniformity statements here are for fixed $j,d,H,V$.

For any $h\colon\mathbb Z\to[0,1]$ one has

$$
|L_n^i(h)-L_n(h)|\le |i|v_n .
\tag{3}
$$

For one step this is the defining property of total variation, and general $i$ follows by iteration. Averaging $L_n^i(h)$ for $0\le i<a_n$ therefore changes $L_n(h)$ by at most $a_nv_n$. Applying this to each signal and its target proves condition 2 for $i=0$. Equation (3) gives all fixed translates on the same realization.

### 3.2 Necessity in Theorem 3

Since $|\dot v|\le1/m$, starting with $|v|<V$ the height can change by at most $2(V+2/m)$ within two time units. Consequently two adjacent cells cannot meet opposite slow sectors under the cutoffs of condition 3. Thus

$$
g_+(k)+g_-(k+1)\le1,\qquad g_-(k)+g_+(k+1)\le1.
$$

Taking the row average and using the four requested bounds gives $|L_n^1(f)-L_n(f)|\le2\varepsilon$.

To conclude, set $d_n(k)=w_n(k-1)-w_n(k)$. For every binary $f$, $\sum_k d_n(k)f(k)\to0$. In particular $d_n(k)\to0$ for each fixed $k$. For $\eta>0$ the closed sets on which all the sums from index $N$ onward have absolute value at most $\eta$ cover $\{0,1\}^{\mathbb Z}$ as $N$ varies. By Baire one contains a cylinder fixing finitely many bits. The maximizing test $1_{\{d_n\ge0\}}$ has sum $v_n$. Alter its fixed bits to lie in the cylinder. This costs $o(1)$ on the finitely many coordinates, so $\limsup v_n\le\eta$. The implication from condition 2 to condition 3 is immediate.

## 4. A single optimal prescription

### 4.1 Error on one tail

Fix $N$. The set of vectors $(L_n f)_{n\ge N}$ for $f\in[0,1]^\mathbb Z$ is compact and convex in the product topology. Each row has finite support. Its Minkowski sum with the product box $[-q,q]^{[N,\infty)\cap\mathbb N}$, $q\ge0$, is again compact and convex. By separation, $b$ restricted to this tail lies in the sum exactly when

$$
\sum_n\lambda_n b_n
\le
\sum_k\left(\sum_n\lambda_n w_n(k)\right)_+ + q\sum_n|\lambda_n|
\tag{4}
$$

for every finitely supported real $\lambda$ on the tail. Indeed a continuous linear functional on a product depends on finitely many coordinates, by scaling vectors vanishing on the finite set of coordinates restricted by a basic neighborhood of zero. Maximizing over the cube of signals gives the positive parts, and the error box gives the last term. Thus the supremum in (1) at fixed $N$ is the smallest admissible bound for the tail. The zero vector in $\Lambda_N$ ensures nonnegativity. The constant half signal gives the upper bound $1/2$.

### 4.2 Attaining the limiting price

Write $q=q(b)$. We prove existence of a single $f\in[0,1]^\mathbb Z$ satisfying

$$
\limsup_n |L_n f-b_n|\le q.
\tag{5}
$$

This part needs only $w_n(I)\to0$ for every finite $I\subset\mathbb Z$. The Reiter condition implies this because $w_n(k)\le v_n$, by applying the one-step estimate to the indicator of the half-line strictly to the right of $k$.

For $j\ge0$ take $f_j$ with error at most $q+1/((j+1)(j+2))$ on some tail. The means $A_j=(f_0+\cdots+f_j)/(j+1)$ therefore have error at most $q+1/(j+2)$ far enough out, by telescoping. Also $\|A_{j+1}-A_j\|_\infty\le1/(j+2)$.

Write $K(N)=\bigcup_{n<N}\operatorname{supp}w_n$. Recursively choose integers $N_j$ strictly increasing so that for $n\ge N_{j+1}$ the estimate on $A_j$ holds and $w_n(K(N_j))\le1/(j+2)$. At every coordinate $k$ use $f(k)=A_j(k)$ for the first $j$ with $k\in K(N_{j+1})$, using an arbitrary value on never observed coordinates. For $N_{j+1}\le n<N_{j+2}$, outside $K(N_j)$ the row sees only the choices $A_j,A_{j+1}$. Its total error is at most $q+3/(j+2)$, proving (5).

Under the Reiter hypothesis, apply Theorem 3 to this $f$. Equation (3) and (5) give both row targets at error $q$ for all fixed translates. Conversely, for any single orbit and shift $i$, take $f(k)=g_+(k+i)$. Any eventual tolerance on this orbit bounds the corresponding tail price. This proves (1) and the claimed optimality.

## 5. The largest error and independent prescription

### 5.1 Binary targets and category

For a fixed tail, (4) holds for all binary $b$ precisely when it holds for all $b\in[0,1]^\mathbb N$. Maximizing the left side gives $\sum_n(\lambda_n)_+$. Since the rows have total mass one, (4) for all these targets reduces to

$$
\left\|\sum_n\lambda_n w_n\right\|_1
\ge (1-2q)\sum_n|\lambda_n|.
\tag{6}
$$

Hence (2) bounds $q(b)$ above. For $0\le q<Q$, the set of binary targets fitting a fixed tail with tolerance $q$ is closed by (4). It has empty interior. If it contained a cylinder then, beyond the finitely many fixed coordinates and the original cutoff, every binary sequence would fit. This would give (6) on a later tail, contrary to (2). Take a countable union over tails and tolerances increasing to $Q$. This proves the residual assertion when $Q>0$, and when $Q=0$ every target is optimal.

### 5.2 Finite disjoint sets

Assume $Q=0$. Given $\varepsilon>0$, all binary targets fit a common tail at tolerance $\varepsilon$. Consider a finite interval of indices $I$ in that tail. For each binary word $b\in\{0,1\}^I$ choose a fitting $f_b$. At each cell $k$ let

$$
a_i(k)=2^{-|I|}\sum_b |f_b(k)-b_i|,\qquad i\in I.
$$

Then $L_i(a_i)\le\varepsilon$ by positivity and the fact that $b_i$ is zero or one. If $i\ne j$ then $a_i(k)+a_j(k)\ge1/2$ because $b_i\ne b_j$ on half the words. Thus the sets $E_i=\{a_i<1/4\}$ are disjoint and $w_i(E_i^c)\le4\varepsilon$.

In particular $w_n(k)\to0$ at each fixed $k$. Two sufficiently late rows assigning more than $4\varepsilon$ to the same $k$ would force membership in two disjoint sets. The finite-set escape assumption of §4.2 follows.

### 5.3 A single disjoint assignment

For each $j$ choose a starting index $M_j$ from which §5.2 supplies finite assignments of loss at most $1/(j+2)$. Choose $N_j$ strictly increasing with $N_{j+1}\ge\max(M_j,M_{j+1})$ and $w_n(K(N_j))\le1/(j+2)$ for $n\ge N_{j+1}$. At stage $j$ make one finite assignment on $[M_j,N_{j+2})$. At each cell keep the assignment for the first stage $j$ with $k\in K(N_{j+1})$. Leave unused cells unassigned.

For $N_{j+1}\le n<N_{j+2}$ the old cells have mass at most $1/(j+2)$. All other observed cells use stage $j$ or $j+1$, both of which cover row $n$. Total loss is bounded by $3/(j+2)$. We have constructed a single family of disjoint sets satisfying condition 3 of Theorem 1.

Conversely, given such sets, assign $f(k)=b_n$ on $E_n$ and zero elsewhere. Then $|L_n f-b_n|\le w_n(E_n^c)\to0$, so $q(b)=0$ for every $b$ and $Q=0$. Under the Reiter condition Theorem 2 gives the local realizations. Even without that condition, if each binary prescription is attained on one orbit in the sense of Theorem 1(2), (1) vanishes on all binary prescriptions, so (2) vanishes as well. This completes the proof.

## 6. Scope and earlier work

The dynamics enter through [moving occupation windows](moving-windows.md), the flight bounds used there, and the short-time displacement estimate in §3.2. The geometry and dimension estimates are inherited unchanged. We have imposed no distribution on the trajectories. There is no assertion of almost-sure behavior for physical initial conditions or of an optimal Hausdorff exponent.

The variation criterion and smoothing argument have classical antecedents. For one-sided regular matrix methods [Lorentz, Theorem 7, pp. 176–179](https://www.math.nagoya-u.ac.jp/~richard/teaching/s2017/Lorentz_1948.pdf#page=10) gave the row-difference condition for summing every almost convergent sequence. The argument in §3.2 for binary tests is an elementary form of the [Schur property of $\ell^1$](https://geodesic.mathdoc.fr/item/JRAM_1921__151_149500/). Here the smoothing lengths must grow slowly enough for (3) and determine the family of intervals submitted to the dynamics.

For a finite set of indices, (4) and (6) follow from classical comparison of statistical experiments. See [Torgersen, Theorem 10 and Corollaries 11–13, pp. 230–231](https://link.springer.com/content/pdf/10.1007/BF00534598.pdf#page=12) and the diagonal case of [Jenčová, Theorems 2–3](https://arxiv.org/pdf/1110.4792#page=6). Take the experiment whose distributions are $w_n$. Its power functions have coordinates $L_n f$. Comparing it to the Bernoulli distributions $(1-b_n,b_n)$ tests approximation of $b$ itself, since all their power functions have the form $\alpha+(\beta-\alpha)b$, $0\le\alpha,\beta\le1$. For distinct point masses the full cube of targets is available. Its binary vertices suffice. The deficiency parameter is $2q$ in Torgersen's normalization and $q$ in Jenčová's. A fixed infinite tail follows by compactness.

The implication from a uniform lower $\ell^1$ estimate to disjoint concentration is the subject of Dor's theorem. See [Oikhberg and Tradacete, §6, p. 19](https://arxiv.org/pdf/1508.04074#page=19). Pfitzner discusses perturbations of the whole commutative sequence in [the preprint, §6](https://arxiv.org/pdf/math/0003152v1#page=10) and [the journal version, Question 6.1](https://jot.theta.ro/jot/archive/2002-047-001/2002-047-001-008.pdf). We give an explicit assignment on the atoms at vanishing tolerance. The proof in §5.2 uses a finite binary code. The half-distance argument is standard in error-correcting output codes. Compare [Dietterich and Bakiri, §§2.3–2.4](https://arxiv.org/pdf/cs/9501101#page=8) and the pointwise argument of [Allwein, Schapire and Singer, Theorem 1](https://www.jmlr.org/papers/volume1/allwein00a/allwein00a.pdf#page=10). With one column per binary word and scores $2f_b-1$, the normalized distance between distinct rows is $1/2$ and the hinge loss is twice the absolute error.

These comparisons account for the fixed-tolerance ingredients. The quantifiers here also require one signal attaining the limiting tolerance, one assignment of disjoint sets working down to zero loss, and physical realizations on the same local family for all dates, cutoffs and fixed translations.

## 7. Formal statements

The namespace is `ThreeBody.SitnikovSize.Twin.Kernel`. In (1) the formalization uses the equivalent supremum of zero and the ratios for nonzero finite coefficient vectors. In (2) it takes the infimum of all nonnegative $q$ for which (6) holds on some tail.

| Result | Lean declarations |
|---|---|
| Independent prescriptions and the combined statement | [`disjoint_iff`, `weakIndependent.disjoint`, `kepler_interpolation`](../../lean/ThreeBody/SitnikovSize/KernelInterpolation.lean) |
| The numerical optimum and its physical realization | [`price_iff`](../../lean/ThreeBody/SitnikovSize/KernelPrice.lean), [`attained`](../../lean/ThreeBody/SitnikovSize/KernelAttain.lean), [`single_bound`, `kepler_kernels`](../../lean/ThreeBody/SitnikovSize/KernelTheorem.lean) |
| Baire typical binary prescriptions | [`lowerBound_iff`](../../lean/ThreeBody/SitnikovSize/KernelNorm.lean), [`worst_residual`](../../lean/ThreeBody/SitnikovSize/KernelWorst.lean) |
| Disjoint sets and limiting assignment | [`Vote.disjoint`, `Vote.lost`](../../lean/ThreeBody/SitnikovSize/KernelVote.lean), [`zero_labels`](../../lean/ThreeBody/SitnikovSize/KernelLabels.lean) |
| Two neighboring readings | [`kepler_criterion`](../../lean/ThreeBody/SitnikovSize/KernelCriterion.lean), [`failed_tests`](../../lean/ThreeBody/SitnikovSize/KernelBinary.lean), [`sufficient`](../../lean/ThreeBody/SitnikovSize/KernelTransfer.lean) |
| The variation formula and Schur argument | [`Row.tv_eq`](../../lean/ThreeBody/SitnikovSize/KernelRows.lean), [`reiter_iff`](../../lean/ThreeBody/SitnikovSize/KernelSchur.lean) |
