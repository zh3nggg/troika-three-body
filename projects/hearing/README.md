# Can one hear the primaries?

**Question.** In a Sitnikov-type problem $z''=-z/(z^2+c(t))^{3/2}$ with $c>0$ periodic, let $V(t)$ be the critical launch speed from $z=0$ at date $t$: faster particles escape, slower ones fall back. Does the function $V$ determine $c$?

**Short answer.** Yes, among laws with values in a fixed range $[m,M]$, if both have the same sufficiently short period or both vary sufficiently slowly (Theorems 6 and 7). The two laws need not be close to each other. For arbitrary periodic $c$ we know it locally: near every constant and near every $c$ in an open dense set (Theorems 3, 4 and Corollary 5). The price is exactly two derivatives. Whether two very different $c$ on an intermediate time scale can share the same $V$ is open. On the way one finds that for the Sitnikov problem the mean of $V^2$ is the same for all eccentricities (Theorem 1).

**Status.** Theorem 1 at $z=0$ for the Sitnikov problem and for even $2\pi$-periodic Lipschitz $c$ is **grade L**: [`Kepler.mean_square`](../../lean/ThreeBody/SitnikovMeanSquare.lean). Everything else is **grade P** (complete written proofs, AI-assisted, read by independent AI referees, not peer reviewed, not machine checked). See "How this was checked".

## 1. Setting and results

Let $f(z,c)=-z(z^2+c)^{-3/2}$ and $U(z,c)=(z^2+c)^{-1/2}$, so $U_z=f$. The function $c$ is continuous, positive and $P$-periodic, and "mean" is the average over a period. In the Sitnikov problem $c=r(t)^2/4$, where $r$ is the distance of the primaries. Write $C^k$ for the $P$-periodic $C^k$ functions and $\mathcal P\subset C^0$ for the cone of positive functions.

A solution is *parabolic* if $z\to+\infty$ and $z'\to0$. From every $(t,z)$ with $z\ge0$ starts exactly one parabolic solution (Section 2). Its initial speed is $v(z,t)$, and $V(t)=v(0,t)$. Put $F(c)=V$.

**Theorem 1 (mean square).** For every $z\ge0$, $\ \mathrm{mean}\,v(z,\cdot)^2=2\,\mathrm{mean}\,U(z,c(\cdot))$. In particular $\mathrm{mean}\,V^2=2\,\mathrm{mean}\,c^{-1/2}$. For the Sitnikov problem in units with $G=1$, total mass $1$ and semi-major axis $1$,

$$\mathrm{mean}\,V^2=4\qquad\text{for every eccentricity }0\le e<1 .$$

**Theorem 2 (regularity, instant detection).** $F$ is a real-analytic map from $\mathcal P$ to $C^2$. With $a=-V'/V$ there is $b=b[c]\in C^1$ such that

$$V''=2Va^2+V^2b+Vc^{-3/2}.$$

So $V''$ sees $c$ directly, up to a term that is one derivative smoother. A corner of $c$ appears in $V$ as a jump of the third derivative at the same date.

**Theorem 3 (uniqueness near constants).** For every $c\in\mathcal P$ the derivative $DF(c):C^0\to C^2$ is a Fredholm operator of index $0$. If $c$ is constant it is an isomorphism. Hence every constant has a $C^0$-neighbourhood $N$ on which $F$ is injective, and $F^{-1}:F(N)\to N$ is analytic from the $C^2$ topology to the $C^0$ topology.

**Theorem 4 (families).** Let $\mu\mapsto c_\mu\in\mathcal P$ be real-analytic on an interval. If $DF(c_\mu)$ is an isomorphism for one $\mu$, for example if one $c_\mu$ is constant, then it is an isomorphism for all $\mu$ outside a closed discrete subset of the interval. This applies to

- $c_0+\mu a$, with $c_0>0$ constant and $a$ any continuous periodic function, on the interval where it is positive;
- the Kepler family, parametrised by $e\in[0,1)$. The exceptional eccentricities, if any, can accumulate only at $e=1$. For all others, $V$ determines $c_e$ among all $c\in\mathcal P$ that are $C^0$-close to $c_e$.

**Corollary 5.** The set of $c\in\mathcal P$ for which $DF(c)$ is an isomorphism is open and dense in $\mathcal P$.

*Proof.* Isomorphisms form an open set. For density, apply Theorem 4 to the segment from the mean of $c$ to $c$. ∎

Theorems 3 and 4 do not exclude a distant $c$ with the same $V$. The next two do, in two regimes. In Theorem 7 the laws need not be periodic.

**Theorem 6 (short periods).** For all $0<m<M$ there are $P_0,C>0$ such that, if $c_1,c_2$ are $P$-periodic with $P\le P_0$ and values in $[m,M]$, then $\sup|c_1-c_2|\le C\,\|V_1-V_2\|_{C^2}$. In particular $V_1=V_2$ implies $c_1=c_2$.

**Theorem 7 (slowly varying laws).** For all $0<m<M$ there are $L,\varepsilon,C>0$ such that the same conclusion holds for all continuous $c_1,c_2:\mathbb R\to[m,M]$ that oscillate by at most $\varepsilon$ on every interval of length $L$.

This covers slow laws $c(\omega t)$, $c$ in a set of positive periodic functions that is compact in the sup norm and $\omega$ small, and all laws uniformly close to a given constant, with a closeness that depends on the constant but not on any period.

**Corollary 8.** For every positive periodic $c$, $DF(\lambda c)$ is an isomorphism for all $\lambda>0$ outside a finite set.

None of the constants is computed.

Three further results concern what $V$ remembers of $c$. They are proved in Section 8.

**Theorem 10 (the future determines the past).** Let $c_1,c_2:\mathbb R\to[m,M]$ be continuous, not necessarily periodic, with $V_1=V_2$ on $\mathbb R$. If $c_1=c_2$ on some half-line $[t_0,\infty)$, then $c_1=c_2$ on $\mathbb R$.

**Theorem 11 (equal regularity).** Let $c\in\mathcal P$. For every $k\ge0$, $c$ is $C^k$ if and only if $V$ is $C^{k+2}$. Moreover $c$ is real-analytic if and only if $V$ is.

**Theorem 12 (constant critical speed).** Let $c\in\mathcal P$ be non-constant. Then $V_{\lambda c}$ is constant for at most finitely many $\lambda>0$. Equivalently, if the shape of $c$ is kept and only its period is changed, at most finitely many periods give a constant critical speed.

We do not know whether a non-constant $c$ with constant $V$ exists. If it does, it is real-analytic by Theorem 11.

## 2. Parabolic solutions and their first variation

**Existence and uniqueness.** Let $m\le c\le M$. Every parabolic solution satisfies the sandwich $\sqrt2(z^2+M)^{-1/4}\le z'\le\sqrt2(z^2+m)^{-1/4}$ for $z\ge0$ ([rigidity note](../rigidity/README.md), Section 1); larger initial speeds escape with positive limit speed, smaller ones return, and existence follows by shooting. Uniqueness: let $z_1,z_2$ be parabolic from the same point with $z_2>z_1$ just afterwards. Since $f(z,c)/z$ increases in $z$, $W=z_1z_2'-z_2z_1'$ has $W'=z_1z_2\big(f(z_2)/z_2-f(z_1)/z_1\big)>0$ as long as $z_2>z_1$, and $W\ge0$ at the start. So $z_2/z_1$ increases and stays above a number larger than $1$. But $z_2/z_1\to1$, since $z\sim(9/2)^{1/3}x^{2/3}$ for both. Contradiction.

Fix $c$ and a date $t$, write $x\ge0$ for the time since $t$, and let $z(x)$ be the parabolic solution with $z(0)=0$. Let $\eta$ be the solution of $y''=f_z(z,c)\,y$ with $\eta\sim x^{-1/3}$; all solutions independent of it grow like $x^{4/3}$.

**Lemma 1.** $\eta$ has no zero on $[0,\infty)$.

*Proof.* We have $zf_z-f=3z^3(z^2+c)^{-5/2}>0$ for $z>0$. Suppose $x_0\ge0$ is the last zero and $\eta>0$ afterwards. Then $W=z\eta'-z'\eta$ has $W'=(zf_z-f)\eta>0$ on $(x_0,\infty)$ and $W(x_0)=z(x_0)\eta'(x_0)\ge0$. But $W=O(x^{-2/3})\to0$. Contradiction. ∎

**Lemma 2.** $V(t)$ is an analytic function of $c(t+\cdot)\in BC[0,\infty)$ near the given one, and

$$dV(t)[\gamma]=-\frac1{\eta(0)}\int_0^\infty\eta\,f_c\,\gamma(t+x)\,dx,\qquad f_c=\tfrac32z(z^2+c)^{-5/2}>0 .\tag{1}$$

*Proof.* We look for $z+h$ with $h(0)=0$ and $h''-f_zh=N$, $N=f(z+h,c+\gamma)-f(z,c)-f_z(z,c)h$. Let $\xi$ be the growing solution with $\xi(0)=0$, which is independent of $\eta$ by Lemma 1, normalised so that $\eta\xi'-\eta'\xi=1$. The only solution with $h(0)=0$ that does not grow is

$$h=-\xi\int_x^\infty\eta N-\eta\int_0^x\xi N,\qquad |h|\le C\,\sup_x\big[(1+x)^{8/3}|N|\big]\,(1+x)^{-1/3}.$$

Since $f_c$ and the second derivatives of $f$ along $z$ are $O((1+x)^{-8/3})$, $N$ is an analytic function of $(h,\gamma)$ with values in the space with norm $\sup(1+x)^{8/3}|N|$, quadratic in $h$ and $O(\gamma)$. The implicit function theorem gives $h$. As $h,h'\to0$, $z+h$ is parabolic. To first order $h''-f_zh=f_c\gamma$. Multiply by $\eta$ and integrate: $-\eta(0)h'(0)=\int\eta f_c\gamma$. ∎

The set $\{c(t+\cdot):t\in\mathbb R\}$ is compact in $BC[0,\infty)$, so the radius and the bounds in Lemma 2 are uniform in $t$, and $F$ is analytic from $\mathcal P$ to $C^0$.

**Monotonicity.** If $c_1\le c_2$ and $c_1\ne c_2$, then $V_1(t)>V_2(t)$ for every $t$: integrate (1) along the segment from $c_1$ to $c_2$.

**The velocity field.** The same argument with $z(0)=\zeta$, for $\zeta\ge0$ and for complex $\zeta$ near $0$, shows that $v(\zeta,t)$ is analytic in $\zeta$, with all $\zeta$-derivatives analytic functions of $c$ with values in $C^0$. It satisfies

$$v_t+v\,v_z=f(z,c(t)).\tag{2}$$

Existence of $v_t$ needs a word, as $c$ is only continuous. Along the parabolic solution from $(\zeta,t)$,

$$v(\zeta,t+s)-v(\zeta,t)=\big[z'(t+s)-z'(t)\big]-\big[v(z(t+s),t+s)-v(\zeta,t+s)\big].$$

Divide by $s$ and use the continuity of $v_z$. For complex $\zeta$ continue analytically.

## 3. Proof of Theorem 1

Integrate (2) over a period at fixed $z\ge0$. The term $v_t$ drops out, so $\frac{d}{dz}\,\mathrm{mean}(\tfrac12v^2-U)=0$. As $z\to\infty$, $v\to0$ uniformly by the sandwich, and $U\to0$. This gives the identity. In the Sitnikov problem $c^{-1/2}=2/r$, and the time average of $1/r$ over a Kepler ellipse with semi-major axis $1$ is $1$. ∎

**Remark.** This is the time average of a Hamilton–Jacobi equation, a standard device. It works for $z''=U_z(z,t)$, $U$ periodic in $t$, whenever through every $(z,t)$ with $z\ge z_1$ there is exactly one outgoing parabolic solution, its speed $v$ is $C^1$, and $v,U\to0$ uniformly as $z\to\infty$. Some such condition is needed: if an autonomous $U$ with $U(0)=1$ dips to $-1$ further out, the square of the smallest escaping speed at $0$ is $4$, not $2U(0)=2$.

## 4. Proof of Theorem 2

Write $v=V+az+\tfrac12bz^2+\tfrac16dz^3+\dots$ near $z=0$, and $f=-c^{-3/2}z+O(z^3)$. The coefficients of $z^0,z^1,z^2$ in (2) give

$$V'=-Va,\qquad a'=-a^2-Vb-c^{-3/2},\qquad b'=-3ab-Vd .$$

The right-hand sides are analytic functions of $c$ with values in $C^0$. So $V,a,b$ are analytic with values in $C^1$, and $V''=-V'a-Va'=2Va^2+V^2b+Vc^{-3/2}$ is analytic with values in $C^0$. If $c$ has a corner, all terms on the right except the last are $C^1$, so $V'''$ jumps by $V$ times the jump of $(c^{-3/2})'$. ∎

## 5. Proof of Theorems 3 and 4

**Fredholm property.** Differentiate the formula for $V''$:

$$D^2\,DF(c)\gamma=-\tfrac32Vc^{-5/2}\gamma+K\gamma,$$

where $K\gamma$ is a combination of $dV,da,db$ with coefficients in $C^0$. These three are bounded operators $C^0\to C^1$, so $K$ is compact on $C^0$, and so is $DF(c)$. Hence $(D^2-1)DF(c)$ is multiplication by a function without zeros plus a compact operator, which is Fredholm of index $0$. As $D^2-1:C^2\to C^0$ is an isomorphism, $DF(c)$ is Fredholm of index $0$.

**Constant $c$.** By scaling let $c=1$. Let $z_0$ be the parabolic solution with $z_0(0)=0$ and $p=(1+z_0^2)^{-1/2}$. Then $\eta$ is a multiple of $z_0'$, with $z_0'(0)=\sqrt2$, and $z_0'f_c=\tfrac32z_0z_0'p^5=-\tfrac12(p^3)'$. By (1), $DF(1)$ multiplies $e^{i\omega t}$ by

$$m(\omega)=\frac1{2\sqrt2}\int_0^\infty(p^3)'e^{i\omega x}dx=-\frac1{2\sqrt2}\Big(1+i\omega\int_0^\infty p^3e^{i\omega x}dx\Big).$$

So $m(0)=-1/(2\sqrt2)$, and for real $\omega\ne0$

$$-2\sqrt2\;\mathrm{Im}\,m(\omega)=\omega\int_0^\infty p^3\cos(\omega x)\,dx\neq0,$$

because the cosine transform of $p^3$ is positive ([rigidity note](../rigidity/README.md), Theorem 1). No harmonic is lost, $DF(1)$ is injective, and index $0$ makes it an isomorphism. Theorem 3 follows from the analytic inverse function theorem.

**Families.** The operator $\big(-\tfrac32V_\mu c_\mu^{-5/2}\big)^{-1}(D^2-1)DF(c_\mu)$ is the identity plus a compact operator, analytic in $\mu$ in the operator norm. By the analytic Fredholm theorem it is invertible outside a closed discrete set, or nowhere. For the Kepler family, $c_e(t)=\tfrac14(1-e\cos E)^2$ with $E-e\sin E=t$ is analytic in $e\in(-1,1)$ with values in $C^0$, and constant at $e=0$. ∎

## 6. Proof of Theorems 6 and 7 and Corollary 8

Here $c$ is a continuous function on $\mathbb R$ with values in $[m,M]$, not necessarily periodic.

**Lemma 3 (uniform bounds).** There is $C=C(m,M)$ such that for all such $c$ and all $t$

1. $V,\,1/V,\,|a|,\,|b|,\,|d|\le C$, where $d=v_{zzz}(0,t)$;
2. the kernel $k_c(t,x)=\eta(x)f_c(z(x),c(t+x))/\eta(0)$ of (1) satisfies $0\le k_c\le C(1+x)^{-3}$ and $\int_0^\infty k_c\,dx\ge1/C$;
3. for two such laws, $|b_1-b_2|+|d_1-d_2|\le C\sup|c_1-c_2|$;
4. if $c_n\to c$ locally uniformly, then $k_{c_n}(t,\cdot)\to k_c(t,\cdot)$ in $L^1$, locally uniformly in $t$.

*Proof.* The sandwich controls $z$ and $z'$ uniformly, so $z=(9/2)^{1/3}x^{2/3}(1+o(1))$ and $f_z=\frac49x^{-2}(1+O(x^{-s}))$ with some $s>0$, uniformly. Hence $\eta\sim x^{-1/3}$ comes from a Volterra equation on $[X,\infty)$ with $X=X(m,M)$, and $\eta,\eta'$ are bounded on $[0,X]$.

*Lower bound for $\eta$.* By the proof of Lemma 1, $z'\eta-z\eta'=\int_x^\infty3z^3(z^2+c)^{-5/2}\eta\ge q>0$ on $[0,X]$, with $q$ given by the tail. At $x=0$ this is $\eta(0)\ge q/V$, and the bound persists on a short interval. Further out, if $\eta(x_1)$ were very small, then $\eta'(x_1)\le-q/(2z(x_1))$ would be bounded away from $0$, and as $\eta''$ is bounded, $\eta$ would vanish soon after, against Lemma 1. So $\eta\ge q'>0$ on $[0,X]$.

This gives 2. It also bounds the Green operator in Lemma 2, so the implicit function theorem there has a radius in $(\zeta,\gamma)$, $\zeta$ complex, and bounds that depend only on $m,M$. Cauchy's estimates give 1, and 3 along the segment from $c_1$ to $c_2$. For 4, formula (1) and 2 give $|V_c-V_{\tilde c}|(t)\le C\int_0^\infty(1+x)^{-3}|c-\tilde c|(t+x)\,dx$, so the initial speeds converge, $z_n\to z$ locally uniformly, the Volterra equations pass to the limit, and dominated convergence applies. ∎

**The identities without periodicity.** The last estimate, applied to $c$ and its translates and also at starts $\zeta$ near $0$, shows that $v(\zeta,\cdot)$ is continuous in $t$, and so are $a,b,d$ by Cauchy's estimates. The quotient in Section 2 then gives a continuous right derivative in $t$, so $v$ is $C^1$ in $t$ and (2) holds; for complex $\zeta$ continue the time-integrated form of (2). Hence the three equations of Section 4 hold too. (Monotonicity is strict at $t$ only if $c_1\ne c_2$ somewhere on $(t,\infty)$. It is used below only for periodic laws.)

**Lemma 4 (one derivative for free).** Let $g_i=c_i^{-3/2}$ and $V_1=V_2=V$. Then

$$g_1-g_2=-V\,(b_1-b_2),\qquad \big|(g_1-g_2)'\big|\le C\sup|c_1-c_2|.$$

In general, with $D=\|V_1-V_2\|_{C^2}\le1$, $g_1-g_2=-V_1(b_1-b_2)+O(D)$, and $V_1(b_1-b_2)$ has Lipschitz constant at most $C(\sup|c_1-c_2|+D)$.

*Proof.* By Theorem 2, $g=V''/V-2a^2-Vb$ with $a=-V'/V$. Subtract. Then use $b'=-3ab-Vd$, $V'=-Va$ and Lemma 3. ∎

So the difference of two laws with the same $V$ is smoother than the laws themselves. Put $\delta=\sup|g_1-g_2|$, which is comparable to $\sup|c_1-c_2|$, and $u=(g_1-g_2)/\delta$, so $\sup|u|=1$.

**Proof of Theorem 6.** Suppose $D\le\delta/K$. By Lemma 4, $u$ is within $C/K$ of a $P$-periodic function with Lipschitz constant $C$. If $K$ is large and $P$ small, $u$ varies by less than $\frac12$, so $|u|\ge\frac12$ and $c_1-c_2$ has one sign everywhere, with $|c_1-c_2|\ge\delta/C$. By (1) along the segment from $c_1$ to $c_2$ and $\int k_c\ge1/C$, $|V_1-V_2|\ge\delta/C'$. So $\delta\le\max(K,C')D$ whenever $D\le1$, and for $D>1$ the claim is trivial, as $\delta$ is bounded. ∎

**Proof of Theorem 7.** If it fails, there are $c_{1,n},c_{2,n}$ with values in $[m,M]$ that oscillate by at most $1/n$ on intervals of length $n$, with $\delta_n>0$ and $D_n\le\delta_n/n$. After a translation $|u_n(0)|\ge\frac12$. For a subsequence $c_{i,n}\to c_i^*$ locally uniformly, where $c_1^*,c_2^*$ are constants, possibly different, and by Lemma 4 $u_n\to u$ locally uniformly with $|u(0)|\ge\frac12$, $|u|\le1$.

Let $c_\theta=c_2+\theta(c_1-c_2)$. By (1),

$$V_1-V_2=-\int_0^1\!\!\int_0^\infty k_{c_\theta}(t,x)\,(c_1-c_2)(t+x)\,dx\,d\theta .$$

Here $c_1-c_2=-w\,(g_1-g_2)$ with $w=\frac23\int_0^1(g_2+\theta(g_1-g_2))^{-5/3}d\theta>0$, and $w_n$ tends to a positive constant. Divide by $\delta_n$ and let $n\to\infty$. By Lemma 3

$$\int_0^\infty K(x)\,u(t+x)\,dx=0\quad\text{for all }t\in\mathbb R,\qquad K=\int_0^1k_{c_\theta^*}\,d\theta\in L^1 .$$

For a constant law $c$, Section 5 and scaling give $\int_0^\infty k_ce^{i\omega x}dx=-c^{-5/4}m(\omega c^{3/4})$. Its imaginary part is positive for every $\omega>0$, negative for $\omega<0$ by conjugation, and at $\omega=0$ it is a positive number. **Signs survive averaging over $\theta$.** So the Fourier transform of $K$ has no real zero. By Wiener's Tauberian theorem a bounded $u$ whose convolution with (the reflection of) $K$ vanishes is zero. This contradicts $|u(0)|\ge\frac12$. ∎

**Proof of Corollary 8.** By index $0$ only injectivity matters. If $DF(c)\gamma=0$, the linearised Lemma 4 bounds the derivative of $c^{-5/2}\gamma$ by $C\sup|\gamma|$, and the two proofs apply to $\gamma$. With $z=\lambda^{1/2}Z$ and $t=\lambda^{3/4}T$, the law $\lambda c$ becomes $c(\lambda^{3/4}T)$. For large $\lambda$ its period is short. For small $\lambda$ it is slow, as $c$ is uniformly continuous. So $DF(\lambda c)$ is an isomorphism near $\lambda=0$ and near $\lambda=\infty$. In between, Theorem 4 applies to the analytic family $\lambda c$. ∎

## 7. The global question

**Open.** Is $F$ injective on $\mathcal P$? What remains is the intermediate regime: a period comparable to the time of escape and $c$ far from constant. Then limits of translates are not constant, and the operator in the last proof is no longer a convolution.

**Proposition 9.** Suppose that $DF(c)$ is injective for every $c\in\mathcal P$ and that $F$ is proper as a map onto its image. Then $F$ is injective.

*Proof.* By index $0$ and the inverse function theorem, $F$ is a local homeomorphism and $F(\mathcal P)$ is open and connected. Being proper, $F$ is a finite covering of $F(\mathcal P)$. Translations in time act continuously on the finite fibre over a constant $V$, so they fix each of its points, which are therefore constant functions $c$. Constant $c$ gives $V=\sqrt2\,c^{-1/4}$, so the fibre is a single point, and the covering has one sheet. ∎

Neither hypothesis is known. If some non-constant $c$ had a constant $V$, its time translates would form a curve in a fibre, and $DF(c)$ would be singular.

## 8. What the critical speed remembers

**The Cauchy problem behind $V$.** Let $c:\mathbb R\to[m,M]$ be continuous. By Lemma 3 and its proof there are $r,C>0$, depending only on $m,M$, with $r^2<m/2$, such that $v(\cdot,t)$ is holomorphic and bounded by $C$ on $|z|<r$, and continuous in $t$ at each $z$. By Theorem 2, which holds without periodicity (Section 6), $c$ can be recovered from $V$ and $v$:

$$c(t)=\Gamma(t,v(\cdot,t)),\qquad \Gamma(t,w)=\Big(\frac{V''}{V}-2\frac{V'^2}{V^2}-V\,w_{zz}(0)\Big)^{-2/3}.$$

So $v$ solves an equation from which $c$ has been eliminated:

$$v_t=-v\,v_z+f\big(z,\Gamma(t,v)\big).\tag{3}$$

The function $V$ is $C^2$ with bounds depending only on $m,M$. Let $X_s$, $\frac r2\le s\le r$, be the space of bounded holomorphic functions on $|z|<s$ with the sup norm. By Montel's theorem $t\mapsto v(\cdot,t)$ is continuous with values in $X_s$ for $s<r$, and by (3) it is $C^1$. By Cauchy's estimates, for two functions $v_1,v_2\in X_{s'}$ bounded by $C$ whose values of $\Gamma$ lie in $[m,M]$, the right-hand sides of (3) differ in $X_s$, $s<s'$, by at most $\frac{K}{s'-s}\|v_1-v_2\|_{s'}$ with $K=K(m,M)$.

**Proof of Theorem 10.** The function $v_i(\cdot,t_0)$ depends only on $c_i$ on $[t_0,\infty)$, so $v_1(\cdot,t_0)=v_2(\cdot,t_0)$. Both solve (3) with the same $V$. Let $w=v_1-v_2$, $|t-t_0|\le T$, $\delta=r/4$. Then

$$\|w(t)\|_s\le\frac K{s'-s}\Big|\int_{t_0}^t\|w(t')\|_{s'}dt'\Big| .$$

Iterate this $n$ times with steps $s'-s=\delta/n$, from $s=\frac r2$ to $\frac34r$:

$$\|w(t)\|_{r/2}\le\Big(\frac{Kn}\delta\Big)^n\frac{T^n}{n!}\,2C\le\Big(\frac{eKT}\delta\Big)^n2C\to0\qquad\text{if }T<\frac{\delta}{eK}.$$

So $v_1=v_2$ near $z=0$ for $|t-t_0|\le T$, hence on $|z|<r$, and $c_1=\Gamma(t,v_1)=\Gamma(t,v_2)=c_2$ there. As $T$ depends only on $m,M$, the step can be repeated. ∎

The proof uses only that $v_1(\cdot,t_0)=v_2(\cdot,t_0)$ near $z=0$ for one $t_0$.

**Proof of Theorem 11.** *Finite regularity.* Let $c$ be periodic and $C^j$. Then $t\mapsto c(t+\cdot)$ is a $C^j$ map into $BC[0,\infty)$, and by Lemma 2 the coefficients $V,a,b,d$ are $C^j$. By $b'=-3ab-Vd$, $b$ is $C^{j+1}$. Likewise $V'=-Va$ and $a'=-a^2-Vb-c^{-3/2}$ show that $a,V$ are $C^{j+1}$. Now use $V''=2Va^2+V^2b+Vc^{-3/2}$. If $c$ is $C^k$, take $j=k$: the right-hand side is $C^k$, so $V$ is $C^{k+2}$. Conversely let $V$ be $C^{k+2}$. If $c$ is $C^j$ with $j<k$, then $c^{-3/2}=V''/V-2a^2-Vb$ with $a=-V'/V$ is $C^{j+1}$. Start with $j=0$.

*Analyticity.* If $c$ is real-analytic and periodic, $t\mapsto c(t+\cdot)$ extends holomorphically to a strip with values in complex-valued $BC[0,\infty)$, and $V$ is analytic by Lemma 2. Conversely let $V$ be real-analytic. Being periodic, it is holomorphic in a strip, where $V\ne0$ if the strip is narrow. Fix a real $t_0$ and consider complex $t$ with $|t-t_0|<\rho$ and $u\in X_s$ with $\|u-v(\cdot,t_0)\|_s<R$. If $\rho$ and $R$ are small, the bracket in $\Gamma(t,u)$ stays in a small complex neighbourhood of $[M^{-3/2},m^{-3/2}]$ and $|z^2+\Gamma(t,u)|\ge m/4$ for $|z|<r$. There the right-hand side of (3) is holomorphic in $(t,u)$, satisfies the Lipschitz estimate above with a larger $K$, and at $u=v(\cdot,t_0)$ it is $O(1/(r-s))$ in $X_s$. This is the setting of the abstract Cauchy–Kovalevskaya theorem (Ovsyannikov, [Nirenberg](https://doi.org/10.4310/jdg/1214430643), [Nishida](https://doi.org/10.4310/jdg/1214434231)). Its Picard iterates are holomorphic in $t$ and converge uniformly, for $\rho$ small, in $X_{r/2}$. So there is a solution that is holomorphic in $t$ and equals $v(\cdot,t_0)$ at $t_0$. For real $t$ near $t_0$, $v$ lies in the same ball, and the iteration in the proof of Theorem 10, with the larger $K$, shows that the two agree. So $c=\Gamma(t,v)$ is real-analytic. ∎

**Proof of Theorem 12.** Suppose $V_{\lambda c}$ is constant. By Theorem 11, $c$ is $C^1$. All translates of $\lambda c$ have the same critical speed. Differentiating along the translates gives $DF(\lambda c)\,c'=0$, and $c'\ne0$. So $DF(\lambda c)$ is not an isomorphism, and by Corollary 8 this happens for finitely many $\lambda$ only. The statement about periods follows by scaling. ∎

## 9. Numerical experiments

The scripts are in [`code`](code). They are experiments, not proofs.

- **Mean square** (`invert.py`). For $c=1+0.5\cos t+0.3\sin2t$ both sides of Theorem 1 are $2.1778088$. For Kepler $e=0.3$ and $0.6$ both are $4.0000000$.
- **Recovery** (`invert.py`). $c=1+0.5\cos t+0.3\sin2t+0.1\cos3t-0.05\sin4t$ was recovered from $V$ by Newton's method, starting from a constant. After five steps the largest coefficient error was $5\cdot10^{-9}$.
- **Search for a singular derivative** (`second_kind.py`, `scan.py`). Formula (1) was discretised in the form identity plus compact. The cases were Kepler $e=0.8,0.9,0.97$ on three time scales, each with 16 and 32 harmonics, and 72 others: narrow dips and peaks of $c$ by a factor $e^{\pm3}$, and random $c$ whose logarithm has coefficients with absolute sum up to 4. The determinant never changed sign. An earlier scan in an ill-conditioned form had shown one sign change, at $e=0.97$, which the better-conditioned form did not reproduce. In the most extreme cases the smallest singular value is only about $3\cdot10^{-5}$ of the largest, so these are weak evidence.

This is consistent with injectivity of $DF(c)$ everywhere. That alone would not give global uniqueness.

- **Sign of the kernel** (`sign.py`). For $c=0.1$ and $1$ the imaginary part used in Section 6 was positive at 25 frequencies between $0.01$ and $40$. For $c=10$ it is below the rounding error at high frequency, so that case says nothing there.
- **Elimination of $c$** (`past.py`). For $c=1+0.5\cos t$, $V$ and $v$ near $z=0$ were computed by shooting, and $c$ was rebuilt as $\Gamma(t,v)$ at six dates, with errors below $10^{-5}$.
- **Constant critical speed** (`constV.py`). A least-squares search with five harmonics of $\log c$, six time scales and 16 starts each found no candidate for a non-constant $c$ with constant $V$. Only harmonics 1 to 5 of $V$ were tested, each descent was stopped after at most 14 steps, and on several time scales the smallest residual changed by a factor of two to four on a finer grid. This is weak evidence. (`signq.py` supplies the integrator.)

## 10. Related work

A brief search found neither the inverse problem nor Theorem 1 in the literature, which is weak evidence of novelty. The mechanism of Theorem 1 is standard, and only its consequence for the Sitnikov problem may be new.

- S. Luo, H. V. Tran, Y. Yu, [Some inverse problems in periodic homogenization of Hamilton–Jacobi equations](https://arxiv.org/abs/1505.05943): what the effective Hamiltonian says about a potential. Only the abstract was consulted.
- L. Bakker, S. Simmons, [A separating surface for Sitnikov-like n+1-body problems](https://arxiv.org/abs/1410.2636): the surface between escape and return. Only the abstract was consulted.
- B. Simon, [A new approach to inverse spectral theory, I](https://arxiv.org/abs/math/9906118): the potential is eliminated from an evolution equation whose uniqueness gives a local uniqueness theorem for Schrödinger operators. Section 8 has the same structure, and Theorem 11 resembles the remark there that the $A$-function differs from the potential by a smoother term.
- D. Durdiev, Zh. Totieva, [a hyperbolic inverse problem](https://elib.sfu-kras.ru/bitstream/2311/148516/1/Durdiev_Totieva_n.pdf): scales of analytic Banach spaces in an inverse problem, a method credited there to Romanov.

## 11. How this was checked

The proofs were written with AI assistance. One AI referee who had not taken part read a draft from the beginning, re-derived the lemmas and theorems and repeated part of the numerics, but did not see the search for a singular derivative. The referee found Theorems 1 to 4 correct, one false side remark (now the corrected remark in Section 3, whose counterexample was confirmed numerically), and gaps in the existence and uniqueness of $V$, the uniformity in $t$, the derivative $v_t$ and Proposition 9. These have been repaired as the referee proposed. Corollary 5 was added later and has been checked only by its author.

Section 6 was written after the first release. A second AI referee, who had not taken part either, read it with this note at hand and found the argument correct after repairs: the remarks on laws that are not periodic, the convergence of the kernels and the lower bound for $\eta$ near $0$ were too thin. The referee also proposed the common form of Theorem 7 and the stability estimates in Theorems 6 and 7. The same referee then checked the final text of Section 6 with these additions and found no error.

Section 8 was added later. A third AI referee, who had not taken part, read it with the rest of the note at hand and found Theorems 10 to 12 correct. The referee asked for the details of the analytic case, which have been added, and proposed the present proof of Theorem 12, which is shorter than the original one. The repaired text has been checked only by its author.

The Lean theorem `Kepler.mean_square` covers $0<e<1$ and compiles with the standard axioms only. It concerns any $V$ whose value at each date is the initial speed of a parabolic solution, and `Kepler.exists_critical_speed` shows that there is one. The general statement in Lean is `System.Symmetric.integral_speed_sq`. Its proof follows the action of the parabolic orbits instead of the velocity field. There has been no peer review.
