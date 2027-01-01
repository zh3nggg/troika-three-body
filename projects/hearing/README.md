# Can one hear the primaries?

**Question.** In a Sitnikov-type problem $z''=-z/(z^2+c(t))^{3/2}$ with $c>0$ periodic, let $V(t)$ be the critical launch speed from $z=0$ at date $t$: faster particles escape, slower ones fall back. Does the function $V$ determine $c$?

**Short answer.** Locally yes, near every constant $c$ and near every $c$ in an open dense set (Theorems 3, 4 and Corollary 5). The price is exactly two derivatives. Whether two very different $c$ can share the same $V$ is open. On the way one finds that for the Sitnikov problem the mean of $V^2$ is the same for all eccentricities (Theorem 1).

**Status: grade P** (complete written proofs, AI-assisted, read by one independent AI referee, not peer reviewed, not machine checked). See "How this was checked".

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

Theorems 3 and 4 do not exclude a distant $c$ with the same $V$.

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

## 6. The global question

**Open.** Is $F$ injective on $\mathcal P$?

**Proposition 6.** Suppose that $DF(c)$ is injective for every $c\in\mathcal P$ and that $F$ is proper as a map onto its image. Then $F$ is injective.

*Proof.* By index $0$ and the inverse function theorem, $F$ is a local homeomorphism and $F(\mathcal P)$ is open and connected. Being proper, $F$ is a finite covering of $F(\mathcal P)$. Translations in time act continuously on the finite fibre over a constant $V$, so they fix each of its points, which are therefore constant functions $c$. Constant $c$ gives $V=\sqrt2\,c^{-1/4}$, so the fibre is a single point, and the covering has one sheet. ∎

Neither hypothesis is known. If some non-constant $c$ had a constant $V$, its time translates would form a curve in a fibre, and $DF(c)$ would be singular.

## 7. Numerical experiments

The scripts are in [`code`](code). They are experiments, not proofs.

- **Mean square** (`invert.py`). For $c=1+0.5\cos t+0.3\sin2t$ both sides of Theorem 1 are $2.1778088$. For Kepler $e=0.3$ and $0.6$ both are $4.0000000$.
- **Recovery** (`invert.py`). $c=1+0.5\cos t+0.3\sin2t+0.1\cos3t-0.05\sin4t$ was recovered from $V$ by Newton's method, starting from a constant. After five steps the largest coefficient error was $5\cdot10^{-9}$.
- **Search for a singular derivative** (`second_kind.py`, `scan.py`). Formula (1) was discretised in the form identity plus compact. The cases were Kepler $e=0.8,0.9,0.97$ on three time scales, each with 16 and 32 harmonics, and 72 others: narrow dips and peaks of $c$ by a factor $e^{\pm3}$, and random $c$ whose logarithm has coefficients with absolute sum up to 4. The determinant never changed sign. An earlier scan in an ill-conditioned form had shown one sign change, at $e=0.97$, which the better-conditioned form did not reproduce. In the most extreme cases the smallest singular value is only about $3\cdot10^{-5}$ of the largest, so these are weak evidence.

This is consistent with injectivity of $DF(c)$ everywhere. That alone would not give global uniqueness.

## 8. Related work

A brief search found neither the inverse problem nor Theorem 1 in the literature, which is weak evidence of novelty. The mechanism of Theorem 1 is standard, and only its consequence for the Sitnikov problem may be new.

- S. Luo, H. V. Tran, Y. Yu, [Some inverse problems in periodic homogenization of Hamilton–Jacobi equations](https://arxiv.org/abs/1505.05943): what the effective Hamiltonian says about a potential. Only the abstract was consulted.
- L. Bakker, S. Simmons, [A separating surface for Sitnikov-like n+1-body problems](https://arxiv.org/abs/1410.2636): the surface between escape and return. Only the abstract was consulted.

## 9. How this was checked

The proofs were written with AI assistance. One AI referee who had not taken part read a draft from the beginning, re-derived the lemmas and theorems and repeated part of the numerics, but did not see the search for a singular derivative. The referee found Theorems 1 to 4 correct, one false side remark (now the corrected remark in Section 3, whose counterexample was confirmed numerically), and gaps in the existence and uniqueness of $V$, the uniformity in $t$, the derivative $v_t$ and Section 6. These have been repaired as the referee proposed. Corollary 5 was added later and has been checked only by its author. There has been no peer review, and nothing here is formalised.
