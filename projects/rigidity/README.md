# Can a Sitnikov-type problem be transparent without being integrable?

**Question.** For $z''=-z/(z^2+c(t))^{3/2}$ with $c>0$ periodic, if every orbit that arrives parabolically from $-\infty$ leaves parabolically to $+\infty$, must $c$ be constant?

**Short answer.** Yes when $c$ is uniformly close to a constant with a given bound on its $C^3$ norm (Theorem 2). In general, yes up to a discrete set of parameters in natural families (Theorems 3 and 4). For an arbitrary $c$ the question is open.

**Status: grade P** (complete written proofs, AI-assisted, read by one AI referee, not peer reviewed, not machine checked). See "How this was checked".

## 1. Setting

$c$ is continuous, positive and $2\pi$-periodic, $U(z,c)=(z^2+c)^{-1/2}$, and $L=\tfrac12 z'^2+U$. Let $W^-$ be the set of orbits with $z\to-\infty$, $z'\to0^+$ as $t\to-\infty$, and $W^+$ the set with $z\to+\infty$, $z'\to0^+$ as $t\to+\infty$.

**Definition.** $c$ is *transparent* if every orbit of $W^-$ goes to $+\infty$ with $z'>0$ throughout and $z'\to0$.

An orbit of $W^-$ accelerates while $z<0$, so it always reaches $z=0$; afterwards it either keeps $z'>0$ or turns back. Constant $c$ is transparent by energy conservation. If $c$ is transparent, the map from orbits of $W^-$ to orbits of $W^+$ is a continuous, injective, degree-one map of circles, so it is onto and $W^-=W^+$.

**Sandwich.** Let $m\le c\le M$. On $W^+$ at $z\ge0$, and on $W^-$ at $z\le0$,

$$\sqrt2\,(z^2+M)^{-1/4}\le z'\le\sqrt2\,(z^2+m)^{-1/4}.$$

*Proof.* For $z\ge0$ the function $E_M=\frac12z'^2-(z^2+M)^{-1/2}$ has derivative $z'z[(z^2+M)^{-3/2}-(z^2+c)^{-3/2}]\le0$ and tends to $0$, so $E_M\ge0$. Similarly $E_m\le0$. The other case follows by reversing time. ∎

**Action.** Put $S_K(z)=2\sqrt2\,|z|^{1/2}$. A homoclinic orbit has the renormalised action

$$A=\lim_{T,T'\to\infty}\Big[\int_{-T'}^{T}L\,dt-S_K(z(T))-S_K(z(-T'))\Big].$$

It converges, uniformly given $m,M$: after subtracting the derivative of $\pm S_K$ the integrand is $\frac12(z'-\sqrt2|z|^{-1/2})^2+U-|z|^{-1}=O(|z|^{-3})$, and $\int|z|^{-3}dz/z'<\infty$. If $c$ is transparent, all homoclinics have the same $A$, because the first variation has only endpoint terms, which vanish in the limit. For constant $c$, scaling gives $A=A_1c^{1/4}$, and $dA/dc=-\frac12\int U^3dt<0$ gives $A_1<0$.

## 2. The kernel is positive

Let $z_0$ solve the problem with $c=1$: $z_0'=\sqrt2(1+z_0^2)^{-1/4}$, $z_0(0)=0$. Put $p=(1+z_0^2)^{-1/2}$ and

$$\hat g(\omega)=\int_{\mathbb R}p(s)^3\cos(\omega s)\,ds,\qquad T_0=\frac1{\sqrt2}\int_0^1(1-y^2)^{1/4}dy=0.618024\ldots$$

**Theorem 1.** There is a function $\Phi>0$ on $(0,\infty)$ with

$$e^{\omega T_0}\hat g(\omega)=\hat g(0)+2\int_0^\infty(1-e^{-\omega\tau})\Phi(\tau)\,d\tau .$$

So $\hat g(\omega)>0$ for all $\omega\ge0$, $e^{\omega T_0}\hat g(\omega)$ is increasing, and $e^{\omega T_0}\hat g(\omega)\sim C\omega^{1/5}$ with $C=1.5035\ldots$ In particular $e^{\omega T_0}\hat g(\omega)\ge c_1(1+\omega)^{1/5}$ with $c_1>0$.

*Proof.* **(i) Uniformisation.** Let $s(z)=2^{-1/2}\int_0^z(1+x^2)^{1/4}dx$ and $Q=\{\mathrm{Re}\,z>0,\ \mathrm{Im}\,z>0\}$. On $Q$, $\arg(1+z^2)\in(0,\pi)$, so $\arg s'(z)\in(0,\pi/4)$, $\mathrm{Re}\,s'>0$, and $s$ is injective on the convex set $Q$. On the boundary, $[0,\infty)\to[0,\infty)$, $i[0,1]\to i[0,T_0]$, and $i[1,\infty)$ goes to the ray from $iT_0$ in direction $e^{3\pi i/4}$; at infinity $s\sim\frac{\sqrt2}3z^{3/2}$. So $s(Q)$ contains the open first quadrant and $i(T_0,\infty)$. Hence $z_0$ is analytic in the first quadrant up to its boundary except at $iT_0$ and, using $z_0(-\bar s)=-\overline{z_0(s)}$, in the upper half plane minus the cut $i[T_0,\infty)$.

**(ii) A phase trap.** On the right side of the cut write $s=i(T_0+\tau)$, $W=1+z_0^2$, $\theta=\arg W$, $\zeta=\arg z_0$. Then $dW/d\tau=2\sqrt2\,i\,z_0W^{-1/4}$, and $z_0^2=W-1$ gives $\theta<2\zeta<180^\circ$. The sign of $d\theta/d\tau$ is that of $\sin(90^\circ+\zeta-\frac54\theta)$. Near $\tau=0$, $W\sim\mathrm{const}\,\tau^{4/5}$ with $\theta\to144^\circ$. At $\theta=120^\circ$ the angle in the sine is $\zeta-60^\circ>0$, so $\theta$ cannot fall through $120^\circ$; at $\theta=144^\circ$ it is $\zeta-90^\circ<0$, so $\theta$ cannot rise through $144^\circ$. Therefore $\frac32\theta\in(180^\circ,216^\circ]$ and $\Phi:=\mathrm{Im}\,W^{-3/2}=-|W|^{-3/2}\sin\frac{3\theta}2>0$.

**(iii) Contour.** Move the contour of $\int p^3e^{i\omega s}ds$ up onto the cut. Near $iT_0$, $p^3\sim\mathrm{const}\,(s-iT_0)^{-6/5}$; the divergent endpoint terms cancel against the small circle, leaving a Hadamard finite part. The two sides of the cut carry conjugate values, so $\hat g(\omega)=-2e^{-\omega T_0}\,\mathrm{FP}\!\int_0^\infty e^{-\omega\tau}\Phi\,d\tau$. Subtracting the case $\omega=0$ gives the formula, since $(1-e^{-\omega\tau})\Phi=O(\tau^{-1/5})$ near $0$. Watson's lemma gives the asymptotics. ∎

For mean value $c_0$, harmonic $k$ corresponds to $\omega=kc_0^{3/4}$. So the linearised splitting at a constant is injective on all harmonics, but its coefficients are exponentially small.

## 3. The remainder has the same exponential weight

Normalise $c=1+a$, with $a$ continuous, of any period, and $\eta=\|a\|_\infty$. For real $t_0$ and complex $s_0$, let $D(t_0,s_0)$ be minus the renormalised action of the $W^-$ path into $(t_0,z_0(s_0))$ followed by the $W^+$ path out of it. Then $\partial_zD=v^+-v^-$, the difference of the two velocities at that point.

**Lemma 1.** There are universal $c_1,C>0$ such that, for $0<\delta\le T_0/2$ and $\eta\le c_1\delta^{4/5}$, $D(t_0,\cdot)$ is analytic near $[-\frac\delta2,\frac\delta2]+i[0,T_0-\delta]$ and

$$D(t_0,s_0)=D_0+\tfrac12\int_{\mathbb R}a(t_0+x)\,p^3(s_0+x)\,dx+R,\qquad |R|\le C\eta^2/\delta,$$

with $D_0$ constant.

Only real times occur. The phase $s_0$ is complex, so $a$ is needed on the real line only.

*Proof.* Take the $W^+$ half: $z(t_0+x)=z_0(s)+\zeta$, $s=s_0+x$, $x\ge0$, $\zeta=0$ at $x=0$. Put $d=|s-iT_0|$; along the ray $d\ge\mathrm{const}\,(\delta+x)$. By (i) above, $|1+z_0^2|\asymp d^{4/5}$ for $d\le1$ and $\asymp d^{4/3}$ for $d\ge1$. With $f(z,c)=-z(z^2+c)^{-3/2}$ the equation is

$$\zeta''-f_z(z_0,1)\zeta=N,\qquad N=f(z_0+\zeta,1+a)-f(z_0,1)-f_z(z_0,1)\zeta .$$

The solutions $\psi_1=z_0'$ and $\psi_2=\psi_1\int_{s_0}^s\psi_1^{-2}$ of the homogeneous equation have Wronskian $1$ and satisfy (first value for $d\le1$, second for $d\ge1$)

$$|\psi_1|\asymp d^{-1/5},\,d^{-1/3};\quad|\psi_2|\lesssim d^{6/5},\,d^{4/3};\quad|\psi_1'|\lesssim d^{-6/5},\,d^{-4/3};\quad|\psi_2'|\lesssim d^{1/5},\,d^{1/3}.$$

The solution vanishing at $s_0$ and bounded at infinity is $\mathcal GN=-\psi_2\int_s^\infty\psi_1N-\psi_1\int_{s_0}^s\psi_2N$. Let $b=d^{-2}$ for $d\le1$ and $b=d^{-8/3}$ for $d\ge1$. If $|N|\le b$, integrating these powers gives $|\mathcal GN|\le C$ and $|(\mathcal GN)'|\le Cd^{-1}$, resp. $Cd^{-4/3}$. For example, for $d\le1$, $d^{6/5}\int_dr^{-11/5}dr$ and $d^{-1/5}\int^dr^{-4/5}dr$ are bounded.

Next, $|f_c(z_0,1)|\le Cb$. If $|\zeta|+|a|\le\kappa\min(d^{4/5},1)$ with $\kappa$ small, then $|(z_0+\zeta)^2+1+a|\ge\frac12|1+z_0^2|$ and $|D^2f|\le Cb/\min(d^{4/5},1)$. So $|N|\le Cb\,[\eta+(|\zeta|+\eta)^2\delta^{-4/5}]$, with the analogous bound for differences. For $\eta\le c_1\delta^{4/5}$ the map $\zeta\mapsto\mathcal GN$ is a contraction on $\|\zeta\|_\infty\le\kappa'\delta^{4/5}$; its fixed point is unique in that ball and satisfies $\|\zeta\|_\infty\le C'\eta$, $|\zeta'|\le C'\eta d^{-1}$, resp. $C'\eta d^{-4/3}$. It is analytic in $s_0$.

For the action, $L(z)-L(z_0)=z_0'\zeta'+z_0''\zeta+U_ca+\frac12\zeta'^2+q$ with $|q|\le C\eta^2d^{-2}$. The first two terms integrate to $[z_0'\zeta]=0$; also $S_K(z)-S_K(z_0)\to0$; $U_c=-\frac12p^3$; and the rest is at most $C\eta^2\int d^{-2}dx\le C\eta^2/\delta$. The $W^-$ half follows by reflection. Differentiating the truncated action in $s_0$ and letting the truncation go to infinity gives $\partial_zD=v^+-v^-$. ∎

**Lemma 2.** Let $1+a$ be transparent with period $P$, and let $\omega_k=2\pi k/P$. If $\eta\le c_2\min(1,\omega_k^{-4/5})$ then, for $k\ge1$, the Fourier coefficients of $a$ satisfy

$$|a_k|\le C(1+\omega_k)^{4/5}\eta^2 .$$

*Proof.* Let an orbit $O$ of $W^-$ cross $z=0$ at time $\tau$. By the sandwich, used on both sides because $c$ is transparent, $z(\tau+s)$ lies between the solutions for $c=m$ and $c=M$. The travel time to height $z$ changes by $O(\eta)$ uniformly in $z$, so $|z(\tau+s)-z_0(s)|\le C''\eta$ for all $s$. The time $\tau$ takes all real values. So for given $t_0$ and small real $s_0$ some $O$ passes through $(t_0,z_0(s_0))$ and stays $O(\eta)$-close to the corresponding translate of $z_0$. For real $s_0$ we may take $\delta=T_0/2$ in the contraction. For $\eta$ small, $O$ lies in the ball where the fixed point is unique (the constants $C'$ and $C''$ need not agree), so its two halves are the solutions of Lemma 1. Hence $\partial_zD=0$ for real $s_0$ near $0$, and by analyticity $D(t_0,\cdot)$ is constant on its whole domain. The constant is minus the common action, so it does not depend on $t_0$.

Now take $s_0=i\sigma$, $\sigma=T_0-\delta$, $\delta=\min(T_0/2,1/\omega_k)$. Shifting the contour, the $k$-th Fourier coefficient in $t_0$ of the linear term is $\frac12a_ke^{\omega_k\sigma}\hat g(\omega_k)$. So $\frac12|a_k|e^{\omega_k\sigma}\hat g(\omega_k)\le C\eta^2/\delta$, and Theorem 1 gives the claim: the factors $e^{\pm\omega_kT_0}$ cancel. ∎

## 4. Local rigidity

**Theorem 2.** For all $c_0,M>0$ there is $\varepsilon>0$ such that if $c$ has mean $c_0$, $\|c\|_{C^3}\le M$, $\|c-c_0\|_{C^0}\le\varepsilon$ and $c$ is transparent, then $c$ is constant.

*Proof.* Scale to mean $1$, so $a_0=0$. If $N\omega_1\le(c_2/\eta)^{5/4}$, Lemma 2 and the $C^3$ bound give

$$\eta\le2\sum_{k\le N}|a_k|+2\sum_{k>N}|a_k|\le C\eta^2N^{9/5}+CN^{-5/2}\|a\|_{C^3}.$$

Take $N=\lfloor\kappa\eta^{-5/9}\rfloor$ with $\kappa$ small and fixed. This is allowed for small $\eta$ since $\frac59<\frac54$. The first term is at most $\eta/4$. The second is $O(\eta^{25/18})\|a\|_{C^3}\le\eta/4$ for small $\eta$. So $\eta\le\eta/2$, that is $\eta=0$. ∎

**Theorem 3.** Let $a$ be continuous with mean zero. If for some $k\ge1$

$$|a_k|>\frac C{c_0}(1+kc_0^{3/4})^{4/5}\|a\|_\infty^2\quad\text{and}\quad\|a\|_\infty\le c_2c_0\min\big(1,(kc_0^{3/4})^{-4/5}\big),$$

then $c_0+a$ is not transparent. So for each fixed non-constant continuous $a$ with mean zero, $c_0+\mu a$ is not transparent for small $\mu\ne0$, and $\kappa+a$ is not transparent for all large $\kappa$.

*Proof.* This is Lemma 2 after scaling $z=c_0^{1/2}Z$, $t=c_0^{3/4}T$. For $\kappa+a$, fix $k$ with $a_k\neq0$: the first condition reads $|a_k|>C_k\kappa^{-2/5}\|a\|^2_\infty$, the second $\|a\|_\infty\le C_k'\kappa^{2/5}$. Both hold for large $\kappa$. ∎

## 5. Discreteness, without closeness to a constant

**Theorem 4.** (a) Let $\mu\mapsto c_\mu$ be real-analytic from an interval $J$ to positive continuous $2\pi$-periodic functions. Either every $c_\mu$ is transparent, or the transparent $\mu$ form a closed discrete subset of $J$.

(b) Let $c$ be positive, continuous and not constant. Then $\{\lambda>0:\lambda c\text{ transparent}\}$ is discrete in $(0,\infty)$ and bounded away from $0$, and $\{\kappa>-\min c:c+\kappa\text{ transparent}\}$ is discrete and bounded above.

(c) The non-constant transparent $c$ form a set that is relatively closed among non-constant positive continuous functions, nowhere dense and Haar null.

*Proof of (a).* *Local manifolds.* For $|z|\ge Z$ the orbits of $W^+$ form a graph $v=\phi^+(t,z;\mu)$, analytic in $(z,\mu)$. To see this, repeat the contraction of Lemma 1 around the Kepler orbit $(9/2)^{1/3}s^{2/3}$ on $s\ge s_1$ with $s_1$ large, treating $c_\mu$ as a forcing of size $O(s^{-8/3})$; it works uniformly for $\mu$ in compact sets, including complex $\mu$ near $J$. By the sandwich every orbit of $W^+$ lies on this graph once $z\ge Z$. The same holds for $W^-$.

*Closedness.* For transparent $\mu_n\to\mu_*$ the sandwich bounds the transit time from $-Z$ to $Z$ and keeps $z'$ bounded below there. Pass to the limit.

*Accumulation.* Let $\mu_*\in J$ be an accumulation point of transparent parameters; it is transparent. Follow the $W^-_\mu$ orbit that is at $-Z$ at time $t_1$ for a fixed time $T$ long enough that it is beyond $Z$ for $\mu$ near $\mu_*$, reaching $(z_2,v_2)$. The function $G(t_1,\mu)=v_2-\phi^+(t_1+T,z_2;\mu)$ is analytic in $\mu$ on a neighbourhood of $\mu_*$ independent of $t_1$, and vanishes along a sequence tending to $\mu_*$. So $G\equiv0$ and all $\mu$ near $\mu_*$ are transparent. The set of accumulation points is therefore open and closed in $J$, so it is empty or all of $J$. ∎

*Proof of (b).* By (a) it is enough to exclude one end of each family. For $c+\kappa$ use Theorem 3. For $\lambda c$ with $\lambda\to0$, rescaling gives $z''=-z/(z^2+c(\epsilon T))^{3/2}$ with $\epsilon=\lambda^{3/4}\to0$. If this is transparent along a sequence $\epsilon\to0$, the homoclinic crossing $z=0$ at time $\tau/\epsilon$ converges locally uniformly to that of the constant $c(\tau)$, and by the uniform tail bound its action tends to $A_1c(\tau)^{1/4}$. For each $\epsilon$ all actions are equal, so $c(\tau)$ does not depend on $\tau$, a contradiction. ∎

*Proof of (c).* Closedness is as in (a). By (b), every line $\{c+\kappa\}$ meets the set in a countable discrete set. So the set has empty interior. It is a Borel set, being relatively closed in an open set, and Lebesgue measure on a segment of constants is a transverse measure. ∎

**What this does and does not say about chaos.** Theorem 4 concerns transparency only. For **even, Lipschitz** $c$ there is a separate, machine-checked theorem: if the critical escape speed at $z=0$, as a function of time, is not even, then there are oscillatory motions and motions with prescribed crossing times. For even $c$, an even critical speed is the same as transparency. So, for even Lipschitz $c$, the exceptional parameters above are the only ones where oscillation could fail. Nothing of this kind is claimed here for other $c$.

## 6. Transparent time-periodic potentials exist in general

The special form $U(z,c(t))$ matters. For $z''=\partial_zV(z,t)$, choose any smooth $S(t,z)$, $2\pi$-periodic in $t$, with $S_z>0$ and, as $z\to\pm\infty$, $S=\pm S_K+\mathrm{const}_\pm+\sigma$, where $\partial_z^j\sigma=O(|z|^{-1/2-j})$ for $j\le3$ and $\partial_z^j\sigma_t=O(|z|^{-2-j})$ for $j\le2$. Put

$$V=S_t+\tfrac12S_z^2 .$$

Then $V=|z|^{-1}+O(|z|^{-2})$ with matching derivative bounds. Every orbit of $z'=S_z(t,z)$ solves $z''=V_z$ and runs parabolically from $-\infty$ to $+\infty$. These are all the parabolic orbits. Indeed a parabolic orbit has $z'=\sqrt2|z|^{-1/2}(1+O(|z|^{-1}))$, so it stays at bounded distance from a Kepler parabolic orbit, and the contraction used for Theorem 4(a) makes its velocity at a given $(t,z)$ with $|z|$ large unique. So $V$ is transparent.

**An explicit even example.** Let $\psi=z+\epsilon\cos t\;z(1+z^2)^{-5/2}$ and

$$w=-\frac{\psi_t}{\psi_z}=\frac{\epsilon\sin t\;z(1+z^2)^{-5/2}}{1+\epsilon\cos t\,(1-4z^2)(1+z^2)^{-7/2}},\qquad S=\int_0^{\psi}\!\sqrt2(1+x^2)^{-1/4}dx-\int_z^\infty\! w\,dx .$$

The first term of $S$ is transported by $w$, so for small $\epsilon$

$$V=\frac{\psi_z^2}{\sqrt{1+\psi^2}}+\frac{w^2}2-\int_z^\infty w_t\,dx .$$

This $V$ is even in $z$, analytic, $2\pi$-periodic, time dependent and transparent. Expanding,

$$V=(1+z^2)^{-1/2}-\tfrac\epsilon3\cos t\,(1+z^2)^{-3/2}+\epsilon\cos t\,\frac{2-9z^2}{(1+z^2)^4}+O(\epsilon^2).$$

The first two terms are, to first order, the Sitnikov potential with $c=1+\frac{2\epsilon}3\cos t$, which is not transparent for small $\epsilon\ne0$ by Theorem 3. A correction of size $z^{-6}$ removes the splitting.

## 7. The tails cannot decide the question

**Proposition.** For every $c$ and every sufficiently large $Z$ there is a transparent $2\pi$-periodic potential $V$ with $V(z,t)=U(z,c(t))$ for $|z|\ge Z$. It is smooth in $z$ and continuous in $t$, and smooth in both if $c$ is smooth.

*Proof.* For $|z|\ge Z$ let $S^\pm$ be the generating functions of $W^\pm$, so $S^\pm_z=\phi^\pm>0$ and $S^\pm_t+\frac12(S^\pm_z)^2=U$. Take $S=S^-$ for $z\le-Z$ and $S=S^++K$ for $z\ge Z$ with $K$ large, and interpolate smoothly in between with $S_z>0$. Put $V=S_t+\frac12S_z^2$. The orbits of $z'=S_z$ are parabolic at both ends, and by Section 5 they are all the parabolic orbits. ∎

So no argument that uses only expansions or identities at $z\to\pm\infty$ can prove that transparent implies constant. The region $|z|\sim\sqrt c$ has to enter.

## 8. What is open

**The global case.** Is there any non-constant transparent $c$? Theorem 4 excludes no particular $c$ far from constants. It also leaves open whether transparent parameters can accumulate at $\lambda\to\infty$ or $\kappa\to-\min c$.

*Why the local proof does not extend.* Lemma 1 compares the $k$-th coefficient with its linear part only for $\omega_k^{4/5}\eta\lesssim1$. For small $\eta$ the smoothness of $c$ takes care of the other harmonics; for $\eta$ of order one no useful range is left. Heuristically, a perturbation of size $\eta$ moves the complex singular time of the homoclinic by an amount of order $\eta$, which changes the exponent. This is a picture, not a proved statement. A global proof along these lines would need control of complex homoclinics up to their first singularity.

**A numerical search, and why it is weak evidence.** For $c=g(1+\mathrm{Re}\sum_{k\le N}A_ke^{ikt})$, $0.03\le g\le8$, the splitting coefficients $e_k$ at $z=0$ were normalised so that linear theory gives $e_k=A_k$. Then $|e|/|A|$ was minimised from random starts, over the first $N$ coefficients or over the first $8$.

| $N$ | starts | smallest ratio, first $N$ | smallest ratio, first $8$ |
|---|---|---|---|
| 1 | 23 / 27 | 1.00 | 1.00 |
| 2 | 17 / 19 | 0.88 | 0.92 |
| 3 | 11 / 12 | 0.66 | 0.79 |
| 4 | 13 / 17 | 0.59 | 0.60 |
| 6 | 8 / 9 | 0.36 | 0.51 |

No transparent $c$ appeared. But the minimum falls as $N$ grows, the starts are few, the range of $g$ is limited, and for large $g$ and $N$ the normalised high coefficients become very large and the test is uninformative. The table supports the conjecture only for few harmonics in this range.

## 9. Related work

This is based on a limited literature search. No theorem of the form "unsplit separatrix implies autonomous" was found, which does not prove that none exists.

- M. Bialy, [On Newton equations which are totally integrable at infinity](https://arxiv.org/abs/1505.07971): Hopf-type rigidity for time-periodic potentials on tori of dimension at least 3. It assumes a whole neighbourhood of infinity filled by minimal orbits, not one invariant manifold.
- A. Delshams, Yu. Fedorov, R. Ramírez-Ros, [splitting for billiards near ellipsoids](https://web.ma.utexas.edu/mp_arc-bin/mpa?yn=00-465): non-quadratic entire symmetric perturbations split the separatrices.
- F. Battelli, M. Fečkan, [equations whose Melnikov map has an infinite-dimensional kernel](https://ejde.math.txstate.edu/Volumes/2002/13/battelli-tex).
- M. Garrido, P. Martín, J. Paradela, [Parabolic saddles and Newhouse domains in celestial mechanics](https://arxiv.org/abs/2411.02761): Appendix B recalls the first-order splitting for the Sitnikov problem at small eccentricity.
- The paired note "general primaries" treats the same equation for general $c$. It is related, but nothing here depends on it.

## 10. How this was checked

- The proofs were written with AI assistance. One AI referee read them independently and found no defect in the results of Sections 2–5 or the even example in Section 6. The general statement in Section 6, the regularity in Section 7 and the wording on chaos in Section 5 were corrected after that report. There has been no peer review, and these theorems are not formalised.
- Theorem 1 was compared with direct quadrature for $0.1\le\omega\le40$: $e^{\omega T_0}\hat g(\omega)$ rises from $1.694$ at $\omega=0$ to $3.205$ at $\omega=40$, consistent with $C\omega^{1/5}$.
- The bound $|R|\le C\eta^2/\delta$ was tested on complex orbits for $a=A\cos mt$ with $\delta=1/(2m)$. The second harmonic times $\delta/A^2$ was $0.027,0.022,0.020,0.018$ for $m=2,4,8,16$, and the same for $A=0.01$ and $0.02$.
- For the even example with $\epsilon=0.3$, the acceleration along $z'=S_z$ agreed with $V_z$ to about $10^{-12}$ at three test points.
- Constants such as $\varepsilon$ in Theorem 2 are not computed.
