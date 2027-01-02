# One velocity curve shows a tilted system of light planets, up to its mirror image

**Question.** We see a star and know exactly how fast it moves along the line of sight. Its planets are dark and light, and their orbits are tilted against each other. How much does this one curve tell?

**Short answer.** Everything except a reflection: the masses of the star and of the planets, the inclinations and the orientation of the orbits. The information sits in the small mutual perturbations, and the reason lies in complex time, where the planets meet.

**Status.** The theorem is proved on paper (P), three algebraic steps are in Lean (L). It concerns exact data and sufficiently light planets, without an estimate of how light. Author [zh3nggg](https://github.com/zh3nggg), prepared with AI assistance (Claude).

## 1. Question and result

A star has $n\ge2$ light planets. We know exactly its velocity along the line of sight during some interval. As long as the planets do not disturb each other, the curve is a sum of $n$ Keplerian signals. Each signal gives five numbers: period, eccentricity, time of pericentre, amplitude and argument of pericentre. Hidden are the mass of the star, the $n$ inclinations and the $n-1$ relative directions of the nodes on the sky, $2n$ numbers in all. They enter only through the mutual perturbations, which are smaller by a factor of the order of the planetary masses. What do the perturbations tell?

One ambiguity is obvious. A reflection in a plane that contains the line of sight does not change the velocity. Another was found in the preceding note ([One body of three](../one-of-three/README.md)): in a coplanar system only the products $m\sin^3i$ can be seen.

**Theorem.** Let a generic planetary system be given in which no two orbits lie in one plane, with planetary masses $\varepsilon\mu_j$. Let $I$ be a compact time interval and $C$ a bound such that the system lies within the bounds $\mathcal K(C)$ of Section 2. There is $\varepsilon_0>0$, depending on the system, on $I$ and on $C$, such that for $0<\varepsilon<\varepsilon_0$ the following holds. Among all systems with the same number of planets, with planetary masses $\varepsilon\mu_j'$ and within the bounds $\mathcal K(C)$, exactly two have the same line-of-sight velocity of the star during $I$, up to an additive constant, the numbering of the planets and a rotation about the line of sight: the system itself and its mirror image.

The mirror image is a different system, because a system that agrees with it after a rotation lies in a plane.

So in principle a single velocity curve gives the masses of the star and of all planets, all inclinations up to the reflection, and all mutual inclinations. No measured mass of the star is needed, only the a priori bounds. The bounds are a real restriction: competitors with much heavier planets, with nearly face-on orbits or with another number of planets are not excluded. Newtonian point masses are assumed.

**The idea.** In complex time the planets meet. The squared distance of two planets is an analytic function of time, and it has zeros at complex times $t_\ast$. At such a time the perturbation of the star has a branch point of the form $(t-t_\ast)^{1/2}$. The *positions* of the branch points determine how the two orbits are oriented relative to each other. Their *strengths* determine the direction of the line of sight and the mass of the star. In a coplanar system the strengths see only the projection of the line of sight onto the common plane, and this is the scaling $m\sin^3i$.

## 2. Setting

Let $G=1$, $F(r)=r/|r|^3$, and let $e_z$ be the unit vector along the line of sight. With the star of mass $m_0$ at $x_0$ and $r_j=x_j-x_0$, Newton's equations are
$$\ddot x_0=\varepsilon\sum_j\mu_jF(r_j),\qquad \ddot r_j=-m_0F(r_j)-\varepsilon\Big[\mu_jF(r_j)+\sum_{k\ne j}\mu_k\big(F(r_k)+F(r_j-r_k)\big)\Big].\tag{1}$$
Fix a compact interval $I$ and $t_0\in I$. The state at $t_0$ is described by the ellipses on which the planets would move for $\varepsilon=0$: period $P_j=2\pi/n_j$, semi-major axis $a_j=(m_0/n_j^2)^{1/3}$, eccentricity $e_j$, time of pericentre $T_j$, and orthonormal vectors $p_j,q_j$ along the axes, $N_j=p_j\times q_j$. Thus for $\varepsilon=0$
$$r_j=a_j\big[(\cos E_j-e_j)p_j+\beta_j\sin E_j\thinspace q_j\big],\quad E_j-e_j\sin E_j=n_j(t-T_j),\quad\beta_j=\sqrt{1-e_j^2},\quad \rho_j=|r_j|=a_j(1-e_j\cos E_j).$$
Write $e_z=s_ju_j+c_jN_j$ with a unit vector $u_j$ in the plane of the orbit and $s_j=\sin i_j>0$.

**Bounds.** The class $\mathcal K(C)$ consists of the systems with $n$ planets for which $m_0,\mu_j,a_j$ lie in $[1/C,C]$, the numbers $e_j,1-e_j,s_j$ are at least $1/C$, and the unperturbed bodies stay at distances at least $1/C$ from each other during $I$.

**Expansion.** Uniformly on $I$ and with derivatives in the parameters,
$$\ddot z_0=\varepsilon f_1+\varepsilon^2f_2+O(\varepsilon^3),\qquad f_1=\sum_j\mu_j\thinspace e_z\cdot F(r_j),\quad f_2=\sum_j\mu_j\thinspace e_z\cdot DF(r_j)r_j^{1},\tag{2}$$
where $r_j$ is now the unperturbed motion and $r_j^1$ the first-order perturbation. Since $F(r_j)=-\ddot r_j/m_0$,
$$f_1=-\frac{d^2}{dt^2}\sum_j\big[X_j(\cos E_j-e_j)+Y_j\sin E_j\big],\qquad X_j=\frac{\mu_ja_j}{m_0}\thinspace e_z\cdot p_j,\quad Y_j=\frac{\mu_ja_j\beta_j}{m_0}\thinspace e_z\cdot q_j.\tag{3}$$
So $f_1$ depends only on the **visible parameters** $\theta=(P_j,e_j,T_j,X_j,Y_j)_j$. They determine $u_j$ in the basis $p_j,q_j$ and the number
$$\kappa_j=\mu_jm_0^{-2/3}s_j>0.\tag{4}$$
The **hidden parameters** $h$ are $m_0$, the $n$ inclinations and the $n-1$ differences of the nodes.

**Complex time.** Put $\cosh\eta_j=1/e_j$. The function $E_j(t)$ has square-root branch points exactly where $\rho_j=0$, that is $E_j=2\pi k\pm i\eta_j$, at the times $T_j+kP_j\pm ih_j$ with $h_j=(\eta_j-e_j\sinh\eta_j)/n_j$ up to sign. Let $S$ be the Riemann surface of $(E_1,\dots,E_n)$ over the $t$-plane, that is the set of all $(t,E_1,\dots,E_n)$ that satisfy Kepler's equations. For a pair let $D_{jk}=(r_j-r_k)\cdot(r_j-r_k)$, a Laurent polynomial in $x_j=e^{iE_j}$, $x_k=e^{iE_k}$.

**Genericity.** We assume

1. the periods are different, and the branch points of $E_j$ and $E_k$ lie at different times for $j\neq k$;
2. each $D_{jk}$ has no multiple factors, and $r_j\cdot r_k\ne0$ when $\rho_j=\rho_k=0$;
3. with $w_j^\pm=a_j(p_j\mp i\beta_jq_j)$, for all choices of signs $\sigma,\sigma'$ the equation $(w_j^\sigma-\zeta w_k^{\sigma'})\cdot(w_j^\sigma-\zeta w_k^{\sigma'})=0$ is not solved by $\zeta=\sigma\sigma' e_jn_k/(e_kn_j)$;
4. no two orbits lie in one plane.

Conditions 2 and 3 are algebraic in the orbits and hold in an example ([`generic.py`](generic.py), exact arithmetic modulo a prime). So all four hold outside a set of measure zero. Condition 4 is the essential one.

**Lemma 1.** $S$ is connected.

*Proof.* The entire function $E-e\sin E$ has no finite asymptotic values. Suppose it stays bounded on a curve to infinity. Then $\sin E/E\to1/e$. Hence $|\mathrm{Im}\thinspace E|$ grows like $\log|E|$ and $|\mathrm{Re}\thinspace E|\to\infty$, so the argument of $\sin E$ changes without limit, while that of $E$ tends to $0$ or $\pi$. This is a contradiction. As the critical values are discrete, the function is a covering away from them. So $E_j(t)$ continues along every path that avoids its branch points, and its Riemann surface is connected. A small loop around a branch point of $E_j$ acts on the sheets of $E_j$ and, by condition 1, leaves all sheets of the other $E_k$ alone. The monodromy group therefore contains the product of the groups of the single functions, and it acts transitively on the sheets of $S$. ∎

**Lemma 2.** Let $Z$ be a component of the curve $D_{jk}=0$ in $(\mathbb C^\ast)^2$. Then there are infinitely many points of $Z$ that belong to $S$ and at which $D_{jk}$, as a function of $t$ along $S$, has a simple zero.

*Proof.* On $Z$ consider $h=(E_j-e_j\sin E_j)/n_j+T_j-(E_k-e_k\sin E_k)/n_k-T_k$, a function on a covering of $Z$. Its zeros are the points of $S$. The curve $Z$ has an end. There one of $x_j,x_k$ tends to $0$ or $\infty$. The terms of $D_{jk}$ of highest degree in $x_j^{\pm1}$ and in $x_k^{\pm1}$ are $a_j^2e_j^2x_j^{\pm2}/4$ and $a_k^2e_k^2x_k^{\pm2}/4$, so the other one tends to $0$ or $\infty$ as well. Let $\xi_j=x_j^{\sigma}$ and $\xi_k=x_k^{\sigma'}$ be the powers that tend to $\infty$. To leading order $r_j=\xi_jw_j^{\sigma}/2$, so $\xi_k/\xi_j$ tends to a root $\zeta$ of the equation in condition 3. Hence with a local parameter $\xi\to\infty$, $\xi_j\sim\xi^m$, up to a constant factor,
$$h=A\xi^m(1+o(1))-i\thinspace m\Big(\frac{\sigma}{n_j}-\frac{\sigma'}{n_k}\Big)\log\xi+O(1).$$
By condition 3 $A\ne0$, and by condition 1 the coefficient of the logarithm is not zero. By Rouché's theorem such a function has infinitely many zeros on the covering with $\xi\to\infty$, near the solutions of $A\xi^m=\mathrm{const}\cdot\log\xi$ with large imaginary part of $\log\xi$. They are simple, as there $\xi\thinspace dh/d\xi\sim mA\xi^m$. At a smooth point of $Z$ a simple zero of $h$ means that $S$ and $Z$ cross transversally, so $D_{jk}$ has a simple zero along $S$. ∎

## 3. The branch points of the perturbation

**Lemma 3.** The function $f_2$ continues analytically along all paths in $S$ that avoid the points with $\rho_j=0$ and with $D_{jk}=0$. At a simple zero $t_\ast$ of $D=D_{jk}$ at which $\rho_1\cdots\rho_n\neq0$ and no other $D_{lm}$ vanishes, it has the form
$$f_2=-\frac{4\mu_j\mu_k}{\dot D^2}\thinspace(e_z\cdot V_{jk})\thinspace D^{1/2}+A+O(D^{3/2}),\qquad V_{jk}=\big[DF(r_j)-DF(r_k)\big]\thinspace(r_k-r_j),\tag{5}$$
where $\dot D$ and $V_{jk}$ are taken at $t_\ast$ and $A$ is analytic near $t_\ast$ on $S$. The formula holds for each branch of $f_2$, with one of the two signs of $D^{1/2}$. More precisely $f_2=\Phi D^{1/2}+\Psi$ with $\Phi,\Psi$ analytic in $t$ and in the parameters of the system.

*Proof.* The first-order perturbation solves the linear equation
$$\ddot r_j^1=-m_0DF(r_j)r_j^1-\mu_jF(r_j)-\sum_{k\neq j}\mu_k\Big(F(r_k)+\frac{r_j-r_k}{D_{jk}^{3/2}}\Big),$$
whose coefficients are analytic away from the points named. Near $t_\ast$ the singular part of the right side is $\mu_k(r_k-r_j)D^{-3/2}$ for planet $j$ and $-\mu_j(r_k-r_j)D^{-3/2}$ for planet $k$. Integrating twice, $D^{-3/2}$ becomes $-4D^{1/2}/\dot D^2$ to leading order. So $r_j^1$ contains $-4\mu_k(r_k-r_j)D^{1/2}/\dot D^2$ and $r_k^1$ contains $+4\mu_j(r_k-r_j)D^{1/2}/\dot D^2$. All further singular terms are half-integral powers of higher order. Insert this in $f_2$. The equation is linear, its coefficients are analytic at $t_\ast$, and half-integral powers integrate to half-integral powers without logarithms. So the solution is the sum of a part odd in $D^{1/2}$ and an analytic part, which is the form $\Phi D^{1/2}+\Psi$. The function $\Phi$ is half the difference of $f_2$ and its continuation once around $D=0$, divided by $D^{1/2}$. It is single-valued and bounded, hence analytic, also in the parameters, as long as the path avoids the other singular points. ∎

[`singular.py`](singular.py) confirms (5) numerically at three encounters of a random pair of orbits: the jump around $t_\ast$ agrees with the formula, with an error that decreases in proportion to the radius of the circle. For two of them radii up to $0.02$ suffice. The third lies at a distance of only $0.004$ from a branch point of one planet, and there the radius has to be $10^{-3}$ or less.

**Lemma 4.** $e_z\cdot V_{jk}$ does not vanish identically on any component $Z$ of $D_{jk}=0$. If $c$ is a fixed vector and $c\cdot V_{jk}=0$ at infinitely many points of every component $Z$, and the two planes are different, then $c=0$.

*Proof.* On a component $Z$ at least one coordinate, say $x_j$, is not constant. It takes the two values with $E_j=\pm i\eta_j$, where $\rho_j=0$, at points of $Z$: the other coordinate stays finite and not zero there, as seen in the proof of Lemma 2. Moreover $x_k$ is not constant either, since for constant $x_k$ the term $x_j^{2}$ of $D_{jk}$ could not be balanced. At such a point $0=D_{jk}=\rho_k^2-2r_j\cdot r_k$, and $\rho_k\ne0$ by condition 2. With $w=r_k-r_j$, $w\cdot w=0$,
$$V_{jk}=w(\rho_j^{-3}-\rho_k^{-3})-3\big[r_j(r_j\cdot w)\rho_j^{-5}-r_k(r_k\cdot w)\rho_k^{-5}\big],$$
and $r_j\cdot w\to\rho_k^2/2\ne0$. So $c\cdot V_{jk}$ is unbounded near the point unless $c\cdot r_j=0$ there. The two vectors $r_j$ at $E_j=\pm i\eta_j$ are $a_j[(1/e_j-e_j)p_j\pm i\beta_j\sinh\eta_j\thinspace q_j]$. They span the complexified plane of orbit $j$. If $c\cdot V_{jk}$ vanishes at infinitely many points of $Z$, it vanishes on $Z$, and so $c$ is orthogonal to plane $j$, and by the same argument to plane $k$. For $c=e_z$ this is impossible because $s_j>0$. For general $c$ it gives $c=0$ if the planes differ. ∎

## 4. What the perturbation determines

Measure lengths in units of $m_0^{1/3}$: $r_j=m_0^{1/3}\hat r_j$, $D=m_0^{2/3}\hat D$, $V=m_0^{-2/3}\hat V$. By (4) the coefficient in (5) is
$$-4\thinspace\kappa_j\kappa_k\thinspace\hat c_{jk}\cdot\hat V_{jk}\thinspace\hat D^{1/2}/\dot{\hat D}^{2},\qquad \hat c_{jk}=\frac{m_0^{-1/3}}{s_js_k}\thinspace e_z.\tag{6}$$
Given $\theta$, the function $\hat D_{jk}=\hat\rho_j^2+\hat\rho_k^2-2\hat r_j\cdot\hat r_k$ depends only on the four products of $p_j,q_j$ with $p_k,q_k$.

**Proposition 5.** Let $p$ be a system as in the Theorem and $p'\in\mathcal K(C)$ a system with the same visible parameters $\theta$. If $f_2(p)-f_2(p')$ continues analytically to all points of $S$ with $\rho_1\cdots\rho_n\neq0$, along all paths, then $p'$ is $p$ or its mirror image, up to rotations about the line of sight.

*Proof.* Consider a pair $j,k$ and a component $Z$ of $\hat D_{jk}=0$. By Lemmas 2 and 4 there are infinitely many points of $S$ over $Z$ at which $f_2(p)$ has a term $\hat D_{jk}^{1/2}$ with nonzero coefficient. If $n\geq3$, the other $E_l$ can be chosen at such a point without changing $t_\ast,E_j,E_k$, by Lemma 1. Over $t_\ast$ each of them has infinitely many sheets, with infinitely many values of $x_l$. Choose them one after the other, such that no other squared distance, neither of $p$ nor of $p'$, vanishes at the point. Also avoid the single value with $\rho_l=0$, if it occurs over $t_\ast$. This is possible since for given $x_m$ each of these equations has finitely many solutions $x_l$, and $t_\ast$ and $x_l$ determine $E_l$. Continue both functions to this point along one path that avoids the singular points of $p$ and of $p'$. One more turn around $t_\ast$ changes $f_2(p)$, and it does not change the difference $f_2(p)-f_2(p')$. At such a point $f_2(p')$ must be singular too, so $\hat D_{jk}'(t_\ast)=0$ by Lemma 3. Thus $\hat D_{jk}'$ vanishes at infinitely many points of $Z$, hence on $Z$. This holds for all components, and $\hat D_{jk}$ has no multiple factors, so $\hat D_{jk}$ divides $\hat D_{jk}'$. Both have the same Newton polygon, with the same coefficients of $x_j^{\pm2}$. So $\hat D_{jk}'=\hat D_{jk}$, and the products of $p_j,q_j$ with $p_k,q_k$ agree.

These products determine the components of $p_k,q_k$ in the plane $j$. The normal components $(x,y)$ satisfy $x^2,y^2,xy=$ known, so they are known up to a common sign. The two cases are related by the reflection in the plane $j$. So after replacing $p'$ by its mirror image, if necessary, the pair of orbits $j,k$ is the same for $p$ and $p'$ up to a rotation. Then $\hat V_{jk}'=\hat V_{jk}$. The roots $\hat D_{jk}^{1/2}$ and $\hat D_{jk}'^{1/2}$ are both positive on $I$ and are continued along the same path, so they stay equal. Comparing the coefficients (6) gives $(\hat c_{jk}-\hat c_{jk}')\cdot\hat V_{jk}=0$ at infinitely many points of every component. By Lemma 4 $\hat c_{jk}'=\hat c_{jk}$. The direction of this vector is $e_z$. So $e_z$ has the same position relative to the two orbits, $s_j,s_k$ agree, then $m_0$, and by (4) $\mu_j,\mu_k$.

For $n=2$ this is the claim. For $n\ge3$ take the mirror image and a rotation so that the orbits 1 and 2 and $e_z$ agree for $p$ and $p'$. Let $k\geq3$. As the products for the pair $(1,k)$ agree, orbit $k$ of $p'$ is orbit $k$ of $p$ or its reflection in plane 1. In the second case the products for the pair $(2,k)$ must agree as well. The reflection changes the sign of the components normal to plane 1, so the product of the normal components of any $a\in\lbrace p_2,q_2\rbrace$ and any $b\in\lbrace p_k,q_k\rbrace$ vanishes. Then orbit 2 or orbit $k$ lies in plane 1, which condition 4 excludes. So all orbits agree, hence all $s_k$, and by (4) all $\mu_k$. ∎

*Remark.* If the two orbits are coplanar, the positions of the branch points still give the angle between the pericentres. But $\hat V$ lies in the common plane, and only the projection of $\hat c$ to this plane is seen. Its length is $m_0^{-1/3}/\sin i$, so $m_0\sin^3i$ is found and nothing more.

**Proposition 6** (infinitesimal version). If $\dot h$ is a variation of the hidden parameters at $p$, with $\theta$ fixed, and $D_hf_2\cdot\dot h$ continues analytically as in Proposition 5, then $\dot h=0$.

*Proof.* By (5) the singular part of $f_2$ near $t_\ast$ is $\Phi D_{jk}^{1/2}$ with $\Phi$ analytic and $\Phi(t_\ast)\ne0$. Its variation contains $\Phi D_{jk}^{-1/2}/2$ times the variation of $D_{jk}$, which at fixed $\theta$ and up to the scale $m_0^{2/3}$ is that of $\hat D_{jk}$. So this variation vanishes at infinitely many points of every component of $\hat D_{jk}=0$. It is a combination of $x_j^{\pm1}x_k^{\pm1}$ and lower terms without $x_j^{\pm2}$, and a multiple of $\hat D_{jk}$, hence zero. So the products of $p_j,q_j$ with $p_k,q_k$ do not vary. Let $\omega$ be the infinitesimal rotation of orbit $k$ against orbit $j$. Then $\omega\cdot(b\times a)=0$ for all $a$ in plane $j$ and $b$ in plane $k$. Let $g$ be a unit vector in both planes. Taking $a$ or $b$ equal to $g$ shows that $\omega$ is orthogonal to both normals, and taking both orthogonal to $g$ shows $\omega\cdot g=0$. So $\omega=0$. Let $\dot c_{jk}$ be the variation of $\hat c_{jk}$. Now the term $D_{jk}^{1/2}$ gives $\dot c_{jk}\cdot\hat V_{jk}=0$, so $\dot c_{jk}=0$ by Lemma 4. Hence $e_z$ does not vary relative to the orbits, and neither do $s_j$ and $m_0$. ∎

## 5. Proof of the Theorem

**Lemma 7.** (a) If two systems in $\mathcal K(C)$ have the same $f_1$ on $I$ and the periods of the first are different, they have the same $\theta$, up to the order of the planets. (b) The derivatives of $f_1$ with respect to the $5n$ components of $\theta$ are linearly independent on $I$.

*Proof.* (a) is the uniqueness of the Keplerian decomposition, proved in Lean: [`velocity_fixes`](../../lean/ThreeBody/StarVelocity/Velocity.lean). Signals of the second system that share period, eccentricity and phase would merge and leave fewer than $n$, so this does not happen.

(b) Let $g_j=X_j(\cos E_j-e_j)+Y_j\sin E_j$. A linear relation, integrated twice, says that
$$\sum_j\Big[\big(A_j+B_j(t-T_j)\big)\dot g_j+C_j\thinspace\partial_{e}g_j+x_j\cos E_j+y_j\sin E_j\Big]$$
is a polynomial in $t$. Near a branch point of $E_j$ alone, $\dot E_j=n_j/(1-e_j\cos E_j)$ is unbounded, and $\partial_eE_j=\sin E_j/(1-e_j\cos E_j)$. The leading terms give
$$\big(-X_j\sin E_j+Y_j\cos E_j\big)\big[n_jA_j+n_jB_j(t-T_j)+C_j\sin E_j\big]=0$$
at $E_j=2\pi k\pm i\eta_j$, $t-T_j=kP_j\pm ih_j$, for all $k$, since $S$ is connected. The first factor is not zero, as $X_j,Y_j$ are real and not both zero. Varying $k$ gives $B_j=0$, and the two signs give $A_j=C_j=0$. The next order gives $-x_j\sin E_j+y_j\cos E_j=0$ there, so $x_j=y_j=0$. ∎

**Step 1.** Suppose the Theorem fails for $p$. Then there are $\varepsilon_\nu\to0$ and $p_\nu\in\mathcal K(C)$ with the same $\ddot z_0$ on $I$, different from $p$ and its mirror image. Pass to a limit $p_\nu\to p'\in\mathcal K(C)$. By (2) $f_1(p')=f_1(p)$, so $\theta(p')=\theta(p)$ by Lemma 7(a), after renumbering.

**Step 2.** By Lemma 7(b) the map $\theta\mapsto f_1$ is an immersion, and (2) gives $\theta(p_\nu)-\theta(p)=O(\varepsilon_\nu)$. Divide the difference of the two expansions by $\varepsilon_\nu^2$ and pass to a limit:
$$f_2(p)-f_2(p')=D_\theta f_1\cdot\tau$$
with some $\tau$. The right side continues analytically to all points of $S$ with $\rho_1\cdots\rho_n\ne0$. By Proposition 5 $p'$ is $p$ or its mirror image. As the mirror images of $p_\nu$ have the same velocity, we may assume $p'=p$.

**Step 3.** Now $p_\nu\to p$. Let $\Delta\theta,\Delta h$ be the differences of the parameters. From (2), with remainders that are continuously differentiable in the parameters,
$$D_\theta f_1\Delta\theta+O(|\Delta\theta|^2)+\varepsilon_\nu\big(D_\theta f_2\Delta\theta+D_hf_2\Delta h+o(|\Delta\theta|+|\Delta h|)\big)+O(\varepsilon_\nu^2)(|\Delta\theta|+|\Delta h|)=0.$$
The immersion gives $|\Delta\theta|=O(\varepsilon_\nu|\Delta h|)$. In particular $\Delta h\neq0$, since otherwise $p_\nu=p$. Divide by $\varepsilon_\nu|\Delta h|$ and pass to a limit: $D_\theta f_1\cdot\tau+D_hf_2\cdot\dot h=0$ with $|\dot h|=1$. This contradicts Proposition 6. ∎

## 6. A numerical test

[`mirror.py`](mirror.py) integrates the full three-body equations for random systems of a star and two planets, with planets of $0.5$ to $1\cdot10^{-3}$ of the stellar mass, mutual inclinations from $21^\circ$ to $150^\circ$ and about $12$ time units of data (the inner period is $1$). It then looks for systems with the same velocity curve. The visible parameters start within about $10^{-3}$ of the true ones. The hidden parameters start at random, with $|\log m_0|\le1.5$ around the true value, $|\cos i_j|\le0.97$ and any direction of the node. In 20 systems and 480 starts the search converged 196 times to a solution with residual below $10^{-10}$. Of these, 100 were the original system and 96 its mirror image (all masses, positions and velocities equal to $10^{-3}$ after the best rotation). The other 284 starts did not converge. No third solution was found.

With planets of 2.5 to 5% of the stellar mass, 288 starts gave 16 solutions, 8 of each kind. At 10 to 20% no start of this type converged, so the test says nothing there.

## 7. What is checked by machine

The complex-analytic part of the proof (Lemmas 1 to 4) is not formalised. Three algebraic steps are proved in Lean 4 with Mathlib ([`Sightline.lean`](../../lean/ThreeBody/Sightline.lean)): the reconstruction of an orbit from its products with another one up to one reflection ([`orientation`](../../lean/ThreeBody/Sightline.lean#L9)), the exclusion of a partial reflection for three and more planets ([`no_single_reflection`](../../lean/ThreeBody/Sightline.lean#L45)), and the masses from (4) and (6) ([`masses`](../../lean/ThreeBody/Sightline.lean#L32)). The uniqueness of the Keplerian decomposition used in Lemma 7(a) is also proved in Lean.

## 8. Limits

- The theorem concerns light planets and exact data. How small $\varepsilon$ must be is not estimated, so we cannot say of any real system that it is covered. The proof gives no uniform threshold. It may tend to zero near the excluded systems. For triple stars of comparable masses only finiteness is known.
- The perturbations are smaller than the signals by a factor of about the planetary masses, so the hidden parameters need far better data than the visible ones. Forecasts for a heavier system are in the preceding note.
- Circular orbits are excluded by the bounds on $e_j$.

## 9. Related work

That mutual perturbations in a velocity curve remove the $\sin i$ degeneracy has been known and used since GJ 876 (G. Laughlin and J. Chambers, [astro-ph/0101423](https://arxiv.org/abs/astro-ph/0101423)). A. Correia et al. ([arXiv:1001.4774](https://arxiv.org/abs/1001.4774)) conclude from their fit to this system that radial velocities alone can, in a favourable case, fully determine the orbital architecture. That $i$ and $180^\circ-i$ cannot be distinguished by velocities is stated by J. Bean and A. Seifahrt ([arXiv:0901.3144](https://arxiv.org/abs/0901.3144)). These are results of fits to one system. New here is, as far as we know, a proof that nothing but the reflection remains in the setting of the Theorem, that the mass of the star is included, and the mechanism.

The use of complex singular points of the perturbing function goes back to Darboux and Poincaré (*Les méthodes nouvelles de la mécanique céleste*, vol. 1, ch. VI). T. Castan studies the complex Kepler equation and the complex collisions between planets in the plane problem, with a view to the stability of planetary systems (*Complex singularities in the plane planetary three-body problem*, [hal-01514624](https://hal.science/hal-01514624v2), 2017). Our search for an earlier uniqueness theorem was limited and found none.
