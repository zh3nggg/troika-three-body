# One body of three gives away the other two

**Question.** One member of a system of gravitating bodies is visible and the others are dark. What does its motion tell about the rest?

**Short answer.** In a binary the masses stay hidden forever. In a triple the exact path of one body determines everything, for almost every motion. If only the velocity along the line of sight is known, tilted orbits give the masses away up to finitely many possibilities, and coplanar orbits show only the products $m\sin^3i$.

**Status.** See Grades in Section 1 and the last paragraph. Author [zh3nggg](https://github.com/zh3nggg), prepared with AI assistance (Claude).

## 1. Question and result

One body is visible. The others are dark. We know the exact path of the visible body during some interval, however short, and nothing else. Which systems of point masses under Newton's law can have produced it?

**Two bodies: never determined.** Let $r=x_1-x_0$, $F(r)=r/|r|^3$. Since $F(\lambda r)=\lambda^{-2}F(r)$, for every $\lambda>0$ the system
$$r^\lambda=\lambda r,\qquad m_1^\lambda=\lambda^2m_1,\qquad m_0^\lambda+m_1^\lambda=\lambda^3(m_0+m_1)$$
gives body $0$ the same acceleration, as long as $m_0^\lambda>0$. This is the degeneracy of the astrometric mass function. Watching longer does not help.

![Two binaries in which the visible star follows the same path](paths.svg)

Two such binaries, $\lambda=1.25$. The dots show one moment.

**Theorem 1 (three bodies).** Let $m_0,m_1,m_2>0$, $G=1$. For almost every initial state of the three bodies in space the following holds. If a system of three bodies with positive masses $m_0',m_1',m_2'$ gives its body $0$ the same motion during some interval, up to a uniform motion, then it is the same system: the masses are equal, and the relative positions and velocities are equal, up to the order of the two dark bodies. The same is true for almost every state of the planar problem, with competitors in space allowed.

The exceptional states lie in a proper algebraic subset, for each choice of masses. There is a number $K$ such that the first $K$ derivatives of the acceleration of body $0$ at one instant are enough, outside that subset.

So the third body, which makes the motion impossible to solve, makes the system possible to read. The two facts are connected. Suppose a competitor exists for an open set of states. Its masses do not change along the motion, so they are conserved quantities of the original system. By the theorem of Bruns there are no algebraic ones except energy, momentum and angular momentum. The proof makes this precise.

**Exceptions exist.** In Lagrange's equilateral motion on circles every body moves uniformly on a circle, and many triangles give the same circle. For example, with $G=1$ the masses $(1,\thinspace 0.5,\thinspace 0.3)$ with side $1$ and $(1.2,\thinspace 0.574,\thinspace 0.3)$ with side $1.048$ give body $0$ the same radius and the same period, to the digits shown.

**Grades.** L means verified in Lean 4 with mathlib, P a complete written proof, C a written proof that depends on published theorems. Theorem 1 is grade C: it uses the theorems listed in Section 2. Section 7 treats the case in which only the velocity along the line of sight is known. There Theorem 2 is grade L and Theorem 3 is grade P, with exact computations.

## 2. What is used

Put $r_i=x_i-x_0$, $v_i=\dot r_i$, $\rho_1=|r_1|$, $\rho_2=|r_2|$, $\rho_{12}=|r_1-r_2|$. Let $\mathcal C$ be the complex variety of $(r_1,r_2,\rho_1,\rho_2,\rho_{12})$ with $\rho_1^2=r_1\cdot r_1$ and so on, all $\rho\ne0$. It is irreducible, because the three quadratic forms are distinct and no product of a nonempty subset of them is a square. Let $\mathcal P=\mathcal C\times\lbrace (v_1,v_2)\rbrace $ and let $X$ be the vector field of the relative motion. The energy $E$ and the angular momentum $L$ are taken in the frame of the centre of mass, $T$ is the kinetic energy there, a quadratic form in $v=(v_1,v_2)$, and $U$ is the force function, so $E=T-U$.

- **(B)** Bruns 1887, Julliard-Tosel 2000: for all positive masses, every algebraic first integral of $X$ is an algebraic function of $E$ and $L$. This holds in the plane and in space. (Julliard-Tosel treats $n+1$ bodies, $n\ge2$, in $\mathbb R^p$, $1\le p\le n+1$. We apply it to relative motion: an algebraic integral of $X$ is one of the full problem that does not change under translations and uniform motions.)
- **(Z)** Bonnet 2006, Theorems 1.3 and 1.4: for a vector field on an irreducible affine variety and a point outside a countable union of proper subvarieties, the Zariski closure of the orbit has codimension equal to the transcendence degree of the field of rational first integrals.
- **(K)** Féjoz 2002 (plane), Zhao 2014 (space): for all positive masses, the quasi-periodic motions of the three-body problem fill a set of positive measure. This is used only for Lemma 1. Statements of Bruns's theorem that allow the time in the integrals would replace it.

**Lemma 1.** There is no rational function $f$ on $\mathcal P$ with $Xf=1$.

*Proof.* Otherwise $f(\varphi_tp)=f(p)+t$ along real orbits wherever both sides are defined. The polar set of $f$ has measure zero among real states. By (K) there is a state $p$ outside it with a quasi-periodic orbit, so $\varphi_{t_n}p\to p$ for some $t_n\to\infty$. Then $f(\varphi_{t_n}p)\to f(p)$, a contradiction. ∎

**Lemma 2.** For almost every real state $p$ the curve $t\mapsto(\varphi_tp,t)$ is Zariski dense in $\Sigma\times\mathbb C$, where $\Sigma\subset\mathcal P$ is the irreducible component through $p$ of the level set of $E$ and $L$. It projects dominantly to $\mathcal C$, and its fibre $\Sigma_r$ over a generic $r$ is the full level set of $E$ and $L$ there, an irreducible quadric of rank $3$ in an affine space of dimension $3$.

*Proof.* Let $R(p,t)$ be a rational first integral of $X+\partial_t$ that depends on $t$. Write $R=c\prod(t-\tau_i)^{e_i}$ with distinct $\tau_i$ in the algebraic closure of $\mathbb C(\mathcal P)$. Then $0=Xc/c+\sum e_i(1-X\tau_i)/(t-\tau_i)$, so $X\tau_i=1$, and the mean of the conjugates of $\tau_i$ is a rational $f$ with $Xf=1$. This contradicts Lemma 1. So all rational integrals of $X+\partial_t$ are integrals of $X$, and by (B) their field has the transcendence degree of $\mathbb C(E,L)$. By (Z) the closure of a very generic orbit has the dimension of $\Sigma\times\mathbb C$ and is contained in it. The starting time may be taken to be $0$, as $X+\partial_t$ does not change under shifts of $t$. It remains to describe the fibres. Take $r\in\mathcal C$ with $r_1,r_2$ independent. The $v$ with the given $L$ form an affine space $v_0+V(r)$, where
$$V(r)=\lbrace w=(w_1,w_2):\ L(r,w)=0\rbrace $$
has dimension $3$: its elements lie in the plane of $r_1,r_2$. On it $T=E+U$ is a quadric. The form $T$ restricted to $V(r)$ is nondegenerate, since $V(r)$ is the $T$-orthogonal complement, within the plane velocities, of the rotation field $Jr$, and $T(Jr)$ is half the moment of inertia, which is not zero for generic $r$. So the fibre is an irreducible quadric. The part of the level set over such $r$ is therefore irreducible. It contains $p$ for almost every $p$, so its closure is $\Sigma$. A countable union of proper subvarieties meets the real states in a set of measure zero. ∎

## 3. The competitor is a function of the configuration

Fix a state as in Lemma 2 and a competitor, with quantities marked by a prime. Let $M,M'$ be the total masses, $\kappa=M'/M$. In the frame of the centre of mass of the true system $m_1r_1+m_2r_2=-Mx_0$. For the competitor the same expression equals $-M'x_0$ up to a uniform motion. So with constant vectors $a,b$
$$m_1'r_1'+m_2'r_2'=\kappa(m_1r_1+m_2r_2)+a+bt=:B,\tag{1}$$
$$m_1'F(r_1')+m_2'F(r_2')=m_1F(r_1)+m_2F(r_2)=:A.\tag{2}$$
No velocity occurs here. For fixed $t$ these are six equations for the six coordinates of $r'$. The map $(r_1,r_2)\mapsto(m_1r_1+m_2r_2,\thinspace m_1F(r_1)+m_2F(r_2))$ has a nonzero Jacobian, for any masses, so it is dominant with generically finite fibres. For the same reason $(r,t)\mapsto(A,B)$ is dominant for fixed $t$, so a generic $r$ leads to a generic pair $A,B$. (In the plane, a competitor in space solves (1), (2) in the span of $A,B$, and the solutions depend only on $A\cdot A,A\cdot B,B\cdot B$. These three functions are independent on plane configurations, so the fibres are again finite for generic $r$.) Since $(r(t),t)$ is dense in $\mathcal C\times\mathbb C$, $r'(t)$ is given by an algebraic function:
$$r'=G(r,t).$$
Both sides of Newton's equation for $r'$ are then algebraic functions of $(r,v,t)$ on a finite cover of $\Sigma\times\mathbb C$. They agree along the orbit. Let $\mathcal Z$ be the closure of the curve $(r(t),t,r'(t),\rho'(t))$, a finite cover of an open part of $\mathcal C\times\mathbb C$. The fibres $\Sigma_r$ stay irreducible over every extension field, as quadrics of rank $3$. So the fibre product of $\Sigma$ and $\mathcal Z$ over $\mathcal C$ is irreducible. It has the dimension of $\Sigma\times\mathbb C$, and so the orbit, lifted by $r'(t)$, is dense in it. Hence they agree everywhere:
$$D^2G(v,v)+2D\partial_tG\thinspace v+\partial_t^2G+DG\cdot\ddot r=\ddot r'(G),\qquad v\in\Sigma_r,\tag{3}$$
where $\Sigma_r$ is the fibre of $\Sigma$ over $r$. The accelerations $\ddot r$ and $\ddot r'(G)$ do not depend on $v$.

The left side is a polynomial of degree two in $v\in v_0+V(r)$ that vanishes, after moving $\ddot r'$ to the left, on the irreducible quadric $T=E+U$. So it is a multiple of $T-E-U$. Comparing the quadratic parts,
$$D^2G(w,w)=\lambda(r,t)\thinspace T(w)\qquad\text{for all }w\in V(r),\tag{4}$$
with a vector $\lambda$.

**Lemma 3.** Near a generic point of the divisor $\mathcal H=\lbrace \rho_1=0\rbrace $ of complex configurations, expand $G$ in powers of $\varepsilon=\rho_1$, possibly fractional or negative. Then all exponents smaller than $4$ are $0$ or $2$.

*Proof.* Near $\mathcal H$ the function $\varepsilon^2=r_1\cdot r_1$ and five other smooth functions $y$ are coordinates for $r$. Let $G=\sum\varepsilon^kg_k(y)$. Then
$$D^2(\varepsilon^kg)(w,w)=k(k-2)\varepsilon^{k-4}(r_1\cdot w_1)^2g+k\varepsilon^{k-2}\big[(w_1\cdot w_1)g+2(r_1\cdot w_1)Dg\thinspace w\big]+\varepsilon^kD^2g(w,w).$$
Let $k<4$ be the smallest exponent other than $0,2$ with $g_k\neq0$. There are bounded $w,\tilde w\in V(r)$ with
$$r_1\cdot w_1=0,\ T(w)=1,\qquad r_1\cdot\tilde w_1=1.$$
Indeed, the linear form $w\mapsto r_1\cdot w_1$ is represented with respect to $T$ by a multiple of $\delta$, the velocity $(-r_1/m_0,\thinspace r_1/m_1,\thinspace 0)$ of the three bodies. It satisfies $L(r,\delta)=0$ and $T(\delta)=O(\varepsilon^2)$. So for $\varepsilon=0$ the space $\lbrace w\in V:r_1\cdot w_1=0\rbrace $ has dimension $2$ and is the orthogonal complement of the span of $Jr$ and $\delta$ in the four-dimensional space of plane velocities. Its radical is spanned by $\delta$, so $T$ is not zero on it. And $\delta$ is not a multiple of $Jr$, so the form is not zero on $V$. Now (4) with $w$ gives $\lambda=O(1)+O(\varepsilon^{k-2})$. With $\tilde w$ it gives $k(k-2)g_k\varepsilon^{k-4}+o(\varepsilon^{k-4})=O(1)+O(\varepsilon^{k-2})$. So $g_k=0$. ∎

## 4. Near a null separation

Let $r_1\to n$ with $n\cdot n=0$, generic otherwise, $r_2$ generic. By Lemma 3, $r'$ has a finite limit. Put $Q_0=\rho_2^{-3}$ and
$$\xi=\frac{\varepsilon^3}{m_1}A=r_1+\varepsilon^3\frac{m_2}{m_1}Q_0r_2.$$
The vectors $A$ and $B$ are independent, so $r_1',r_2'$ are independent and lie in their span:
$$r_i'=\alpha_i\xi+\beta_iB,\quad m_1'\alpha_1+m_2'\alpha_2=0,\quad m_1'\beta_1+m_2'\beta_2=1.$$
With $P=\rho_1'^{-3}$, $Q=\rho_2'^{-3}$, (2) becomes
$$m_1'\alpha_1(P-Q)=m_1\varepsilon^{-3},\qquad m_1'\beta_1P=-m_2'\beta_2Q.\tag{5}$$
The limits of $\alpha_i,\beta_i$ are finite, and in them
$$\rho_i'^2\to2\alpha_i\beta_i\thinspace n\cdot B+\beta_i^2B\cdot B.$$
By Lemma 3 the function $\rho_i'^2$ has below $4$ only the exponents $0,2$. By (5) at least one of $P,Q$ is unbounded.

**Only one of them is.** Suppose $\rho_1'\to0$ and $\rho_2'\to0$. If both limits $\beta_i$ are nonzero, then $\beta_iB\cdot B=-2\alpha_in\cdot B$, and the sum with weights $m_i'$ gives $B\cdot B=0$, which is false for generic $r$. So say $\beta_1\to0$, $\beta_2\to1/m_2'$ and $\alpha_1\to B\cdot B/(2m_1'\thinspace n\cdot B)\ne0$. By (5) $Q/P\to0$, so $P\sim\mathrm{const}\cdot\varepsilon^{-3}$. Either $\beta_1$ has a term $\varepsilon^2$. Then $Q\sim\mathrm{const}\cdot\varepsilon^{-1}$ and $\rho_2'^2\sim\mathrm{const}\cdot\varepsilon^{2/3}$, which is not allowed. Or $\beta_1=O(\varepsilon^3)$, and then $Q$ is bounded, a contradiction.

**Expansion.** Number the dark bodies of the competitor so that $\rho_1'\to0$ and $Q$ has a finite limit. This limit is not zero, as $\rho'_2$ is bounded. By (5) $\beta_1\to0$, and $\rho_1'^2=\alpha_1^2\xi\cdot\xi+2\alpha_1\beta_1\xi\cdot B+\beta_1^2B\cdot B$ with $\xi\cdot\xi=\varepsilon^2+O(\varepsilon^3)$ and $\beta_1=-Q\alpha_1\varepsilon^3/m_1$. So $\rho_1'^2=\alpha_1^2\varepsilon^2(1+O(\varepsilon))$, and (5) gives for the limit $\alpha$ of $\alpha_1$
$$\alpha^2=\pm\frac{m_1'}{m_1},\tag{6}$$
in particular $\alpha\ne0$ is a constant. Now
$$r_1'=\alpha_1r_1+\varepsilon^3\alpha_1\Big(\frac{m_2}{m_1}Q_0r_2-\frac{Q}{m_1}B\Big),\qquad B=\kappa m_1r_1+\kappa m_2r_2+a+bt.$$
By Lemma 3 there is no term $\varepsilon^3$. So on $\mathcal H$
$$m_2Q_0r_2-Q\thinspace (\kappa m_2r_2+a+bt)\ \text{ is a multiple of } n.\tag{7}$$

**Space.** If $a+bt\neq0$, then for generic $n,r_2$ the vectors $n,r_2,a+bt$ are independent, and (7) gives $Q=0$, a contradiction. So $a=b=0$ and $Q_0=\kappa Q$, that is $\rho_2'^3=\kappa\rho_2^3$. By (1) $m_2'r_2'=\kappa m_2r_2+(\kappa m_1-m_1'\alpha)n$ on $\mathcal H$. Therefore
$$\big[\kappa^2m_2^2\thinspace r_2\cdot r_2+2\kappa m_2(\kappa m_1-m_1'\alpha)\thinspace n\cdot r_2\big]^3=m_2'^6\kappa^2(r_2\cdot r_2)^3$$
for all $r_2$. This forces
$$m_1'\alpha=\kappa m_1,\qquad m_2'=\kappa^{2/3}m_2.\tag{8}$$

**Plane.** A component of $a+bt$ orthogonal to the plane vanishes as before. In the plane use coordinates $x_\pm$ with $x\cdot x=x_+x_-$ and let $n_+=0$. Let $u=\kappa m_2r_{2+}+(a+bt)_+$ and $s=\kappa m_2r_{2-}+(a+bt)_-+(\kappa m_1-m_1'\alpha)n_-$ be the coordinates of $m_2'r_2'$. Then (7) says $m_2r_{2+}Q_0=Qu$. Squaring, $m_2'^6\thinspace r_{2+}r_{2-}^3=m_2^2\thinspace u\thinspace s^3$ for all $r_2$ and $n_-$. So $u$ is a multiple of $r_{2+}$ and $s$ of $r_{2-}$. This gives $a+bt=0$ and again (8).

## 5. End of the proof

We have $a=b=0$, so $G$ does not depend on $t$, and by Lemma 3 and (8)
$$r_1'=\alpha r_1+O(\varepsilon^2),\qquad r_2'=c\thinspace r_2+O(\varepsilon^2),\qquad c=\frac{\kappa m_2}{m_2'}.$$
Compare the terms of order $\varepsilon^{-3}$ in Newton's equations (3). On $\Sigma_r$ we have $v=O(\varepsilon^{-1/2})$ for suitable points, so the terms $O(\varepsilon^2)$ contribute only $O(\varepsilon^{-1})$. From
$$\ddot r_1=-(m_0+m_1)F(r_1)+O(1),\qquad\ddot r_2=-m_1F(r_1)+O(1),$$
the same for the competitor, and $m_1'F(r_1')=m_1F(r_1)+O(1)$ by (2), we get, since $r_1'-r_2'\to\alpha n-c\thinspace r_2$ is not null for generic $r_2$,
$$c=1,\qquad \alpha(m_0+m_1)=(m_0'+m_1')\frac{m_1}{m_1'}.\tag{9}$$
Now $m_2'=\kappa m_2$ and (8) give $\kappa=1$ and $m_2'=m_2$. Then $\alpha=m_1/m_1'$, and (6) gives $m_1'^3=\pm m_1^3$. So $m_1'=m_1$, $\alpha=1$, and (9) gives $m_0'=m_0$.

It remains to see that $r'=r$. With equal masses and $a=b=0$, $r'=r$ solves (1) and (2). In the unknowns $\alpha_1$ and $\beta_1\varepsilon^{-3}$ the system (5) is analytic in $\varepsilon$ near $\varepsilon=0$, $\alpha_1=1$, where its equations are $\alpha_1^{-2}=1$ and $\beta_1\varepsilon^{-3}=-Q\alpha_1/m_1$, with $Q$ independent of $\beta_1\varepsilon^{-3}$. The Jacobian is triangular with diagonal $-2,1$. So the solution with $\alpha_1\to1$, $\rho_1'/\varepsilon\to1$ and $Q\to Q_0$ is unique, and $G$ is the identity near a point of $\mathcal H$. Hence everywhere. ∎

**Exceptional set.** The derivatives of the acceleration of body $0$ are polynomials in masses, positions, velocities and inverse distances. By Hilbert's basis theorem finitely many of them decide whether two systems agree. So for given masses the set of states with a competitor is semialgebraic. It has measure zero, hence lies in a proper algebraic subset. This set $S$ refers to competitors at time $0$. If a competitor exists only during a later interval, the orbit meets $S$ later. But $S$ is locally invariant under the motion, so its Zariski closure is invariant, and the orbit lies in that closure from the start.

## 6. Counting derivatives, and more bodies

[`rank.py`](rank.py) computes, exactly modulo the prime $2^{61}-1$, the rank of the map from masses and relative states to the first $k$ derivatives (the acceleration counts as the first) at a random point. A rank found modulo a prime is a lower bound for the generic rank in characteristic zero.

| Bodies | Plane: unknowns | rank | Space: unknowns | rank |
|---|---|---|---|---|
| 2 | 6 | 5 | 8 | 7 |
| 3 | 11 | 11 with 6 accelerations | 15 | 15 with 5 |
| 4 | 16 | 16 with 8 | 22 | 22 with 8 |

So also for four bodies a generic motion of one body leaves only finitely many possibilities for the others with the same number of bodies. Here the counting also shows that fewer bodies never suffice: a generic four-body motion of one body is not produced by any three-body system, as $22>15$.

**Open.** Are four and more bodies determined uniquely? Can more bodies pose as three? In the proof above it was essential that (1) and (2) determine the two dark bodies from the configuration alone.

## 7. Only the velocity along the line of sight

A spectroscopist sees less than the whole path: only the velocity along the line of sight. Let $i$ be the inclination of an orbital plane, $i=90^\circ$ for a plane seen edge-on. For a binary only a combination of masses and $\sin i$ can be found. For three and more bodies the answer depends on whether the orbits lie in one plane.

**Theorem 2 (coplanar systems).** Let any number of bodies move in one plane with inclination $i$. Multiply all masses by $\lambda^3$, all lengths and velocities by $\lambda$, and replace $\sin i$ by $\sin i/\lambda$, for any $\lambda$ with $\sin i\le\lambda$. Then Newton's equations still hold, and the line-of-sight velocities of all bodies are the same at all times.

*Proof.* The acceleration $\sum m_jr/|r|^3$ is multiplied by $\lambda^3\lambda^{-2}=\lambda$, as it must be. Heights along the line of sight are $\sin i$ times a coordinate in the plane. ∎

So in a coplanar system only the products $m\sin^3i$ can be seen, however long and however precisely one watches, and even if the velocities of all bodies are measured. This is **grade L** ([`coplanar_hidden`](../../lean/ThreeBody/OneOfThree.lean#L121)).

**Theorem 3 (general systems).** Let $3\le N\le6$. For almost every choice of positive masses and of an initial state of $N$ bodies in space, the line-of-sight velocity of one body during any interval, up to an additive constant, leaves only finitely many possibilities for the $N$ masses and the relative motion of all $N$ bodies, up to a common rotation about the line of sight. For $N=2$ a family with two parameters remains, besides the rotation.

*Proof.* Let $J_k$ send masses, relative positions and relative velocities to the first $k$ derivatives of the line-of-sight velocity at time $0$. It is an algebraic map on an irreducible variety of dimension $7N-6$. Rotations about the line of sight do not change it, so its rank is at most $7N-7$. [`rank_rv.py`](rank_rv.py) and [`rank_many.py`](rank_many.py) find this rank at one point modulo the prime $2^{61}-1$, with $k=7N-7$. A minor that is nonzero modulo a prime is not the zero function, so the generic rank is $7N-7$. Hence every component of a generic fibre has dimension one. States that are fixed by the rotations have all bodies and velocities on the axis. They form a set of dimension $3N-2<7N-7$, and generic fibres do not meet it. A real fibre is semialgebraic, so it has finitely many connected components. Each has dimension at most one and is a union of circles, the orbits of the rotations, so it is one circle. This settles time $0$. The exceptional states have measure zero, and so have their images under the motion for all rational times, which covers every interval. For $N=2$ the velocity depends only on $P,e,T,K,\omega$, five numbers, out of $8$ parameters. ∎

| Bodies | Parameters | Visible at most | Rank in general | Coplanar: rank if $\sin i$ is known, of possible |
|---|---|---|---|---|
| 2 | 8 | 7 | 5 | 5 of 6 |
| 3 | 15 | 14 | 14 | 11 of 11 |
| 4 | 22 | 21 | 21 | 16 of 16 |
| 5 | 29 | 28 | 28 | 21 of 21 |
| 6 | 36 | 35 | 35 | not computed |

The last column ([`coplanar.py`](coplanar.py)) shows that the scaling of Theorem 2 is the only continuous freedom among coplanar systems of three to five bodies. So if a system of three to five bodies is known to be coplanar, and is generic otherwise, one velocity curve fixes the products $m\sin^3i$ of all bodies, the visible one included, up to finitely many possibilities.

So it is the tilt between the orbits that gives the masses away, and not the perturbations alone. More than one possibility does remain: a reflection in a plane that contains the line of sight does not change the velocity.

That perturbations can lift the uncertainty in $\sin i$ is known in practice. It was used for the planets of GJ 876 (Laughlin and Chambers 2001, Rivera and Lissauer 2001). By Theorem 2 a coplanar fit of this kind rests on the mass of the star, which has to be known from elsewhere.

## 8. How good must the data be?

[`fisher_rv.py`](fisher_rv.py) gives a forecast. A star of $0.93$ solar masses circles two dark bodies of $4.81$ solar masses each. The outer orbit has a period of $185.6$ days, eccentricity $0.45$ and inclination $126.6^\circ$, as published for Gaia BH1. The inner orbit has eccentricity $0.05$ and is tilted by a given angle against the outer one. There are $200$ velocities of the star with independent errors of $10$ m/s, evenly spread. Nothing is known in advance, not even the mass of the star. The table gives the median error, and, in brackets, the spread over nine random choices of phases, node and pericentre.

| Inner period | Tilt | Time span | Star | Less well known dark body |
|---|---|---|---|---|
| any | 0° | any | not determined | not determined |
| 22.4 d | 10° | 2 yr | 1.8% (1.0–3.6) | 1.9% (1.1–3.9) |
| 22.4 d | 30° | 2 yr | 0.4% (0.2–0.6) | 0.5% (0.3–0.6) |
| 15.1 d | 10° | 2 yr | 6% (3–8) | 4% (3–7) |
| 15.1 d | 30° | 2 yr | 3% (2–4) | 1.2% (0.9–1.8) |
| 9.1 d | 10° | 2 yr | 33% (31–40) | 18% (17–22) |
| 9.1 d | 30° | 2 yr | 17% (14–20) | 6% (5–8) |
| 9.1 d | 30° | 5 yr | 3% (2–7) | 2% (1.5–3) |

These are Cramér-Rao bounds near the true solution, for exact Newtonian gravity. The larger ones are beyond the range where a linear estimate is reliable. They do not address other solutions far away, stellar noise, tides or relativity. Stability over long times was not checked. The example is only an illustration. For Gaia BH1 itself 115 published velocities, 40 of them with errors of 3 to 5 m/s, already exclude inner pairs with periods longer than about 1.5 days (Nagarajan et al. 2024, arXiv:2312.05313), and all periods in the table are longer. Searches of this kind for a hidden pair were proposed by Hayashi, Wang and Suto (arXiv:1905.07100), Hayashi and Suto (arXiv:2006.02210) and Hayashi, Suto and Trani (arXiv:2307.01793).

## 9. Numerical checks

A search for competitors ([`search.py`](search.py)) found no second exact solution. This is weak evidence, as it recovered the true system in only 1 of 20 cases. It did find a very different system that agrees to $4\cdot10^{-7}$ over a short arc.

[`expansion.py`](expansion.py) lists the branches of (1), (2) near $\mathcal H$ for random constants. It confirms (6) and the coefficient of the next order, and shows that the exponents $1/3$ and $2/3$ of Section 4 do occur for branches that are not motions.

[`OneOfThree.lean`](../../lean/ThreeBody/OneOfThree.lean) contains the statement on binaries of Section 1 ([`binary_hidden`](../../lean/ThreeBody/OneOfThree.lean#L36)), Theorem 2 ([`coplanar_hidden`](../../lean/ThreeBody/OneOfThree.lean#L121)) and the algebra that leads from (6), (8), (9) to equal masses ([`masses_equal`](../../lean/ThreeBody/OneOfThree.lean#L64)). The rest is not formalised.

## 10. Related work

- H. Bruns, *Acta Math.* 11 (1887) 25. E. Julliard-Tosel, *Celest. Mech. Dyn. Astron.* 76 (2000) 241.
- P. Bonnet, *Minimal invariant varieties and first integrals for algebraic foliations*, arXiv:math/0602274.
- J. Féjoz, *J. Differential Equations* 183 (2002) 303. L. Zhao, *Celest. Mech. Dyn. Astron.* 119 (2014) 91, arXiv:1308.5529.
- The problem goes back to Adams and Le Verrier, who found Neptune from the motion of Uranus. In practice all three masses of a triple have been measured by timing one of its members, the pulsar J0337+1715 (S. Ransom et al., *Nature* 505 (2014) 520, arXiv:1401.0535). Planets: G. Laughlin and J. Chambers, arXiv:astro-ph/0101423; E. Rivera and J. Lissauer, *Astrophys. J.* 558 (2001) 392.
- That rational first integrals decide whether parameters can be identified from input-output equations is known for general differential models: A. Ovchinnikov, G. Pogudin, P. Thompson, arXiv:2007.14787. We have not found Theorem 1, or another uniqueness theorem for unseen bodies, in a limited search.

**How this was checked.** An independent AI referee read the text, recomputed the steps of the proofs and the ranks with separate programs, and found Theorem 1 correct after small changes. The referee also found a unit error in an earlier forecast and pointed out the coplanar case, which is now Theorem 2, and reproduced most rows of the corrected forecast independently. The published theorems of Section 2 were not checked. No human expert has read the text.
