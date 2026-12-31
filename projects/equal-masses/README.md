# All combinations of final motions in the planar three-body problem, for all masses

**Status: grade C.** Conditional on the hypotheses (H1)–(H5) below, which are results of Guardia, Martín, Paradela and Seara and of Herman. The rest is proved here. The text is AI-assisted and has not been peer reviewed.

## 1. Result

Three bodies of masses $m_0,m_1,m_2>0$ move in a plane under Newtonian gravity, centre of mass at rest. Chazy's final motions at negative energy are, with $m_2$ the distant body: $OS$ (oscillatory: $\limsup$ of the largest mutual distance is infinite, $\liminf$ finite), $B$ (bounded), $PE$ and $HE$ (body $m_2$ escapes parabolically or hyperbolically while $m_0,m_1$ stay bound). A superscript $\pm$ refers to $t\to\pm\infty$.

> **Theorem A.** Let $m_0,m_1,m_2>0$ be arbitrary, in particular possibly all equal, and assume (H1)–(H5). Then for all $X,Y\in\{OS,B,PE,HE\}$
> $$X^-\cap Y^+\neq\emptyset .$$
> The orbits can be taken at any prescribed negative energy, for every sufficiently large total angular momentum, with a nearly circular inner binary.

> **Theorem B.** In the same setting there are an open set $U_0$ of inner shapes and a function $\kappa:\mathbb N\to\mathbb N$ such that, for every $z_0\in U_0$ and all integers $k_n\ge\kappa_{|n|}$ ($n\in\mathbb Z$), some orbit passes the binary infinitely often in both time directions, has its $n$-th excursion last $k_n$ turns of the binary up to a bounded error, and has normal-form shape coordinate $z_0$ at passage $0$.

For $m_0\ne m_1$, Theorem A is Theorem 1.2 of [GMPS], which moreover provides a hyperbolic set (their Theorem 1.3). If $m_0=m_1\ne m_2$, their theorem applies after relabelling, with one of the two equal masses as the escaping body. Here the case of three equal masses is new to our knowledge; the proof covers all masses at once.

**Idea.** [GMPS] work near the fixed points of two scattering maps. For equal masses these move into the region where the leading splitting vanishes. We work instead on an annulus of inner eccentricities of size $\Theta^{-3/2}$, where the splitting is simple for all masses. The inner shape is a centre direction, and KAM curves confine it. No hyperbolicity in the shape is needed. Bounded motions come from KAM curves on a two-dimensional centre manifold of the return map.

## 2. Setting

We use the accepted version of [GMPS] and its numbering. After Jacobi reduction and scaling the reduced Hamiltonian is
$$K=-\frac{\nu}{2L^2}+\frac{\tilde y^2}{2}+\frac{(\Theta-L+\eta\xi)^2}{2\tilde r^2}-\frac1{\tilde r}-W(\lambda,L,\eta,\xi,\tilde r),\qquad d\lambda\wedge dL+i\,d\eta\wedge d\xi+d\tilde r\wedge d\tilde y,$$
with $\xi=\bar\eta$, $|\eta|^2=L-\Gamma$ ($\Gamma$ the inner angular momentum), $\lambda$ the mean longitude of the binary relative to the direction of the third body, and
$$W=\frac{\tilde\nu}{\tilde r}\Bigl(\frac{m_0}{|1+\tilde\sigma_0\frac{\tilde\rho}{\tilde r}e^{i\psi}|}+\frac{m_1}{|1-\tilde\sigma_1\frac{\tilde\rho}{\tilde r}e^{i\psi}|}-m_0-m_1\Bigr)=\tilde\nu\sum_{n\ge2}c_n\frac{\tilde\rho^n}{\tilde r^{n+1}}P_n(\cos\psi).$$
With $\mu_1=\frac{m_0m_1}{m_0+m_1}$, $M=m_0+m_1+m_2$, $\mu_2=\frac{m_2(m_0+m_1)}{M}$, our computation gives
$$\nu=\frac{\mu_1m_0^2m_1^2}{\mu_2m_2^2(m_0+m_1)^2},\quad\tilde\nu=\frac1{m_0+m_1},\quad c_2=N_2=\frac{m_2^4(m_0+m_1)^5}{M^2m_0^3m_1^3}>0,\quad c_3\propto m_0-m_1 .$$

Fix $L_0$ by the energy, $\tilde\Theta=\Theta-L_0$, $I=\eta_0\xi_0$, $G_0=\tilde\Theta+I$, $\omega=\nu G_0^3/L_0^3$. At infinity ($\tilde r=\infty$, $\tilde y=0$) there is a periodic orbit $P_{z}$ for each shape $z=\eta_0$; $\mathcal E_\infty$ is their union and $W^{u,s}$ the sets of parabolic orbits. For $W=0$ the homoclinic orbits are
$$\tilde r=G_0^2\hat r(u),\ \lambda=\gamma+\phi_h(u),\ \eta=\eta_0e^{i\phi_h},\ \xi=\xi_0e^{-i\phi_h},\quad \hat r=\tfrac{\tau^2+1}2,\ u=\tfrac12\bigl(\tfrac{\tau^3}3+\tau\bigr),\ e^{i\phi_h}=\tfrac{\tau+i}{\tau-i},$$
with time $G_0^3s$, $u=s$, $\gamma=\sigma+\omega s$. The coordinates $Z=(Y,\Lambda,\alpha,\beta)$ measure deviations, with $\Lambda=L-L_0$, $\eta=e^{i\phi_h}(\eta_0+\alpha)$, $\xi=e^{-i\phi_h}(\xi_0+\beta)$ and $du\wedge dY+d\gamma\wedge d\Lambda+i\,d\alpha\wedge d\beta$. Write $\hat y=\hat r'$, $f_1=\frac1{G_0\hat y^2\hat r^2}$, $f_2=\frac2{G_0\hat r^3\hat y^2}$, $g_1'=if_1$, $g_2'=if_2$, $g_2(\pm\infty)=0$. The linearised unperturbed equations along the homoclinic have the fundamental matrix
$$\Phi_A=\begin{pmatrix}1&0&0&0\\0&1&0&0\\\eta_0g_1&\eta_0g_2&1-\eta_0\xi_0g_2&-\eta_0^2g_2\\-\xi_0g_1&-\xi_0g_2&\xi_0^2g_2&1+\eta_0\xi_0g_2\end{pmatrix}.$$
Put $P_1=-G_0^3W$ and $\mathcal L(\sigma,\eta_0,\xi_0)=\int_{-\infty}^\infty P_1\,ds$ along the homoclinic, with Fourier coefficients $\mathcal L^{[q]}$ in $\sigma$.

## 3. Hypotheses

> **(H1) Harmonics of the Melnikov potential** ([GMPS] Prop. 4.3). There is $\varrho>0$ such that for $|\eta_0|\Theta^{3/2}\le\varrho$ and $\Theta$ large
> $$\mathcal L^{[1]}=e^{-\omega/3}\bigl[b_3(m_1-m_0)\Theta^{-1/2}+b_2\Theta^{3/2}\eta_0+O(\Theta^{-1},|\eta_0|,|\eta_0|^2\Theta^{5/2})\bigr],\quad b_2\neq0,$$
> analytically in $(\eta_0,\xi_0)$, and the harmonics $|q|\ge2$ together are $O(\Theta^{7/2}e^{-2\omega/3})$.
>
> **(H2) Splitting** ([GMPS] Theorem 4.4, Lemma 8.14 and (123)). For $|\eta_0|\Theta^{3/2}\le\varrho$, $|\delta z|\Theta^3\le\varrho$ and real $u$ in a fixed interval, $W^u(P_{z_0})$ and $W^s(P_{z_0+\delta z})$ are graphs $Z^u,Z^s$ over $(u,\gamma)$, and $Z^u-Z^s=\mathcal N\,(M_Y,M_\Lambda,\delta\eta+M_\alpha,\delta\xi+M_\beta)^\top$ up to the sign convention for $M_\alpha,M_\beta$. Here $\mathcal N=\mathrm{Id}+O(\Theta^{-3}\ln\Theta)$, $\mathcal N_{21}=O(\Theta^{-9/2}\ln\Theta)$, and $M_\Lambda=\mp\partial_\sigma\mathcal L(\gamma-\omega u)+O(e^{-\omega/3}\Theta^{-1}\ln^2\Theta)$. The last estimate also holds for $\gamma$-derivatives, and each $z_0$-derivative costs a factor $\Theta^{3/2}$. The $\gamma$-dependent parts of $M_\alpha,M_\beta$ are $O(\Theta^{C}e^{-\omega/3})$ with derivatives.
>
> **(H3) Regularity** ([GMPS] Prop. 7.5). For real $u$ away from $0$ in the common domain, $Z^{u,s}$ extend analytically to $|\eta_0|,|\xi_0|\le1/2$, and all their derivatives differ from those of the first-order solutions (linear in $P_1$) by $O(G_0^{-6})$.
>
> **(H4) Normal form at infinity** ([GMPS] Theorem 5.2 and Remark 5.3, applied to their system (52) with $z=(a,b)$, before the change $\Upsilon$ of their Theorem 4.9). For any $N$ and compact $\mathcal K$, near $\mathcal E_\infty$ over $\mathcal K$, with $t=\lambda$ as time, there are coordinates in which
> $$\dot q=q((q+p)^3+O_4),\quad\dot p=-p((q+p)^3+O_4),\quad\dot z=q^Np^NO_4,\quad\dot t=1,$$
> with $O_k=O(|(q,p)|^k)$. The change of variables and the vector field are analytic for $|\mathrm{Im}\,q|<\delta_0\mathrm{Re}\,q$, $|\mathrm{Im}\,p|<\delta_0\mathrm{Re}\,p$, $|\mathrm{Im}\,t|<\sigma_0$, $z$ in a complex neighbourhood of $\mathcal K$, and $C^N$ up to $q=0$ (for $p>0$) and up to $p=0$ (for $q>0$); there we extend the coordinates across zero as $C^N$ charts, $W^s$ and $W^u$ separating the two signs. $W^s=\{q=0\}$ and $W^u=\{p=0\}$, with fibres $z=$ const, and $z$ equals $\eta_0$ on $\mathcal E_\infty$.
>
> **(H5) Herman's twist theorem** ([GMPS] Theorem 9.3; [Her]). Let $f=f_0+\delta f_1$ be an exact symplectic $C^\ell$ embedding of $\mathbb T\times[0,1]$ into $\mathbb T\times\mathbb R$, $\ell$ large enough, $f_0(\varphi,J)=(\varphi+A(J),J)$, $|A'|\ge M_0$, $\|f_1\|_{C^\ell}\le1$, $A$ bounded in $C^\ell$. If $\delta^{1/2}M_0^{-1}$ is small, there are invariant graphs with irrational rotation numbers, $O(\delta^{1/2})$-close to horizontal, covering the annulus up to area $CM_0^{-1}\delta^{1/2}$.

**How this differs from the printed text.**
- The exponent in (H1)–(H2) is $\omega/3=\nu G_0^3/(3L_0^3)$; the printed statements have $\tilde\nu$ in place of $\nu$, or $G_0^3/3$.
- Our value of the coefficient of $\eta_0$ in Prop. 4.3 is the printed one times $-4(\nu/L_0^3)^{3/2}$, the minus sign coming from the sign of $W$; only $b_2\neq0$ is used.
- Our values of $\nu,\tilde\nu$ differ from those printed in (5).
- The error of $M_\Lambda$ in (H2) is the one given by (123); (37) states a smaller one, which we do not need.
- Our coefficients in Theorem 1 below are four times those of (44), with the opposite sign, which comes from the sign of $W$.

## 4. The scattering map on an annulus

**Theorem 1.** Let $0<\rho_1<\rho_2$ be small and $\Theta\ge\Theta_*$. On $A_0=\{\rho_1\le\tilde\Theta^{3/2}|z|\le\rho_2\}$ there are exactly two scattering maps, both exact symplectic and smooth, and for every $\ell$
$$S(z)=z+i\tilde\Theta^{-3}(a_1z+a_2|z|^2z)+R(z),\qquad a_1=\tfrac{3\pi}2\tilde\nu N_2L_0^3,\quad a_2=-\tfrac{3\pi}2\tilde\nu N_2L_0^2,$$
where, up to exponentially small terms, $R$ is smooth near $0$ with $R(0)=O(\Theta^{-5})$, $DR=O(\Theta^{-4})$, $D^2R=O(\Theta^{-5})$ on $A_0$ and $D^kR=O(\Theta^{-4})$, $3\le k\le\ell$.

**Lemma 1 (exact first order).** Let $F=(-\partial_uP_1,-\partial_\gamma P_1,-i\partial_\beta P_1,i\partial_\alpha P_1)$ at $Z=0$, along $u=s$, $\gamma=\sigma+\omega s$. Let $C=\int\Phi_A^{-1}F\,ds$ on a path from $-\infty$ to $+\infty$ avoiding $u=0$. For the full potential $W$ there is a constant $c=O(G_0^{-1})$, depending only on the normalisation of $g_1$, with
$$C_\Lambda=-\partial_\sigma\mathcal L,\qquad C_\alpha=-i\partial_{\xi_0}\mathcal L-c\,\omega\eta_0\,\partial_\sigma\mathcal L,\qquad C_\beta=i\partial_{\eta_0}\mathcal L+c\,\omega\xi_0\,\partial_\sigma\mathcal L,$$
where $\partial_{\xi_0},\partial_{\eta_0}$ act at fixed $\sigma,\Theta,L_0$, hence also on $G_0=\tilde\Theta+\eta_0\xi_0$.

*Proof.* The $\Lambda$ component is immediate. Write $r=G_0^2\hat r$, $\hat y=\hat r'$, $\phi'=-\hat r^{-2}$, and
$$\Gamma=\partial_\gamma P_1,\quad D=\Gamma+i\eta_0\partial_\alpha P_1-i\xi_0\partial_\beta P_1,\quad \mathcal R=-G_0^5\,\partial_rW .$$
Since $P_1$ depends on $u$ through $\phi_h(u)$ (in $\lambda=\gamma+\phi_h$, $\eta=\eta_0e^{i\phi_h}$, $\xi=\xi_0e^{-i\phi_h}$) and through $\hat r(u)$, we have $\partial_uP_1=\phi'D+\hat y\mathcal R$, and along the path $\dot P_1=\phi'D+\hat y\mathcal R+\omega\Gamma$.

*Closed forms.* I claim, up to an additive constant $c$ in $g_1$,
$$g_1=\frac{i}{G_0}\Bigl(3s-\frac{2\hat r}{\hat y}\Bigr),\qquad g_2=-\frac{2i}{G_0\,\hat r\,\hat y}.$$
Use $\hat y^2=2/\hat r-1/\hat r^2$ and $\hat y'=\hat r^{-3}-\hat r^{-2}$. Then
$$\Bigl(3s-\frac{2\hat r}{\hat y}\Bigr)'=1+\frac{2(\hat r^{-2}-\hat r^{-1})}{\hat y^2}=\frac{\hat r^{-2}}{\hat y^2},\qquad \Bigl(-\frac1{\hat r\hat y}\Bigr)'=\frac{\hat y^2+\hat r\hat y'}{\hat r^2\hat y^2}=\frac{1}{\hat r^3\hat y^2},$$
which are $G_0f_1$ and $G_0f_2/2$. Also $\hat r\hat y\sim|s|^{1/3}\to\infty$, so $g_2\to0$ at both ends: $g_2^u=g_2^s$.

*Variation of constants.* Inverting $\Phi_A$ (its lower right block is $1-g_2\mathcal N$ with $\mathcal N^2=0$),
$$C_\alpha=\int\bigl[-i\partial_\beta P_1+\eta_0g_1\partial_uP_1+\eta_0g_2\Gamma+\eta_0g_2(-i\xi_0\partial_\beta P_1+i\eta_0\partial_\alpha P_1)\bigr]
=\int\bigl[-i\partial_\beta P_1+\eta_0(g_1\phi'+g_2)D+\eta_0g_1\hat y\mathcal R\bigr].$$
With $c=0$: $g_1\phi'+g_2=\frac{3i}{G_0}s\phi'$, because $\frac{2\hat r}{\hat y}\hat r^{-2}=\frac{2}{\hat r\hat y}$; and $g_1\hat y=-\frac{i}{G_0}(2\hat r-3s\hat y)$. Both are regular at $u=0$, so there is no residue and the path is irrelevant.

*Derivative of $\mathcal L$.* From $\partial_{\xi_0}G_0=\eta_0$,
$$-i\partial_{\xi_0}\mathcal L=\int-i\partial_\beta P_1-\frac{i\eta_0}{G_0}\int\bigl[3P_1+2\hat r\mathcal R+3\omega s\Gamma\bigr].$$
As $P_1=O(s^{-2})$, integration by parts gives $\int3P_1=-\int3s(\phi'D+\hat y\mathcal R+\omega\Gamma)$. The $\Gamma$ terms cancel, and the bracket integrates to $\int[(2\hat r-3s\hat y)\mathcal R-3s\phi'D]$. This is $C_\alpha$ with $c=0$.

*The constant.* A constant $c$ adds $c\eta_0\int\partial_uP_1=c\eta_0\int(\dot P_1-\omega\Gamma)=-c\,\omega\eta_0\partial_\sigma\mathcal L$. The computation for $\beta$ is the conjugate one. $\square$

**Crossings.** On $A_0$ the first harmonic of $\partial_\sigma\mathcal L$ has size at least $c\rho_1e^{-\omega/3}$, and by (H1), (H2) all other terms of $M_\Lambda$ are $o(e^{-\omega/3})$, with their $\gamma$-derivatives. So for each $z_0\in A_0$, $M_\Lambda$ has exactly two zeros in $\gamma$, both simple, with derivatives of opposite signs, at $\gamma_j(z_0)=\omega u^*-\arg z_0+$ const $+j\pi+o(1)$. They wind $-1$ times around the annulus and define two channels.

*A zero of $M_\Lambda$ is a transversal crossing of $W^s(\mathcal E_\infty)$.* At the section $u=u^*$, choose $\delta z(\gamma)$ so that the $\alpha,\beta$ entries on the right of (H2) vanish. Then $Z^u-Z^s=(\mathcal N_{11}M_Y+\mathcal N_{12}M_\Lambda,\ \mathcal N_{21}M_Y+\mathcal N_{22}M_\Lambda,\ \cdot\,,\cdot)$. Both points lie on the same energy level, where $\partial_YK\approx1$ and $\partial_\Lambda K\approx\omega$ in these units, so $M_Y=-\omega(1+o(1))M_\Lambda$. As $\omega\mathcal N_{21}=O(\Theta^{-3/2}\ln\Theta)$, the difference in $\Lambda$ is $(1+o(1))M_\Lambda$. The mismatch in $\alpha,\beta$ is $O(\ln\Theta)M_\Lambda$. In the energy level at fixed $(u,\gamma)$, $W^s(\mathcal E_\infty)$ is a graph $\Lambda=h(\alpha,\beta)$ with $|Dh|=O(\Theta^{-3})$, so this mismatch changes the distance only by a factor $1+o(1)$. So the signed distance to it is $M_\Lambda$ times a nonvanishing factor.

**The scattering map.** At a real section $u=u^*$, $\mathcal F^u(0)-(\mathcal F^s(0)-\Phi_A\delta z)=\Phi_AC$, since both sides solve the same linear homogeneous equation, where $\mathcal F^{u,s}(0)$ are the first-order solutions of (H3). With (H3) the $(\alpha,\beta)$ part of $Z^u=Z^s$ reads
$$\delta z=(C_\alpha,C_\beta)+E(\gamma,z_0),\qquad \|E\|_{C^\ell}\le C\Theta^{-6}\ \text{on } |\eta_0|\le1/4 .\tag{1.1}$$
(The coupling to $C_Y,C_\Lambda$ through $\Phi_A$ is exponentially small.)

The roots satisfy $|D^k\gamma_j|\le C\Theta^{3k/2}$. All $\gamma$-dependent terms are $O(e^{-c\Theta^3})$ with derivatives losing only powers of $\Theta$. So
$$S_j(z_0)=z_0+(-i\partial_{\xi_0},\,i\partial_{\eta_0})\mathcal L^{[0]}+O_{C^\ell}(\Theta^{-6}).$$

**$\mathcal L^{[0]}$.** Expand $W=\tilde\nu\sum_{n\ge2}c_n\tilde\rho^n\tilde r^{-n-1}P_n(\cos\psi)$, $c_2=N_2$. For $n=2$: $\int\hat r_h^{-3}ds=2\pi$, $\int\hat r_h^{-3}e^{\pm2i\phi_h}ds=0$ and $\langle\tilde\rho^2\rangle=L_0^4(1+\frac32e_c^2)$, $e_c^2=2I/L_0-I^2/L_0^2$. Hence
$$\mathcal L^{[0]}=-\tfrac{\pi}{2}\tilde\nu N_2L_0^4(\tilde\Theta+I)^{-3}\Bigl(1+\tfrac{3I}{L_0}-\tfrac{3I^2}{2L_0^2}\Bigr)+\mathcal R_0 .$$
For real $s$ the series converges geometrically ($\tilde\rho/\tilde r=O(\Theta^{-2})$), so $\mathcal R_0$ is analytic on $|\eta_0|,|\xi_0|\le1/2$ and $O(\Theta^{-5})$. If $m_0=m_1$ only even $n$ occur and it is $O(\Theta^{-7})$. Cauchy estimates bound all its derivatives. Differentiating gives $a_1,a_2$; the expansion of $(\tilde\Theta+I)^{-3}$ gives the $\Theta^{-4}$ terms of odd degree in $R$, and $\Theta^{-4}|z|\le\Theta^{-5}$ on $A_0$ gives $D^2R$.

**Exactness.** The form $\vartheta=L\,d\lambda+i\xi\,d\eta+\tilde y\,d\tilde r$ is a primitive (up to sign) of the symplectic form, so $\oint\vartheta$ agrees on loops of the same flow tube in an energy level. Take the loop of heteroclinic points over a loop $C\subset A_0$ and cut its tube with $\tilde r=R$, $R\to\infty$. There $d\tilde r=0$, $L-L_0=O(R^{-3})$, and $\lambda$ varies by $O(R^{1/2})$ along the loop. The limits are $2\pi L_0w+\oint_Ci\xi_0d\eta_0$ and $2\pi L_0w+\oint_{S(C)}i\xi_0d\eta_0$ with the same winding $w$.

**Symmetry.** For $m_0=m_1$ the exchange $(\lambda,\eta,\xi)\mapsto(\lambda+\pi,-\eta,-\xi)$ preserves the Hamiltonian and maps the channel with $\gamma_j(z)$ to that with $\gamma_j(-z)$. $\square$

**Lemma 1' (KAM).** For $\Theta\ge\Theta_*$, $S=S_1$ has invariant graphs winding around $A_0$. In suitable action–angle coordinates $(\varphi,J)\in\mathbb T\times[0,1]$ on a closed sub-annulus of $\mathrm{int}\,A_0$ there are $S$-invariant open annuli $U_0,U_1,\dots$, bounded by such graphs, with
$$\mathbb T\times[0.3,0.7]\subset U_0,\qquad \overline{U_j}\subset U_{j+1}\subset\mathbb T\times(0.1,0.9).$$

*Proof.* *Scaling.* Put $\varepsilon=\tilde\Theta^{-3}$, $z=\tilde\Theta^{-3/2}\zeta$, $\varrho=|\zeta|^2\in[\rho_1^2,\rho_2^2]$. By Theorem 1,
$$S(\zeta)=\zeta+i\varepsilon a_1\zeta+i\varepsilon^2a_2\varrho\zeta+\hat R,\qquad \hat R=\text{(affine, }O(\Theta^{-7/2}))+O_{C^\ell}(\Theta^{-13/2}).$$
Indeed, a term of degree $k$ in $z$ acquires the factor $\tilde\Theta^{3/2-3k/2}$: degree 0 gives $\Theta^{3/2-5}$, degree 1 gives $\Theta^{-4}$, degree 2 gives $\Theta^{-5-3/2}=\Theta^{-13/2}$, degree $k\ge3$ gives at most $\Theta^{-4-3}=\Theta^{-7}$.

*Interpolation.* $S$ is $O(\varepsilon)$-close to the identity in $C^\ell$ and exact. An exact near-identity map $\mathrm{id}+\varepsilon^{j}s_j$ has a single-valued generating function $\varepsilon^jh_j$, and composing with the inverse time-one flow of $\varepsilon^jh_j$ leaves $\mathrm{id}+O(\varepsilon^{j+1})$, at the cost of finitely many derivatives. After four steps $S=\phi^1_H+O_{C^{\ell}}(\Theta^{-15})$ with a single-valued $H$ (start with larger $\ell$). The vector field of $H$ is $S-\mathrm{id}$ plus products of its derivatives. Hence it is an affine field plus $i\varepsilon^2a_2\varrho\zeta$ plus $O_{C^\ell}(\Theta^{-13/2})$. Since the field is divergence free, the affine part is divergence free up to $O(\Theta^{-13/2})$; put that defect in the remainder. So, with respect to $i\,d\zeta\wedge d\bar\zeta$,
$$H=Q(\zeta)-\tfrac12\varepsilon^2a_2\varrho^2+O_{C^\ell}(\Theta^{-13/2}),\qquad Q=-\varepsilon a_1\varrho+O(\Theta^{-7/2})\ \text{a polynomial of degree}\le2 .$$

*Twist.* An affine symplectic change $\mathrm{id}+O(\Theta^{-1/2})$ brings $Q$ to $-\varepsilon a_1'\varrho+$const, $a_1'=a_1+O(\Theta^{-1/2})$. It changes the quartic term by $O(\Theta^{-13/2})$. So $H=-\varepsilon a_1'\varrho-\frac12\varepsilon^2a_2\varrho^2+O_{C^\ell}(\Theta^{-13/2})$, and since the main frequency is of order $\Theta^{-3}$, action–angle variables are $O(\Theta^{-7/2})$-close to polar ones and $H=h(\varrho')$ with $h''=-\varepsilon^2a_2(1+O(\Theta^{-1/2}))$. The affine part of $R$, although larger than the twist term, is isochronous and does not enter.

*KAM.* Let $J$ be $\varrho'$ rescaled to $[0,1]$. Then $S=(\varphi+A(J),J)+O_{C^\ell}(\delta_S)$ with $|A'|\ge M_0=c\,\Theta^{-6}$, $\delta_S=C\Theta^{-15}$, and $\delta_S^{1/2}M_0^{-1}=C\Theta^{-3/2}\to0$. (H5) applies; the excluded area is $<10^{-2}$ for large $\Theta$. Two invariant graphs with different irrational rotation numbers are disjoint, because orbits are dense in each. Choose $\varphi_0$ for which the excluded part of $\{\varphi=\varphi_0\}$ has length $<10^{-2}$. At a density point of the family with $J$ near $0.8$, curves accumulate from below; near $0.2$, from above. Two strictly monotone sequences of curves bound the $U_j$. $\square$

## 5. Passage near infinity as a boundary value problem

Work in (H4), $q,p>0$, with $a>0$ small and fixed. Let $R=q+p$.

**Lemma 2.** There are $a,\sigma,T_*>0$, $C$ such that for real $T\ge T_*$ and complex $(z_0,t_0)$, $|\mathrm{Im}|\le\sigma$, there is a solution of (H4) on $[0,T]$ with $p(0)=a$, $q(T)=a$, $z(0)=z_0$, initial time $t_0$, staying in the sector. It depends analytically on $(z_0,t_0)$ and on $T$ in $|\mathrm{Im}\,T|\le\sigma$. The functions $\mathcal Q=q(0)$, $\mathcal P=p(T)$, $\mathcal Z=z(T)-z_0$ satisfy, with all derivatives up to any fixed order,
$$|\mathcal Q|+|\mathcal P|+|\mathcal Z|\le C\,T^{-2/3},\qquad \mathcal Q,\mathcal P>0\ \text{for real data}.$$

*Proof.* *Model.* Let $\dot{\hat q}=\hat q\hat R^3$, $\dot{\hat p}=-\hat p\hat R^3$, $\hat q(T)=\hat p(0)=a$. Then $\hat q\hat p=h$, $\hat q(t)=\hat p(T-t)$ and $T\sim c\,h^{-3/2}$. On $[T/2,T]$, $\hat p\le\hat q$ and $(\hat q^{-3})^{\cdot}\le-3$, so $\hat R(t)^3(T-t)\le8/3$; symmetrically on $[0,T/2]$. Moreover $\int_0^T\hat R^4\le4a$, since on $[T/2,T]$ $\hat R^4dt\le2\hat q\,d\hat q/\hat q$.

*Unknowns.* $q=\hat qe^x$, $p=\hat pe^y$, $x(T)=0$, $y(0)=0$. Writing the $O_4$ terms of (H4) as $R^3e_i$ with $|e_i|\le K|R|$ (analytic in the sector, hence Lipschitz in $x,y$ with constant $K'\hat R$),
$$\dot x=3\hat R^2(\hat qx+\hat py)+f_1,\quad \dot y=-3\hat R^2(\hat qx+\hat py)+f_2,\quad |f_i|\le C\hat R^3(|x|^2+|y|^2)+C\hat R^4,\quad f_1+f_2=R^3(e_1-e_2)=O(\hat R^4).$$

*Linear problem.* Suppose $|f_i|\le\hat R^3\epsilon_1+\hat R^4\epsilon_2$ and $|f_1+f_2|\le\hat R^4\epsilon_2$. Put $m=x+y=m_0+\int_0^t(f_1+f_2)$, so $|m-m_0|\le4a\epsilon_2$. As $3\hat R^2(\hat q-\hat p)=3\dot{\hat R}/\hat R$,
$$x=-\hat R^3\!\int_t^T\!\Bigl(\frac{3\hat p}{\hat R}m+\frac{f_1}{\hat R^3}\Bigr),\qquad y=\hat R^3\!\int_0^t\!\Bigl(-\frac{3\hat q}{\hat R}m+\frac{f_2}{\hat R^3}\Bigr).$$
Both formulas together with $x+y=m$ at $t=T/2$ determine $m_0$: its coefficient is $1+\hat R(T/2)^3\bigl(\int_{T/2}^T\frac{3\hat p}{\hat R}+\int_0^{T/2}\frac{3\hat q}{\hat R}\bigr)\ge1$, and the other terms are at most $C(\epsilon_1+a\epsilon_2+\epsilon_2T^{-1/3})$, using $\hat R(T/2)^3T\le C$. For $t\ge T/2$ use the formula for $x$: $\hat R(t)^3\int_t^T3\hat p/\hat R\le8$ and $\hat R(t)^3\int_t^T\hat R\le C\hat R(t)\le Ca$. Then $y=m-x$. For $t\le T/2$ exchange the roles. Hence $\sup(|x|+|y|)\le C(\epsilon_1+a\epsilon_2)$.

*Nonlinear problem.* On $|x|,|y|\le r=C'a$ we have $\epsilon_1\le Cr^2$, $\epsilon_2\le C$, and Lipschitz constant $C(r+a)<1/2$ for small $a$. Adding $\dot z=O(q^Np^N\hat R^4)=O(h^N\hat R^4)$ changes nothing. The contraction holds for complex $(z_0,t_0)$, since time is real and $\mathrm{Im}\,t=\mathrm{Im}\,t_0$. For $T$ near a real $T_1$ use the time $\kappa\tau$, $\kappa=T/T_1$, $\tau\in[0,T_1]$; the extra source $(\kappa-1)\hat R^3=O(\hat R^3/T)$ is harmless. So $q(0)=(h/a)e^{x(0)}$, $p(T)=(h/a)e^{y(T)}$, $h\asymp T^{-2/3}$. All bounds hold on complex neighbourhoods whose size does not depend on $T$; Cauchy's estimate gives the derivatives. For $T$ large, $r$ is below the sector opening. $\square$


## 6. One passage in cross form

*Arrivals* on $\Sigma_2=\{q=a\}$: coordinates $(p,t,z)$. *Departures* on $\Sigma_1=\{p=a\}$: $(q,t,z)$. $G:\Sigma_2\to\Sigma_1$ is the flow near the channel $\Gamma_1$; it is a $C^\ell$ diffeomorphism near $\{(0,\theta(z),z)\}$, $z\in\overline{A_0}$, where $\theta(z)$ is the phase with $q\circ G=0$. By Theorem 1, $G(0,\theta(z),z)=(0,\theta^{\rm dep}(z),S(z))$ and $|\partial_t(q\circ G)|\ge c(\Theta)>0$ there. So $\{q\circ G=0\}$ is a graph $t=\theta(z)+w(p,z)$, $w(0,z)=0$. Put $\tau=\pm(t-\theta(z)-w(p,z))$, the sign chosen so that $q\circ G$ has the sign of $\tau$. The map $z\mapsto\theta(S(z))-\theta^{\rm dep}(z)\in\mathbb R/2\pi\mathbb Z$ has winding zero (both phases wind $-1$), hence a real lift $\chi$ on $A_0$.

Prescribe that the flight lasts $2\pi k+$ (the bounded quantity that brings the phase to the next arrival, lifted near $\chi$). By Lemma 2 and the implicit function theorem, for $k\ge k_*(\Theta)$, $|p|,|\tau'|\le\epsilon_*$, $z\in A_0$ there are unique small $\tau$, $p'$ and
$$(\tau,p',z')=\Phi_k(p,z,\tau'):\qquad \|\tau\|_{C^\ell}+\|p'\|_{C^\ell}\le C\epsilon_k,\quad z'=S(z)+\mathcal E,\quad |\mathcal E|\le C(|p|+\epsilon_k),\tag{3.1}$$
$\epsilon_k=k^{-2/3}$, where $\mathcal E$ is $C^\ell$, vanishes for $p=0$ up to $O_{C^\ell}(\epsilon_k)$, and $p'>0$, $q>0$. Conversely a sequence with $(\tau_n,p_{n+1},z_{n+1})=\Phi_{k_n}(p_n,z_n,\tau_{n+1})$, $p_n\ge0$, is an orbit of the three-body problem.

*Ends.* $\tau_N=0$: parabolic escape after passage $N$. $\tau_N=-s<0$ small: hyperbolic escape by Lemma 2'. $p_{-N}=0$, or $p_{-N}=-s$: parabolic, hyperbolic arrival.

**Lemma 2' (escape beyond $W^s$).** If a departure on $\Sigma_1$ has $q<0$ small, the third body escapes hyperbolically.

*Proof.* Use the McGehee form of the equations, $\dot x=-x^3y(1+O_2)$, $\dot y=-x^4(1+O_2)$, $\dot z=O(x^6)$, $\tilde r\propto x^{-2}$, $y$ the radial momentum. Near infinity $W^s(\mathcal E_\infty)$ is a graph $y=\psi(x,z,t)$, $\psi=x+O(x^2)$. Departures with $q>0$ lie below it, those with $q<0$ above. Put $w=y-\psi(x,z,t)$, $w(0)>0$. $W^s$ is invariant, so $w$ stays positive. Subtracting the equations at $y$ and at $\psi$,
$$\dot w=x^3\psi_x\,w\,(1+O(|x|+|y|))+O(x^4)w\ \ge\ \tfrac12x^3w>0 .$$
So $w$ increases, $y\ge\psi+w(0)$ stays positive, and $\dot x\le-\frac12x^3y<0$. As $\dot y<0$ and $\int|\dot z|\,dt\le C\int x^3y^{-1}|dx|\le C'x(0)^3$ (because $y\ge\psi\ge x/2$), the orbit stays in the small neighbourhood. $x$ decreases to a limit, which must be $0$, and $y$ decreases to a limit $\ge w(0)>0$. $\square$

*Extension.* $S-\mathrm{id}$ is $O(\Theta^{-3})$ in $C^1$ after scaling, so cutting it off gives a diffeomorphism $S_e$ of $\mathbb C$, equal to $S$ near the closed sub-annulus $\mathbb T\times[0,1]$ of Lemma 1', which contains $\bigcup U_j$. Cut off $\mathcal E$, $\tau$, $p'$ in $z$ likewise, away from that sub-annulus. Solutions of the extended system with all $z_n$ in it are true orbits.

**Lemma 3 (existence).** For the extended system, any $k_n\ge k_*$, any $z_0$, and any of the ends above, there is a solution, $|p_n|,|\tau_n|\le\epsilon_*$.

*Proof.* Given $u=((p_n),(\tau_n))$ in the compact convex set $\prod[0,\epsilon_*]\times\prod[-\epsilon_*,\epsilon_*]$ (end values fixed), define $z_n$ from $z_0$ by the third component, forwards and, inverting it (it is $C^1$-close to $S_e$), backwards. Then let $u'$ be given by the first two components. Each entry of $u'$ depends on finitely many entries of $u$, so the map is continuous for the product topology. Schauder–Tychonoff gives a fixed point. $\square$

## 7. Two-sided orbits: proof of Theorem B

By (3.1), $z_{n+1}=S(z_n)+e_n$, $|e_n|\le C(\epsilon_{k_{n-1}}+\epsilon_{k_n})$; here $k_n$ is the flight between passages $n$ and $n+1$. Let $d_j=\mathrm{dist}(U_j,\mathbb C\setminus U_{j+1})>0$ and let $\kappa$ be any nondecreasing function with $\kappa_0\ge k_*$ and
$$2C\,\epsilon_{\kappa_j}<\min_{i\le j+2}d_i\qquad(j\ge0).$$
*Claim: $z_n\in U_{|n|}$.* Forward, $z_n\in U_n$ gives $S(z_n)\in U_n$; as $|e_n|\le2C\epsilon_{\kappa_{\max(n-1,0)}}<d_n$, $z_{n+1}\in U_{n+1}$. Backward, let $z_{-m}\in U_m$. Then $S(z_{-m-1})=z_{-m}-e_{-m-1}$ with $|e_{-m-1}|\le2C\epsilon_{\kappa_{m+1}}<d_m$, so $S(z_{-m-1})\in U_{m+1}$ and $z_{-m-1}\in U_{m+1}$. Lemma 3 now gives a true orbit. Each passage meets fixed compact sections, and flight $n$ reaches distance $\ge c\,k_n^{2/3}$. As $\kappa_{|n|}\to\infty$ the orbit is oscillatory in both directions. $\square$

With the ends of §6 ($s$ small, so that $Cs$ is below half of the relevant $d_j$) the same argument gives $X^-\cap Y^+\ne\emptyset$ for $X,Y\in\{OS,PE,HE\}$.

## 8. Bounded ends: proof of Theorem A

Constant $k_n=k$ makes the errors non-summable, so the barrier argument fails. Instead use that the shape directions form a **centre** and that KAM survives in it. No hyperbolicity in $z$ is needed.

**Lemma 4 (centre manifold and its KAM curves).** For $k\ge k_1(\Theta)$ there is a surface $\mathcal N_k=\{p=P_k(z),\tau=Q_k(z)\}$, $\|P_k\|_{C^{\ell-1}}+\|Q_k\|_{C^{\ell-1}}\le C\epsilon_k$, invariant under the extended return map with all flights of $k$ turns. The induced map $F_k(z)=S_e(z)+O_{C^{\ell-1}}(\epsilon_k)$ has, for large $k$, an invariant curve $\mathcal C_k$ winding around $U_0$ and contained in $U_0$.

*Proof.* Invariance means
$$Q(z)=\tau_k(P(z),z,Q(Fz)),\qquad P(Fz)=p'_k(P(z),z,Q(Fz)),\qquad Fz=z'_k(P(z),z,Q(Fz)).$$
Given $(P,Q)$ in the ball $\|\cdot\|_{C^{\ell}}\le C\epsilon_k$, the last equation defines a diffeomorphism $F$ close to $S_e$, and the first two define a new pair in the same ball, because $\tau_k,p_k'$ are $C\epsilon_k$ in $C^\ell$. The map contracts in $C^0$ with factor $C\epsilon_k$ (differences of $F$ are bounded by $C|\Delta(P,Q)|_0$ and enter multiplied by $\|D(P,Q)\|\le C\epsilon_k$ or by $\|D\tau_k\|,\|Dp'_k\|$). The limit is in $C^{\ell-1,1}$.

*Intersection property.* On $\Sigma_2$ the return map $f$ satisfies $\oint_{f(c)}\vartheta=\oint_c\vartheta$ (same flow tube). At $p=\tau=0$ the surface $\Gamma_1\cap\Sigma_2$ carries the area form $i\,d\eta_0\wedge d\xi_0$, because along homoclinic orbits the wave map is symplectic. $\mathcal N_k$ is $C^1$-close to it, so $d\vartheta|_{\mathcal N_k}$ is an area form. If an essential curve $c$ and $F_k(c)$ were disjoint they would bound positive area, a contradiction.

Writing the area form as $g\,d\varphi\wedge dJ$, $g=1+O(\epsilon_k)$, the change $J\mapsto\int_0^Jg$ makes it standard. So $F_k$ is an exact symplectic embedding of the form in Lemma 1' with $\delta=\delta_S+C\epsilon_k$. For $k\ge k_1(\Theta)$, $\delta^{1/2}M_0^{-1}$ is still small and the excluded area is $<10^{-2}$. So (H5) gives an invariant curve $\mathcal C_k\subset\mathbb T\times(0.4,0.6)\subset U_0$, at a distance from $\partial U_0$ independent of $k$. $\square$

Orbits on such a curve $\mathcal C_k$ have all flights equal to $k$ turns up to a bounded error: they are **bounded for all time**, so $B^-\cap B^+\neq\emptyset$. They are quasi-periodic. Between two such curves the Poincaré–Birkhoff theorem also gives infinitely many periodic orbits.

**Lemma 5 (unstable fibre).** Let $w\in\mathcal C_k$, $k$ large. For each $\tau_0\in[-\epsilon_*,\epsilon_*]$ there is exactly one backward solution $(p_n,\tau_n,z_n)_{n\le0}$ with $k_n=k$ for $n<0$, the given $\tau_0$, and $\sup_{n\le0}\mu^{|n|}|z_n-F_k^n(w)|<\infty$, $\mu=\epsilon_k^{-1/2}$. $(p_0,z_0)$ depends continuously on $\tau_0$, $|z_0-w|\le C\epsilon_k$, $p_0>0$, and all $z_n$, $n\le 0$, lie in $U_0$.

*Proof.* Let $w_n=F_k^nw$ and let $\Delta$ denote the deviation from the orbit $(P_k(w_n),Q_k(w_n),w_n)$. In the norm $\sup_{n\le0}\mu^{|n|}|\cdot|$:
- $|\Delta\tau_n|\le C\epsilon_k(|\Delta p_n|+|\Delta z_n|+|\Delta\tau_{n+1}|)$ for $n<0$, with $\Delta\tau_0$ given. The shift costs a factor $\mu$, leaving $C\epsilon_k\mu=C\epsilon_k^{1/2}$.
- $|\Delta p_{n+1}|\le C\epsilon_k(|\Delta p_n|+|\Delta z_n|+|\Delta\tau_{n+1}|)$; the shift gains.
- $|\Delta z_{n+1}|\le\Lambda|\Delta z_n|+C|\Delta p_n|+C\epsilon_k|\Delta\tau_{n+1}|$, solved as a sum from $-\infty$, which converges since $\mu>2\Lambda$ and gives a factor $C/\mu$ in front of $\Delta p$ and $C\epsilon_k$ in front of $\Delta\tau$.

This is a contraction for large $k$, with $|\Delta z_n|\le C\epsilon_k\mu^{-|n|}$. As $\mathcal C_k$ lies at a distance from $\partial U_0$ independent of $k$, $z_n\in U_0$. $\square$

**End of the proof of Theorem A.**
- $B^-$ with $PE^+$, $HE^+$: take $\tau_0=0$, respectively $\tau_0=-s$, in Lemma 5.
- $B^-\cap OS^+$: first fix the $U_j$ and $\kappa$; then choose $k$ so large that Lemmas 4 and 5 hold and $C(\epsilon_k+\epsilon_{k_0})<d_0$ for all $k_0\ge\kappa_0$. Join Lemma 5 at $n\le0$ to flights $k_n\ge\kappa_n$, $n\ge0$. The unknowns are $\tau_0$ and $(p_n,\tau_n)_{n\ge1}$; $(p_0,z_0)$ is the continuous function of $\tau_0$ from Lemma 5. The map of Lemma 3 is again continuous on a compact convex set. Since $z_0\in U_0$, and $|e_0|\le C(\epsilon_k+\epsilon_{k_0})<d_0$, the barrier argument of §7 keeps $z_n\in\bigcup U_j$.
- $Y^+=B$ with $X^-\in\{OS,PE,HE\}$: the planar problem is reversible. Reversal followed by a reflection preserves $\Theta$ and the energy and exchanges past and future. Apply it to the previous items.
- $B^-\cap B^+$: Lemma 4. The other nine combinations: §7. $\square$

## 9. What is not proved

- **No horseshoe for equal masses.** We do not obtain the analogue of [GMPS] Theorem 1.3, a hyperbolic set conjugate to the full shift. That needs hyperbolicity in the shape $z$. A natural source is a transversal crossing between a KAM curve of $S_1$ and its image under $S_2$. For equal masses both maps preserve circles $|z|=$ const to leading order. The first angular term of the difference has relative size of order $\Theta^{-1}$ on $A_0$ and is nonzero in our numerical quadrature. The available error bound is of relative size $\Theta^{-1}\ln^2\Theta$, which is not enough.
- No hyperbolicity, entropy or measure statement is made, and no explicit $\Theta_*$ or $k_1$.
- (H1)–(H5) are quoted, not reproved.

## 10. Related work

- **[GMPS]** proves Theorem A, and a hyperbolic set with infinite-symbol dynamics, for $m_0\ne m_1$, hence after relabelling for masses not all equal. Everything here rests on its analysis of the exponentially small splitting.
- **Xia (1994)** studies the planar problem with small eccentricity and two small masses, so equal masses are excluded. He already applies KAM theory to the exact symplectic map induced at infinity by the homoclinic orbits, and combines its invariant curves with an obstruction (shadowing) argument to obtain oscillatory solutions; he also remarks that two-sided versions and capture or escape orbits can be constructed similarly. The use of KAM curves at infinity for this purpose is his. [GMPS] describe his argument as a sketch with several gaps.
- **Guardia, Martín, Sabbagh, Seara** ([arXiv:1506.04551](https://arxiv.org/abs/1506.04551)) use KAM curves of a scattering map and a $C^0$ lambda lemma to obtain oscillatory orbits in one time direction for the restricted planar elliptic problem. Our one-sided argument follows the same scheme.
- **Moeckel (1984)**, of which we have seen only the abstract, finds oscillation and capture orbits in the *spatial* isosceles problem, a subsystem with two equal masses; it may include three equal masses. **Moeckel (2007)** constructs symbolic dynamics, including oscillatory orbits, in the planar problem for small angular momentum and masses in a large open set; three exactly equal masses are not asserted there.
- **Hu and Wu** ([arXiv:2612.23487](https://arxiv.org/abs/2612.23487), preprint) prove horseshoes and orbits oscillating in both time directions for the planar elliptic *restricted* problem, for all primary masses and all eccentricities $0<e<1$.
- **[Physics Commons #6295](https://github.com/OpenRSI-Foundation/physics-commons/issues/6295)** (unrefereed) treats the full planar problem for all positive masses, with an independent computation of the splitting for eccentric inner binaries. It constructs orbits with parabolic ends and finitely many excursions along which the inner eccentricity drifts.
- **[Physics Commons #16281](https://github.com/OpenRSI-Foundation/physics-commons/issues/16281)** (unrefereed) claimed a Hausdorff dimension greater than $21/5$ for doubly oscillatory data, for masses not all equal; its author has since made the bound conditional on a splitting estimate.

## 11. How this was checked

- *Lemma 1* was compared with numerical quadrature using the exact potential, for equal and unequal masses and harmonics 0 and 1: agreement between $10^{-8}$ and $5\cdot10^{-5}$, limited by the quadrature.
- *The coefficient of $\eta_0$* in (H1): quadrature divided by our leading term is $0.9825$, $0.9981$, $0.9998$ at $G_0=10,40,160$ (equal masses).
- *Direct integration of three equal masses*: the first harmonic in the binary phase of the energy exchange is proportional to the inner eccentricity. Its ratio to the Melnikov integral is $1.058,1.046,1.037,1.032$ at outer pericentre $4,6,8,10$ binary separations.
- *The scattering map*, computed by direct integration at pericentre 5 to 7: two crossings in each of 24 directions, winding $-1$, relative change of enclosed area below $10^{-8}$. Rotation and twist agree with Theorem 1's generating function up to a few per cent at the largest $\Theta$ used.
- *Lemma 2*: the scaling $T^{-2/3}$ was confirmed on a perturbed model saddle.
- The proof was read by a second AI reviewer, whose corrections are included. Theorems A and B were not tested on computed orbits, and no human expert has reviewed the text.

The scripts are in [`code/`](code/).

## References

- [GMPS] M. Guardia, P. Martín, J. Paradela, T. M. Seara, *Hyperbolic dynamics and oscillatory motions in the 3-Body Problem*, Ann. of Math., accepted; [arXiv:2207.14351](https://arxiv.org/abs/2207.14351).
- [Her] M. R. Herman, *Sur les courbes invariantes par les difféomorphismes de l'anneau*, Astérisque 103 (1983) and 144 (1986).
- R. Moeckel, *Heteroclinic phenomena in the isosceles three-body problem*, SIAM J. Math. Anal. 15 (1984), 857–876.
- R. Moeckel, *Symbolic dynamics in the planar three-body problem*, Regul. Chaotic Dyn. 12 (2007), 449–475.
- Z. Xia, *Arnold diffusion and oscillatory solutions in the planar three-body problem*, J. Differential Equations 110 (1994), 289–321.
