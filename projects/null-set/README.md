# A remote delay makes oscillation improbable in a Sitnikov return map

**Status.** Theorem A is machine checked in Lean 4 with mathlib (no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`). Items graded **P** are paper proofs. The text is AI-assisted and has not been reviewed by a human expert.

**What this is not.** It is not progress on the measure of oscillatory motions in the three-body or Sitnikov problem itself. Theorem A concerns *a delay inserted after the return map, not a perturbation of the differential equation*.

## 1. Question

In the Sitnikov problem a massless body moves on the axis through the centre of mass of two equal primaries:
$$\ddot z=-\frac{z}{(z^2+c(t))^{3/2}},\qquad c>0\ \text{even and } 2\pi\text{-periodic}.$$
A motion is *oscillatory* if it is unbounded but returns to $z=0$ for ever. Such motions exist (Sitnikov 1960). Alekseev conjectured, and the conjecture is often traced back to Kolmogorov, that they have Lebesgue measure zero. This is open, also for the Sitnikov problem.

We ask a softer question. Change the return map only for very long flights. Can this decide the measure? The answer is yes, in both directions.

## 2. Setting

A *launch* is a pair $(t,w)$: at the date $t$ the body leaves $z=0$ with speed $w>0$. Let $V(t)$ be the parabolic launch speed. The body returns iff $w<V(t)$. Let $S(t,w)$ be the date and speed of the next return, with the motion reflected in the plane. By time reversal a landing satisfies $w<V(-t)$. Its **depth** is
$$d(t,w)=\tfrac12V(-t)^2-\tfrac12w^2>0 .$$
Small depth means that the past flight was long. The measure $w\,dt\,dw$ is preserved by $S$, and equals $dt\,dd$ in the coordinates $(t,d)$.

There are *gates* if $V(-t)\ne V(t)$ for some $t$: then on an open set of phases every sufficiently shallow landing escapes at once. For the Kepler problem gates exist for every eccentricity $0<e<1$ (also proved in Lean).

For a function $\theta$ on $(0,\infty)$ the **delayed return map** is
$$S_\theta(t,w)=\text{the landing with date } t'+\theta(d')\text{ and the same depth } d',\qquad (t',w')=S(t,w),\ d'=d(t',w').$$
The speed is adjusted so that the depth stays the same. (In Lean the delay acts for $d'<1/\sqrt{\max c}$, where this is possible at every phase, and does nothing at larger depth.) A launch is *oscillatory for $S_\theta$* if its $S_\theta$-orbit returns for ever and its flights have unbounded duration.

## 3. The theorem

> **Theorem A (Lean).** Let $0<e<1$ and let $c$ be given by the Kepler motion of eccentricity $e$. For every $e_0>0$ there is $\theta:(0,\infty)\to\mathbb R$ with
> 1. $\theta$ is $C^\infty$ on $(0,\infty)$, $|\theta|\le2\pi$, and $\theta(d)=0$ for $d\ge e_0$;
> 2. the set of oscillatory launches of $S_\theta$ has Lebesgue measure zero in $\{(t,w):w>0\}$;
> 3. at every date $t$ there is an oscillatory launch of $S_\theta$.
>
> **Almost sure form (Lean).** There are deterministic levels $e_0\ge e(0)>e(1)>\dots\to0$, widths $r(k)>0$ and delays $\theta_\omega$ as in 1, with $\theta_\omega=\omega_k$ on $[e(k+1),e(k)-r(k)]$, such that 2 and 3 hold for almost every sequence $\omega$ of independent uniform values in $[0,2\pi]$.

**Exact meaning.**
- $S_\theta=S$ for all flights that land at depth $\ge e_0$, and $e_0$ is arbitrary. "Remote" means this.
- $\theta$ is *not* small: it is of the order of one period, at arbitrarily small depth.
- $\theta$ is not smooth at $d=0$. Its derivatives grow at a rate dictated by $r(k)$, which depends on the unknown dynamics of $S$.
- $\theta$ is constructed after $S$ is given. Nothing is said about $\theta=0$.
- We do not claim that $S_\theta$ is the return map of a differential equation.

### The abstract statement

> **Theorem A′ (Lean).** Let $X$ be a measurable space, $D\subset X$, $S:X\to X$ and $\delta:X\to\mathbb R$ measurable, $\delta(Sx)>0$ for $x\in D$. Let $K_s:X\to X$ $(s\in\mathbb R)$ be jointly measurable with $\delta\circ K_s=\delta$. Assume that for some $L,q,e_1>0$, $q\le1$,
> $$|\{s\in[0,L]:K_sx\in D\}|\le(1-q)L\quad\text{whenever }0<\delta(x)<e_1. \tag{leak}$$
> Let $\mu$ be a finite measure, $\theta_0\in C^\infty(0,\infty)$, $e_0>0$. Then there is $\theta\in C^\infty(0,\infty)$ with $\theta=\theta_0$ on $[e_0,\infty)$ and $|\theta|\le|\theta_0|+L$, such that $\mu$-almost no orbit of $T_\theta x=K_{\theta(\delta(Sx))}(Sx)$ stays in $D$ for ever with $\inf_{n\ge1}\delta(T_\theta^nx)=0$.

No topology, no invariant measure and no hyperbolicity is assumed.

## 4. Proof

For $e>0$ let $R(\theta,e)$ be the set of $x$ such that for some $n$ the points $x_0=x,\dots,x_n$ of the $T_\theta$-orbit are in $D$ and $\delta(Sx_n)<e$: the orbit lands below $e$.

1. *The past does not see the change.* If $\theta=\theta'$ on $[e,\infty)$, both orbits agree up to the first landing below $e$, taken before the kick. So $R(\theta,e)=R(\theta',e)$.
2. *One step.* Let $\theta$ be constant on $(0,e]$, $e\le e_1$. For $x\in R(\theta,e)$ let $Y$ be this first landing. For $0<u<e/2$ and $s\in[0,L]$ let $\theta_s=\theta$ on $[e,\infty)$, $\theta_s=s$ on $(0,e-u]$, with a smooth transition. If $x\in R(\theta_s,u)$, then $x\in R(\theta,e)$ and either $\delta(Y)\notin[u,e-u]$, or the orbit has to go on after $Y$, so $K_sY\in D$. Since $Y$ does not depend on $s$, Fubini and (leak) give
$$\frac1L\int_0^L\mu(R(\theta_s,u))\,ds\le\mu\{\delta(Y)\notin[u,e-u]\}+(1-q)\,\mu(R(\theta,e)).$$
As $0<\delta(Y)<e$ and $\mu$ is finite, the first term on the right is at most $\frac q2\mu(R(\theta,e))$ for small $u$. So some $s$ gives $\mu(R(\theta_s,u))\le(1-\frac q2)\mu(R(\theta,e))$.
3. *Iteration.* First cut $\theta_0$ off smoothly between $\min(e_0,e_1)$ and half of it. Then repeat step 2 with $u$ as the next $e$. Near each $d>0$ the delay changes finitely often, so the limit $\theta$ is smooth on $(0,\infty)$. An orbit with $\inf\delta=0$ lies in every $R(\theta,e)$, so these orbits have measure at most $(1-\frac q2)^k\mu(X)$ for every $k$. $\square$

*Almost sure form.* In step 2 choose $u$ for the product of $\mu$ and the law of the earlier values (dominated convergence). Then $u$ does not depend on the noise, and the fresh value is independent of the past.

*Sitnikov.* Here $K_s$ moves a landing by $s$ along its phase at constant depth and $L=2\pi$. A shallow landing at phase $t$ escapes if $V(-t)^2-V(t)^2\ge2d$. By continuity and gates this holds on an arc of phases of fixed length for all small $d$: this is (leak). For $\mu$ take a finite measure equivalent to Lebesgue measure. Flights of duration $\ge N(\varepsilon)$ have depth $<\varepsilon$, by compactness in the phase.

*Oscillatory launches still exist.* Take an arc of launches that all return except its end point, which is on the parabolic curve. Near the end the depths tend to $0$ and the dates $t'+\theta(d')$ to $\infty$, because $\theta$ is bounded. So the image of the arc crosses a phase where landings return and then one where they escape, and contains a new arc of the same kind. Nested arcs give a launch with flights as long as prescribed.

## 5. A Baire version (P)

Fix $0<\beta<3/2$ and a small $e_1$. Let $\mathcal Z_\beta$ be the Fréchet space of $\theta\in C^\infty(0,\infty)$ with $\theta=0$ on $[e_1,\infty)$ and $d^\beta\theta(d)\to0$ as $d\to0$, with the $C^\infty$ seminorms on compact sets and $\sup d^\beta|\theta|$.

> **Theorem B (P).** For a residual set of $\theta\in\mathcal Z_\beta$ the oscillatory launches of $S_\theta$ have measure zero.

*Proof.* Let $a(\theta)$ be the $\mu$-measure of launches that never escape. It is the infimum over $n$ of the measure of launches with at least $n$ returns. Each of these is upper semicontinuous, since escaping strictly above the parabolic curve after finitely many returns is stable, and launches with an iterate on the curve form a null set. So $a$ is upper semicontinuous, hence continuous on a residual set. Let $\theta_0$ be a continuity point and $o$ the measure of its oscillatory launches. The sets $R(\theta_0,e)$ decrease to the oscillatory set as $e\to0$. One step as in Section 4 at levels $e_j\to0$ gives $\theta_j\to\theta_0$ in $\mathcal Z_\beta$ with $\limsup a(\theta_j)\le a(\theta_0)-q\,o$. By continuity $o=0$. $\square$

We do not know whether an analogous statement holds for $c(\cdot)$, for the eccentricity or for potentials.

## 6. The counterpart: positive measure (P)

> **Theorem C (P).** Suppose $c$ is $C^\infty$ and there are gates. For every $e>0$ there is an area-preserving $C^\infty$ diffeomorphism $\Phi$ of the open collar $\{0<d<e\}$, equal to the identity near $d=e$ and preserving the end $d=0$, such that $\Phi\circ S$ has a set of positive area consisting of recurrent, unbounded, never escaping launches.

No regularity of $\Phi$ at $d=0$ is claimed. The $\Phi$ constructed below moves landings by a fixed amount in phase at arbitrarily small depth, so **it destroys the twist at infinity** (flight time $\sim$ depth$^{-3/2}$). We do not claim that $\Phi\circ S$ comes from a differential equation.

*Proof.* Put $h(t)=\frac12V(t)^2-\frac12V(-t)^2$, an odd continuous periodic function, not identically zero. A landing $(t,d)$ is a launch with parabolic defect $\delta^+=d+h(t)$; it returns iff $\delta^+>0$, and lands arbitrarily shallow as $\delta^+\to0$.

*Two points.* Take $o=(t_o,0)$ with $h(t_o)>0$ so small that $S(o)$ has depth $<e$; $S$ is smooth near $o$. Take $y_\ast=(t_\ast,-h(t_\ast))$ with $0<-h(t_\ast)<e$, on the curve $\delta^+=0$.

*An odometer.* Choose a small closed disc $\Delta_0\subset\{d\ge0\}$ touching $d=0$ only at $o$, and an area-preserving diffeomorphism $f_0$ from it onto a small closed disc $\Delta_1\subset\{\delta^+\ge0\}$, disjoint from $\Delta_0$, inside the collar and touching $\delta^+=0$ only at $y_\ast$, with $p_0=f_0^{-1}(y_\ast)\ne o$. Fix $\varepsilon_n$ with $\prod(1-\varepsilon_n)>0$. Inductively choose integers $q_n$ $(n\ge2)$ and nested closed discs $\Delta_0(s_2,\dots,s_n)$, $0\le s_j<q_j$, of equal area at each level, filling a proportion $\ge1-\varepsilon_n$ of the previous level, and area-preserving diffeomorphisms
$$g_{n,i}:\Delta_0(\max,\dots,\max,i)\to\Delta_0(0,\dots,0,i+1),\qquad0\le i<q_n-1,$$
where $\max$ stands for $q_j-1$ and there are $n-2$ entries before the last. At step $n$ the earlier maps carry $\Delta_0(0,\dots,0)$ to $\Delta_0(\max,\dots,\max)$. The last of them is chosen such that $o$ is not carried to $p_0$. Among the new discs in $\Delta_0(0,\dots,0)$ the first touches $o$, the last touches the point that is carried to $p_0$, and the others are interior. With $q_n$ large, the first and the last disc, and the image of the last near $p_0$, have diameter $<1/n$. The other level $n-1$ discs get their subdivision by transport. Let $K_0$ be the intersection over $n$ of the unions of the level $n$ discs; it has positive area. Define
$$f=f_0\ \text{on }\Delta_0,\qquad f=g_{n,i}\circ f_0^{-1}\ \text{on }f_0(\Delta_0(\max,\dots,\max,i)).$$
On $K=K_0\cup f_0(K_0)$, apart from the backward orbit of $y_\ast$, $f$ is a two-point extension of an odometer. Every orbit enters the discs $f_0(\Delta_0(\max,\dots,\max))$ of every level infinitely often. They shrink to $y_\ast$, so $\delta^+$ has infimum $0$ along the orbit, and the orbit never escapes. By Poincaré's theorem almost every point is recurrent.

*The map $\Phi$.* We need $\Phi=f\circ S^{-1}$ on the discs $S(\Delta_0)$ and $S(f_0(\Delta_0(\max,\dots,\max,i)))$. They are pairwise disjoint and compact in the collar, and so are their images $\Delta_1$ and $\Delta_0(0,\dots,0,i+1)$. Both families are locally finite, with depths tending to $0$: the sources because the preimages shrink to $y_\ast$, the targets because they shrink to $o$. Cut the collar, for the sources and for the targets, by nested essential circles tending to $d=0$ that avoid the discs, separate the same finite sets of discs, and bound equal areas. This is possible because the total areas of the remaining discs agree. Corresponding compact pieces have equal area and equally many holes, so the prescribed germs at their boundaries extend to a diffeomorphism, which Moser's theorem relative to the boundary makes area-preserving. $\square$

### A smaller $\Phi$

**Theorem C′ (P).** Let $c$ be $C^\infty$ and $h\not\equiv0$. For all $e,\varepsilon>0$ the map $\Phi$ in Theorem C can be chosen supported in a locally finite disjoint union of closed discs $U_0,U_1,\dots\subset R_e$ with $U_n\to\{d=0\}$, each of phase width and of width in $\log d$ at most $\varepsilon_n\le\varepsilon$, $\varepsilon_n\to0$. So on $U_n$
$$|t(\Phi y)-t(y)|\le\varepsilon_n,\qquad|\log d(\Phi y)-\log d(y)|\le\varepsilon_n ,$$
and $\Phi$ extends by the identity to a homeomorphism up to $d=0$. For $\Phi\circ S$ dates of landing are therefore $T(\delta^+)+t+o(1)$ as before. **Derivatives of $\Phi$ are not controlled**, so the derivative form of the twist can still fail inside the $U_n$; and again no differential equation is claimed.

*Proof.* **A homoclinic point.** The image under $S$ of an arc of $\{d=0,h>0\}$ ending at a zero of $h$ has depth $\to0$ and date $\to\infty$. On it $\delta^+=d+h(t)$ takes both signs at arbitrarily late dates. So there is $o=(t_o,0)$, $h(t_o)>0$, with $y_*:=S(o)$ on $\{\delta^+=0\}$, of depth as small as we like, in particular $<e$. ($h<0$ at $y_*$, as $d>0$.)

**Bands.** Let $B_o\subset\{d\ge0\}$, $B_*\subset\{\delta^+\ge0\}$ be half-disc neighbourhoods of $o$, $y_*$. Along a path in $B_*$ to $y_*$ the image under $S$ has date $\to\infty$ and depth $\to0$, so it passes the phase $t_o$ inside $B_o$: $S(B_*)\cap B_o$ has interior, for all $B_o,B_*$, however small.

**Data at stage $n\ge1$.** Closed discs $E_n\ni o$ in $\{d\ge0\}$ and $M_n\ni y_*$ in $\{\delta^+\ge0\}$, of equal area, touching these boundary curves only at $o$, resp. $y_*$, and an area-preserving diffeomorphism $\tau_n:E_n\to M_n$. There is a *core* $C_n$: finitely many closed discs with
$$C_n\subset E_n,\quad S^{-1}(C_n)\subset M_n,\quad|C_n|\ge(1-\eta_n)|E_n|,\qquad\textstyle\sum\eta_n\text{ small.}$$
Such pairs exist in any $B_o,B_*$: take finitely many discs in the interior of $S(B_*)\cap B_o$, join them to each other and to $o$ by thin necks to get $E_n$, do the same with their preimages and $y_*$ to get $M_n$, and adjust the necks so that the areas agree. $\tau_n$ is ours to choose (see below), so we may prescribe it on finitely many disjoint discs of equal areas and at finitely many boundary points. Choose disjoint discs $c_1,\dots,c_N$ of equal area in the interior of $C_n$, filling it up to a proportion $\eta_n$, with $c_1$ very small; points $b\ne b'$ in $\partial E_n$, $b\in\partial S(M_n)$, both close to $c_1$ (take $c_1$ near a common boundary point of $C_n$, $E_n$, $S(M_n)$); and ask
$$S\tau_n(c_l)=c_{l+1}\ (l\bmod N),\qquad S\tau_n(o)=b,\qquad\tau_n(b')=y_* .$$
Let $U_n$ be a small disc containing $c_1,b,b'$ in its interior, disjoint from $c_2,\dots,c_N$ and from $o$.

**Stage $n\to n+1$.** Choose $E_{n+1}\subset E_n$, $M_{n+1}\subset M_n$ as above, of common area $a$, in neighbourhoods of $o$, $y_*$ so small that they, $S(M_{n+1})$, and everything at later stages avoid $U_n$ and all $c_l$, that $X_0:=S\tau_n(E_{n+1})\subset U_n$ and $P':=\tau_n^{-1}(M_{n+1})\subset U_n$ are disjoint from $c_1$, and that $c_1$ contains disjoint discs $p_1,\dots,p_k$ of area $a$ filling it up to a proportion $\eta_n$. The return map $\mathcal R=(S\tau_n)^N$ maps $c_1$ to itself. On $U_n$ let $\Phi$ be an area-preserving diffeomorphism, the identity near $\partial U_n$, with
$$X_0\to p_1,\quad\mathcal R(p_1)\to p_2,\ \dots,\ \mathcal R(p_{k-1})\to p_k,\quad\mathcal R(p_k)\to P'.$$
Sources are $k+1$ disjoint discs in $U_n$, and so are targets; all areas are $a$; so $\Phi$ exists (extension of finitely many discs inside a disc, then Moser), and its restriction to the last source may be any area-preserving diffeomorphism onto $P'$. The composition along the chain
$$E_{n+1}\to X_0\to p_1\to(\text{once through }c_2,\dots,c_N)\to\mathcal R(p_1)\to p_2\to\cdots\to P'\xrightarrow{\tau_n}M_{n+1}$$
is an iterate of $\Phi\circ S$, given that $\tau_n$ is one, because $\Phi=\mathrm{id}$ at the landings in $c_2,\dots,c_N$. It is our $\tau_{n+1}$, and it is arbitrary because the map $\mathcal R(p_k)\to P'$ is.

**Start.** Let $E_1$, $M_1$ lie in tiny neighbourhoods of $o$, $y_*$. Then $S(E_1)$ and $M_1$ lie in a tiny disc $U_0$ around $y_*=S(o)$; let $\Phi:S(E_1)\to M_1$ on $U_0$ be such that $\tau_1=\Phi\circ S$ is as prescribed.

**Conclusion.** The $U_n$ are disjoint, tend to $d=0$, and are as small as we like in phase and in $\log d$; so $\Phi$ (identity elsewhere) is smooth on $R_e$. Let $K_0\subset E_1$ be the points that at every stage $n$ lie in one of the discs of the chain between $E_{n+1}$ and $P'$. At stage $n$ these discs fill $E_n$, and by transport every copy of $E_n$, up to a proportion $O(\eta_n)$; so $|K_0|\ge|E_1|\prod(1-O(\eta_n))>0$. From any disc of the stage-$n$ chain the orbit goes on to $P'$ and then to $M_{n+1}$. So, except on the backward orbit of $y_*$, every orbit from $K_0$ enters every $M_n$; as $M_n\to y_*$ its launch depths have infimum $0$, and it never escapes. A.e. such orbit is recurrent by Poincaré, the union of the orbits being invariant up to a null set and of finite area. ∎

The derivatives of $\Phi$ on $U_n$ blow up at an uncontrolled rate. We have no $C^1$-small version.

## 7. What neither theorem says about the real problem

- Theorem A does not say that oscillatory motions of the Sitnikov problem have measure zero, or that they do so for a typical nearby equation. Theorem C does not say that they have positive measure for some equation.
- Together they say only this. The return map at all depths $\ge e$, area preservation and the existence of gates do not determine whether the oscillatory set is null. A proof of the conjecture must use the map near infinity, where the true map has a strong smooth twist that both constructions disturb.
- The obstacle to a smooth, small version of Theorem A are orbits whose record depths improve by ever smaller steps. They enter each new region so gently that a smooth perturbation supported there hardly moves them. We cannot exclude them.

## 8. Related work

- **Gorodetski, Kaloshin**, [arXiv:2610.25750](https://arxiv.org/abs/2610.25750): for the Sitnikov and the restricted planar circular problem the oscillatory set often has maximal Hausdorff dimension. This is compatible with measure zero; the paper recalls the conjecture and its history.
- **Fleischer, Knauf**, [arXiv:1802.08566](https://arxiv.org/abs/1802.08566): in a volume-preserving flow the *wandering* points that cross a sequence of surfaces with areas tending to zero form a null set. Almost every point of an invariant set of finite measure is recurrent, so this does not apply to oscillation.
- **de Simoi, Dolgopyat**, [arXiv:2003.00053](https://arxiv.org/abs/2003.00053): in dispersing Fermi–Ulam models almost every orbit is oscillatory. In [arXiv:1112.2400](https://arxiv.org/abs/1112.2400), on piecewise smooth models, a positive measure of oscillatory orbits is stated as open.
- On a finite-area hyperbolic surface with a cusp almost every geodesic is unbounded and recurrent. What is particular to Theorem C is the presence of escape.
- Cutting and stacking, and smooth constructions with prescribed discs in the spirit of Anosov and Katok, are standard tools; we only combine them.

We found no earlier almost sure or generic measure-zero statement for oscillatory motions. This rests on a limited web and literature search, not a systematic review.

## 9. The Lean files

| File | Content |
|---|---|
| `NullSet.lean` | Theorem A′: `Kicked.exists_delay` |
| `NullSetRandom.lean` | abstract almost sure form: `Kicked.ae_null` |
| `NullSetSitnikov.lean` | (leak): `Gates.leaky`; existence of oscillation: `Gates.exists_oscillatoryDelayed`; Theorem A: `exists_null_delay`; almost sure form: `Gates.ae_null_delay` |

The almost sure form in Lean is stated for every Lipschitz, even, $2\pi$-periodic $c$ with positive bounds that has gates; gates for the Kepler case are proved separately. Theorems B and C are not formalised.

## References

- V. M. Alekseev, *Quasirandom dynamical systems I–III*, Math. USSR Sbornik 5–7 (1968–69).
- S. Fleischer, A. Knauf, *Improbability of wandering orbits passing through a sequence of Poincaré surfaces of decreasing size*, arXiv:1802.08566.
- A. Gorodetski, V. Kaloshin, *On the Hausdorff dimension of oscillatory motions in three-body problems*, arXiv:2610.25750.
- J. Moser, *On the volume elements on a manifold*, Trans. Amer. Math. Soc. 120 (1965), 286–294.
- K. Sitnikov, *The existence of oscillatory motions in the three-body problem*, Soviet Physics Doklady 5 (1960), 647–650.
