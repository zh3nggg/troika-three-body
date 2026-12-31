# A massless body on the axis of general primaries

**Grade L.** The equation is $\ddot z=-z/(z^2+c(t))^{3/2}$ with $c$ positive, Lipschitz, even and
$2\pi$-periodic: the squared distance of the primaries from the axis.

**Theorem** (`System.Symmetric.main`). Assume $c\le7$ and $c(s)\le c(\pi-s)$ for $0\le s\le\pi/2$, with
strict inequality somewhere; for example, $c$ nondecreasing on $[0,\pi]$ and not constant. Then
1. all sequences of crossing years with sufficiently large gaps, indexed by $\mathbb Z$, are realised;
2. all sixteen combinations of past and future final motions occur (hyperbolic, parabolic, bounded,
   oscillatory);
3. the oscillatory states are non-empty, nowhere dense and in the closure of the escaping states, and
   the oscillatory launches have Hausdorff dimension at least 1.

There is no small parameter and no exceptional value. If $c$ is constant the problem is integrable and
none of the oscillatory motions exist.

**Cases, for every eccentricity $0<e<1$.**
- The classical Sitnikov problem (`sitnikov_rich`).
- $N$ equal primaries on homographic ellipses at the vertices of a regular polygon, for
  $2\le N\le2900$ (`polygon`). The reduction from Newton's equations to the axis equation is formalised
  for $N=2$ only.
- Homographic primaries with $a(1+e)\le\sqrt7$, $a$ the semi-major axis (`homographic`).

## Idea of the proof

Let $V(t)$ be the parabolic launch speed at date $t$. By the [Sitnikov note](../sitnikov/README.md),
everything follows once $V(\varphi)\ne V(-\varphi)$ for some $\varphi$. Suppose $V$ is even, and let
$B(t)$ be the renormalised action of the parabolic half-orbit launched at $t$. Then
$B'(t)=\frac12V(t)^2-c(t)^{-1/2}$ is even, so $B(\pi)=B(0)$. But the half-orbit launched at $0$, moved
rigidly to date $\pi$, sees the primaries farther away when it is low, and its action drops below
$B(0)$. Since parabolic half-orbits minimise the action, $B(\pi)<B(0)$, a contradiction. In the formal
proof a partition of $[0,\pi]$ replaces the derivative, and convexity of $(z^2+c)^{-1/2}$ in $z^2$ gives
minimality.

## The bound $c\le7$

It comes from the method: the comparison of a path with its shift needs the body to rise far enough
within half a period. The comparison itself fails for large $c$: numerically, for
$c=45(1-0.3\cos t)$ the shift raises the action. We do not know whether the theorem holds without the
bound. In a search over 515 random monotone $c$ with maximum between 10 and 70 we found no
counterexample to $V(t)<V(-t)$ on $(0,\pi)$.

## Related work

Periodic motions in generalised Sitnikov problems have a large literature, for example
[arXiv:2409.03934](https://arxiv.org/abs/2409.03934). We are not aware of an earlier result on
oscillatory motions for this class without a small parameter. The search was short; please open an
issue if you know one.

Files: `ShiftCalibration`, `ShiftKernel`, `ShiftStep`, `ShiftGates`, `ShiftMotions`, `ShiftTheorem`.
