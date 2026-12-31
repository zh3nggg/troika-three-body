# Oscillatory motions of the Sitnikov problem for every eccentricity

**Grade L.** The equation is $\ddot z=-z/(z^2+c(t))^{3/2}$, where $c(t)$ is the squared distance
of each primary from the centre of mass, an even function of period $2\pi$.

**Theorem.** Let $0<e<1$.
1. There is $K$ such that for every sequence $(k_n)_{n\in\mathbb Z}$ of integers with
   $k_{n+1}\ge k_n+K$ some motion crosses the plane of the primaries exactly at dates $t_n$ with
   $|t_n-2\pi k_n|\le\pi/2$.
2. Some motion is unbounded and returns to the centre for ever, both as $t\to+\infty$ and as
   $t\to-\infty$.
3. At every date the parabolic launch speed is a limit from below of oscillatory launch speeds.
   The oscillatory launches have Hausdorff dimension at least 1 in the plane of (date, speed).

## Proof

**Launches at a fixed date.** Slower launches come back earlier (a Wronskian argument), fast ones
do not come back, and the critical launch, of speed $V(t)$, is parabolic. A comparison of energies
gives $V(\pi/2)<V(-\pi/2)$ for every $e$ (`launch_speed_lt`). Fix $w^*$ strictly between the two,
and let $T^*$ be the duration of the flight launched at $-\pi/2$ with speed $w^*$.

**Two gates.** Since $c$ is even, a flight run backwards is a flight.
- *Landing at phase $\pi/2$ after a flight longer than $T^*$: the next launch escapes.* Backwards,
  this is a flight from $-\pi/2$ with the landing speed $u$ and duration above $T^*$, so
  $u>w^*>V(\pi/2)$.
- *Landing at phase $-\pi/2$: the next launch comes back within $T^*$.* Backwards, this is a
  flight from $\pi/2$ that comes back, so $u<w^*<V(-\pi/2)$.

**Shooting.** Take an arc of launches that come back, except the last one. Towards its end the
flights get arbitrarily long, so the landings pass both gates in every late year. Between them
lies a first landing that does not come back. This gives a shorter arc whose image is again such
an arc, in any prescribed late year. Nested intervals give an orbit that follows any prescribed
one-sided sequence, and compactness gives the two-sided statement.

No transversality, no area preservation and no small parameter are used.

## What was known

- Alekseev (1969, *Quasirandom dynamical systems III*, Theorem 9): existence for small $e$.
- Dankowicz and Holmes (1995, J. Differential Equations 116, Theorem 2): for all but possibly
  finitely many values of the eccentricity parameter in any bounded region, the invariant manifolds
  of infinity intersect transversely, which gives a horseshoe. The proof uses Melnikov's method for
  small $e$ and then analyticity. Moser (1973) is reported to have used a similar argument.

What the theorem above adds is that **no value of $e$ has to be excluded**, that transversality is
not needed, and that the proof is formally verified. At eccentricities where the intersection is
transverse, the horseshoe gives more than we prove, namely hyperbolicity.

Hu and Wu ([arXiv:2612.23487](https://arxiv.org/abs/2612.23487), December 2026) treat every
eccentricity in a different problem, the *planar* elliptic restricted one. If you know of an earlier
proof without exceptional eccentricities, please open an issue.

## Files

`SecondOrder`, `FirstReturn`, `Nested`, `SitnikovFlow`, `SitnikovCompare`, `Sitnikov`,
`SitnikovReturn`, `SitnikovGates`, `SitnikovOscillation`, `SitnikovTwoSided`,
`SitnikovDimension`, `NewtonThreeBody` in [`lean/ThreeBody`](../../lean/ThreeBody).
