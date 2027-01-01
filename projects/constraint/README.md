# Oscillatory motions are limits of escaping motions

**Theorem (Grade L, `Sitnikov.constraint_theorem`).** For every eccentricity $0<e<1$ and every
date, the states (height, speed) whose future motion is oscillatory form a non-empty, nowhere
dense subset of the plane, contained in the closure of the states whose motion escapes.

**Idea.** Suppose a small connected piece of states never escapes but makes arbitrarily long
flights. The two gates of the [Sitnikov note](../sitnikov/README.md) forbid certain landing phases
after long flights, so the whole piece must depart within a single year. At some date it is
therefore entirely in a long flight. States in long flights have area tending to zero, while the
area of the piece is preserved by the flow: a contradiction. Area preservation is proved in Lean by
writing the flow as a limit of shears, since mathlib has no Liouville theorem for flows.

**General form (Grade L, abstract).** `ScatteringMap.oscillatory_boundary_of_phase` proves the same
for measure-preserving scattering maps with an asymptotic phase, provided scattering is not rigid.

**Limits of the method (Grade P).** In four dimensions a symplectic model with parabolic infinity and a
[capture portal](model-with-portal.md) violates the conclusion. It is a model, not the three-body problem,
and it rests on an exact coincidence. Whether the planar three-body problem has this property is open.

**What was known.** Alekseev proved limit properties of this kind for the points of his horseshoes.
The accumulation lemma of Mather (1981) is a close relative of the method.

The theorem says nothing about the Lebesgue measure of the set, which is the open question of
Kolmogorov and Alekseev.
