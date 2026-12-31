# Oscillation at every eccentricity

[All projects](../README.md) · [Claims and grades](../../STATUS.md) · [Source history](../../HISTORY.md#first-sitnikov-results)

Two primaries of mass 1/2 follow Kepler ellipses with eccentricity $0<e<1$. A massless particle moves on the perpendicular axis through their centre of mass. It can reach arbitrarily large heights and still cross the plane infinitely often in **both** time directions.

## Prescribing an orbit

| Result | Scope | Evidence |
|---|---|---|
| Crossing years | Every two-sided sequence of integer years with sufficiently large gaps can be realised. The gap bound depends on the system. | [Shooting argument](README.md#proof) · [L](../../lean/ThreeBody/SitnikovTwoSided.lean#L310) |
| The spatial orbit | The axial construction yields a solution of the spatial Newton equations with oscillation in both directions. | [Statement](README.md) · [L](../../lean/ThreeBody/NewtonThreeBody.lean#L209) |
| Launch speeds | At every date, oscillatory speeds approach the parabolic speed from below. The joint date–speed set has Hausdorff dimension at least one. | [Statement](README.md) · [L](../../lean/ThreeBody/SitnikovDimension.lean#L200) |

The last dimension estimate allows the date to vary. For a single fixed date, see [speed lines](../sitnikov-geometry/guide.md#speed-lines).

## Where escape can occur

The [constraint theorem](../constraint/README.md) puts oscillatory states in the closure of the escaping states at each date. The oscillatory set is nonempty and nowhere dense. Its [Lean proof](../../lean/ThreeBody/SitnikovConstraintPlane.lean#L233) uses the gates and area preservation. A separate [abstract result](../../lean/ThreeBody/AsymptoticPhase.lean#L126) treats scattering maps under a phase assumption. Both have grade L.

A topological restriction alone leaves the measure question open. The [common frontier](../sitnikov-geometry/guide.md#the-escape-boundary) sharpens the topological description.

## The measure question for modified maps

These results change the return map after long flights. Neither determines the Lebesgue measure for the original differential equation.

- **Remote delay · L.** A delay confined to arbitrarily long flights gives a null oscillatory set while preserving oscillatory launches at every date. The result also holds for almost every sequence in the specified random model. [Theorem A](../null-set/README.md#3-the-theorem) · [Proof](../../lean/ThreeBody/NullSetSitnikov.lean#L537)
- **Generic delays · P.** A separate [Baire category argument](../null-set/README.md#5-a-baire-version-p) gives a null oscillatory set for a residual set of delay functions.
- **Positive area · P.** [A different area-preserving change](../null-set/README.md#6-the-counterpart-positive-measure-p) gives positive area. The small-displacement estimate does not control derivatives.

[Priority and references](README.md#what-was-known) · [Historical correction](../../CORRECTIONS.md) · [Modified-map snapshot](../../HISTORY.md#modified-return-maps)
