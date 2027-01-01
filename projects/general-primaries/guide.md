# Final motions and scattering

[All projects](../README.md) · [Claims and grades](../../STATUS.md) · [Source history](../../HISTORY.md#general-primaries)

A trajectory can be bounded, oscillatory or escaping with zero or nonzero limiting speed. Which of the sixteen past–future pairs occur? The answer depends on the system. The axial and planar results below have different hypotheses and evidence.

## Axial systems

For the positive, even, Lipschitz periodic law $c$ of the [general theorem](README.md), assume $c\leq 7$ and the stated tilt over a half-period. All sixteen pairs occur, and sufficiently separated crossing years can be prescribed in both time directions. [Proof idea](README.md#idea-of-the-proof) · [Main theorem · L](../../lean/ThreeBody/ShiftTheorem.lean#L37)

- **Sitnikov system · L.** The hypotheses hold for every $0<e<1$. [All pairs](../../lean/ThreeBody/ShiftTheorem.lean#L229) · [Spatial oscillation](../sitnikov/guide.md)
- **Regular polygons · L.** The axial result applies to 2 through 2,900 equal primaries for every elliptic eccentricity. The full reduction from Newton's equations is formalised for two primaries only. [Geometric bound](README.md) · [Declaration](../../lean/ThreeBody/ShiftTheorem.lean#L205)

## How scattering can fail

If every incoming parabolic trajectory leaves parabolically, the law is called transparent. The [rigidity problem](../rigidity/README.md) asks whether this can happen for a nonconstant periodic law.

- **Near constants · P.** With fixed mean and a bound on the $C^3$ norm, sufficiently close transparent laws are constant. [Local theorem](../rigidity/README.md#4-local-rigidity)
- **In families · P.** The [analytic-family theorem](../rigidity/README.md#5-discreteness-without-closeness-to-a-constant) gives a discreteness alternative and applies it to selected families. Global rigidity remains open. [First version](../../HISTORY.md#transparency)

## Abstract tools near infinity

[Soft shadowing · L](../../lean/ThreeBody/SoftShadowing.lean#L200) gives oscillating points under crossing hypotheses that allow tangencies. In an abstract model of parabolic infinity there is an [existence theorem · L](../../lean/ThreeBody/ParabolicInfinity.lean#L197) and, under additional hypotheses on the shape variables, a [dimension estimate · L](../../lean/ThreeBody/ParabolicInfinity.lean#L257) of codimension at most one on the section.

## Three positive masses in the plane

**Conditional · C.** For arbitrary positive masses, including three equal masses, the [planar argument](../equal-masses/README.md) obtains all sixteen pairs at fixed negative energy and sufficiently large total angular momentum. It uses [five inputs from the literature](../equal-masses/README.md#3-hypotheses). The abstract Lean results above do not check those inputs or the planar conclusion.

**Which visitors are captured?** A third body arrives parabolically and passes a binary once. Its fate depends on the shape of the binary's orbit and on the phase.

- **Conditional on a reformulation · C\*.** For all positive masses and large angular momentum, some shape near the prograde circle makes [every visitor escape](../parabolic-encounters/README.md), whatever the phase. The estimates used come from the statements and proofs of one paper and are listed there.
- **Conditional on an adaptation · C\*.** Some shape near the retrograde circle makes [every visitor captured](../parabolic-encounters/retrograde.md). The estimates are adapted by us from the prograde case and are not in the literature.
- **Topology · P.** The phases cannot split into one arc of escape and one of capture [for every shape](../parabolic-encounters/topology.md). For two equal primaries this is immediate.
- **Mean and index · P.** An abstract [formula for the mean exchange](../parabolic-encounters/mean.md). Its application to all shapes remains open.
- **A model · P.** With a capture portal, oscillatory states [need not be limits of escaping ones](../constraint/model-with-portal.md). This is shown for a symplectic model, not for three bodies.

[Scope](../equal-masses/README.md#9-what-is-not-proved) · [First version](../../HISTORY.md#planar-three-body-problem)
