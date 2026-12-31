# Geometry and physical time

[All projects](../README.md) · [Statement and notation](README.md) · [Claims and grades](../../STATUS.md) · [Source history](../../HISTORY.md#dimension-and-boundaries)

Fix any elliptic eccentricity $0<e<1$. The [crossing construction](../sitnikov/guide.md) gives oscillatory motion. Here the question is how much choice remains once the date or the time distribution has been prescribed. Each result below has grade L. Open the corresponding statement for its precise hypothesis.

## Speed lines

At a specified upward crossing date, write $v_*$ for the critical speed. Every interval $(v_*-\varepsilon,v_*)$ with $\varepsilon>0$ contains two different large sets.

- **Oscillatory speeds.** The Hausdorff dimension is strictly greater than 3/5. [Return estimates and proof](dimension.md) · [Speed line](../../lean/ThreeBody/SitnikovSize/Local.lean#L121) · [Physical threshold](../../lean/ThreeBody/SitnikovSize/Physical.lean#L101)
- **Bounded speeds on both frontiers.** The dimension is also strictly greater than 3/5 for bounded motions on both speed-set frontiers. Their first excursion can exceed any fixed height, with a uniform height cap after the first return. [Proof](dimension.md#bounded-motion-on-a-fixed-speed-line) · [Declaration](../../lean/ThreeBody/SitnikovSize/CrossPhysical.lean#L145)

## Observing at a fixed date

For forward oscillation the dimension is greater than 8/5 in every open set meeting the closure of the oscillatory set. Requiring oscillation in both time directions gives a **global** bound greater than 6/5 in the state plane. [Transfer to the plane](dimension.md#from-codes-to-initial-conditions) · [Local forward theorem](../../lean/ThreeBody/SitnikovSize/Local.lean#L129) · [Global two-sided theorem](../../lean/ThreeBody/SitnikovSize/SectionBoth.lean#L103)

## The escape boundary

The [constraint theorem](../constraint/README.md) and the decomposition by numbers of returns lead to three separate questions.

| Question | Answer | Proof |
|---|---|---|
| What happens when return counts are grouped together? | The closures and frontiers can be described for arbitrary selections of return counts. | [Layers](boundary.md#from-return-counts-to-the-two-signs) · [Selections](../../lean/ThreeBody/SitnikovBoundary/SitnikovEscape.lean#L37) |
| What if escape direction and limiting speed are distinguished? | The four types of escape, bounded motion and oscillation have a common frontier. Every nonempty proper union has that frontier. | [Classification](boundary.md#bounded-and-escaping-motion) · [Declaration](../../lean/ThreeBody/SitnikovBoundary/FinalClasses.lean#L170) |
| What can a typical boundary point do? | Prescribed late excursions yield residual time windows and an exact cluster interval for cubed height divided by squared time. Here typicality is in the sense of Baire category. | [Time windows](boundary.md#late-flights-and-prescribed-intervals-of-physical-time) · [Cluster sets](boundary.md#exact-cluster-sets) · [Declaration](../../lean/ThreeBody/SitnikovBoundary/ParabolicEnvelope.lean#L277) |

## Physical time at the two ends

Prescribe any fraction between zero and one for time spent far above the plane at low speed. The complementary fraction is spent far below. The speed-line and local forward bounds hold separately for **every** fraction. The global two-sided bound allows independent choices for the past and future.

[Statement and proof](profiles.md) · [Kepler case](../../lean/ThreeBody/SitnikovSize/NeighbourTheorem.lean#L54) · [Other primary motions](../../lean/ThreeBody/SitnikovSize/NeighbourTheorem.lean#L48) · [First version](../../HISTORY.md#time-fractions)

## What can be prescribed beyond a limiting fraction?

| Question | Conclusion | Lean |
|---|---|---|
| Can a time-dependent target be followed at every sufficiently large time? | [Tracking](tracking.md#1-statement) with square-root error and three dimension bounds | [Kepler law](../../lean/ThreeBody/SitnikovSize/TrackingTheorem.lean#L35) |
| Can one ask for smaller error for all targets? | [Equal sharing](tracking.md#7-a-universal-obstruction-at-square-times) forces square-root errors infinitely often | [Obstruction](../../lean/ThreeBody/SitnikovSize/TrackingTheorem.lean#L43) |
| How large are these sets at the three lower-bound exponents? | [No countable cover by sets of finite Hausdorff outer measure](tracking.md#appendix-a-non-σ-finiteness-at-the-three-lower-bound-exponents) | [Covering result](../../lean/ThreeBody/SitnikovSize/FineTrackTheorem.lean#L60) |
| Can both directions be chosen in the same local family? | [Independent choices](local-families.md#1-the-compact-family) on every relative patch, including parabolic escape | [Compact family](../../lean/ThreeBody/SitnikovSize/TwinTheorem.lean#L98) |
| Can a typical motion approximate all pairs of fractions? | [A dense Gδ](local-families.md#2-a-typical-motion-on-this-family) works for countably many sequences of entire windows | [Windows](../../lean/ThreeBody/SitnikovSize/TwinCalendar.lean#L57) |

The [measure question](../sitnikov/guide.md#the-measure-question-for-modified-maps) remains open for the original equation.
