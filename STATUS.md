# Status of every claim

[Research projects](projects/README.md) · [Dated source versions](HISTORY.md) · [Corrections](CORRECTIONS.md)

Lean names are in the namespace `ThreeBody`.

| Claim | Grade | Where |
|---|---|---|
| Sitnikov, all 0<e<1: oscillation in both time directions, for Newton's equations in space | L | [`sitnikov_oscillatory`](lean/ThreeBody/NewtonThreeBody.lean#L209) |
| Every sequence of years with gaps at least K(e), indexed by the integers, is realised | L | [`Sitnikov.exists_two_sided`](lean/ThreeBody/SitnikovTwoSided.lean#L310) |
| At every date the parabolic launch speed is a limit of oscillatory ones; Hausdorff dimension ≥ 1 | L | [`Sitnikov.oscillatory_launches`](lean/ThreeBody/SitnikovDimension.lean#L200) |
| Oscillatory states are non-empty, nowhere dense, in the closure of the escaping states | L | [`Sitnikov.constraint_theorem`](lean/ThreeBody/SitnikovConstraintPlane.lean#L233) |
| Forward oscillatory speeds of dimension > 3/5 locally below the critical speed at every crossing date | L | [`SitnikovSize.kepler_slice`](lean/ThreeBody/SitnikovSize/Local.lean#L121), [`SitnikovSize.Physical.critical_slice`](lean/ThreeBody/SitnikovSize/Physical.lean#L101) |
| At each crossing date, dimension > 3/5 for bounded motion on both speed-set frontiers locally below critical, with any requested first height exceeded and a uniform cap from the first return | L | [`SitnikovSize.Cross.kepler_bounded_slice`](lean/ThreeBody/SitnikovSize/CrossPhysical.lean#L145) |
| Every fixed-date plane, forward dimension > 8/5 in each open set meeting the oscillatory closure, two-sided dimension > 6/5 globally | L | [`SitnikovSize.kepler_local`](lean/ThreeBody/SitnikovSize/Local.lean#L129), [`SitnikovSize.kepler_both_plane`](lean/ThreeBody/SitnikovSize/SectionBoth.lean#L103) |
| Exact escape-layer closures and frontiers for arbitrary selections of return counts | L | [`Sitnikov.EscapeStrata.kepler_layers`](lean/ThreeBody/SitnikovBoundary/SitnikovEscape.lean#L26), [`Sitnikov.EscapeStrata.kepler_selection`](lean/ThreeBody/SitnikovBoundary/SitnikovEscape.lean#L37) |
| Six forward classes, common frontier for any nonempty proper grouping, in every fixed-date plane | L | [`Sitnikov.EscapeStrata.kepler_final_classes`](lean/ThreeBody/SitnikovBoundary/FinalClasses.lean#L170) |
| Prescribed late flights and residual physical-time windows on the boundary | L | [`Sitnikov.EscapeStrata.kepler_late_codes`](lean/ThreeBody/SitnikovBoundary/SitnikovEscape.lean#L66), [`Sitnikov.EscapeStrata.kepler_statistics`](lean/ThreeBody/SitnikovBoundary/SitnikovEscape.lean#L109) |
| Residual cluster interval [−9/2, 9/2] for cubed height over squared time and two families of irregular time averages | L | [`Sitnikov.EscapeStrata.kepler_envelope`](lean/ThreeBody/SitnikovBoundary/ParabolicEnvelope.lean#L277) |
| Prescribed physical-time fractions in the two distant slow regions, with uniform dimension bounds for each launch date, local forward states and independent past and future profiles in the state plane | L | [Time profiles](projects/sitnikov-geometry/profiles.md) · [`SitnikovSize.Neighbour.kepler_profiles`](lean/ThreeBody/SitnikovSize/NeighbourTheorem.lean#L54), [`SitnikovSize.Neighbour.tilted_profiles`](lean/ThreeBody/SitnikovSize/NeighbourTheorem.lean#L48) |
| Arbitrary nondecreasing cumulative occupation targets with unit Lipschitz bound and zero initial value, tracked to square-root accuracy with dimension bounds of 3/5, 8/5 and 6/5 | L | [Tracking](projects/sitnikov-geometry/tracking.md) · [`SitnikovSize.Tracking.kepler_tracking`](lean/ThreeBody/SitnikovSize/TrackingTheorem.lean#L35) |
| For equal sharing, a uniform square-root obstruction at arbitrarily late square times for every initial state | L | [Balanced target](projects/sitnikov-geometry/tracking.md) · [`SitnikovSize.Tracking.sharp_half`](lean/ThreeBody/SitnikovSize/TrackingTheorem.lean#L43) |
| The three tracking sets have non-σ-finite Hausdorff measure at the respective lower-bound exponents | L | [Covering theorem](projects/sitnikov-geometry/tracking.md) · [`SitnikovSize.FineTrack.kepler_measures`](lean/ThreeBody/SitnikovSize/FineTrackTheorem.lean#L60) |
| On one compact family, every nonempty relative patch supports independent fractions in both directions and mixtures with parabolic escape, with local dimension bounds | L | [Local families](projects/sitnikov-geometry/local-families.md) · [`SitnikovSize.Twin.kepler_twin`](lean/ThreeBody/SitnikovSize/TwinTheorem.lean#L98) |
| For countably many prescribed sequences of observation windows tending to infinity, a common dense Gδ on the launch family exhibits each pair of fractions along subsequences of whole windows | L | [Observation windows](projects/sitnikov-geometry/local-families.md) · [`SitnikovSize.Twin.kepler_history`](lean/ThreeBody/SitnikovSize/TwinCalendar.lean#L57) |
| Even periodic primaries, c ≤ 7, tilted over half a period: prescribed crossings, all sixteen combinations of final motions | L | [`Sitnikov.System.Symmetric.main`](lean/ThreeBody/ShiftTheorem.lean#L37) |
| The same for the Sitnikov problem and for regular N-gons, 2 ≤ N ≤ 2900, all 0<e<1 | L | [`Sitnikov.sitnikov_rich`](lean/ThreeBody/ShiftTheorem.lean#L229), [`Sitnikov.polygon`](lean/ThreeBody/ShiftTheorem.lean#L205) |
| Soft shadowing in any dimension, tangential crossings allowed | L | [`SoftScattering.exists_oscillating`](lean/ThreeBody/SoftShadowing.lean#L200) |
| The same near parabolic infinity, with codimension at most one | L | [`ParabolicInfinity.exists_oscillating`](lean/ThreeBody/ParabolicInfinity.lean#L197), [`ParabolicInfinity.le_dimH`](lean/ThreeBody/ParabolicInfinity.lean#L257) |
| Abstract constraint theorem for measure-preserving scattering maps | L | [`ScatteringMap.oscillatory_boundary_of_phase`](lean/ThreeBody/AsymptoticPhase.lean#L126) |
| Planar three-body problem, all positive masses: all sixteen combinations of final motions | C | [note](projects/equal-masses/README.md) |
| Planar three-body problem, all positive masses, large angular momentum: near the prograde circle there is a shape of the inner orbit from which every parabolic visitor escapes, whatever the phase. Conditional on our reformulation of published estimates, including one extension | C\* | [note](projects/parabolic-encounters/README.md) |
| Same setting: near the retrograde circle there is a shape from which every parabolic visitor is captured, whatever the phase. Conditional on our adaptation of published estimates to retrograde motion, which is not in the literature | C\* | [note](projects/parabolic-encounters/retrograde.md) |
| A four-dimensional symplectic model (not the three-body problem) with parabolic infinity and a capture portal in which an oscillatory state is not a limit of escaping states | P | [note](projects/constraint/model-with-portal.md) |
| Same setting as the escape and capture results: for some shape the phases do not split into one arc of escape and one of capture (immediate for an equal pair) | P | [note](projects/parabolic-encounters/topology.md) |
| Formula for the mean of a small splitting, and an index count, for abstract circle-fibred hypersurfaces; not applied to all shapes of the three-body problem | P | [note](projects/parabolic-encounters/mean.md) |
| Transparent scattering forces constant primaries, near constants; discreteness in families | P | [note](projects/rigidity/README.md) |
| Sitnikov return map followed by a delay at depth < e₀: null oscillatory set for almost every delay | L | [`Sitnikov.exists_null_delay`](lean/ThreeBody/NullSetSitnikov.lean#L537), [`Sitnikov.System.Gates.ae_null_delay`](lean/ThreeBody/NullSetSitnikov.lean#L503) |
| The same map changed by a C⁰-small area-preserving map near infinity: oscillatory set of positive area | P | [note](projects/null-set/README.md) |

Not claimed: anything about the Lebesgue measure of oscillatory motions of the differential equation, which remains open.
