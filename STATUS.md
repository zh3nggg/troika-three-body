# Status of every claim

Lean names are in the namespace `ThreeBody`.

| Claim | Grade | Where |
|---|---|---|
| Sitnikov, all 0<e<1: oscillation in both time directions, for Newton's equations in space | L | `sitnikov_oscillatory` |
| Every sequence of years with gaps at least K(e), indexed by the integers, is realised | L | `Sitnikov.exists_two_sided` |
| At every date the parabolic launch speed is a limit of oscillatory ones; Hausdorff dimension ≥ 1 | L | `Sitnikov.oscillatory_launches` |
| Oscillatory states are non-empty, nowhere dense, in the closure of the escaping states | L | `Sitnikov.constraint_theorem` |
| Forward oscillatory speeds of dimension > 3/5 locally below the critical speed at every crossing date | L | `SitnikovSize.kepler_slice`, `SitnikovSize.Physical.critical_slice` |
| At each crossing date, dimension > 3/5 for bounded motion on both speed-set frontiers locally below critical, with any requested first height exceeded and a uniform cap from the first return | L | `SitnikovSize.Cross.kepler_bounded_slice` |
| Every fixed-date plane, forward dimension > 8/5 in each open set meeting the oscillatory closure, two-sided dimension > 6/5 globally | L | `SitnikovSize.kepler_local`, `SitnikovSize.kepler_both_plane` |
| Exact escape-layer closures and frontiers for arbitrary selections of return counts | L | `Sitnikov.EscapeStrata.kepler_layers`, `Sitnikov.EscapeStrata.kepler_selection` |
| Six forward classes, common frontier for any nonempty proper grouping, in every fixed-date plane | L | `Sitnikov.EscapeStrata.kepler_final_classes` |
| Prescribed late flights and residual physical-time windows on the boundary | L | `Sitnikov.EscapeStrata.kepler_late_codes`, `Sitnikov.EscapeStrata.kepler_statistics` |
| Residual cluster interval [−9/2, 9/2] for cubed height over squared time and two families of irregular time averages | L | `Sitnikov.EscapeStrata.kepler_envelope` |
| Prescribed physical-time fractions in the two distant slow regions, with uniform dimension bounds for each launch date, local forward states and independent past and future profiles in the state plane | L | [Time profiles](projects/sitnikov-geometry/profiles.md) · `SitnikovSize.Neighbour.kepler_profiles`, `SitnikovSize.Neighbour.tilted_profiles` |
| Even periodic primaries, c ≤ 7, tilted over half a period: prescribed crossings, all sixteen combinations of final motions | L | `Sitnikov.System.Symmetric.main` |
| The same for the Sitnikov problem and for regular N-gons, 2 ≤ N ≤ 2900, all 0<e<1 | L | `Sitnikov.sitnikov_rich`, `Sitnikov.polygon` |
| Soft shadowing in any dimension, tangential crossings allowed | L | `SoftScattering.exists_oscillating` |
| The same near parabolic infinity, with codimension at most one | L | `ParabolicInfinity.exists_oscillating`, `ParabolicInfinity.le_dimH` |
| Abstract constraint theorem for measure-preserving scattering maps | L | `ScatteringMap.oscillatory_boundary_of_phase` |
| Planar three-body problem, all positive masses: all sixteen combinations of final motions | C | [note](projects/equal-masses/README.md) |
| Transparent scattering forces constant primaries, near constants; discreteness in families | P | [note](projects/rigidity/README.md) |
| Sitnikov return map followed by a delay at depth < e₀: null oscillatory set for almost every delay | L | `Sitnikov.exists_null_delay`, `Sitnikov.System.Gates.ae_null_delay` |
| The same map changed by a C⁰-small area-preserving map near infinity: oscillatory set of positive area | P | [note](projects/null-set/README.md) |

Not claimed: anything about the Lebesgue measure of oscillatory motions of the differential equation, which remains open.
