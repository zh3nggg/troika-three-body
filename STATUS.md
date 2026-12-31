# Status of every claim

Lean names are in the namespace `ThreeBody`.

| Claim | Grade | Where |
|---|---|---|
| Sitnikov, all 0<e<1: oscillation in both time directions, for Newton's equations in space | L | `sitnikov_oscillatory` |
| Every sequence of years with gaps at least K(e), indexed by the integers, is realised | L | `Sitnikov.exists_two_sided` |
| At every date the parabolic launch speed is a limit of oscillatory ones; Hausdorff dimension ≥ 1 | L | `Sitnikov.oscillatory_launches` |
| Oscillatory states are non-empty, nowhere dense, in the closure of the escaping states | L | `Sitnikov.constraint_theorem` |
| Soft shadowing in any dimension, tangential crossings allowed | L | `SoftScattering.exists_oscillating` |
| The same near parabolic infinity, with codimension at most one | L | `ParabolicInfinity.exists_oscillating`, `ParabolicInfinity.le_dimH` |
| Abstract constraint theorem for measure-preserving scattering maps | L | `ScatteringMap.oscillatory_boundary_of_phase` |
| Planar three-body problem, all positive masses: all sixteen combinations of final motions | C | [note](projects/equal-masses/README.md) |

Not claimed: anything about the Lebesgue measure of oscillatory motions, which remains open.
