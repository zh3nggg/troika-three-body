# TROIKA

**T**hree-body **R**esearch on **O**scillation, **I**ntegrability, **K**AM and **A**llied problems

AI-assisted work on the classical three-body problem and its relatives. Nothing here has been
peer reviewed. Every statement carries a grade, and [STATUS.md](STATUS.md) lists them all.

| Grade | Meaning |
|---|---|
| **L** | verified by the Lean 4 kernel with mathlib: no `sorry`, only the three standard axioms |
| **P** | complete written proof, read by an AI referee, not peer reviewed, not machine checked |
| **C** | complete written proof, conditional on explicitly listed results from the literature; not refereed |
| **C\*** | complete written proof, conditional on our own reformulation or adaptation of published estimates, which as such is not in the literature. Weaker than C |

## Explore the research

<a href="https://zh3nggg.github.io/troika-three-body/#research/dimension"><img src="docs/research.svg" width="49%" alt="Open the 3D research map of results, methods and questions"></a>
<a href="https://zh3nggg.github.io/troika-three-body/#lean/ThreeBody.SitnikovSize.Local"><img src="docs/lean.svg" width="49%" alt="Explore direct imports and transitive dependencies in Lean"></a>

[Results at a glance](#results-at-a-glance) · **[Research map](https://zh3nggg.github.io/troika-three-body/#research/dimension)** · **[Lean dependencies](https://zh3nggg.github.io/troika-three-body/#lean/ThreeBody.SitnikovSize.Local)** · [Text index](https://zh3nggg.github.io/troika-three-body/#index) · [Offline HTML](https://github.com/zh3nggg/troika-three-body/raw/refs/heads/main/docs/index.html)

Select a node to follow the evidence. Colour shows status. Shape identifies recorded AI assistance.
Proof grades appear separately. Unnamed points show connections only and make no claim to a result or priority.

<a name="results"></a>

## Research projects

| Project | Central question |
|---|---|
| **[Oscillation at every eccentricity](projects/sitnikov/guide.md)** | Can one prescribe the crossing years of a spatial Sitnikov orbit in both directions of time? |
| **[Geometry and physical time](projects/sitnikov-geometry/guide.md)** | How large are the sets of initial states with a prescribed long-term behaviour? |
| **[Final motions and scattering](projects/general-primaries/guide.md)** | Which pairs of past and future motions occur as the model or the masses change? |
| **[Stability of a close pair](projects/pair-stability/README.md)** | How long does a close pair keep its energy when a third body of any mass moves far away? |
| **[What a star's velocity determines](projects/star-velocity/README.md)** | Can two different sums of Keplerian signals give a star exactly the same velocity? |
| **[One body of three gives away the other two](projects/one-of-three/README.md)** | What does the motion of one visible body tell about its dark companions? |
| **[One velocity curve shows a tilted system of light planets](projects/sightline/README.md)** | How much does the line-of-sight velocity of a star tell about its planets, if their mutual perturbations are seen? |

Each project leads to individual results, hypotheses and proofs. See the [project directory](projects/README.md), [claims and grades](STATUS.md), [publication record](HISTORY.md) and [corrections](CORRECTIONS.md).

The measure of the oscillatory set for the original differential equation remains open. The [planar result for three positive masses](projects/equal-masses/README.md) is conditional.

## Results at a glance

The elliptic Sitnikov results hold for every eccentricity 0 < e < 1 with two equal primaries and a massless third body. The table on three arbitrary masses concerns Newton’s equations in space. The last table separates the planar problem with three positive masses from the restricted and abstract models.

### The Sitnikov problem

| Topic | Result | Grade and source |
|---|---|---|
| Oscillatory motion | Newton’s equations admit a trajectory oscillatory in both time directions. Any two-sided sequence of crossing years with sufficiently large gaps can be realised. | **L** · [Newton](lean/ThreeBody/NewtonThreeBody.lean#L209) · [Crossings](lean/ThreeBody/SitnikovTwoSided.lean#L310) |
| Parabolic launch speed | At every crossing date the critical speed is approached by oscillatory speeds. The oscillatory set is nowhere dense and lies in the closure of escaping states. | **L** · [Launches](lean/ThreeBody/SitnikovDimension.lean#L200) · [Closure](lean/ThreeBody/SitnikovConstraintPlane.lean#L233) |
| Hausdorff dimension | Forward oscillatory speeds have local dimension greater than 3/5 below critical. In the state plane the corresponding local bound exceeds 8/5, and the global two-sided bound exceeds 6/5. | **L** · [Speeds](lean/ThreeBody/SitnikovSize/Local.lean#L121) · [Plane](lean/ThreeBody/SitnikovSize/Local.lean#L129) |
| Bounded motion | At every crossing date, bounded launches on both speed frontiers have dimension greater than 3/5 locally below critical, even with an arbitrarily high first excursion. | **L** · [Frontiers](lean/ThreeBody/SitnikovSize/CrossPhysical.lean#L145) |
| Escape boundary | Return counts determine the closures and frontiers of escape layers. Every nontrivial grouping of the six forward classes has the same frontier. | **L** · [Layers](lean/ThreeBody/SitnikovBoundary/SitnikovEscape.lean#L26) · [Classes](lean/ThreeBody/SitnikovBoundary/FinalClasses.lean#L170) |
| Late flights | Late flights can be prescribed on the boundary. On a residual set the cluster set of cubed height divided by squared time is [−9/2, 9/2]. | **L** · [Flights](lean/ThreeBody/SitnikovBoundary/SitnikovEscape.lean#L66) · [Envelope](lean/ThreeBody/SitnikovBoundary/ParabolicEnvelope.lean#L277) |
| Mean square speed | The average over launch dates of the squared critical speed from the plane is exactly 4 when G, total mass and semi-major axis are one. | **L** · [Mean square](lean/ThreeBody/SitnikovMeanSquare.lean#L297) |
| Delayed returns | For almost every small delay in the modified return map the oscillatory set has measure zero. | **L** · [Delay](lean/ThreeBody/NullSetSitnikov.lean#L537) |
| Perturbed returns | A uniformly small area-preserving change near infinity can give the modified map an oscillatory set of positive area. The measure question for the original flow remains open. | **P** · [Construction](projects/null-set/README.md) |

### Occupation times and observation windows

| Topic | Result | Grade and source |
|---|---|---|
| Time fractions | On a common compact launch family, one can prescribe past and future fractions independently. At each end of time the two distant, slow sectors receive complementary fractions. | **L** · [Profiles](lean/ThreeBody/SitnikovSize/NeighbourTheorem.lean#L54) · [Family](lean/ThreeBody/SitnikovSize/TwinTheorem.lean#L98) |
| Repeated observations | For countably many sequences of windows tending to infinity, a common dense Gδ realises every pair of fractions along subsequences of whole windows. | **L** · [Windows](lean/ThreeBody/SitnikovSize/TwinCalendar.lean#L57) |
| Cumulative time | Every nondecreasing 1-Lipschitz target starting at zero can be tracked within order √T. Equal sharing forces errors of this order at arbitrarily late square times. | **L** · [Tracking](lean/ThreeBody/SitnikovSize/TrackingTheorem.lean#L35) · [Sharpness](lean/ThreeBody/SitnikovSize/TrackingTheorem.lean#L43) |
| Hausdorff measure | The tracking sets have non-σ-finite Hausdorff measure at the respective lower-bound exponents 3/5, 8/5 and 6/5. | **L** · [Covering](lean/ThreeBody/SitnikovSize/FineTrackTheorem.lean#L60) |
| Accuracy and dimension | Allowing error of order √(T log T) raises the launch dimension bound above 3/5. For a single preferred end, order log T suffices. | **L** · [Rates](lean/ThreeBody/SitnikovSize/EdgeTrackTheorem.lean#L104) |
| Product bound | For interior targets and cylinder exponent above one, peak error times missing time is eventually at least a constant times T log T almost surely. The obstruction can fail at exponent one. | **L** · [Bound](lean/ThreeBody/SitnikovSize/TrackProductTheorem.lean#L68) · [Examples](lean/ThreeBody/SitnikovSize/TrackThresholdTheorem.lean#L66) |
| Conflicting requests | A sharp asymptotic error is attained for arbitrary past and future requests. For observations at powers of two the worst-case error is 1/3. | **L** · [Optimum](lean/ThreeBody/SitnikovSize/HistoryData.lean#L115) · [Separated windows](lean/ThreeBody/SitnikovSize/HistoryOptimal.lean#L62) |
| Joint limit sets | Every nonempty compact connected subset of the unit square occurs as the exact joint limit set of the past and future fractions. | **L** · [Limit sets](lean/ThreeBody/SitnikovSize/ContinuumTheorem.lean#L45) |

### Crossing counts and moving observations

| Topic | Result | Grade and source |
|---|---|---|
| Sparse crossings | For forward oscillatory states, zero lower crossing frequency on the log log T scale gives local Hausdorff dimension one with non-σ-finite length. A preferred end changes the small-frequency excess from order exp(−1/λ) to exp(−2/λ). | **L** · [Frequency spectra](lean/ThreeBody/SitnikovSize/RareFlightTheorem.lean#L54) |
| Counting crossings | For forward oscillatory motions and increasing bi-Lipschitz F, the least limsup error against F(log log T) is 1/2, rising to 1 with positive lower occupation of one far, slow sector. | **L** · [Discrepancy](lean/ThreeBody/SitnikovSize/CountTrackTheorem.lean#L88) |
| Forced residence | Accurate counts force residence in alternating sectors. For slope λ and optimal error 1/2, the sharp window condition is ε + λs < 1/2. | **L** · [Intervals](lean/ThreeBody/SitnikovSize/CountTrackLock.lean#L52) · [Threshold](lean/ThreeBody/SitnikovSize/CountTrackFrontier.lean#L76) |
| Moving intervals | On proper families of intervals, every nondecreasing 1-Lipschitz target can be tracked in increments. For equal sharing with a nondecreasing minimum length, any divergent threshold suffices. | **L** · [Increments](lean/ThreeBody/SitnikovSize/SegmentAbundant.lean#L64) · [Balance](lean/ThreeBody/SitnikovSize/SegmentBand.lean#L106) |
| Overlapping intervals | Finite directed cycles give the optimal error for conflicting requests. No fixed bound on the number of requests to test suffices. | **L** · [Cycles](lean/ThreeBody/SitnikovSize/SegmentCriterion.lean#L79) · [Examples](lean/ThreeBody/SitnikovSize/SegmentFinite.lean#L42) |
| Weighted observations | Testing binary time signals at adjacent shifts detects vanishing translation variation. Under this condition, finite signed combinations of the rows give the optimal error. | **L** · [Shifts](lean/ThreeBody/SitnikovSize/KernelCriterion.lean#L41) · [Error](lean/ThreeBody/SitnikovSize/KernelTheorem.lean#L70) |
| Independent prescriptions | For probability rows with vanishing translation variation, arbitrary complementary fractions are attainable exactly when disjoint sets capture asymptotically all of each row’s mass. | **L** · [Criterion](lean/ThreeBody/SitnikovSize/KernelInterpolation.lean#L101) |

### Three arbitrary positive masses in space

| Topic | Result | Grade and source |
|---|---|---|
| Stability of the close pair | At fixed total energy −η < 0 and large angular momentum J, a closest pair with energy between −η − b/J² and −η/2 keeps it up to C/J⁴ for a time exp(aJ³). The eccentricity of the pair and the inclination are arbitrary. Collisions are excluded. | **L** · [Theorem](lean/ThreeBody/CubicStability.lean#L221) · [Note and earlier work](projects/pair-stability/README.md) |
| No exchange | If J² times the absolute value of the energy exceeds an explicit bound, the closest pair is the same at all times. The result is classical in substance. | **L** · [Theorem](lean/ThreeBody/HillSpace.lean#L139) |

### Other primaries, inverse problems and scattering

| Topic | Result | Grade and source |
|---|---|---|
| Final motions on the axis | All sixteen pairs of past and future motions occur for positive even Lipschitz periodic laws with c ≤ 7 and the stated tilt, including Sitnikov and regular polygons with 2 to 2,900 primaries. | **L** · [Axial law](lean/ThreeBody/ShiftTheorem.lean#L37) · [Examples](lean/ThreeBody/ShiftTheorem.lean#L205) |
| Soft shadowing | The crossing criterion permits tangencies. At parabolic infinity, additional shape hypotheses bound the codimension of the oscillatory set on the section by one. | **L** · [Crossings](lean/ThreeBody/SoftShadowing.lean#L200) · [Dimension](lean/ThreeBody/ParabolicInfinity.lean#L257) |
| Scattering maps | For a measure-preserving map with the stated asymptotic phase and nonrigidity hypotheses, oscillatory points lie in the closure of hyperbolic escape. | **L** · [Constraint](lean/ThreeBody/AsymptoticPhase.lean#L126) |
| Planar three-body problem | For arbitrary positive masses at fixed negative energy and sufficiently large angular momentum, the argument for all sixteen past–future pairs is conditional on five external inputs. | **C** · [Assumptions](projects/equal-masses/README.md) |
| Parabolic encounters | At large angular momentum, the prograde argument predicts escape at every phase for some shape, and the retrograde argument predicts capture for another. Both rely on unverified extensions of estimates. | **C\*** · [Prograde](projects/parabolic-encounters/README.md) · [Retrograde](projects/parabolic-encounters/retrograde.md) |
| Symplectic model | In a four-dimensional model with a capture portal, an oscillatory state can lie outside the closure of escape. | **P** · [Example](projects/constraint/model-with-portal.md) |
| Phase topology | Some shapes prevent a split into one arc of escape and one of capture. A separate mean and index formula holds for abstract circle-fibred hypersurfaces. | **P** · [Arcs](projects/parabolic-encounters/topology.md) · [Index](projects/parabolic-encounters/mean.md) |
| Transparency | At fixed mean and bounded C³ norm, a transparent periodic law sufficiently close to a constant is constant. | **P** · [Rigidity](projects/rigidity/README.md) |
| Inverse problem | The critical launch speed determines the law with stability in the stated short-period and slow-variation regimes. Equal speeds at all dates and a common future also force a common past. | **P** · [Recovery](projects/hearing/README.md) · [Past](projects/hearing/README.md#8-what-the-critical-speed-remembers) |
| Velocity of a star | For planets that do not disturb each other, to first order in their masses, the velocity of the star along the line of sight during any interval determines all Keplerian signals. Signals with equal period, eccentricity and phase merge. | **L** · [Theorem](lean/ThreeBody/StarVelocity/Velocity.lean#L166) · [Note and earlier work](projects/star-velocity/README.md) |
| One visible body of three | For almost every motion of three bodies with positive masses, the exact path of one of them during any interval determines all masses and the motion of the other two, among systems of three bodies. For two bodies this never holds. | **C** · [Note](projects/one-of-three/README.md) · **L** for two bodies · [Theorem](lean/ThreeBody/OneOfThree.lean#L36) |
| Coplanar systems seen from the side | Line-of-sight velocities of coplanar bodies, however many are measured, show only the products m sin³i. For three to six bodies in general position one velocity curve leaves finitely many possibilities for all masses. | **L** · [Coplanar](lean/ThreeBody/OneOfThree.lean#L121) · **P** · [General position](projects/one-of-three/README.md) |
| One velocity curve of a star with light planets | If no two orbits lie in one plane, the line-of-sight velocity of the star determines the masses of the star and the planets and the orientation of all orbits up to a reflection. This holds for generic orbits and sufficiently light planets, among systems with the same number of planets within given bounds. | **P** · [Note](projects/sightline/README.md) |
| Regularity and period | A periodic law is Cᵏ exactly when the critical speed is Cᵏ⁺². Analyticity is equivalent too. A fixed nonconstant shape has at most finitely many periods giving constant speed. | **P** · [Regularity](projects/hearing/README.md#8-what-the-critical-speed-remembers) · [Periods](projects/hearing/README.md#1-setting-and-results) |

## Check it yourself

You need [elan](https://github.com/leanprover/elan). The first command downloads mathlib (about 7 GB).

```bash
cd lean
lake exe cache get
lake build
lake env lean Check.lean   # prints the axioms used by each main theorem
```

The statement to read first is `sitnikov_oscillatory` in
[NewtonThreeBody.lean](lean/ThreeBody/NewtonThreeBody.lean): it is about Newton's equations for
three point masses in space.

## How this was made

Author: [zh3nggg](https://github.com/zh3nggg), assisted by the AI systems Claude (Anthropic) and GPT (OpenAI).
The mathematics, the Lean code and the text were largely produced by AI under the author's direction.
What backs the results of grade L is the Lean verification, which anyone can repeat; there has been no human
expert review. Errors, once found, are recorded in [CORRECTIONS.md](CORRECTIONS.md). Corrections and
references we have missed are welcome as issues.

## Licence

Open source: code under Apache-2.0, text and figures under CC BY 4.0. See [LICENSE](LICENSE).
