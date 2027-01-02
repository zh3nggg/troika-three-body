// A deliberately curated mathematical graph. Each arrow cites the relevant
// proof or discussion. The separate file graph is extracted by build.mjs.
export function research({source, files}) {
  const concepts = {}, edges = []
  function moduleName(name) {
    return 'ThreeBody.' + name.replace(/^D\./, 'SitnikovSize.').replace(/^B\./, 'SitnikovBoundary.')
  }
  function ref(pointer) {
    const [where, range] = pointer.split(':')
    const path = where[0] === '@'
      ? 'projects/' + where.slice(1) + (where.endsWith('.md') ? '' : '/README.md')
      : 'lean/' + moduleName(where).replaceAll('.', '/') + '.lean'
    return source(path, range)
  }
  const grades = {
    L: 'L · Lean verified', P: 'P · Written proof', C: 'C · Conditional argument', 'C*': 'C* · Conditional on our version of published estimates',
    Q: 'Open in the cited note'
  }
  function topic(id, label, grade, note, document, modules = []) {
    if (concepts[id]) throw Error('Repeated topic ' + id)
    const [file, ...extras] = modules.map(moduleName)
    const owner = grade === 'Q' ? 'open' : file ? files[file].owner : 'claude'
    const links = [[document.startsWith('@') ? 'Read note' : 'Read argument', ref(document)]]
    if (file && document.startsWith('@')) links.push(['Lean source', files[file].path])
    concepts[id] = {label, note, owner, tag: grades[grade], state: grade === 'Q' ? 'candidate' : 'published', file, extras, links}
  }
  function join(kind, a, b, text, evidence) {
    if (!concepts[a] || !concepts[b]) throw Error('Unresolved link ' + a + ' → ' + b)
    edges.push([a, b, kind, text, ref(evidence)])
  }
  const use = (...p) => join('proof', ...p)
  const compare = (...p) => join('method', ...p)
  const ask = (...p) => join('idea', ...p)
  const geom = '@sitnikov-geometry', dim = geom + '/dimension.md', bd = geom + '/boundary.md'

  // Crossing geometry
  topic('flow', 'Axial flow', 'L',
    'The third body moves on a line perpendicular to the orbit of the primaries. Its height and velocity at a fixed date form the two-dimensional state plane.',
    '@sitnikov', ['SitnikovFlow', 'SitnikovReturn'])
  topic('speed', 'Critical speed', 'L',
    'A launch is specified by a crossing date and an upward velocity. The critical speed separates returns from hyperbolic escape. Comparison of two parabolic motions detects an asymmetry between opposite phases.',
    'Sitnikov:160-167', ['Sitnikov', 'SitnikovCompare'])
  topic('gates', 'Kepler gates', 'L',
    'At each eccentricity strictly between zero and one, two phase windows force different outcomes for the next flight. This supplies the gates used in the crossing constructions.',
    'SitnikovOscillation:204-212', ['SitnikovOscillation'])
  topic('crossing', 'Crossing lemma', 'L',
    'An elementary intermediate-value argument selects a subarc crossing a prescribed interval. Nested choices then give a point meeting all finite requirements.',
    'SitnikovGates:200', ['SitnikovGates', 'Nested'])
  topic('years', 'Prescribed years', 'L',
    'Given gates, a bi-infinite sequence of sufficiently separated years can be realised by one orbit. The minimum gap depends on the system.',
    'SitnikovTwoSided:144-149', ['SitnikovTwoSided'])
  topic('newton', 'Newtonian oscillation', 'L',
    'For every 0 < e < 1 an actual spatial solution oscillates in both time directions. Both primaries have mass 1/2. The third body is massless.',
    '@sitnikov', ['NewtonThreeBody'])
  topic('section', 'Launch section', 'L',
    'Oscillatory speeds approximate critical speed at every date. Projecting the set of launches onto the date axis gives dimension at least one for the entire section. A fixed date needs a separate argument.',
    'SitnikovDimension:186-207', ['SitnikovDimension'])
  topic('shift', 'General primaries', 'L',
    'For even periodic squared distance c with a positive lower bound, a Lipschitz bound, half-period tilt and c ≤ 7, an action comparison supplies the gates. All sixteen past and future motion pairs occur.',
    '@general-primaries', ['ShiftTheorem', 'ShiftGates', 'ShiftStep'])
  topic('polygon', 'Polygonal primaries', 'L',
    'The axial result covers regular polygons with 2 to 2,900 primaries. The reduction from the spatial Newton equations has been formalised here for two primaries.',
    '@general-primaries:17-22', ['ShiftTheorem'])
  topic('large', 'Beyond the size bound?', 'Q',
    'Can the conclusion for tilted symmetric laws survive without c ≤ 7? The comparison argument uses a reach estimate which becomes problematic for large laws.',
    '@general-primaries:35-41')
  compare('flow', 'speed', 'The comparison uses the scalar flight equation for two parabolic motions.', 'SitnikovCompare:343')
  use('speed', 'gates', 'Strict order at opposite quarter phases gives the gate inequalities in the Kepler case.', 'SitnikovOscillation:204-212')
  use('crossing', 'years', 'Repeated crossings and compact limits realise first finite and then two-sided schedules.', 'SitnikovGates:269-319')
  use('years', 'newton', 'Choosing gaps which grow in both directions produces the axial orbit used in the spatial construction.', 'NewtonThreeBody:209-218')
  use('gates', 'newton', 'The Kepler gates specialise the two-sided construction to each eccentricity.', 'SitnikovTwoSided:310-321')
  use('crossing', 'section', 'At the end of an arc, nearby returning launches can make arbitrarily long flights.', 'SitnikovDimension:115-146')
  use('years', 'shift', 'Once gates are available, the general theorem invokes the two-sided coding theorem.', 'ShiftTheorem:37-42')
  compare('gates', 'shift', 'Both arguments seek an asymmetry of speeds. The general proof reaches it through action comparison.', '@general-primaries:24-33')
  use('shift', 'polygon', 'The explicit size estimate applies the general criterion to these axial laws.', 'ShiftTheorem:205-231')
  ask('shift', 'large', 'The reach estimate is the step where the size restriction enters.', 'ShiftGates:382-430')

  // Constraints and escape
  topic('phase', 'Phase pinning', 'L',
    'In an abstract scattering map, pinning and containment combine with assumptions on measure and asymptotic phase to restrict oscillatory points.',
    'AsymptoticPhase:126-144', ['AsymptoticPhase', 'Pinning', 'Containment', 'Dichotomy'])
  topic('area', 'Area comparison', 'L',
    'At one common observation date, the remaining area of a family of deep flights tends to zero. A volume inequality transports the estimate back to the launch section.',
    'SitnikovConstraint:188-226', ['SitnikovConstraint', 'SitnikovConstraintDeep', 'SitnikovMeasureLiouville'])
  topic('constraint', 'Nowhere density', 'L',
    'Forward oscillatory states are nonempty, nowhere dense and in the closure of escaping states. This leaves their Lebesgue measure undecided.',
    '@constraint', ['SitnikovConstraintPlane', 'SitnikovConstraintOpen'])
  topic('layers', 'Escape layers', 'L',
    'Group launches by the number of returns before escape. Individual parabolic layers and infinite selections of layers have explicit closure formulas.',
    bd, ['B.Boundary', 'B.Strata', 'B.Exits'])
  topic('tails', 'Prescribed tails', 'L',
    'An arc entering near a parabolic end can be steered through prescribed late return windows. Constant tails give bounded motion on the boundary.',
    'B.Coding:159-192', ['B.Coding'])
  topic('directed', 'Directed escape', 'L',
    'Signs of escape and zero versus nonzero limiting speed give four different exits. Their frontiers agree in the fixed-date state plane.',
    'B.EscapePlane:289-319', ['B.EscapePlane', 'B.ParabolicPlane', 'B.SitnikovEscape'])
  topic('boundary', 'Six motion classes', 'L',
    'The four directed exits, bounded motion and oscillation partition each state plane. Every nonempty proper union has the same frontier. Connectedness of the regions is a separate issue.',
    bd, ['B.FinalClasses', 'B.Bounded'])
  topic('statistics', 'Residual windows', 'L',
    'Relative to the common boundary, residual sets realise prescribed long windows of different behaviour. A countable family of schedules is fixed before taking the residual set.',
    'B.PlaneStatistics:141-164', ['B.PlaneStatistics', 'B.EscapeStatistics', 'B.Historic'])
  topic('envelope', 'Excursion envelope', 'L',
    'On a dense residual subset of the boundary, the set of limit points of z(T)³/T² is exactly [−9/2, 9/2]. The same construction gives irregular time averages.',
    bd, ['B.ParabolicEnvelope'])
  compare('phase', 'area', 'Both proofs restrict open sets by phase and measure. In the physical proof one synchronises actual dates directly.', 'SitnikovConstraint:188-226')
  use('area', 'constraint', 'The launch-section constraint passes through the return maps to the fixed-date plane.', 'SitnikovConstraintPlane:179-197')
  use('gates', 'constraint', 'The Kepler theorem supplies gates for the constraint in the actual equation.', 'SitnikovConstraintPlane:233-239')
  use('constraint', 'layers', 'The launch version of the constraint is used for accumulation of the union of parabolic layers.', 'B.Boundary:224-246')
  use('layers', 'directed', 'Late returns of either parity put both escape directions on the section boundary, then on the plane boundary.', 'B.Exits:101-146')
  use('layers', 'tails', 'The end-of-arc construction selects a late return and retains boundary membership in the limit.', 'B.Coding:264-316')
  use('tails', 'boundary', 'Bounded tails provide the dense bounded part required for the partition argument.', 'B.FinalClasses:34-64')
  use('directed', 'boundary', 'Common frontiers for the four exits combine with the other two pieces of the partition.', 'B.FinalClasses:93-126')
  use('tails', 'statistics', 'Bounded late motion supplies long time intervals in a compact region.', 'B.PlaneStatistics:76-100')
  use('directed', 'statistics', 'Both parabolic ends are dense on the frontier. Flow continuity transfers each finite time window.', 'B.SitnikovEscape:109-117')
  use('statistics', 'envelope', 'Intersecting residual conditions yields the joint cluster and time-average conclusions.', 'B.ParabolicEnvelope:277-305')
  use('speed', 'envelope', 'Parabolic comparison bounds the scaled height. The two extremal limits are realised densely.', 'B.ParabolicEnvelope:225-250')


  // Hausdorff dimension
  topic('clock', 'Return distortion', 'L',
    'Two long returning flights of duration at most U have a truncated landing-distance estimate with growth of order U⁵ᐟ³. This is a finite-difference estimate on actual returns.',
    'D.Landing:229-257', ['D.Landing', 'D.Growth', 'D.Energy', 'D.Clock', 'D.Split', 'D.Flight'])
  topic('pressure', 'Finite alphabet', 'L',
    'A sufficiently rich finite family of separated flight windows admits a weight exponent s greater than 3/5. It is chosen for the fixed system.',
    'D.Alphabet:101', ['D.Alphabet'])
  topic('decode', 'Hölder decoding', 'L',
    'Separation of return windows and a distortion budget allow one to read back a continuous parameter from the flights. Its regularity gives a lower bound for Hausdorff dimension.',
    'D.Decode:97-123', ['D.Decode', 'D.Schedule', 'D.Size'])
  topic('entry', 'Critical entry', 'L',
    'One can enter the coding region from an arbitrarily short interval below critical speed, keeping the launch date fixed. A common construction works on a small interval of dates.',
    'D.Patch:23-45', ['D.Patch', 'D.Seed'])
  topic('slice', 'Speed fibres', 'L',
    'At every upward crossing date and for each 0 < e < 1, every left neighbourhood of the critical speed contains forward oscillatory speeds of Hausdorff dimension greater than 3/5.',
    dim, ['D.Physical', 'D.Local'])
  topic('transport', 'Flow transport', 'L',
    'Local control of the section maps and flight flow transports dimension bounds from crossing data to physical states at a fixed date.',
    'D.Section:197-214', ['D.Section', 'D.SectionLand'])
  topic('dimension', 'Local dimension', 'L',
    'For every 0 < e < 1, at every observation date, the forward oscillatory states have Hausdorff dimension greater than 8/5 inside any open set that meets their closure.',
    dim, ['D.Local', 'D.Patch'])
  topic('glue', 'Orbit gluing', 'L',
    'The gluing lemma aligns one past itinerary and one future itinerary on the same trajectory. It can be used without the full classification of final motions.',
    'ShiftMotions:219-246', ['ShiftMotions'])
  topic('both', 'Two time directions', 'L',
    'For every 0 < e < 1 the initial states oscillating in both directions have dimension greater than 6/5 in every fixed-date plane. This bound concerns the whole plane.',
    dim, ['D.SectionBoth', 'D.Both'])
  topic('finite', 'Bounded decoder', 'L',
    'A finite-alphabet decoder uses separated windows without forcing unbounded late flights. This permits bounded tails and a positive dimension estimate at the same time.',
    'D.CrossDecode:19-50', ['D.CrossDecode'])
  topic('bounded', 'Bounded frontier', 'L',
    'On each launch-speed line, the two speed-set frontiers share bounded motions of dimension greater than 3/5 locally below critical speed. Their first excursion can exceed any fixed height. A uniform height cap starts at the first return.',
    dim, ['D.CrossPhysical', 'D.CrossEntry'])
  use('flow', 'clock', 'Two flight legs are estimated separately and recombined at landing.', 'D.Landing:229-257')
  use('clock', 'decode', 'The growth estimate sets the cost of each window in the inverse Hölder estimate.', 'D.Decode:35-46')
  use('pressure', 'decode', 'Weights for ordinary windows pay for a sparse sequence of forced long flights.', 'D.Schedule:138-163')
  use('tails', 'entry', 'The entry step uses the arc construction for prescribing later flights.', 'D.Seed:75-95')
  use('entry', 'slice', 'The patch construction fixes the date and restricts initial speeds to the requested interval.', 'D.Local:35-85')
  use('decode', 'slice', 'The flight data recover a parameter interval from the oscillatory speeds.', 'D.Patch:47-85')
  compare('section', 'slice', 'The earlier bound comes from projecting onto the date axis. The speed estimate keeps the date fixed.', 'D.Physical:68-110')
  use('transport', 'dimension', 'Transport through finitely many landings moves the constructed sets into the chosen neighbourhood.', 'D.Local:89-117')
  use('layers', 'dimension', 'Late parabolic counts give a suitable entrance inside any patch meeting the oscillatory closure.', 'D.Local:89-117')
  use('entry', 'dimension', 'Varying the launch date on a common patch supplies a parameter square.', 'D.Patch:47-85')
  use('decode', 'dimension', 'Decoding the speed parameter uniformly while retaining the date supplies the bound above 1 + 3/5.', 'D.Local:89-117')
  use('years', 'both', 'The gate-level prescribed-years result realises the two-sided schedule.', 'D.Both:108-118')
  use('glue', 'both', 'The actual gluing lemma connects the two time directions.', 'D.Both:51-79')
  use('decode', 'both', 'Reading both codes produces a two-parameter set on a section.', 'D.Both:84-125')
  use('transport', 'both', 'The two-sided section estimate passes to the state plane at an arbitrary observation date.', 'D.SectionBoth:73-106')
  use('pressure', 'finite', 'The same finite alphabet admits a separate decoder for bounded flights.', 'D.CrossDecode:19-50')
  use('clock', 'finite', 'One-step separation is certified using the return estimate in the bounded-speed proof.', 'D.CrossPhysical:103-150')
  use('entry', 'bounded', 'A limit of oscillatory approximants at one date preserves every finite return window.', 'D.CrossEntry:39-89')
  use('finite', 'bounded', 'Finite decoding retains the dimension lower bound with a cap after the first return.', 'D.CrossPhysical:103-150')
  use('tails', 'bounded', 'A uniform upper bound on later flight times supplies the height bound.', 'D.CrossPhysical:68-99')

  // Measure and rigidity
  topic('null', 'Zero area for the ODE?', 'Q',
    'Do oscillatory initial conditions for the original differential equation have zero Lebesgue measure? Density, category and the present dimension estimates do not decide this.',
    '@null-set:5-13')
  topic('delay', 'Delayed returns', 'L',
    'For a modified return map, a delay applied far out makes oscillatory launches null while preserving their existence at every date. There is also an almost sure result for independent random delays on prescribed levels.',
    '@null-set:27-62', ['NullSetSitnikov', 'NullSet', 'NullSetRandom'])
  topic('baire', 'Generic delays', 'P',
    'A residual set of delays in the specified function space gives a null oscillatory set. The topology of this function space matters.',
    '@null-set:67-75')
  topic('positive', 'Positive area', 'P',
    'A different area-preserving change near infinity produces a positive-area oscillatory set. The small-displacement version controls the phase and logarithmic depth, with no bound on derivatives.',
    '@null-set:77-99')
  topic('smooth', 'Small smooth changes?', 'Q',
    'What happens under changes small in a differentiable norm? Both the leakage estimate for delays and the positive-area construction face additional constraints.',
    '@null-set:119-127')
  topic('rigidity', 'Local rigidity', 'P',
    'At fixed mean and under a C³ bound, a transparent periodic law sufficiently close to a constant must be constant. The proof uses a positive Fourier kernel and a weighted remainder.',
    '@rigidity:83-99')
  topic('families', 'Analytic families', 'P',
    'In analytic families the alternatives are transparency throughout or a discrete set of transparent parameters. The note treats scaling and constant shifts of a nonconstant law.',
    '@rigidity:103-117')
  topic('global', 'Global rigidity?', 'Q',
    'Can a nonconstant periodic law be transparent, sending every incoming parabolic motion through to a parabolic exit? The local estimate loses control away from constants.',
    '@rigidity:143-155')
  ask('constraint', 'null', 'A nowhere dense set can still have positive area.', '@constraint:20-21')
  ask('dimension', 'null', 'The lower bound for dimension leaves the area question open.', geom+':48')
  use('gates', 'delay', 'The gates give a leak for the delay construction and specialise the result to Kepler motion.', 'NullSetSitnikov:479-494')
  use('crossing', 'delay', 'Nested arcs preserve actual oscillatory launches after the modification.', 'NullSetSitnikov:455-469')
  use('delay', 'baire', 'The written Baire argument reuses the first-record estimate at continuity points.', '@null-set:67-75')
  compare('delay', 'positive', 'These two modifications yield opposite measure outcomes while preserving selected remote data.', '@null-set:111-127')
  ask('delay', 'null', 'An answer for a changed return map leaves the original law to be studied.', '@null-set:11-13')
  ask('positive', 'null', 'The positive-area example tests which features of the original dynamics a proof would need.', '@null-set:111-127')
  ask('positive', 'smooth', 'Small displacement of the transported discs does not control derivatives.', '@null-set:95-99')
  ask('delay', 'smooth', 'Smooth smallness could limit the available delay at a new record.', '@null-set:125-127')
  compare('shift', 'rigidity', 'Both study variation of the primary law. The note compares action shifts with transparent scattering for even laws.', '@rigidity:119')
  ask('rigidity', 'global', 'The small-displacement assumption limits the local result.', '@rigidity:143-155')
  ask('families', 'global', 'Discreteness in the interior leaves open the existence of exceptional parameters.', '@rigidity:103-117')
  topic('meansquare', 'Mean-square law', 'L',
    'The mean square of the critical launch speed from the plane equals twice the mean depth of the potential there. For the Sitnikov problem it has the same value at every eccentricity.',
    '@hearing:15-17', ['SitnikovMeanSquare'])
  topic('hearing', 'Hearing the primaries', 'P',
    'Near constant laws, and locally on an open dense set of periodic laws, the critical launch speed as a function of the date determines the motion of the primaries. Two derivatives are lost.',
    '@hearing:25-33')
  topic('hearlarge', 'Hearing without closeness', 'P',
    'Among laws of short period, and among slowly varying laws, the critical launch speed determines the law with a stability estimate. Two laws with the same critical speed have a difference that is one derivative smoother than the laws.',
    '@hearing:38-44')
  topic('hearall', 'Global uniqueness?', 'Q',
    'Can two very different periodic laws have the same critical launch speed at every date, when the period is comparable to the time of escape?',
    '@hearing:171-179')
  use('rigidity', 'hearing', 'The positive Fourier kernel of the rigidity note shows that no harmonic is lost at a constant law.', '@hearing:114-122')
  use('rigidity', 'hearlarge', 'The sign of the same kernel survives averaging over constants, as Wiener\'s theorem requires.', '@hearing:126-169')
  use('hearing', 'hearlarge', 'The formula for the second derivative of the critical speed gives the gain of one derivative.', '@hearing:126-169')
  compare('meansquare', 'hearing', 'In the note both follow from the velocity field of parabolic solutions. The Lean proof uses the action instead.', '@hearing:82-112')
  ask('hearlarge', 'hearall', 'Neither argument applies on intermediate time scales.', '@hearing:171-179')
  topic('hearpast', 'The future determines the past', 'P',
    'Two laws with the same critical launch speed at all dates and the same future have the same past. The speed is exactly two derivatives smoother than the law, and a constant speed is possible for at most finitely many periods of a given shape.',
    '@hearing:50-56')
  use('hearing', 'hearpast', 'The formula for the second derivative lets one eliminate the law from the equation of the velocity field.', '@hearing:181-209')
  use('hearlarge', 'hearpast', 'The count of exceptional periods rests on the result for the derivative at short and long periods.', '@hearing:181-209')
  ask('hearpast', 'hearall', 'Can a non-constant law have a constant critical speed?', '@hearing:54-56')

  // Scattering models and planar dynamics
  topic('shadow', 'Soft shadowing', 'L',
    'Crossing and nesting suffice to construct oscillatory trajectories in an abstract scattering system, including tangential crossings.',
    'SoftShadowing:200-209', ['SoftShadowing'])
  topic('parabolic', 'Parabolic infinity', 'L',
    'Under the hypotheses of this abstract model, including shape crossings back into a specified open set, oscillatory points have codimension at most one.',
    'ParabolicInfinity:197-248', ['ParabolicInfinity', 'ExampleAnnulus'])
  topic('hopf', 'Hopf obstruction', 'L',
    'Equivariance over the Hopf fibration forces each nonconstant Fourier coefficient to vanish somewhere. The zero can depend on the harmonic.',
    'HopfObstruction:138-158', ['HopfObstruction'])
  topic('inputs', 'Planar hypotheses', 'C',
    'The planar note records estimates by Guardia, Martín, Paradela and Seara and a twist theorem in H1 to H5. The argument is conditional and records normalization differences.',
    '@equal-masses:34-55')
  topic('planar', 'Planar end states', 'C',
    'For arbitrary positive masses at fixed negative energy and sufficiently large total angular momentum, the argument gives sixteen pairs of final motions under its stated hypotheses.',
    '@equal-masses:142-199')
  topic('horseshoe', 'Equal-mass horseshoe?', 'Q',
    'Can the proposed KAM-curve crossing be made transverse for three equal masses? The bound in the note does not control the required angular term.',
    '@equal-masses:201-205')
  use('crossing', 'shadow', 'The abstract argument uses the elementary crossing lemma in the Sitnikov file.', 'SoftShadowing:137')
  use('shadow', 'parabolic', 'The parabolic model supplies the data for the soft shadowing theorem.', 'ParabolicInfinity:197-248')
  use('inputs', 'planar', 'The conditional proof uses annular scattering and KAM barriers under H1 to H5.', '@equal-masses:142-199')
  compare('inputs', 'parabolic', 'The abstract model draws motivation from the planar passage estimates. The physical hypotheses are not verified by the model.', 'ParabolicInfinity:7-19')
  compare('hopf', 'inputs', 'The Hopf calculation explains a limitation of uniform harmonic control over all shapes. The planar note works on an annulus.', 'HopfObstruction:8-14')
  ask('planar', 'horseshoe', 'Prescribed end states do not settle the stronger hyperbolicity question.', '@equal-masses:201-205')
  // Three arbitrary masses in space
  topic('onephase', 'One fast phase', 'L',
    'With a single fast periodic phase there are no small divisors. The average of the perturbation over the phase is conserved to second order, up to an exponentially small drift. The principle is known. The proof here has explicit constants and allows an equilibrium of the fast motion.',
    'CircleSecond:57-67', ['CircleSecond', 'AdiabaticSecond', 'AdiabaticInvariant', 'CircleAction'])
  topic('exchange', 'No exchange of partners', 'L',
    'For arbitrary positive masses, a strictly closest pair stays the closest for all time when the squared angular momentum times the absolute energy exceeds an explicit bound. The result is classical in substance.',
    'HillSpace:138-148', ['HillSpace', 'HillStability', 'HillDistance'])
  topic('pairstable', 'Stability of a close pair', 'L',
    'At fixed negative energy and large angular momentum, the energy of the closest pair, if it starts in a stated range, is almost conserved for a time exponential in the cube of the angular momentum. Masses, eccentricity of the pair and inclination are arbitrary.',
    '@pair-stability:17-25', ['CubicStability', 'CubicStep', 'FrameField', 'PairStability', 'HillRegion'])
  use('onephase', 'pairstable', 'In regularised variables the pair is a harmonic oscillator. Averaging over its phase controls its energy at every instant.', '@pair-stability:47-60')
  use('exchange', 'pairstable', 'The pair stays the same and the third body stays far away as long as the energy of the pair stays in its range.', '@pair-stability:62')
  compare('pairstable', 'planar', 'Both concern arbitrary positive masses at fixed negative energy and large angular momentum. One bounds the drift of the pair, the other asks for the end states of the third body.', '@pair-stability:29-35')
  // The velocity of a star
  topic('starvelocity', "A star's velocity", 'L',
    'For planets that do not disturb each other, to first order in their masses, the velocity of the star along the line of sight during any interval determines all Keplerian signals. Signals with equal period, eccentricity and phase merge into one.',
    '@star-velocity:21-27', ['StarVelocity.Velocity', 'StarVelocity.Main', 'StarVelocity.Unique', 'StarVelocity.Circle'])
  compare('starvelocity', 'hearing', 'Both ask whether an observed function of time fixes the law behind it. The methods differ.', '@star-velocity:53-87')

  // One visible body
  topic('oneofthree', 'One body of three', 'C',
    'For almost every motion of three bodies with positive masses, the exact path of one of them determines all masses and the motion of the other two, among three-body systems. In a binary this never holds.',
    '@one-of-three:21-25')
  topic('sightline', 'Coplanar systems', 'L',
    'Seen along the line of sight, coplanar systems show only the products m sin³ i, even if all velocities are known.',
    '@one-of-three:132-136', ['OneOfThree'])
  topic('sighttilt', 'Tilted orbits', 'P',
    'For three to six bodies in general position, one line-of-sight velocity curve leaves finitely many possibilities for all masses and inclinations.',
    '@one-of-three:138-140')
  topic('onecurve', 'Only the mirror image', 'P',
    'For generic mutually tilted orbits of sufficiently light planets, one line-of-sight velocity curve of the star determines everything up to a reflection, among systems within given bounds.',
    '@sightline:15-21', ['Sightline'])
  compare('sighttilt', 'onecurve', 'Finitely many possibilities for comparable masses, exactly two for light planets.', '@sightline:15-21')
  compare('starvelocity', 'onecurve', 'Without mutual perturbations the masses and the tilts stay hidden. The perturbations reveal them.', '@sightline:64-94')
  compare('starvelocity', 'oneofthree', 'The first treats companions that do not disturb each other, the second exact Newtonian motion.', '@one-of-three:21-29')
  compare('oneofthree', 'sighttilt', 'The path in space is replaced by its velocity along one direction.', '@one-of-three:138-140')
  compare('sightline', 'sighttilt', 'The tilt between the orbits removes the freedom of scale.', '@one-of-three:132-140')

  // Residence time and dimension
  const profiles=geom+'/profiles.md'
  topic('pairs', 'Paired excursions', 'L',
    'A block of ordinary symbols is followed by two controlled excursions on opposite sides. Their total duration grows quadratically with the block index. An endpoint fraction can leave one of those durations bounded.',
    profiles, ['D.NeighbourPlan', 'D.NeighbourCode'])
  topic('clock-time', 'Physical time', 'L',
    'Fix any height H and speed threshold V, both positive. The time well beyond H with speed below V has the prescribed fraction on each side. The estimate includes observations partway through a block.',
    'D.NeighbourTime:166-182', ['D.NeighbourTime','D.NeighbourPassage','D.NeighbourDensity','D.NeighbourTranslate'])
  topic('profiles', 'Time profiles', 'L',
    'For each eccentricity one exponent s > 3/5 works for every prescribed fraction. The speed-line bound is s, the local forward bound is 1 + s and the global two-sided bound is 2s. Past and future fractions can be chosen independently in the whole state plane.',
    profiles, ['D.NeighbourTheorem','D.NeighbourDimension','D.NeighbourLocal','D.NeighbourJoint','D.NeighbourPlane'])
  use('pressure','pairs','The finite alphabet leaves enough weight for the inserted flights at the same strict exponent.','D.NeighbourPlan:39-80')
  use('pairs','clock-time','Alternation fixes the spatial signs. A bound for the unfinished pair controls the continuous-time limit.','D.NeighbourTime:71-114')
  use('clock-time','profiles','Each word gives the same prescribed occupation fractions for every realization.','D.NeighbourDimension:25-62')
  use('entry','profiles','A common entrance date interval lets the speed estimate hold at any chosen launch date.','D.NeighbourDimension:63-99')
  use('decode','profiles','The modified schedules still allow inverse decoding of a continuous parameter.','D.NeighbourDimension:37-62')
  use('both','profiles','Two words are realised together, with the past word encoded using the complementary fraction after reversal.','D.NeighbourJoint:72-89')
  use('layers','profiles','An even return count preserves the sign in the local forward argument.','D.NeighbourLocal:18-71')
  use('transport','profiles','Transport to the observation date preserves the dimension bound and a finite time shift preserves the limiting fractions.','D.NeighbourPlane:63-85')
  compare('statistics','profiles','The residual construction has irregular time averages. Each of these large level sets has a specified limit instead.',profiles)
  // Cumulative time, critical covers and local families
  const track=geom+'/tracking.md', twin=geom+'/local-families.md'
  topic('feedback', 'Flight selection', 'L',
    'The sign of the running error decides which interval of digits to allow next. The rule uses only the finite word chosen so far. Each neighbouring pair contains a large digit.',
    track+':127-150', ['D.TrackingControl','D.TrackingTarget','D.TrackingAlphabet','D.TrackingWords'])
  topic('tracking', 'Cumulative time', 'L',
    'For every nondecreasing 1-Lipschitz target F with F(0) = 0, the positive and negative occupations track F(T) and T − F(T) to order √T. The dimension bounds on launch lines, in open sets meeting the closure of forward oscillation and globally for independent past and future targets are 3/5, 8/5 and 6/5.',
    track+':24-70', ['D.TrackingTheorem','D.TrackingInverse','D.TrackingObservation','D.TrackingFlights','D.TrackingDimension','D.TrackingJoint'])
  topic('sharp', 'Half-time obstruction', 'L',
    'For the balanced target and each fixed pair of positive cutoffs, every initial state has a maximum error of at least c√T at arbitrarily late square times. The constant is uniform in the initial state.',
    track+':235-259', ['D.TrackingLower','D.TrackingGaps'])
  topic('covers', 'Infinite measure', 'L',
    'In every countable cover of each tracking set at least one member has infinite Hausdorff outer measure at the stated lower-bound exponent. The exact dimensions remain undetermined.',
    track+':281-299', ['D.FineTrackTheorem','D.FineTrackDecode','D.FineTrackInverse','D.FineTrackCover','D.FineTrackRectangle','D.FineTrackChart','D.FineTrackLocal'])
  topic('carrier', 'Localizing words', 'L',
    'A compact family realizes all paired words. In each nonempty relative open part, a finite prefix on each side still leaves every continuation available. Several points may realize the same word.',
    twin+':77-109', ['D.TwinLocal','D.TwinCarrier','D.TwinLimit'])
  topic('twin', 'Local families', 'L',
    'In each nonempty relative patch of one compact family, two oscillatory time directions with independent limiting fractions have dimension at least 2s, where s > 3/5. With one parabolic end the bound is s. Two parabolic ends can have either sign independently.',
    twin+':35-52', ['D.TwinTheorem','D.TwinMixed','D.TwinPlane','D.TwinProfile'])
  topic('windows', 'Whole windows', 'L',
    'Prescribe countably many sequences of observation windows escaping to infinity. On a common dense Gδ of the launch family, every pair of fractions is approached throughout whole windows along a subsequence. The subsequence may depend on the motion, schedule and target pair.',
    twin+':54-75', ['D.TwinCalendar','D.TwinOpen','D.TwinWindows','D.TwinBaire','D.TwinHistory'])
  compare('pairs','feedback','A fixed time split suggests how to track a varying target. The feedback construction selects a range of choices for the next flight.',track+':111-150')
  use('feedback','tracking','The cumulative nominal error grows at most linearly in the number of flights, while nominal elapsed time grows at least quadratically.',track+':183-217')
  use('clock-time','tracking','A uniform bound on time missed during a flight transfers nominal lengths to real observations.',track+':105-109')
  use('decode','tracking','The inverse estimate uses a different alphabet at each scale and the exponent 3/5.',track+':152-181')
  use('entry','tracking','The entry flight gives the speed-line and local estimates inside the chosen neighbourhood.',track+':219-231')
  use('glue','tracking','Two independent parameters select words for the future and the reversed past. The past target is complemented on reversal.',track+':231-233')
  compare('profiles','tracking','For constant fractions, adding a prescribed rate changes the available dimension estimates.',track+':265-279')
  use('flow','sharp','A uniform acceleration bound forces a positive separation in time between visits to opposite sectors.',track+':251-259')
  compare('sharp','tracking','For equal sharing, the discrepancy lower bound gives the same order as the construction. The two arguments are independent.',track+':64-78')
  use('tracking','covers','The realizing sets and exponent bounds supply the families to be covered. Finer control of one inverse coordinate forces the measure conclusion.',track+':281-364')
  use('glue','carrier','Each pair of words has a realization. Compactness and a finite covering argument give the prefixes in every relative patch.',twin+':77-107')
  use('carrier','twin','Keeping the finite prefixes fixes the patch while either continuation may run to infinity or terminate at a prescribed count.',twin+':111-119')
  use('profiles','twin','A prescribed limiting fraction keeps one freely coded parameter in each oscillatory direction.',twin+':119-142')
  use('transport','twin','Evaluation at a fixed date transfers the dimension bounds to the state plane.',twin+':129-142')
  use('twin','windows','Every relative patch contains each limiting pair. Open conditions on compact windows and a countable intersection yield the simultaneous statement.',twin+':144-163')
  compare('statistics','windows','Both constructions use category arguments. The compact family and the common escape boundary carry different relative topologies.',twin+':165-175')
  // Parabolic encounters with a binary
  topic('mean-exchange', 'Mean exchange', 'P',
    'For two nearby hypersurfaces fibred by circles of equal action, the mean of their separation is a sum of Poisson brackets of its harmonics. An abstract index count follows under further assumptions.',
    '@parabolic-encounters/mean.md:26-49')
  topic('phase-topology', 'Phases of an encounter', 'P',
    'For large angular momentum the phases cannot split into one arc of escape and one of capture for every shape of the inner orbit. Immediate when the pair has equal masses.',
    '@parabolic-encounters/topology.md:17-29')
  topic('escape-shape', 'A shape of certain escape', 'C*',
    'Near the prograde circle some inner shape lets every parabolic visitor escape, whatever the phase. Conditional on a reformulation of published estimates, including one extension.',
    '@parabolic-encounters:15-20')
  topic('capture-shape', 'A shape of certain capture', 'C*',
    'Near the retrograde circle some inner shape makes every parabolic visitor captured, whatever the phase. Conditional on an adaptation of published estimates that is not in the literature.',
    '@parabolic-encounters/retrograde.md:11-17')
  use('mean-exchange', 'escape-shape', 'At the zero of the first harmonic the mean is given by the bracket and dominates.', '@parabolic-encounters:21-36')
  use('phase-topology', 'escape-shape', 'The lemmas on the encounter identify the sign of the separation with the outcome.', '@parabolic-encounters:21-28')
  use('mean-exchange', 'capture-shape', 'The bracket has the opposite sign for retrograde motion and dominates at the zero of the first harmonic.', '@parabolic-encounters/retrograde.md:44-64')
  compare('escape-shape', 'capture-shape', 'The same argument with the angular weights reversed. Harmonics are damped instead of amplified.', '@parabolic-encounters/retrograde.md:25-43')

  topic('portal-model', 'A model that traps oscillation', 'P',
    'A symplectic model with parabolic infinity and a capture portal has an open region that never escapes and contains an oscillatory state. It is not the three-body problem.',
    '@constraint/model-with-portal.md:13-16')
  topic('generic-constraint', 'Constraint for smooth generic maps?', 'Q',
    'The model rests on an exact coincidence. Is every oscillatory state a limit of escaping ones for generic smooth maps? Shown only for perturbations small in position.',
    '@constraint/model-with-portal.md:52-61')
  compare('constraint', 'portal-model', 'The conclusion proved on the axis fails in the model. Without the shape variable the same contact with infinity is excluded by a change of sign.', '@constraint/model-with-portal.md:42-51')
  compare('capture-shape', 'portal-model', 'The model has the same kind of portal. Its basic encounter is the first harmonic together with a positive mean.', '@constraint/model-with-portal.md:17-21')
  ask('portal-model', 'generic-constraint', 'Small smooth perturbations open the trapped region of the example.', '@constraint/model-with-portal.md:52-61')

  // Two error scales and fitting observed fractions
  const rates=geom+'/tracking-scales.md', data=geom+'/history-criteria.md'
  const series=(prefix,names)=>names.split(' ').map(s=>'D.'+prefix+s)
  topic('log-blocks', 'Flight blocks', 'L',
    'Group returns into blocks whose duration is close to a prescribed increment. The flight lengths in the coding positions stay bounded, and the number of long control flights grows much more slowly than elapsed time.',
    rates+':166-243', series('LogTrack','Theorem Clock Targets Blocks Plan Observation Flights Dimension'))
  topic('scales', 'Two error scales', 'L',
    'A common launch-line dimension bound s > 3/5 permits cumulative errors of order √(T log T) for any target and log T for a single preferred end. Local and joint bounds are 1 + s and 2s. The time outside both sectors has matching upper and lower bounds at every sufficiently late time.',
    rates+':41-80', series('EdgeTrack','Theorem Clock Plan Observation Flights Accuracy Goal Program Dimension'))
  topic('load', 'Cylinder cost', 'L',
    'A power bound on parameter cylinders with exponent greater than one forces bounded average logarithmic digit size almost surely. Under that hypothesis, a balanced target costs at least order √(T log T) infinitely often. A single preferred end costs at least order log T eventually.',
    rates+':316-416', [...series('TrackCost','Arrival Sum Cover Time Passage Schedule'),...series('TrackLoss','Log Scale Flights')])
  topic('product-bound', 'Error times missing time', 'L',
    'For targets that increase on both sides at a positive rate up to bounded errors, the running maximum discrepancy times the time outside both sectors is at least c T log T eventually under the cylinder hypothesis. The running maximum cannot simply be replaced by the current error.',
    rates+':417-448', series('TrackProduct','Theorem Scalar Error Flights Time'))
  topic('threshold', 'Exponent one', 'L',
    'The cylinder obstructions can fail at exponent one. Two constructions give the counterexamples, one for equal sharing and one for a single preferred end.',
    rates+':489-518', [...series('TrackThreshold','Theorem Plan Slow'),'D.TrackThreshold'])
  topic('delayed', 'Flexible compact families', 'L',
    'A decreasing family of launch sets allows increasingly late starts. A fixed finite past and future prefix still leaves enough choices to realize independent cumulative functions with uniform errors on compact subsets.',
    data+':147-199', [...series('Delay','Theorem Base Cuts'),...series('Flex','Family Digits Flights Graph'),...series('History','Theorem Rule Clip Time Family')])
  topic('fitting', 'Optimal observation error', 'L',
    'Request arbitrary time fractions, including several at the same instant. The maximal asymptotic violation of the increment constraint, normalized by the sum of the two dates, gives the sharp error. Both time directions attain their respective optima together on local compact sets of dimension greater than 6/5.',
    data+':27-64', series('History','Data Defect Envelope Threshold Classification'))
  topic('all-windows', 'Keeping every window', 'L',
    'For consecutive windows [aₙ, bₙ] with bₙ < aₙ₊₁ and aₙ → ∞ the minimax error over all target sequences is limsup bₙ/(bₙ + aₙ₊₁). At observation times 2ⁿ the answer is 1/3.',
    data+':66-105', series('History','Optimal Windows Columns Penalty'))
  topic('joint-limits', 'Exact joint limit sets', 'L',
    'Past and future fractions can have any nonempty compact connected subset of the unit square as their exact joint limit set. Selected windows from countably many calendars can be synchronized across each finite collection of compact families.',
    data+':201-243', series('Continuum','Theorem Walk Clock Cluster Law Select'))
  compare('tracking','scales','Allowing a logarithmic factor in the squared error gives a strict dimension gain for general targets.',rates+':530-540')
  use('pressure','log-blocks','Finite alphabets with a strict exponent margin leave room for occasional imposed positions.',rates+':130-165')
  use('clock-time','log-blocks','Flight estimates convert the nominal schedule into real occupation times.',rates+':82-129')
  use('log-blocks','scales','The blocks handle general targets. A different construction at a preferred end retains the same dimension bound.',rates+':244-314')
  use('glue','scales','Separate encodings on the two tails yield a two-parameter set of initial conditions.',rates+':283-314')
  compare('scales','load','The lower bounds concern parameter measures subject to the cylinder estimate. They impose no restriction on unrelated orbit families.',rates+':404-416')
  use('load','product-bound','The bounded logarithmic load forces a tradeoff between the current loss and the largest discrepancy so far.',rates+':449-487')
  compare('load','threshold','Reducing the power in the cylinder estimate to one permits words that defeat the two lower bounds.',rates+':489-518')
  compare('sharp','product-bound','The unconditional square-root obstruction concerns current errors at selected times. The product estimate uses an extra hypothesis and holds at all late times.',rates+':417-448')
  use('carrier','delayed','Restricted launch pieces preserve the flexibility of a finite prefix on each side.',data+':147-160')
  use('delayed','fitting','Fitted cumulative paths are realized together with vanishing relative errors.',data+':161-199')
  compare('scales','fitting','Global attainment follows directly from sublinear tracking. The local statement also requires uniformity on compact pieces in every patch.',data+':244-254')
  use('fitting','all-windows','Increments between constant-fraction windows need only be tested at the nearest endpoints.',data+':66-105')
  use('delayed','joint-limits','A slowly traversed sequence of targets keeps the prescribed limit set and schedules whole windows on compact pieces.',data+':201-243')
  compare('windows','all-windows','Keeping every window imposes an endpoint condition that disappears if a subsequence may be chosen.',data+':66-105')
  compare('all-windows','joint-limits','Selecting synchronized windows leaves the freedom to traverse an arbitrary continuum.',data+':201-243')

  // Crossing counts and observations in physical time.
  topic('sparse', 'Sparse returns', 'L',
    "Among forward oscillatory states, when the lower crossing frequency on the log log T scale is zero, the local Hausdorff dimension is one with non-σ-finite length. At small positive frequency bounds λ, the excess over one has order exp(−1/λ), or exp(−2/λ) with a preferred end.",
    geom+'/rare-flight.md:40-108', ["D.RareFlightTheorem","D.RareFlightDefinitions","D.RareFlightRectangle","D.RareFlightCode","D.RareFlightSlope","D.RareFlightTube","D.RareFlightBack","D.RareFlightGrowth","D.RareFlightCover","D.RareFlightIndex","D.RareFlightDimension","D.RareFlightGauge","D.RareFlightCounting","D.RareFlightSpacing","D.RareFlightOccupation","D.RareFlightPatch","D.RareFlightLocal","D.RareFlightUpper","D.RareFlightZeros","D.RareFlightRatio","D.RareFlightPhysical","D.RareFlightMissing","D.RareDigitLimit","D.RareDigitScale","D.RareDigitBlockScale","D.RareDigitBlockPlan","D.RareDigitPlan","D.RareDigitRate","D.RareDigitPreferred","D.RareDigitBlockPreferred","D.RareDigitDimension","D.RareDigitContinuous","D.RareFlightSpectrum","D.RareDigitThreshold","D.RareDigitSigned","D.RareFlightThreshold","D.RareDigitBoth","D.RareFlightBoth"])
  topic('counts', 'Counting crossings', 'L',
    "For forward oscillatory motions and increasing bi-Lipschitz F, the minimum limsup discrepancy from F(log log T) is 1/2. It rises to 1 if one far, slow sector must have positive lower occupation.",
    geom+'/count-tracking.md:74-101', ["D.CountTrackTheorem","D.CountTrackBase","D.CountTrackOffset","D.CountTrackPrecision","D.CountTrackScale","D.CountTrackGrid","D.CountTrackPlan","D.CountTrackSeed","D.CountTrackTime","D.CountTrackUpper","D.CountTrackPreferred","D.CountTrackDimension","D.CountTrackAbsolute","D.CountTrackDirected","D.CountTrackJoint"])
  topic('residence', 'Forced residence', 'L',
    "For an oscillatory motion, a limsup discrepancy A below one forces residence in alternating sectors near integer target values, with timing and width slack bounded by 1 − A.",
    geom+'/count-tracking.md:103-117', ["D.CountTrackLock","D.CountTrackObstacle","D.CountTrackPin","D.CountTrackQuiet"])
  topic('frontier', 'A sharp window', 'L',
    "For slope λ and optimal discrepancy 1/2, eventual residence throughout the stated windows holds exactly when ε + λs < 1/2.",
    geom+'/count-tracking.md:103-131', ["D.CountTrackFrontier","D.CountTrackLinear","D.CountTrackPad"])
  topic('moving', 'Moving intervals', 'L',
    "On a proper family of intervals one can prescribe the increments of any nondecreasing 1-Lipschitz function. Local compact sets of doubly oscillatory realisations have dimension greater than 6/5.",
    geom+'/moving-windows.md:51-67', ["D.SegmentAbundant","D.SegmentClock","D.SegmentControl","D.SegmentOccupation","D.SegmentIndex","D.SegmentPressure","D.SegmentAdjust","D.SegmentInverse","D.SegmentYears","D.SegmentSupport","D.SegmentFamily","D.SegmentPatch","D.SegmentTargets","D.SegmentFlights","D.SegmentObserved"])
  topic('cycles', 'Cycle criterion', 'L',
    "The optimal asymptotic error on a proper family is determined by finite directed cycles.",
    geom+'/moving-windows.md:73-102', ["D.SegmentCriterion","D.SegmentGraph","D.SegmentCycles","D.SegmentMean","D.SegmentSplice","D.SegmentOptimum"])
  topic('sharing', 'Equal sharing', 'L',
    "For a nondecreasing length threshold in the maximum endpoint radius, asymptotic equal sharing on every tested interval is possible exactly when that threshold diverges.",
    geom+'/moving-windows.md:69-71', ["D.SegmentBand"])
  topic('finite-tests', 'Finite tests', 'L',
    "For every positive integer m some proper family has optimal error 1/(2m) although any m requests fit exactly.",
    geom+'/moving-windows.md:263-268', ["D.SegmentFinite","D.SegmentStack","D.SegmentDeletion"])
  topic('translations', 'Translation test', 'L',
    "Vanishing one-cell translation variation is necessary and sufficient for all time signals. Binary signals tested at two adjacent shifts already detect this condition under the stated cutoff test.",
    geom+'/weighted-observations.md:71-79', ["D.KernelCriterion","D.KernelRows","D.KernelSchur","D.KernelCell","D.KernelSeparation","D.KernelBinary","D.KernelScales","D.KernelSmooth","D.KernelTransfer"])
  topic('weights', 'Weighted error', 'L',
    "Under vanishing translation variation, finite signed combinations of the probability rows determine the optimal error. Baire typical binary requests attain the worst error.",
    geom+'/weighted-observations.md:53-70', ["D.KernelTheorem","D.KernelLinear","D.KernelDual","D.KernelPrice","D.KernelEscape","D.KernelStages","D.KernelMean","D.KernelAttain","D.KernelWorst"])
  topic('disjoint', 'Independent requests', 'L',
    "Under vanishing translation variation, independent prescription is possible exactly when disjoint cell sets carry asymptotically all of the respective row masses. Pairwise small overlaps do not suffice.",
    geom+'/weighted-observations.md:45-52', ["D.KernelInterpolation","D.KernelNorm","D.KernelVote","D.KernelAllocate","D.KernelLabels"])
  use('clock-time','sparse',"Passage and return estimates relate a missed occupation interval to a crossing count.",geom+'/rare-flight.md:131-188')
  compare('covers','sparse',"A dimension-one bound can coexist with length that fails to be σ-finite.",geom+'/rare-flight.md:399-417')
  compare('scales','sparse',"The choice of a preferred end changes the cost of making visits rare.",geom+'/rare-flight.md:86-108')
  compare('sparse','counts',"The same double logarithm measures scarcity and the additive error of a prescribed count.",geom+'/count-tracking.md:147-163')
  compare('scales','counts',"Here the target controls the count at each late date. A shortfall in occupation is a separate observable.",geom+'/count-tracking.md:11-52')
  use('clock-time','residence',"A crossing-free interval, away from either end of a flight, keeps the orbit high and slow.",geom+'/count-tracking.md:201-233')
  use('residence','counts',"Positive lower occupation on a specified side rules out discrepancy below one.",geom+'/count-tracking.md:201-233')
  use('residence','frontier',"For linear targets, phase tolerance and the width of the observed interval draw on the same error allowance.",geom+'/count-tracking.md:103-131')
  use('counts','frontier',"Optimal counting provides the half-unit scale for the sharp residence threshold.",geom+'/count-tracking.md:103-131')
  use('twin','moving',"Absolute dates on a nested family make it possible to prescribe moving intervals in both tails.",geom+'/moving-windows.md:103-122')
  compare('fitting','moving',"Control of cumulative fractions is replaced by control of increments between any two allowed endpoints.",geom+'/moving-windows.md:51-67')
  use('moving','cycles',"A nondecreasing trajectory with speed at most one becomes a physical prescription on the same interval family.",geom+'/moving-windows.md:214-253')
  use('moving','sharing',"Apply the interval theorem to half the elapsed time. Long one-sided excursions obstruct bounded lengths.",geom+'/moving-windows.md:69-71')
  use('cycles','finite-tests',"The cost of a long cycle may be invisible to every bounded collection of requests.",geom+'/moving-windows.md:263-268')
  use('moving','translations',"Smoothing by long moving blocks transfers the physical estimate to probability rows.",geom+'/weighted-observations.md:86-106')
  compare('fitting','weights',"The rows can now put weight on a disconnected set of cells and need not be uniform.",geom+'/weighted-observations.md:11-42')
  use('translations','weights',"Small variation under a unit shift makes a single approximate signal applicable to all physical observations.",geom+'/weighted-observations.md:86-106')
  use('weights','disjoint',"The largest error measures how much row mass is lost when the sets of assigned cells must be disjoint.",geom+'/weighted-observations.md:151-184')
  compare('finite-tests','disjoint',"Small tests can miss incompatibility, both for contiguous intervals and for weighted requests.",geom+'/weighted-observations.md:80-85')

  return {concepts, charts: [{id:'main', focus:'dimension', edges}]}
}
