# TROIKA

**T**hree-body **R**esearch on **O**scillation, **I**ntegrability, **K**AM and **A**llied problems

AI-assisted work on the classical three-body problem and its relatives. Nothing here has been
peer reviewed. Every statement carries a grade, and [STATUS.md](STATUS.md) lists them all.

| Grade | Meaning |
|---|---|
| **L** | verified by the Lean 4 kernel with mathlib: no `sorry`, only the three standard axioms |
| **P** | complete written proof, read by an AI referee, not peer reviewed, not machine checked |
| **C** | complete written proof, conditional on explicitly listed results from the literature; not refereed |

## Explore the research

<a href="https://zh3nggg.github.io/troika-three-body/#research/dimension"><img src="docs/research.svg" width="49%" alt="Open the 3D research map of results, methods and questions"></a>
<a href="https://zh3nggg.github.io/troika-three-body/#lean/ThreeBody.SitnikovSize.Local"><img src="docs/lean.svg" width="49%" alt="Explore direct imports and transitive dependencies in Lean"></a>

**[Research map](https://zh3nggg.github.io/troika-three-body/#research/dimension)** · **[Lean dependencies](https://zh3nggg.github.io/troika-three-body/#lean/ThreeBody.SitnikovSize.Local)** · [Text index](https://zh3nggg.github.io/troika-three-body/#index) · [Offline HTML](https://github.com/zh3nggg/troika-three-body/raw/refs/heads/main/docs/index.html)

Select a node to follow the evidence. Colour shows status. Shape identifies recorded AI assistance.
Proof grades appear separately. Unnamed points show connections only and make no claim to a result or priority.

## Results

**[Sitnikov problem, every eccentricity](projects/sitnikov/README.md) (L).** Two primaries of
mass 1/2 move on Kepler ellipses of eccentricity *e*; a massless body moves on the axis. For
*every* 0 < *e* < 1 there are motions that oscillate in the past and in the future, and the years
of all crossings of the plane of the primaries can be prescribed. No small parameter, no
exceptional values, no transversality.

**[General primaries](projects/general-primaries/README.md) (L).** The same for every even periodic
distance of the primaries that grows over half a period, up to an explicit size. This covers regular
polygons of 2 to 2900 primaries at every eccentricity, and gives all sixteen combinations of past and
future final motions, for the Sitnikov problem too.

**[Constraint theorem](projects/constraint/README.md) (L for the Sitnikov problem).** The
oscillatory initial states are nowhere dense and lie in the closure of the escaping ones.

**[Oscillatory sets and escape boundaries](projects/sitnikov-geometry/README.md) (L).** For every
0 < *e* < 1 and every crossing date the forward oscillatory speeds have Hausdorff dimension
greater than 3/5 in every left neighbourhood of the critical speed. In every fixed-date state
plane the forward local bound is greater than 8/5 at the oscillatory closure. All six types
of forward motion have the same frontier.
The dimension bounds also hold for each [prescribed time fraction](projects/sitnikov-geometry/profiles.md).
The two-sided result allows independent past and future fractions in the full state plane.

**[Planar three-body problem, all masses](projects/equal-masses/README.md) (C).** For arbitrary
positive masses, three equal masses included, all sixteen combinations of past and future final
motions (oscillatory, bounded, parabolic, hyperbolic escape of one body) occur. Conditional on
estimates of Guardia, Martín, Paradela and Seara, listed there one by one. This part is not
formalised.

**[Is the oscillatory set null?](projects/null-set/README.md) (L and P).** Open for the real problem.
For the *return map* followed by a remote delay, almost every choice of the delay makes the
oscillatory set Lebesgue null (L). Another remote area-preserving change, continuously small, gives it
positive area (P). So a proof of the conjecture must use the dynamics near infinity in detail.

**[Rigidity](projects/rigidity/README.md) (P).** If every orbit that comes parabolically from infinity
leaves parabolically again, must the distance of the primaries be constant? Yes near constants. In
natural one-parameter families, yes except for a discrete set of parameters. Open in general.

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
