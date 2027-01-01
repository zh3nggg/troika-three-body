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

**[Research map](https://zh3nggg.github.io/troika-three-body/#research/dimension)** · **[Lean dependencies](https://zh3nggg.github.io/troika-three-body/#lean/ThreeBody.SitnikovSize.Local)** · [Text index](https://zh3nggg.github.io/troika-three-body/#index) · [Offline HTML](https://github.com/zh3nggg/troika-three-body/raw/refs/heads/main/docs/index.html)

Select a node to follow the evidence. Colour shows status. Shape identifies recorded AI assistance.
Proof grades appear separately. Unnamed points show connections only and make no claim to a result or priority.

<a name="results"></a>

## Research projects

| Project | Central question |
|---|---|
| **[Oscillation at every eccentricity](projects/sitnikov/guide.md)** | Can one prescribe the crossing years of a spatial Sitnikov orbit in both directions of time? |
| **[Geometry and physical time](projects/sitnikov-geometry/guide.md)** | How large are the sets of initial states with a prescribed long-term behaviour? |
| **[Final motions and scattering](projects/general-primaries/guide.md)** | Which pairs of past and future motions occur as the model or the masses change? |

Each project leads to individual results, hypotheses and proofs. See the [project directory](projects/README.md), [claims and grades](STATUS.md), [publication record](HISTORY.md) and [corrections](CORRECTIONS.md).

The measure of the oscillatory set for the original differential equation remains open. The [planar result for three positive masses](projects/equal-masses/README.md) is conditional.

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
