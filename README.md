# On fractional triangle decompositions of random graphs

This is a Lean 4 formalization of Theorem 1.1 of Ghaura Mahabaduge and Michael Simkin’s [paper, revision 2](https://arxiv.org/abs/2511.15877v2).

For every fixed ε > 0 and every sequence of edge probabilities satisfying p(n) ≥ n^(−4/11 + ε) for all sufficiently large n, the probability that G(n,p(n)) admits a fractional triangle decomposition tends to one. A decomposition assigns a nonnegative real weight to each unordered triangle. The weights of the triangles containing any given edge sum to one.

The main declaration is `FractionalTriangleDecomposition.theoremOneOne`. The underlying graph law is mathlib’s `SimpleGraph.binomialRandom` on `Fin n`. The proof constructs the limiting weights from the paper’s sequence of octagonal pinwheel adjustments.

## Build from scratch

Install Git and the Elan toolchain manager, then clone or download this repository and open a terminal in the directory containing `lakefile.toml`. Elan installs the version of Lean and Lake requested by `lean-toolchain` when you first invoke Lake. [Elan installation instructions](https://github.com/leanprover/elan#installation)

```sh
lake exe cache get
lake build
lake env lean scripts/CheckAxioms.lean
```

The project uses Lean **4.33.1** and mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. Lake reads the dependency revisions from the committed manifest. The first command downloads precompiled mathlib artifacts, the second builds the complete project library, and the third checks the proofs’ axiom dependencies. [Toolchain](lean-toolchain) · [Lake configuration](lakefile.toml) · [Dependency manifest](lake-manifest.json)

## Theorems and declarations

All names in the table are relative to the namespace `FractionalTriangleDecomposition`. Import `FractionalTriangleDecomposition` to use them. The proposition `TheoremOneOne` gives the quantifiers, the eventual lower bound on the edge probability, and the high-probability conclusion. [RandomGraph.lean](FractionalTriangleDecomposition/RandomGraph.lean#L24)

| Paper result | Lean declaration | Source |
| --- | --- | --- |
| **Theorem 1.1**, existence of a fractional triangle decomposition with high probability | `theoremOneOne` | [TheoremOneOne.lean](FractionalTriangleDecomposition/TheoremOneOne.lean#L70) |
| Theorem 4.1, multiplicative Chernoff bound for independent Bernoulli variables on a finite probability space | `multiplicative_chernoff` | [Chernoff.lean](FractionalTriangleDecomposition/Chernoff.lean#L36) |
| Corollary 4.3, concentration of rooted extensions and the bound for extensions through a prescribed vertex | `Rooted.extensionLaw` | [RootedMoments.lean](FractionalTriangleDecomposition/RootedMoments.lean#L150) |
| Corollary 4.3, alternative derivation assuming the cited Kim–Vu inequality | `Rooted.extensionLaw_of_kimVu` | [ConcentrationUnion.lean](FractionalTriangleDecomposition/ConcentrationUnion.lean#L81) |
| Claim 4.5, the density bound from a rooted degeneracy ordering | `Rooted.density_of_degenerate` | [RootedDegeneracy.lean](FractionalTriangleDecomposition/RootedDegeneracy.lean#L24) |
| Claim 5.1, uniform degree and codegree estimates | `Neighborhood.degree_codegree_whp` | [NeighborhoodConcentration.lean](FractionalTriangleDecomposition/NeighborhoodConcentration.lean#L134) |
| Claims 5.3 and 5.6, the bowtie and pinwheel estimates used by the construction | `smallGadgetEvents_of_extensionLaw`, `Pinwheel.wheelAvoidance_whp` | [GadgetEvents.lean](FractionalTriangleDecomposition/GadgetEvents.lean#L14), [WheelAvoidance.lean](FractionalTriangleDecomposition/WheelAvoidance.lean#L91) |
| Claim 5.8, the two rooted prefix and completion estimates | `Wheel.prefixCounts_whp` | [PrefixEvents.lean](FractionalTriangleDecomposition/PrefixEvents.lean#L76) |
| Claims 5.11 and 5.15, the double- and triple-wheel counts | `LayerDensity.double_counts_whp`, `LayerDensity.triple_counts_whp` | [Double wheels](FractionalTriangleDecomposition/LayerTypicality.lean#L78), [triple wheels](FractionalTriangleDecomposition/LayerTypicality.lean#L92) |
| Claim 5.17, the two stages of the colored extension counts | `LayerDensity.colored_green_whp`, `LayerDensity.colored_completion_whp` | [GreenTypicality.lean](FractionalTriangleDecomposition/GreenTypicality.lean#L56), [LayerTypicality.lean](FractionalTriangleDecomposition/LayerTypicality.lean#L106) |
| Lemma 6.2, the vertex-balanced initial weighting from the bowtie correction | `initial_weighting` | [InitialEstimates.lean](FractionalTriangleDecomposition/InitialEstimates.lean#L147) |
| Claim 6.3, the discrepancy induction and its application to the pinwheel iterates | `claim63_induction`, `ftd_of_wheel_cancellation` | [Iteration.lean](FractionalTriangleDecomposition/Iteration.lean#L129), [WheelIteration.lean](FractionalTriangleDecomposition/WheelIteration.lean#L92) |
| Claim 6.4, convergence to a nonnegative weighting with unit edge sums | `exists_limit_ftd_of_claim63`, `eventually_construct_ftd` | [Iteration.lean](FractionalTriangleDecomposition/Iteration.lean#L58), [Main.lean](FractionalTriangleDecomposition/Main.lean#L49) |
| Simultaneous high-probability estimates used to prove Theorem 1.1 | `construction_estimates_whp` | [TheoremOneOne.lean](FractionalTriangleDecomposition/TheoremOneOne.lean#L20) |

Several Section 5 declarations take `Rooted.ExtensionLaw` as an explicit input. The theorem `Rooted.extensionLaw` supplies its unconditional proof. The decomposition and the random graph law are defined in [Basic.lean](FractionalTriangleDecomposition/Basic.lean#L28) and [RandomGraph.lean](FractionalTriangleDecomposition/RandomGraph.lean#L20).

## Axiom audit

The audit queries Lean for the **transitive** axiom dependencies of the theorems in all project modules imported by the library. It reports the dependencies of each public named theorem and fails if any audited declaration uses an axiom outside `propext`, `Classical.choice`, and `Quot.sound`. This includes detecting `sorryAx` through an imported lemma. GitHub Actions runs the build and the same audit on pushes and pull requests. [Audit script](scripts/CheckAxioms.lean) · [CI workflow](.github/workflows/lean.yml)

Every theorem in the table depends transitively on exactly these three axioms, `propext`, `Classical.choice`, and `Quot.sound`. You can inspect Theorem 1.1 directly in Lean.

```lean
import FractionalTriangleDecomposition

open FractionalTriangleDecomposition

#print TheoremOneOne
#check theoremOneOne
#print axioms theoremOneOne
```

## Correspondence with the paper

The proof retains the seven-vertex bowtie, the octagonal pinwheel, the division into one-, two-, and three-wheel cases, and the six colored exceptions. For the appendix density checks, Lean verifies finite certificates assigning four units per new edge to its endpoints, with at most eleven units at each new vertex. This proves the required bound for every subset of new vertices.

There are two proofs of the concentration step in Corollary 4.3. The reduction in [ConcentrationUnion.lean](FractionalTriangleDecomposition/ConcentrationUnion.lean) takes the relevant specialization of the cited Kim–Vu inequality as an explicit hypothesis. The unconditional proof used by Theorem 1.1 uses the same expected-derivative estimates and proves a fixed even-moment bound strong enough for the union over all root maps and excluded vertices. The full generality of the cited Kim–Vu theorem is outside this formalization. [MomentTail.lean](FractionalTriangleDecomposition/MomentTail.lean)

For the exceptional wheel cases, the proof fixes red and green images, sums over the available orange neighbors, and normalizes the resulting error by the number of admissible paths. The lower completion count bounds this normalization directly. The two stages of the colored rooted-count estimates are also available as separate theorems. [ColoredPaths.lean](FractionalTriangleDecomposition/ColoredPaths.lean)

For the one-wheel prefix bound, the proof double-counts completed wheels. The lower bound on the number of completions of each enlarged prefix gives the required upper bound on the number of prefixes, using the same exposed vertices as the paper. [PrefixTypicality.lean](FractionalTriangleDecomposition/PrefixTypicality.lean)

## Acknowledgment

This Lean formalization was produced with the assistance of OpenAI Codex. The mathematical result and the original proof are due to Ghaura Mahabaduge and Michael Simkin. [Paper on arXiv](https://arxiv.org/abs/2511.15877v2)
