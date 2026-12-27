# Lean 4 formalization of *When are cuts sharp for three Gaussian sensors?*

[![Official mechanical verification CI](https://github.com/h-lu/three-gaussian-sensor-cut-sharpness/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/h-lu/three-gaussian-sensor-cut-sharpness/actions/workflows/lean.yml)

The three frozen principal results of Haibo Lu's [43-page manuscript](../main.pdf) have complete Lean proofs. The verified proof development comprises **214 proof source files** (19,352 lines), plus independent statement definitions and auxiliary interface checks. All three target declarations use only the three standard axioms `propext`, `Quot.sound`, and `Classical.choice`.

## Mathematical model

One correlated Gaussian sample has a specified linear support. Each of three sensors sends one nonempty binary prefix word based only on its local reading and private randomness. A decoder uses the transmitted words and its own independent seed to estimate a linear target. At precision $b$ with mean squared error at most $2^{-2b}$, attainable budget vectors bound the expected word lengths by $R_i\le a_i b+o(b)$. The full region $\mathcal R$ requires simultaneous feasibility at every sufficiently large precision; the sequential region $\mathcal R_{\mathrm{seq}}$ permits a diverging sequence of precisions.

Seven cut inequalities define $\mathcal C$. The eight-weight program $\mathcal P$ treats seven common-subspace directions and one mixed three-sensor direction, testing all collections of ordinary blocks together with all rational subspaces of a two-dimensional rational coefficient space.

## Verified principal results

| Manuscript result | Lean declaration | Mathematical content |
| --- | --- | --- |
| Theorem 2.4, p. 7 | [`ThreeSensors.theorem_2_4`](Solution.lean#L21) | Operational region inclusions, exactness on all minimal cuts and zero/full local-budget faces, deterministic pointwise-uniform coding, and bounded additive overhead for algebraic graphs. |
| Corollary 2.5, p. 7 | [`ThreeSensors.corollary_2_5`](Solution.lean#L37) | Vertex and minimizing-face tests for sharpness of the cuts, limit of normalized expected cost when sharp, and a strict lower-limit gap otherwise, including arbitrary nonnegative prices. |
| Corollary 3.1, pp. 11–12 | [`ThreeSensors.corollary_3_1`](Solution.lean#L55) | The rational-eigenspace criterion for readings $X,Y,X+Y$ and target $X+\Gamma Y$, all minimal budgets and permutations, the strict sum-cost gap, and the special-eigenvalue regimes for full/sequential equality and almost-sure error. |

In particular, Theorem 2.4 proves

$$
\mathcal P\subseteq\mathcal R\subseteq\mathcal R_{\mathrm{seq}}\subseteq\mathcal C,\qquad
\mathcal R_{\mathrm{seq}}\cap\mathcal C_{\min}=\mathcal P\cap\mathcal C_{\min}.
$$

For nonnegative price vector $p$, let $L_b(p)$ denote the infimum of expected weighted word lengths among admissible policies at precision $b$, and let $\mathcal F_p$ be the minimizing face of the cut polyhedron. Corollary 2.5 proves

$$
\liminf_{b\to\infty}\frac{L_b(p)}b=\min_{a\in\mathcal C}p^\top a
\quad\Longleftrightarrow\quad\mathcal F_p\cap\mathcal P\ne\varnothing.
$$

For a nonsingular Gaussian pair in $\mathbb R^{2m}$ with $\Gamma$ and $\Gamma-I$ invertible, set

$$
d=\max_{t\in\mathbb Q}\dim_{\mathbb R}\ker(\Gamma-tI).
$$

Corollary 3.1 identifies the additional sum constraint $\sum_i a_i\ge m+d$ for the program and gives the criterion $2d\le m$ for exact cut attainment over the entire region. Its special cases distinguish mean squared and almost-sure error under their stated maximizing-eigenvalue assumptions.

## Proof organization and verification

- [Challenge.lean](Challenge.lean) contains the independent comparison statements with their intentional statement-side placeholders. [Statement.lean](Statement.lean) defines the model and all exact target types. [Solution.lean](Solution.lean) supplies the three complete theorem bodies and imports the proven helper modules. Compile the comparison and proof modules in separate environments because they declare the same public names.
- [Graph](Solution/Graph.lean), [Channels](Solution/Channels.lean), and [Experiment](Solution/Experiment.lean) implement the graph quotient, measurable local encoders, independent private seeds, and loss models. [CutBound](Solution/CutBound.lean) establishes the universal outer bounds.
- [Program](Solution/Program.lean), [Weights](Solution/Weights.lean), [DimensionTest](Solution/DimensionTest.lean), and [Pencil](Solution/Pencil.lean) implement the eight weights and rank tests for all relevant rational subspaces. [Achievability](Solution/Achievability.lean) supplies exact-code constructions, while [Minimal](Solution/Minimal.lean) establishes the minimal-cut converse.
- [Algebraic](Solution/Algebraic.lean) handles bounded overhead for real algebraic graph data. [SpectralResult](Solution/SpectralResult.lean) specializes the model to the rational-eigenspace criterion. [Foundations.lean](Foundations.lean) defines the ten proved representation interfaces.
- The independent semantic statement review passed all three full targets. Fresh separate builds and structural expression comparisons matched the exact three original theorem types. The local Lean checker, verified-mode local Con-Ron, and NanoDa replayed the same proof export successfully. See [Verification](VERIFICATION.md) for the scope and exact machine-check evidence; the live badge reports separate official protected verification.

## Reproduce the Lean build

Use the Lean/Mathlib pins in [lean-toolchain](lean-toolchain), [lakefile.toml](lakefile.toml), and [lake-manifest.json](lake-manifest.json). Build from this directory with the pinned dependencies available.

~~~sh
sha256sum -c SHA256SUMS
sha256sum -c PROOF-SOURCES.sha256
lake build Solution Foundations
lake build Challenge
~~~

The [Comparator configuration](comparator.json) fixes the three comparison names and axiom whitelist. [Env](Env) contains a separate environment check. The scientific manuscript and independent computational checks remain in the repository root and its original reproducibility archive.

## Citation and licensing

Haibo Lu, *When are cuts sharp for three Gaussian sensors?*, Shanghai Institute of Technology, December 2026.

The original Lean code under this directory is available under Apache-2.0. See [NOTICE](NOTICE), [LICENSE](LICENSE), and [the repository license scope](../LICENSE-SCOPE.md). The manuscript and corresponding source retain their CC BY 4.0 terms; third-party libraries and tools retain their own licenses and authorship.
