# When are cuts sharp for three Gaussian sensors?

[![Official mechanical verification CI](https://github.com/h-lu/three-gaussian-sensor-cut-sharpness/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/h-lu/three-gaussian-sensor-cut-sharpness/actions/runs/52073766996)

**Formalization scope:** Theorem 2.4, Corollary 2.5 and Corollary 3.1: all three selected principal statements passed official verification. [official run](https://github.com/h-lu/three-gaussian-sensor-cut-sharpness/actions/runs/52073766996).

**Haibo Lu · Shanghai Institute of Technology**

**[Read the paper (PDF, 43 pages)](main.pdf)** · [LaTeX source](main.tex) · [Reproducibility archive](three-gaussian-sensors.zip)

## Research question and significance

When independent encoders observe correlated Gaussian data, classical information-theoretic cut bounds are unavoidable. But can these bounds actually be attained by local binary prefix codes without feedback? The answer determines whether an information relaxation correctly predicts the operational communication cost in a one-decision networked control problem. This work characterizes the boundary of cut attainment for three sensors, where linear dependence and arithmetic structure matter even if all cut ranks agree.

The source ZIP contains [main.tex](main.tex) and the files needed for an offline rebuild. Run `make -s paper` in the extracted directory to produce `main.pdf`. The [statement index](results/artifacts.txt) gives the locations in that PDF. The proofs use no numerical conjecture.

## Reading the result

Each sensor sends one binary prefix word from its own reading of the same Gaussian sample. No encoder hears another encoder or receives feedback. At mean squared error at most $2^{-2b}$, the rates here are coefficients of $b$ in expected word lengths.

**Theorem 2.4 and Corollary 2.5** decide exactly which coordinatewise minimal points of the cut region are attainable, when the entire cut region is attainable and when its minimum cost is sharp for a specified nonnegative price vector. The program is sufficient everywhere and also necessary if any one budget is zero or at least the local reading dimension. Elsewhere a failed test alone can leave the answer open, as the interior example (3.5) shows. The model allows singular observations and private randomization.

Exact real algebraic descriptions of the graph suffice to compute the rank inequalities. Testing prices also requires exact cost comparisons, available for algebraic prices. The general input parser accepts rational matrices, budgets and prices. A separate program implements one quadratic example.

**Assumptions for the examples and control comparison below.** The readings are $X,Y,X+Y$ and the target is $X+\Gamma Y$. The matrices $\Gamma$ and $\Gamma-I$ are invertible. The Gaussian pair $(X,Y)$ has positive definite joint covariance. The two vectors may be correlated. The triple of readings is singular because its third component is the sum of the first two.

* **Proposition 2.6 and Corollary 3.1** give different exact regions with the same cut ranks. For diagonals $(2,3,4)$ and $(2,2,3)$, singletons have rank zero and all larger cuts have rank three. The minimum total expected lengths are $(9/2)b+O(1)$ and $5b+O(1)$, respectively. The second converse uses (2.14) with $\rho=2$. The extra coefficient in that bound is $\min(2,\rho)$ under mean squared error and $\rho$ under an almost sure error bound.
* **Proposition 3.2 and the base-13 code** bound the corresponding minimum for scalar $\Gamma=3$ between $(21/13)b-O(1)$ and $(3-\log_{13}16)b+O(1)$. Its exact leading value remains open.
* **Section 2.2** treats one control decision, $T=1$. At unit prices both diagonal cases give 3 for the nested information coefficient and $9/2$ for the optimized seven-cut coefficient in (2.5), whether conditioned on outside words or outside readings. Optimizing the information quantities permits arbitrarily long words with finite mean. The operational cost charges each transmitted bit. For the second diagonal it exceeds (2.5) by $b/2+O(1)$.

Sections 4–7 prove the minimal-point converse. Section 8 treats zero prices and boundary budgets. Theorem 9.1 distinguishes exact rational-linear computation on formal copies from actual local words on one sample. Its bounded additive overhead applies to algebraic graph data.

## Lean formalization of the three principal results



The [Lean 4 development](formalization/README.md) contains complete proofs of the full three principal statements as printed in the 43-page manuscript. The proof source comprises **214 files (19,352 lines)**. The exact theorem types passed independent semantic review and separate fresh Challenge and Solution builds; each proof depends only on `propext`, `Quot.sound` and `Classical.choice`. Direct Lean, local Con-Ron (verified mode) and NanoDa successfully replayed the same proof export. The CI badge tracks the separate protected workflow.

### Theorem 2.4 — eight-weight program and all minimal cut budgets

([Lean theorem](formalization/Solution.lean#L21).) Let $\mathcal R$ denote the full attainable normalized expected-length region, $\mathcal R_{\mathrm{seq}}$ its sequential analogue, $\mathcal C$ the seven-cut outer region, and $\mathcal P$ the eight-weight linear program. If $r(S)$ is the dimension of the target variation allowed with every observation outside $S$ fixed, the cut inequalities take the form $\sum_{i\in S}a_i\ge r(S)$ for the nonempty sensor subsets.

The theorem establishes

$$
\mathcal P\subseteq\mathcal R\subseteq\mathcal R_{\mathrm{seq}}\subseteq\mathcal C,
\qquad
\mathcal R_{\mathrm{seq}}\cap\mathcal C_{\min}=\mathcal P\cap\mathcal C_{\min}.
$$

The equality on minimal points is valid for arbitrary centered Gaussian vector observations, including singular joint support. Sequential feasibility also implies membership in $\mathcal P$ when at least one coordinate is zero or at least the dimension of its local reading. Every program point admits deterministic local prefix codes with uniform pointwise error at most $2^{-b}$. For algebraic graph data the additive overhead in expected word length is bounded.

### Corollary 2.5 — operational cost and exact cut sharpness

([Lean theorem](formalization/Solution.lean#L37).) The full operational region equals the cut region if and only if all vertices of $\mathcal C$ belong to $\mathcal P$. For a nonnegative price vector $p$, let $L_b(p)$ be the infimum of total weighted expected word lengths at precision $b$, and $\mathcal F_p$ the set of cut-budget minimizers. The theorem determines

$$
\liminf_{b\to\infty} \frac{L_b(p)}{b}=\min_{a\in\mathcal C}p^\top a
\quad\Longleftrightarrow\quad
\mathcal F_p\cap\mathcal P\ne\varnothing.
$$

This covers zero prices as well as positive ones. If the intersection is nonempty, the full normalized-cost limit exists and equals the cut minimum; otherwise the lower limit is strictly greater.

### Corollary 3.1 — rational eigenspaces and the strict price gap

([Lean theorem](formalization/Solution.lean#L55).) For observations $X,Y,X+Y$ of a nonsingular Gaussian pair and linear target $X+\Gamma Y$, with $\Gamma$ and $\Gamma-I$ invertible, write

$$
d=\max_{t\in\mathbb Q}\dim_{\mathbb R}\ker(\Gamma-tI),
\qquad X,Y\in\mathbb R^m.
$$

The program adds the inequality $\sum_i a_i\ge m+d$ to the cut polyhedron. Among each permutation of $(u,m-u,m-u)$ for $0\le u\le m/2$, exactly those satisfying $u\le m-d$ are attainable. The cuts are exact for the entire region if and only if $2d\le m$; otherwise the unit-price normalized lower limit strictly exceeds $3m/2$. The theorem also proves the stated full-region equalities under the special rational-eigenvalue conditions, distinguishing the mean-squared and almost-sure error regimes.

For the diagonal matrices $\operatorname{diag}(2,3,4)$ and $\operatorname{diag}(2,2,3)$, the raw cut ranks coincide but the maximal rational eigenspace dimensions differ. The criterion explains the genuine information-theoretic obstruction that cut ranks alone cannot detect.

Further details on the operational encoding definitions, proof structure, and clean build commands are in [the Lean README](formalization/README.md). [Verification](formalization/VERIFICATION.md) records the local kernel evidence and [Comparator configuration](formalization/comparator.json) fixes the three exact target names.

## Rebuild and check

The original numerical and manuscript reproduction archive remains byte-for-byte unchanged. Its embedded README and source manifest are the frozen paper release. Reproduce it in a separate working directory so the original archive stays immutable while this repository README documents the later Lean formalization.

~~~sh
sha256sum -c SOURCE.sha256
mkdir -p paper-replay
unzip -q three-gaussian-sensors.zip -d paper-replay
cd paper-replay/three-gaussian-sensors
sha256sum -c SOURCE.sha256
make -s verify
make -s package
make -s check-archive
~~~

The extracted source archive has one top-level directory named `three-gaussian-sensors` and contains the original paper inputs and seven reference reports. The verification target typesets the paper in three passes, regenerates the exact calculations, and checks all reports byte for byte. Packaging and archive replay in the extracted directory regenerate and verify the original scientific package. For the manuscript alone use `make -s paper`. For the numerical and symbolic programs alone use `make -s checks`. The separate Lean build instructions are above.

The reference environment used Python 3.14.4, SymPy 1.14.0, mpmath 1.3.0 and pypdf 6.18.0. The Python packages are listed in [requirements.txt](requirements.txt). Other tools were GNU Make, Bash, `cmp`, `sha256sum`, pdfTeX 1.40.28 from TeX Live 2025/Debian, and Poppler 26.01.0 (`pdftotext` and `pdffonts`). LaTeX requires the AMS article class, Latin Modern fonts, geometry, AMS math packages, mathtools, microtype and hyperref. The Makefile fixes timestamps, time zone and Python hash seed and uses no shell escape or network access. Different toolchains may change typesetting, PDF bytes or witness choices. Use `PYTHON=/path/to/python` as a make variable to select an interpreter.

## Inspect the computations

~~~sh
python3 code/criterion.py --input examples/diagonal223.json --audit
python3 code/prefix.py --input examples/diagonal234.json --bits 24
python3 code/quadratic.py
~~~

[The computational guide](code/README.md) gives the exact input convention, algorithms, decoding estimates and limitations. [The certificates](results/certificates.json) include cuts, stronger bounds, vertices, prices, rate tests, binary words and reconstructed targets. All tests are finite. They do not estimate Gaussian expectations by sampling.

## Use of AI

OpenAI Codex (GPT-6.3 Astra) was used extensively to assist in developing and checking mathematical arguments, searching the literature, preparing and revising the manuscript, and preparing and running reproducible computational materials. The mathematical conclusions are based on the arguments presented in the paper. The author takes responsibility for the manuscript.

## License

The manuscript is licensed under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/). The original Lean formalization code is licensed under Apache-2.0; see [LICENSE-SCOPE.md](LICENSE-SCOPE.md).
