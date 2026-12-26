# Computational guide

All paths below are relative to the directory containing `main.tex`. Matrix operations use exact rational arithmetic. The general results for arbitrary real coefficients are proved in the paper. The matrix parser accepts rational data. A separate implementation treats one quadratic field.

## Input and output

Each row is a linear form in a common latent vector. Its covariance can be any nonsingular Gaussian covariance. The three blocks in `readings` may have different sizes and may contain redundant, zero or repeated rows. Every target row must belong to the span of the reading rows. Give `[]` for an empty block. Use integers or quoted rational strings with a common row width. JSON floating-point entries are rejected. Here is the example from `examples/edge.json`.

~~~json
{
  "readings": [[[1, 0]], [[0, 1]], [[1, 1]]],
  "target": [[1, 3]],
  "rates": ["1/4", "3/4", "3/4"],
  "prices": [2, 1, 1]
}
~~~

~~~sh
python3 code/criterion.py --input examples/edge.json --audit
python3 code/prefix.py --input examples/shared.json --bits 24
~~~

`rates` and `prices` are optional nonnegative triples for `criterion.py`. The first command tests the proposed rates and the minimum with those prices. The second requires `rates`. It constructs a design for a passing budget and, when `samples` are supplied, also returns the binary words and exact decoder outputs. Each sample is one latent point. The harness forms each local vector separately. The encoder interface takes only the sensor number, its own vector and the agreed precision. The decoder takes the three words and that precision.

The keys `1`, `2`, `12`, `3`, `13`, `23`, `123` denote the seven nonempty subsets. The order in arrays of sensor variables is 1, 2, 3. Numeric strings, including fractions, are exact.

| Field | Interpretation |
|---|---|
| `cuts`, `vertices` | The seven original ranks and all original vertex tests |
| `cut_region_attainable` | Theorem 2.4 and Corollary 2.5, testing the whole original region |
| `partition_gain`, `crossing_ranks` | Proposition 2.6, with the latter indexed by the sensor receiving equal readings |
| `outer_bounds`, `outer_vertices` | The strengthened polyhedron \(\mathcal C^+\) with the squared-error cap of two |
| `outer_equals_program` | If true, these bounds and the program determine the entire region. A false value leaves a gap between the two polyhedra |
| `spectral_model` | Normalized matrix, rational eigenspace dimensions and any additional rows of Proposition 3.2. Null if this form was not recognized |
| `supplied_rates` | Test of the given point. A positive certificate includes an interval for the eighth weight, its chosen value `special` (\(z_*\)) and the seven `ordinary` weights (\(z_S\)) |
| `price_test` | Coefficients for the nested information bound, the optimized cut bound, the strengthened region, the lower bounds including spectral rows and the achievable program, with the optimizing cut and program certificates |

In a rate test, `attainable` means a verified program certificate. `excluded` means a violated outer inequality or a failed program test where the converse applies. `undecided` means the general routine did not resolve that point. In particular `examples/digits.json` is decided positively by the base-13 construction in Section 3.3 even though the general routine returns `undecided`. A negative output of `prefix.py` alone means no construction by that method. In a price test, `cuts_sharp` is the exact decision in Corollary 2.5. A non-null `known_operational_leading_value` follows from matching lower and upper bounds or Proposition 8.1. Otherwise the program gives an upper bound and the displayed lower bounds need not be sharp.

The price output makes (2.5) directly checkable. Starting at zero, visit the distinct positive prices in increasing order. At each level `nested_multipliers` assigns the increase from the preceding level to the set of sensors priced at least that high. The sum of those multipliers times the corresponding ranks is `nested_information_minimum`. `cut_minimizer` gives a minimizing vertex for all seven cuts and `cut_multipliers` give nonnegative coefficients on its tight sets. The solver checks that each sensor's multipliers add to its price and the rank combination equals the cost of the vertex. At equal unit prices in `diagonal223.json` these information coefficients are 3 for the full set alone and \(9/2\) for half of each pair. The crossed-input lower bound and the actual code give 5.

## Rank calculations and optimization

`criterion.py` retains bases of the reading and target rows. For stacked reading and target maps \(G,T\), it takes the left kernel of the stack of \(G,-T\), obtaining the rows of \([A\ B]\) with \(AG=BT\). A basis of the left kernel of \(B\) gives \(D\). Ordinary intersections and the relation kernel of \([A_1\ A_2\ {-A_3}]\) give the projected spaces in Definition 2.3. For a pencil with \(c\) varying columns and \(r\) rows, the maximum rank at \(0,\ldots,\min(c,r)\) is the generic rank by the degree bound on a nonzero maximal minor. For positive generic rank, every drop at a finite rational parameter lies among the rational roots of one such nonzero minor. The program also tests the vertical line \(\mathbb Q(0,1)\). Irrational parameters are outside the test. For instance, \(tI-\left(\begin{smallmatrix}0&2\\1&0\end{smallmatrix}\right)\) drops rank at \(\pm\sqrt{2}\).

For a partition, the code uses intersections of \(\operatorname{im}B\) with the sums of the chosen local images. For the crossing rank at sensor \(k\), it projects the solutions of
\[
 A_i u+A_k z=B t,\qquad A_j w+A_k z=-B t
\]
onto \(t\). `checks.py` has another calculation in the original latent coordinates, before passing to graph equations.

The spectral test requires positive target rank \(m\) and invertible \(m\)-by-\(m\) matrices \(D A_i\). Write \(C_i=A_i(D A_i)^{-1}\). In the coordinates \(X=D A_1 x_1\), \(Y=D A_2 x_2\), the relation \(D A x=0\) gives \(-D A_3 x_3=X+Y\). The target then satisfies
\[
 Bv=(C_1-C_3)X+(C_2-C_3)Y.
\]
When the two coefficients and their difference have column rank \(m\), the code solves \((C_1-C_3)\Gamma=C_2-C_3\). This uses only fixed changes of basis. For an arbitrary nonnegative budget put \(A_0=\sum_i a_i\) and use the normalized slacks \(s_i=(A_0-a_i-m)_+\) of Section 3.4. Their sum is \(S_0=\sum_i s_i\), and \(t_0=\min_{i\ne j}(s_i+s_j)\). Only after imposing all three pair cuts can we drop the positive parts and use
\[
        S_0=2A_0-3m,\qquad t_0=\min_i(A_0+a_i-2m).
\]
For a rational eigenvalue \(t\), use \(p,q,d_t,c_n\) as in Proposition 3.2. Expanding the minima on the cut region gives the following two rows for each \(i\).
\[
  2pq A_0+a_i\ge 3pqm+d_t,\qquad
  (2+h)A_0+(1+h)a_i\ge(3+2h)m+d_t,\qquad h=c_p+c_q .
\]
The program skips these rows when \(2d_t\le m\), since the pair cuts already imply them. At most one rational eigenvalue can have \(2d_t>m\).

The program is solved as in Appendix B. The ten price directions give intervals. On failure the program records a constant contradiction or incompatible endpoints. On success it mixes at most four greedy solutions. `--audit` tests the returned weights on all \(128\cdot3=384\) reduced rank inequalities and the three local demands. An arbitrary price is minimized by checking the breakpoints of the seven greedy prefixes. Linear lower bounds are optimized by enumerating vertices.

`exact_lp.py` separately solves the 384-row program with rational simplex arithmetic. This check shares the rank table with the interval solver. For feasibility it maximizes a common slack after a constant shift so that the origin is feasible. It validates the primal and dual inequalities and equality of values in the original formulation for every solve. The equivalence for all inputs is mathematical, independent of this finite comparison.

## Rational reports implemented by binary words

`prefix.py` keeps a fixed subset of the original rows at each sensor and uses all original target rows in the accuracy check. Write \(x\) for the retained reading vector. Suppose the selected rational weights have common denominator \(l_0\), with \(n\) projected columns after multiplying by \(l_0\), counting each occurrence of type \(*\) twice. The code tries small integer combinations of the allowed generators at successively larger multiples of \(l_0\), with fixed seed 41072. The trial is accepted only after exact rank checks. At multiplier \(n^2+1\), Lemma 9.2 guarantees a nonzero maximal minor polynomial of degree at most the new column count \(N\). If needed the final search tests the grid \(\{0,\ldots,N\}\) in every parameter, which cannot be contained in the zero set by univariate interpolation in succession. This fallback can be extremely large. For no projected columns the code uses one layer. No search or randomness is required during transmission.

For the resulting \(l\) layers the implementation verifies an integer identity of the form
\[
      C\begin{bmatrix}E\\I_l\otimes H\end{bmatrix}
       =d_0(I_l\otimes J),\qquad Hx=0,\quad Jx=zv .
\]
Here \(E\) has rows supported on individual sensors across layers, and \(z,d_0\) are positive integers. The input columns of the joint stack are ordered by layer, then by sensor and retained row. The matrices in `sensor_matrices` omit the other sensors' zero columns. The columns of `decoder_matrix` index the stack's rows, first reports in sensor order, then relations in layer order.

Write \(h_K\) for the maximum absolute row sum of an integer matrix \(K\), taking zero for an empty matrix. Choose the least integer \(g\ge0\) for which
\[
         z^2 2^{2g}\ge \sum_r\|J_{r,\cdot}\|_1^2 .
\]
For precision \(b\), take \(Q=2^{\max(1,\lceil(b+g)/l\rceil)}\), \(w_j=\lfloor Q^j x\rfloor\) for \(0\le j\le l\), and stack \(w_1,\ldots,w_l\) into \(w\). Each sensor sends the following entries in one prefix word.

1. Send its part of \(w_0\) using the positive integer \(1+2n\) for \(n\ge0\) or \(-2n\) for \(n<0\), followed by Elias gamma coding of that integer. If the binary expansion has width \(d_{\rm bin}\), prepend exactly \(d_{\rm bin}-1\) zeros.
2. Send its entries of \(w\) modulo \(2h_H+1\), omitting these fields if the modulus is one.
3. Send its rows of \(Ew\) modulo the first odd integer \(M\ge 2\max(1,h_J)Q+1\) coprime to \(d_0\). A suitable integer occurs within \(2d_0\) of the starting point by taking a number congruent to one modulo \(2d_0\).

Residues use fixed binary widths. The number of signed integers and all widths are fixed by the design and \(b\). A sensor with no retained row sends the single bit 0. The Gaussian integer parts have bounded expected lengths.

Each \(Hw_j\) has magnitude at most \(h_H\) in maximum norm. Centering its residues recovers it exactly. The identity and the inverse of \(d_0\) modulo \(M\) give each \(Jw_j\) modulo \(M\). The decoder knows \(Jw_0\). Since
\[
           \|Jw_j-QJw_{j-1}\|_\infty\le h_J(Q-1)<M/2,
\]
successive centering recovers \(Jw_l\). The estimate \(Jw_l/(z Q^l)\) has squared Euclidean error at most \(\sum_r\|J_{r,\cdot}\|_1^2/(z Q^l)^2\le2^{-2b}\). With \(s_i\) reports the expected length is \((s_i/l)b+O(1)\). The design and all local symbols are computed without feedback.

## A real quadratic field

`quadratic.py` implements the example in Section 9 with \(X,Y,X+Y\) and \(X+\sqrt2\,Y\). It uses exact pairs \(a+b'\sqrt2\) of rational numbers for the test points, including comparisons and floors. The following estimates hold for all real inputs. A bar denotes the other real embedding.

Let \(k=\lceil(b+4)/2\rceil\), \(Q=2^k\), \(\beta=1+\sqrt2\), and \(u\) the largest nonnegative integer power of \(\beta\) at most \(Q\). Both \(u\) and \(u^{-1}\) lie in \(\mathbb Z[\sqrt2]\), and \(Q/\beta<u\le Q\). For a local reading \(y\), set
\[
        P(t)=\lfloor t/2\rfloor+\sqrt2\lfloor t/(2\sqrt2)\rfloor,
        \qquad w(y)=u^{-1}P(u Q y).
\]
The basis rounding errors in both embeddings of \(P(t)\) relative to \((t,0)\) are less than \(\beta\). Thus
\[
         |w(y)-Q y|<6/Q,\qquad |\overline{w(y)}|<3Q .
\]
Write \(w_1=a+b'\sqrt2,\ w_2=c+d\sqrt2,\ w_3=e+f\sqrt2\). The signed integer part is followed by both coefficients modulo 61, then one local report modulo \(16Q+1\). These reports are \(a,d,e+f\), one from each sensor. The fixed suffix length is \(12+k+5\) bits.

For \(R=w_1+w_2-w_3\), both embeddings of \(uR\) have magnitude less than 27 because the bounds are \(18u/Q\) and \(9Q/u\). Each of its integer coefficients has magnitude below 27. Multiplying the relation residues by \(u\), centering modulo 61 and multiplying back by \(u^{-1}\) recover \(R=R_a+R_b\sqrt2\) exactly. The decoder knows the coefficients of
\[
      W=w_1+\sqrt2\,w_2=(a+2d)+(e+f+R_a+R_b-a-d)\sqrt2
\]
modulo \(16Q+1\). Put \(t_0=Q(\lfloor X\rfloor+\sqrt2\lfloor Y\rfloor)\). Since \(Q\ge4\), one has \(|W-t_0|<4Q\) and \(|\bar W|<8Q\). Hence \(P(t_0)\) predicts the two coefficients of \(W\) to within \(6Q+1\) each. Centering the residues around these predictions recovers \(W\). The output \(W/Q\) differs from the target by less than \(6\beta/Q^2<2^{-b}\). Each rate coefficient is \(1/2\).

## What is checked

The following runs use exact arithmetic. Regression counts refer to the supplied test inputs. No run estimates an expectation over a Gaussian sample.

| Program | Checks and reference output |
|---|---|
| `criterion.py` | Two diagonal cases, four scalar budgets, three price tests and degenerate systems in [criterion.txt](../results/criterion.txt) |
| `prefix.py` | Nine rational models, 1,512 paths at six precisions through 150 bits, finite prefix tests, changed moduli and three rejected constructions in [prefix.txt](../results/prefix.txt) |
| `quadratic.py` | 1,015 paths through 500 bits, with exact recovery of 689 nonzero relation discrepancies in [quadratic.txt](../results/quadratic.txt) |
| `checks.py` | Seed 261226 gives 40 rational models, 112 vertices and 336 coded paths. The full LP checks 272 budgets and 120 prices. There are also 81 paths on a singleton instance, 36 relabelings and negative interface tests. See [checks.txt](../results/checks.txt) |
| `examples_check.py` | The six input files, separate path and rank identities, seven matrices with 123 edge tests, six transformed spectral models and the base-13 digit calculation. See [examples_check.txt](../results/examples_check.txt) and [certificates.json](../results/certificates.json) |
| `artifacts.py` | LaTeX and PDF checks and statement locations in [artifacts.txt](../results/artifacts.txt) |

The singleton calculation illustrates Proposition 6.4. On a selected 54-point subset of a grid it checks the target identity, 11,619 projected paths and 9,618 nonzero comparisons against group representatives. Changing a single target entry leaves the cut ranks unchanged and changes the augmented matrix rank from five to six.

In `shared.json` the latent coordinates are \((p_0,p,q,f,g,h,t)\), the readings are \((p_0,p+t,q,h+2t)\), \((p,f,h,t)\), \((q,g,t)\), and the target is \((p_0,p,q,f+g)\). At \((1,2,2)\) the space generated by the tight cuts has \(t=0\). The lifted \(t\)-direction subtracts twice the \(h\)-direction. A common lift and two independent occurrences then give different ranks. All eight projections in Section 7 are checked with zero and positive singleton deficit. This is a linear rank check of the construction, independent of the asymptotic entropy argument.

The separate check of `digits.json` enumerates all digit differences through three places. At two places it uses \(N=5\cdot13^2=845\). For each local set of size \(z\) the greedy translates maximize the uncovered uniform mass on \(0,\ldots,N-1\). The code checks the first-hit mean bound and the prefix quotient and remainder representation with remainder width \(\lceil\log((4N+1)/z)\rceil\). The three lists contain 75, 245 and 250 translates. This finite test uses the uniform index law. For the actual sample the covering argument in Section 3.1 before (3.2) uses each true marginal law. Equation (3.2) bounds the expected length.

For a real input each sensor sends the integer part (floor) of its **own** reading and the first covering translate for its own fractional index. In particular the third sensor uses only \(X+Y\). From the three integer parts the decoder computes the coarse carry
\[
 k=\lfloor X+Y\rfloor-\lfloor X\rfloor-\lfloor Y\rfloor .
\]
The finite test normalizes \(\lfloor X\rfloor=\lfloor Y\rfloor=0\), so in the table the third integer equals \(k\). Write \(N(X-\lfloor X\rfloor)=i+r\) and \(N(Y-\lfloor Y\rfloor)=j+s\) with indices \(i,j\) and fractional parts \(r,s\in[0,1)\). The enumeration varies the fine carry \(c=\lfloor r+s\rfloor\in\{0,1\}\) to cover all cases. It is never sent. The normalized third integer and fractional index are \(\lfloor(i+j+c)/N\rfloor\) and \((i+j+c)\bmod N\).

The program forms all three words in each of the \(2N^2=1{,}428{,}050\) cases and checks that the same triple always gives the same \(i+3j\). There are 1,034,375 distinct normalized triples. The decoder adds \((i+3j)/N\) to \(\lfloor X\rfloor+3\lfloor Y\rfloor\), giving error less than \(4/N\). The paper proves the digit argument at arbitrary precision.

In `certificates.json`, `price_design` and `price_paths` always refer to the upper bound from the eight-weight program. For the digit example this upper bound of two is strictly improved by the separate construction in the paper. The program never uses a directed-information value as an achievable message length.
