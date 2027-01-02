# Lens spaces • what the equations decide

For a fixed odd prime $p$, how much can reduced topological complexity increase between consecutive lens spaces? There are two different results here. The jumps are unbounded for the actual spaces. For a finer obstruction, one can also say exactly which ranks survive the integral and reduced-power tests. The second answer determines the limits of this particular test.

## The spaces

Write $T_p(m)=\mathrm{TC}(S^{2m+1}/C_p)$ for the scalar action with the reduced convention, and $J_p(A)=T_p(p^A)-T_p(p^A-1)$. For $b=1+p^2j$, $j\ge0$, the [geometric proof](lens-unbounded-v50.md) and [quantitative Lean theorem](../lean/GrossCrossings/Directional/LensRay46Growth.lean) give

$$
J_p((2p-1)b)\ \ge\ 2(p-1)b+2.
$$

The [mean of the signed jumps](lens-jump-rate-v52.md) over all $1\le A\le N$ tends to infinity. The exponents for which $J_p(A)>2(p-1)A/(2p-1)$ have lower natural density at least $1/((2p-1)p^2)$. These statements about motion planning are formalized independently of the relative Euler calculation below. For the earlier question of strict increase see [the preceding guide](lens-results-v51.md).

## The exact range of the relative Euler tests

Fix $Q=p^A$, $A\ge0$. In the ring $R=\mathbb Z[x,y]/(x^Q,y^Q)$, let $z=x+y$. At complex rank $k\ge Q$ ask for integral forms $F,G$ of degree $k-1$ with

$$
p(xF+yG)=z^k,\qquad
H(x+x^p t,y+y^p t)=(1+z^{p-1}t)^k H(x,y)\pmod p
\quad(H=F,G).
$$

The second equality compares every coefficient of $t$ in $(R/pR)[t]$. Both tests use the same integral pair. The [classification](../lean/GrossCrossings/Directional/LensPolyFull56.lean) is

$$
\text{a pair exists}\quad\Longleftrightarrow\quad
 A\le2\quad\text{or}\quad (A\ge3\ \text{and}\ k>2Q-p^{A-1}-p+1),
\qquad k\ge Q.
$$

| $p$ | $Q$ | First admissible rank $k\ge Q$ with a solution | Last failure in this range |
|---|---|---|---|
| 5 | 25 | 25 | none |
| 3 | 27 | 44 | 43 |
| 5 | 125 | 222 | 221 |
| 7 | 343 | 632 | 631 |

[The construction at the square](lens-square-v55.md) and [the stopping-point proof](lens-stop-v53.md) explain both directions. An obstruction at the cube is the first possible one in the range $k\ge Q$. Below $Q$ the pure term $x^k$ by itself rules out the integral identity. Lean proves impossibility separately there, without matching individual coefficient rows.

### How the polynomial check works

At each fixed homogeneous degree $d$, use $X^n$ for $x^ny^{d-n}$. Compare the coefficients with $n\le d$, $n<Q$ and $d<n+Q$. The degree accompanies the polynomial at every step. Setting $y=1$ in the quotient would otherwise lose the truncation condition.

Lean quantifies over polynomial representatives. For $k\ge Q$, discard all terms with $X$-exponent at least $Q$. Every remaining term homogenizes to degree $k-1$. Terms below $k-Q$ have $y$-exponent at least $Q$, which can only increase under the substitutions and multiplications in the test.

* [Total substitution](../lean/GrossCrossings/Directional/LensPolySub56.lean) forms the two polynomials in $t$ with coefficients in $\mathbb F_p[X]$. [Coefficient extraction](../lean/GrossCrossings/Directional/LensPolyTotal56.lean) derives the Cartan sum by expanding each input monomial.
* [The equivalence](../lean/GrossCrossings/Directional/LensPolyBridge56.lean) packs and unpacks the signed integral lists. At $X^{Q-1-i}$ the sign is $(-1)^i$. The integral equation uses the adjacent entry $f_{i+1}$, which has the opposite sign.
* [The quotient](../lean/GrossCrossings/Directional/LensMVClass57.lean) identifies pairs differing by $(pyH,-pxH)$ in the truncated ring. The test descends to this quotient. [The equality criterion](lens-mv-v58.md) recovers the ambiguity from the absolute image and the two reductions, with two extra integer coordinates at $k=Q$.

### What this leaves open

The [topological argument](lens-axial-v48.md#2-integral-lifting-and-separate-power-equations) uses a section to obtain a relative Euler class with the required identities. The [two-radius extension](lens-cone-v59.md) constructs the section on a quotient model in Lean. The identification of relative cohomology with the algebraic presentation, the Thom calculation and naturality of reduced powers remain on paper. In Lean, `SectionClass` is an explicit hypothesis for that implication. In a forbidden rank its truth would already rule out a section. The [planner equivalence](lens-section-v52.md) and the algebra do not discharge that hypothesis.

In particular the deduction of $T_5(124)\ge442$ and $J_5(3)\le59$ is conditional in Lean. A solution at $k=222$ does not decide existence of a map into the target of dimension $443$.

The [finite detection threshold](lens-all-v52.md), [substitution symmetry](lens-symmetry-v52.md) and [fluctuation law](lens-clt-v51.md) concern a separate arithmetic test. Its [Brown–Peterson interpretation](lens-direct-bp-v49.md) is a paper argument.

## Reproduction

From the repository root, use Python 3.10 or later with assertions enabled.

~~~sh
python3 -B paper/lens-cartan-check-v53.py
python3 -B paper/lens-cartan-rank-v54.py
python3 -B paper/lens-square-check-v55.py
python3 -B paper/lens-mv-check-v57.py
~~~

The first checks 11,344 coefficients of the rank step. The second uses independent elimination on 196 systems, checking a lifted integral solution or a row combination giving $0=1$. The last two check 15,912 power coefficients and 28,670 changes of representatives. These are finite cross-checks.

From `lean/` use the pinned toolchain.

~~~sh
lake build
lake env lean -DwarningAsError=true Audit.lean
~~~

The root imports the module audits for [stopping and advancement](../lean/GrossCrossings/Directional/LensAudit52.lean), [small exponents](../lean/GrossCrossings/Directional/LensAudit53.lean) and [polynomials and representatives](../lean/GrossCrossings/Directional/LensAudit54.lean). They reject new axioms and theorem dependencies outside `propext`, `Classical.choice` and `Quot.sound`. An explicit premise is part of a theorem's type and remains visible even when this audit succeeds.

## A separate digit statistic

The [two offsets of the arithmetic threshold](lens-gamma-v60.md) have exact congruence tests and computable limiting frequencies. For example, the smaller offset occurs with frequency about 28.30% at $p=3$. This statistic concerns the digit formula, independently of the geometric jump bound.

## Two paper arguments beyond the Lean checks

- [Stationary motion on weighted lens spaces](lens-stationary-v61.md) compares the diagonal covering, ordinary and monoidal topological complexity, and the category of the diagonal cofiber. The borderline case has covering genus equal to the dimension in the reduced convention.
- [Transcendence of the two frequencies](lens-gamma-transcendence-v62.md) uses strict record values of shifted digit sums and the Adamczewski–Bugeaud criterion. A [separate rational check](lens-gamma-density-v62.py) tests the first 100 digits.
