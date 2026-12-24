# Three-dimensional concentration at a growing order

Take the first $m$ odd primes. On a random volume-one three-dimensional
torus, sample one independent uniform point of each of those exact
orders. Count the signed sums within a ball of volume $x/M$ at the
origin, with no translation, identifying opposite signs. There are
$M=2^{m-1}$ labels. If $Y$ labels hit, $(Y)_r$ counts ordered
$r$-tuples of **distinct** hits.

## What changes at $2/e$?

How much independence does the rate need? The
[stability and counterexample theorem](three-universality-v17.md)
locates a sharp scale for the number of unobserved marks. The
[larger finite amplification](three-amplification-v17.md) comes within
a logarithmic factor of the fixed-plane bound.

Let $m\to\infty$ with $2^{r-1}/(m\log m)\to\lambda\in(0,\infty)$.
At $x=1$ the factorial moment tends to one below $2/e$ and grows
exponentially above it. The exponential rate for every fixed $x>0$ is
$$
      \lim \frac1m\log\mathbb E(Y)_r
                       =\max(0,\log(\lambda/(2/e))).
$$
In the plane partial alignment wins first. Here the exceptional term
comes from a short plane on which **every** label hits.
At the critical ratio, put $P_m=\prod_{i\le m}p_i$ over the odd primes.
For some $c>0$ the two terms are
$$
 \mathbb E(Y)_r=x^r+O(e^{-cm})+
 (1+o(1))\frac{63(\pi^2+16)x^2}{32\pi^4}\frac{M^{r-2}}{P_m}.
$$
One more prime at fixed $r$ changes the ratio of the two leading
terms by a factor tending to $1/e$ at the boundary. There are
infinitely many finite subsequential limits at $x=1$.

| Question | Where to check |
|---|---|
| How can a single bound allow every shape? | [Interval cuts and decreasing prime costs](three-threshold.md) |
| Why is the ordinary term $x^r$? | [Distinct rows, primitive grids and the threshold theorem](three-law.md) |
| What excludes intermediate configurations? | [The saving below full rank and the complete window](three-window.md) |
| Where does the geometry enter? | [Two successive minima and three independent uniforms](three-minima.md) |
| What survives on Gross lattices? | [Effective comparison, assumptions and sample weights](three-transfer.md) |

## From shapes to marked lattices

Both use [Pham, Theorems A and B](https://arxiv.org/pdf/2611.18167#page=4)
for geometric supersingular isomorphism classes with either uniform
or normalized inverse-automorphism weights. Lengths on a Gross lattice
are divided by $(2p)^{1/3}$. The results are about these samples.

* The two shortest independent lengths $s,t$ of the **actual normalized
  lattice** have a limiting joint probability
  $(3a^4 b^2/2-a^6)/\zeta(3)$ for $s\le a,t\le b$, $0<a\le b$,
  $ab^2\le1$. [Equation (6)](three-transfer.md) gives a relative
  estimate even for certain shrinking thresholds. Given $st^2\le1$,
  the limiting variables $(s/t)^2,(st^2)^2$ and the unsigned
  normalized inner product in [Theorem 2](three-minima.md) are
  independent uniforms.
* For the moment law the lattice is sampled as above, then the
  prime-order points are sampled **independently on that lattice**.
  Take $m\le(\kappa/(d+1)-\epsilon)\log_2 p$ with the Sobolev order
  $d$ and saving $\kappa$ of Pham's theorem. The threshold and the
  critical expansion hold in this two-stage experiment. Equidistribution
  of shapes does not prescribe marks selected by an arithmetic rule.
* A [population-wide choice](three-selection.md) preserves the law
  under a sample-size condition that is sharp for the perfect-score
  profile at every fixed positive radius parameter. A [local rule](three-phase.md)
  reads the smallest norm and works in a shorter range. Choosing
  all points on [one shortest axis](three-axis.md) destroys the threshold.

The arithmetic statements use the two specified laws on geometric
classes. Equal weight on order types would be a separate question.
The [higher-dimensional extension](higher-plane-v15.md) and
[small successive minima](higher-minima-v15.md) concern Haar lattices.

## Formal checks and their limits

These are paper proofs with selected steps checked in Lean.
The [primitive-frame average](https://arxiv.org/pdf/2211.05454#page=7)
and Pham's theorem are external mathematical inputs. The count over
prefixes, sieve, asymptotics and effective smoothing still require
paper arguments.

| Lean files | What they check |
|---|---|
| [Rates](../../../lean/GrossCrossings/Directional/ThreeRates.lean), [switch](../../../lean/GrossCrossings/Directional/ThreeSwitch.lean), [threshold](../../../lean/GrossCrossings/Directional/ThreeGamma.lean) | Integrals, maximum at a switching endpoint, sign of the final exponent and exact threshold |
| [Vanishing](../../../lean/GrossCrossings/Directional/ThreeVanishing.lean) | Integral values of small linear forms, invertible matrices and coprime denominators |
| [Reduction](../../../lean/GrossCrossings/Directional/ThreeReduced.lean) | Minima of a generated plane and four ordered minimizing pairs under strict reduction |
| [Frame integral](../../../lean/GrossCrossings/Directional/ThreeFrameIntegral.lean), [curved region](../../../lean/GrossCrossings/Directional/ThreeUniformBox.lean) | Integrations after the frame density is given, including normalized products of interval lengths |
| [Minima transfer](../../../lean/GrossCrossings/Directional/ThreeMinimaTransfer.lean) | Weak convergence and boundary hypotheses imply convergence of the joint and conditional probabilities |
| [Planar cusp](../../../lean/GrossCrossings/Directional/SignFiberCuspArea.lean) | Hyperbolic area on the modular domain, shortest length and change of coordinates including shear for the [earlier planar result](concentration-guide.md) |

The planar calculation starts from upper-half-plane volume. Identifying
it with the pushforward of quotient Haar probability and proving the
unrestricted tail in Lean remain open tasks. No priority claim or
independent external peer review is implied.

The [interval inequality](../../../lean/GrossCrossings/Directional/ThreeDelta.lean)
holds for finite independent menus of nonnegative monotone curves.
[Simultaneous weights](../../../lean/GrossCrossings/Directional/ThreeWeights.lean)
take second moments as input. The [atom obstruction](../../../lean/GrossCrossings/Directional/ThreeAtoms.lean)
and [two consecutive orders](../../../lean/GrossCrossings/Directional/ThreeRatio.lean)
use different asymptotic hypotheses. See also the [uniform upper
bound at the fourth coefficient](prime-values-v15.md). Infinite prime
outputs at a specified coefficient remain open.

## Replay

From the repository root, using Python's standard library and the
pinned Lean toolchain, run

~~~sh
python3 -B -O paper/directional/pairs/check_three_law.py
python3 -B -O paper/directional/pairs/check_three_minima.py
python3 -B -O paper/directional/pairs/check_three_marks.py
python3 -B -O paper/directional/pairs/check_three_selector.py
python3 -B -O paper/directional/pairs/check_higher_minima.py
python3 -B -O paper/directional/pairs/check_prime_values_v15.py
cd lean
lake build
lake env lean -DwarningAsError=true Audit.lean
~~~

The [first check](check_three_law.py) enumerates 16,170 normal-coordinate
patterns on special diagonal examples, checks orders 2 through 6,
and compares the envelopes. The [second](check_three_minima.py)
checks 99 integrals and four lattice examples including boundary ties.
At $p=59$ the [menu check](check_three_marks.py) includes 1,102,608
tuples per form for orders 3, 5 and 7. The [selector](check_three_selector.py)
minimizes a smaller objective with six equally weighted types and three
equally weighted scores, giving $124985/2923362$. The [flag check](check_higher_minima.py)
compares 11,844 flags and the [sieve check](check_prime_values_v15.py)
verifies 192 local averages. These are finite tests only.
