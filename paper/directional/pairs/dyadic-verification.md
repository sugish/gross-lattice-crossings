# What is the chance of one more hit?

Choose a random plane lattice and its marks **once**, as in
[the experiment](poisson-dyadic-tail.md#1-experiment-and-result).
Let $Y$ count the signed sums that hit the disk. For $m$ inputs there are
$2^{m-1}$ labels. In the first critical window, suppose
$k/m\to\theta\approx0.43555$. The answer depends on where the threshold falls.

| Given at least $n$ hits | Probability of at least one more |
|---|---|
| $2^{k-1}<n<2^k$ | $1+o(1)$ |
| $n=2^k$ | $(1+o(1))\,8\,2^{-r}$ |

A successful row with $k$ free signs holds at most $2^k$ labels.
At capacity, the next label usually requires another free sign.
Increasing the number of free signs by one halves the number of rows
and doubles the length scale. Integration contributes a factor of eight.
The combined geometric factor four multiplies a probability ratio
asymptotic to $1/2^{r-1}$. Proving the result requires controlling
the chance that several rows pass together, including when the
threshold is missed by a single hit.

## Results and scope

| Question | Paper proof | Qualification |
|---|---|---|
| How large is the ordinary tail? | [Dyadic expansion, (1)–(5)](poisson-dyadic-tail.md) | The proof uses previous estimates on regular shapes and exceptional tuples. The restricted result (5) uses only the local calculation. |
| Does the jump vary with $k/m$? | [Variable coefficient and rate](poisson-dyadic-rate.md) | For $k/m\to\alpha$ in an open neighborhood of $\theta$ the multiplier of $8\,2^{-r}$ is $d_*/d_\alpha$. The admissible width is unknown. |
| What changes with the observation window? | [Convex bodies](poisson-chord-shape.md) | In the rotation-averaged planar model the leading ordinary jump is unchanged. The separation of the two factorial-moment centers realizes every coefficient in $[3/2,3]$ in units of $\log r/\theta$. |
| Which arithmetic sample has this law? | [Gross planes](poisson-dyadic-planes.md) | Uniform retained planes of prescribed content. Fixed level first uses the earlier marked correspondence. Moving levels require quantitative comparison at the smaller tail scale. No claim about uniformly sampling pairs of orders. |
| What happens in dimension three? | [A strict majority](poisson-plane-majority.md) | With zero shift the leading contribution comes from a plane. Among strict majorities the fraction with every label hitting tends to about 3.8373%. This does not locate the full moment transition. |
| What fails when the orders share an odd prime? | [Shared vertical components](poisson-shared-prime.md) | A second collision mechanism appears. The result concerns vertical coordinates, before the horizontal disk test. |

The [previous two windows](window-verification.md) weight a sample by
the number of ordered tuples it contains. Changing the sampling rule
changes what can be inferred from a convergent moment.

The [fixed-dimensional extension and proof map](concentration-guide.md)
treats all fixed fractions, locates the first transition for decreasing
fractions and identifies a range where perfect scores carry the full
factorial moment. It also gives an explicit Lean error for the planar
restricted tail in (5), with the joint finite-grid count as input.

## Lean proof map

Start with [the jump theorem](../../../lean/GrossCrossings/Directional/SignFiberDyadicJump.lean).
It has two different levels of input.

* **coefficient** starts from a [prime-counting asymptotic](../../../lean/GrossCrossings/Directional/SignFiberPNT.lean)
  and the scaling limits, and proves the limiting adjacent coefficient
  ratio. No local central limit theorem is assumed. See the
  [finite tilt](../../../lean/GrossCrossings/Directional/SignFiberDyadicTilt.lean),
  [mean](../../../lean/GrossCrossings/Directional/SignFiberDyadicMean.lean),
  [centering](../../../lean/GrossCrossings/Directional/SignFiberDyadicSolve.lean),
  [variance](../../../lean/GrossCrossings/Directional/SignFiberDyadicVariance.lean),
  [two blocks](../../../lean/GrossCrossings/Directional/SignFiberDyadicBlocks.lean)
  and [log concavity](../../../lean/GrossCrossings/Directional/SignFiberDyadicLocal.lean).
* **central** and **variable_jump** also take the [row controls](../../../lean/GrossCrossings/Directional/SignFiberDyadicBand.lean)
  at the two thresholds. Each control includes displaced chord tests, a
  bound for duplicates, a bound on the omitted strata and vanishing
  errors **relative to its own scale**. The first conclusion includes
  the limiting conditional atom. The [interior comparison](../../../lean/GrossCrossings/Directional/SignFiberDyadicLaw.lean)
  uses two thresholds on the same scale.

The following independent pieces support those controls.

| Step | Lean boundary |
|---|---|
| Conditional row count | [Inclusive gate](../../../lean/GrossCrossings/Directional/SignFiberDyadicThreshold.lean) handles full coverage. [Chord integrals](../../../lean/GrossCrossings/Directional/SignFiberDyadicKernel.lean) evaluate the disk CDF and the fourth moment. |
| Multiple rows | [Two-row CRT](../../../lean/GrossCrossings/Directional/SignFiberDyadicCRT.lean), [overcount](../../../lean/GrossCrossings/Directional/SignFiberDyadicOverlap.lean) and [cusp integration](../../../lean/GrossCrossings/Directional/SignFiberDyadicOverlapIntegral.lean) treat the pinned external signs. |
| Other shells | [Multiplicity](../../../lean/GrossCrossings/Directional/SignFiberDyadicMultiplicity.lean) proves the deterministic saving and integrated Markov inequalities. [Finite series](../../../lean/GrossCrossings/Directional/SignFiberDyadicSeries.lean) controls higher terms and the subtraction that gives the atom. |
| Earlier moment problem | [Joint measurability and mixing](../../../lean/GrossCrossings/Directional/SignFiberDiskBridge.lean) and [uniform rows](../../../lean/GrossCrossings/Directional/SignFiberDiskUniform.lean) connect the disk calculation to the earlier moment arguments. The actual row identity and outside estimates remain inputs. |
| Arithmetic comparison | [Relative transfer](../../../lean/GrossCrossings/Directional/SignFiberDyadicTransfer.lean) separates retention from loss of hits. [Cusp dilation](../../../lean/GrossCrossings/Directional/SignFiberDyadicCut.lean) derives the latter bound under a product decomposition. |
| Other models | [Convex comparison](../../../lean/GrossCrossings/Directional/SignFiberChordBounds.lean), [the span forced by a majority](../../../lean/GrossCrossings/Directional/SignFiberPlaneMajority.lean), and [distinct labels](../../../lean/GrossCrossings/Directional/SignFiberSharedJoint.lean) cover specific finite or geometric steps. |

**Open formalization.** The formal statements do not yet derive the two
row controls from the full marked Haar experiment. In particular the
ordinary-region and exceptional-tuple estimates outside the restricted
event, the full marked measure identification and the arithmetic
equidistribution are paper inputs. The sum over all patterns of a
fixed size inside (5) is now covered in [Lean](concentration-guide.md#a-planar-result-checked-in-lean).
Checking axioms does not verify those inputs.

## Replay

From the repository root use Python 3 with the standard library.

~~~sh
python3 -B -O paper/directional/pairs/check_poisson_dyadic.py
python3 -B -O paper/directional/pairs/check_poisson_retilt.py
python3 -B -O paper/directional/pairs/check_poisson_chord.py
python3 -B -O paper/directional/pairs/check_poisson_majority.py
python3 -B -O paper/directional/pairs/check_poisson_shared.py
cd lean
lake build
lake env lean -DwarningAsError=true Audit.lean
~~~

The first script checks 39,544 two-row cases and 921,600 finite disk
thresholds including 240 boundary cases. At $(r,m,k)=(12,1094,456)$
the ratio of leading terms is 0.001945424729, compared with 0.001953125
for the limiting expression. The second script independently recenters
the weights and compares the resulting coefficients with integer products.
It includes points outside the range for which a probability asymptotic
is known. Neither program measures the rare Haar probabilities.

The other scripts check the [chord constants](check_poisson_chord.py),
[three-dimensional integrals](check_poisson_majority.py) and
[shared-prime sums](check_poisson_shared.py). Floating-point quadrature
is a consistency check. The analytic derivations are in the papers.
For the distinction between finite checks and the limiting coefficient,
see the [integer and disk checks](check_poisson_dyadic.py) and the
[recentering checks](check_poisson_retilt.py).
