# Two short directions in Gross lattices

**Nonzero shifts.** [Which part survives averaging?](shifts-v22.md)
The original sufficient estimate fails for $5/6\le\beta\le6/7$.
The [partner mean law](law-v22.md) and the [Lean guide](formal-v22.md)
cover the transition at $1/7$.

**Joint averages.** [Which signs must cancel?](joint-v21.md)
The new estimates cover proper denominators and common factors.
Two lower bounds locate the losses in separate absolute-value and
Cauchy–Schwarz arguments. The prime exponent remains open.

**At the cubic threshold.** [What remains at the exponent 2/7?](correlations-v20.md)
The diagonal energy now has an explicit coefficient. The signed sum
over different minors is still open. The guide separates the paper
arguments, conditional improvement, Lean proofs and finite checks.

**New research notes.** [Five thresholds, simultaneous contacts and prime windows](shape-guide-v19.md) links the proofs, the finite checks and the exact scope of the Lean theorems. It includes the marked primitive-pair average and separates the two directions of the first-arrival problem.

[Read the eight-page paper](gross-minima.pdf) · [LaTeX source](gross-minima.tex) · [Calculation of the joint law](../directional/pairs/three-minima.md)

**Beyond radius one.** The [six follow-up results and their Lean scope](window-guide-v17.md)
explain how to correct the plane count when a third direction fits, why
the correction first changes at $b^3=2/\sqrt3$, and how lengths and
angles behave in the limit. These notes extend the linked paper.

The [Lean proof of the Haar mean and determinant density](haar-slice-v18.md)
covers the last successive minimum up to and including the first transition.
It derives the fundamental volume and the first two asymptotic terms.

How often do two independent vectors fit in the unit ball of a normalized Gross lattice? The limiting probability is $1/(2\zeta(3))$, about 41.6%. Conditional on this event, the shortest vector has length at most $1/2$ with limiting probability $5/32$. Its length is at most half the second length with limiting probability $1/16$.

## Where Pham's theorems enter

[Lam L. Pham's Theorem B(1)](https://arxiv.org/pdf/2611.18167v1#page=4) identifies the limiting law of the successive minima with the law for a Haar random lattice of covolume one. [Theorem A](https://arxiv.org/pdf/2611.18167v1#page=4) gives weak convergence of shapes and an estimate for smooth tests. In the table, $s,t$ denote the two successive **lengths** after division by $(2p)^{1/3}$, and $U$ measures the absolute projection of the second vector onto the first, in units of half the first length.

| Read | What is evaluated here | Main step |
|---|---|---|
| [Theorem 1.1, p. 1](gross-minima.pdf#page=1) | The joint probability is $a^4(3b^2-2a^2)/(2\zeta(3))$ exactly for $0<a\le b$ with $ab^2\le1$. For $ab^2>1$ the expression strictly overcounts. | A lattice can contribute more than one qualifying primitive plane. A determinant bound and an open set of examples locate the change. |
| [Theorem 1.2, p. 2](gross-minima.pdf#page=2) | Given $st^2\le1$, the limiting law of $((s/t)^2,(st^2)^2,U)$ is uniform on the unit cube. | The Jacobian cancels the density from the [classical primitive-frame mean value theorem](https://arxiv.org/pdf/2211.05454#page=7). |
| [Proposition 3.2, p. 4](gross-minima.pdf#page=4) and [Theorem 1.3](gross-minima.pdf#page=2) | A height-tail estimate gives a relative error even when the probability tends to zero. | Smooth two bounded indicators with a height cutoff. Apply Pham's estimate to compactly supported functions. |
| [Theorem 4.3, p. 6](gross-minima.pdf#page=6) | Under the stated shrinking condition on $b$, the law of $((s/t)^4,(t/b)^6,U)$ given $t\le b$ approaches uniform measure, with an error uniform in boxes. | In the angle coordinate a variable safety margin has finite integral. Bounds from the complement handle possible arithmetic ties. |

The arithmetic sample is a geometric supersingular isomorphism class, chosen uniformly or with inverse-automorphism weights. Counting each maximal-order type once can give different weights. The shrinking range depends on Pham's Sobolev order and power saving. No numerical values for these exponents are assumed. This paper concerns intrinsic lengths and angles. It requires no independent torsion points.

## Exact checks

Run from the repository root with Python 3.10 or newer. Only the standard library is required.

~~~sh
python3 -B -O examples/crossings.py --check
python3 -B -O paper/directional/pairs/check_gross_minima.py
python3 -B -O paper/directional/pairs/check_three_minima.py
~~~

* The [order certificates](../../examples/README.md#certificates-for-the-orders) explain the input forms. The [first new check](../directional/pairs/check_gross_minima.py) uses the six forms at $p=59$ from [orders.json](../../examples/orders.json), bounding the integer search by a trace estimate. Rows 5 and 6 give $(d_1,d_2,U)=(15,16,4/15),(15,19,14/15)$ in Section 5. Row 1 has a tie between three second lines. Row 2 lies on $st^2=1$.
* The [second check](../directional/pairs/check_three_minima.py) verifies 6 rectangles, 81 length boxes and 12 curved boxes by rational quadrature after cancelling the common zeta factor. It also counts planes and frames in four lattices, including exceptional equalities.

These are finite identity and enumeration tests. They cannot establish convergence.

## Formal verification

The paper is **partially formalized**. Open a file to inspect each theorem's hypotheses. From the pinned [Lean package](../../lean) run

~~~sh
cd lean
lake build
lake env lean -DwarningAsError=true Audit.lean
~~~

[Audit.lean](../../lean/Audit.lean) checks the transitive dependencies of the listed declarations. It rejects any axiom outside `propext`, `Classical.choice` and `Quot.sound`.

| Part of the argument | Lean modules | Scope |
|---|---|---|
| Short pairs | [Saturation](../../lean/GrossCrossings/Directional/ThreeSaturation.lean), [reduction](../../lean/GrossCrossings/Directional/ThreeReduced.lean), [uniqueness](../../lean/GrossCrossings/Directional/ThreePlaneUnique.lean) | Rounding to the saturated plane, the four signs under strict reduction, and plane uniqueness for actual Euclidean lattices below the determinant boundary. |
| Frame count | [Multiplicity](../../lean/GrossCrossings/Directional/ThreePlaneCount.lean), [shear](../../lean/GrossCrossings/Directional/ThreeShear.lean) | Count versus probability given the mean and multiplicity inputs, angular and radial changes of variables, constants and density after the indicated coordinate decomposition. |
| Length laws | [Rectangle integral](../../lean/GrossCrossings/Directional/ThreeFrameIntegral.lean), [curved region](../../lean/GrossCrossings/Directional/ThreeUniformBox.lean), [weak convergence](../../lean/GrossCrossings/Directional/ThreeMinimaTransfer.lean) | Integration of the reduced density and conditional probabilities under convergence and boundary hypotheses. |
| Height and smoothing | [Height](../../lean/GrossCrossings/Directional/ThreeHeight.lean), [product area](../../lean/GrossCrossings/Directional/ThreeCuspProduct.lean), [comparison](../../lean/GrossCrossings/Directional/ThreeComparison.lean) | Operator norm bound from independent vectors, hyperbolic region area, and the cutoff comparison from the stated analytic inputs. |
| Moving windows | [Shrinking](../../lean/GrossCrossings/Directional/ThreeShrinking.lean), [ratios](../../lean/GrossCrossings/Directional/ThreeMovingRatio.lean), [angle perturbation](../../lean/GrossCrossings/Directional/ThreeMarkPerturb.lean) | Optimized relative bound given a comparison estimate, length limits from rectangle estimates and strip inclusions, and perturbation of a specified pair. |
| Marked boxes | [Volume](../../lean/GrossCrossings/Directional/ThreeBoxLoss.lean), [six disjoint boxes](../../lean/GrossCrossings/Directional/ThreeBoxComplement.lean), [normalization](../../lean/GrossCrossings/Directional/ThreeBoxRate.lean), [comparison](../../lean/GrossCrossings/Directional/ThreeBoxTransfer.lean) | Integration of the angle margin, control of closed boxes using open boxes, and conditional discrepancy for arbitrary choices of faces. |
| Reselecting the pair | [Distortion](../../lean/GrossCrossings/Directional/ThreeBoxGuard.lean), [plane](../../lean/GrossCrossings/Directional/ThreeBoxPlane.lean), [signs](../../lean/GrossCrossings/Directional/ThreeBoxSigns.lean), [lattice estimate](../../lean/GrossCrossings/Directional/ThreeBoxLattice.lean) | Transport of a minimizing pair through a linear isomorphism, uniqueness after transport and the finite estimate for a family of unimodular lattices. |

### Entry points for the joint law

For Theorem 1.1 start with [ThreeEvaluatedLaw](../../lean/GrossCrossings/Directional/ThreeEvaluatedLaw.lean).
Its theorem `samples` proves the equality region $ab^2\le1$ and strict
overcounting for every $ab^2>1$. The theorem `unit_ball` gives the
limit $1/(2\zeta(3))$, eventual positivity and the conditional limit
$5/32$. The countable sample spaces can vary and may have ties.
The inputs include weak convergence of the two lengths, a complete
limiting probability measure of full support, unit covolume, an open
basis projection and the primitive-frame mean at the classical intensity.

* [Incidences](../../lean/GrossCrossings/Directional/ThreeIncidence.lean)
  count four signed reduced frames per qualifying plane off the exceptional
  set. The marked count also gives the length and product laws under the
  indicated mean identities.
  [Open sets of frames](../../lean/GrossCrossings/Directional/ThreeOpenFrames.lean)
  give positive mass to multiple planes by perturbing a diagonal lattice.
* [Null sets](../../lean/GrossCrossings/Directional/ThreeNull.lean) treat
  the exceptional loci in six real dimensions for each fixed pair of
  thresholds. [Realizing the minima](../../lean/GrossCrossings/Directional/ThreeFrameRealization.lean)
  starts with discreteness and one independent pair. Given the primitive
  frame mean it proves measurability and atomlessness of both marginals.
* [The primitive-frame argument](../../lean/GrossCrossings/Directional/ThreePrimitiveLaw.lean)
  uses regularity only for the counted frames. [Measurability](../../lean/GrossCrossings/Directional/ThreePlaneMeasurable.lean)
  follows from the frame mean after completion. The more general
  [joint-law module](../../lean/GrossCrossings/Directional/ThreeJointLaw.lean)
  also allows an unspecified normalization.
* [Sections](../../lean/GrossCrossings/Directional/ThreeSectionVolume.lean)
  have volume $\pi r(b^2-r^2)$ for $0<r\le b$.
  [Radial integration](../../lean/GrossCrossings/Directional/ThreeRadialVolume.lean)
  gives $\pi^2(a^4b^2-2a^6/3)$. Multiplication by
  [the intensity](../../lean/GrossCrossings/Directional/ThreeZetaIntensity.lean)
  $1/(\zeta(2)\zeta(3))$ and division by four give the stated expression.

Use the space of actual lattices for the open projection and the
direction-dependent frame mean. A chosen representative of a shape
does not contain every rotation of its bases. It is the distribution
of the rotation-invariant lengths that descends to shapes.

### The two conditional laws in Theorem 1.2

Start with [ThreeWeakLaws.limits](../../lean/GrossCrossings/Directional/ThreeWeakLaws.lean).
It proves weak convergence of both conditional distributions to the
[product of three uniform laws](../../lean/GrossCrossings/Directional/ThreeUniformCube.lean).
The lemmas `marginal` and `independent` identify the three coordinates.
Write $s,t$ for the first two lengths. The observed angle $U$ is zero
when the **ordered pair of unoriented lines** is ambiguous. Exchanging
two equal-length minimizing vectors counts as an ambiguity. For each fixed lower box
$[0,X]\times[0,Y]\times[0,c]$ in the unit cube, Lean gives the following
limits and eventual positivity of both denominators.

| Condition | Limiting mass | Coordinates inside the box | Conditional probability limit |
|---|---|---|---|
| $st^2\le1$ | $1/\zeta(3)$ | $((s/t)^2,(st^2)^2,U)$ | $XYc$ |
| $t\le b$, fixed $0<b\le1$ | $b^6/(2\zeta(3))$ | $((s/t)^4,(t/b)^6,U)$ | $XYc$ |

The proof separates the two projections. Moving bases project openly
onto lattices of covolume one. The primitive-frame mean is assumed on
that space. A second open quotient map identifies isometric lattices.
Only the measures projected to **shapes** need to converge weakly.
[Isometry invariance](../../lean/GrossCrossings/Directional/ThreeAngleIsometry.lean)
includes ties. [The projection argument](../../lean/GrossCrossings/Directional/ThreeShapeEvent.lean)
squeezes probabilities between those of the interior and the closure.
It allows arbitrary choices of representatives in each sample.

* [Exact laws](../../lean/GrossCrossings/Directional/ThreeCompletedLaw.lean)
  start from the primitive mean. The [angle slice](../../lean/GrossCrossings/Directional/ThreeAngleSlice.lean)
  and [rectangle argument](../../lean/GrossCrossings/Directional/ThreeMarkedDensity.lean)
  give the ordered-pair volume density $8\pi^2 c s^3t$ for angle at most $c$.
  The intensity and the four sign choices give $12 c s^3t/\zeta(3)$
  on the unique-plane region. The [curved cut](../../lean/GrossCrossings/Directional/ThreeProductDensity.lean)
  and [length cut](../../lean/GrossCrossings/Directional/ThreeSecondDensity.lean)
  integrate the same density.
* [Local regularity](../../lean/GrossCrossings/Directional/ThreeObservation.lean)
  and [null frontiers](../../lean/GrossCrossings/Directional/ThreeLowerFrontier.lean)
  allow replacement of the auxiliary continuous angle where the observed
  lines are unique. Agreement on an open set of full conditional mass
  is important here. Finite samples can charge $st^2=1$, as at $p=59$.
* [ThreeShapeLaws.limits](../../lean/GrossCrossings/Directional/ThreeShapeLaws.lean)
  gives the two lower-box formulas. To get weak convergence, first
  [clip arbitrary lower orthants to the cube](../../lean/GrossCrossings/Directional/ThreeCubeOrthant.lean).
  The mass outside the cube tends to zero. Subtracting
  [finite unions of orthants](../../lean/GrossCrossings/Directional/ThreeOrthantUnion.lean)
  yields every half-open box, a [convergence-determining family](../../lean/GrossCrossings/Directional/ThreePiLimit.lean).
* [ThreeSampleRatio.transfer](../../lean/GrossCrossings/Directional/ThreeSampleRatio.lean)
  specializes either limit to counts for equally weighted finite samples.
  Repeated observations retain their multiplicities.

The weak-limit statement uses a countably generated filter, measurable
singletons and eventually countably supported samples. Arbitrary weights
are allowed. Under these assumptions the statistic is almost everywhere
measurable on each such sample. Positive denominators make the
[conditional law](../../lean/GrossCrossings/Directional/ThreeConditionalVector.lean)
the actual pushforward eventually. [Changing the default measure](../../lean/GrossCrossings/Directional/ThreeGenuineLaw.lean)
on empty events has no effect on either limit. The arithmetic
equidistribution input, the primitive mean and the
identification of the concrete quotient spaces remain external. This
argument concerns fixed thresholds. The shrinking regime is separate.

### Height and derivatives

[Plane intensity](../../lean/GrossCrossings/Directional/ThreeCuspTail.lean)
controls the tail of the inverse product of the lengths. The
[bridge to height](../../lean/GrossCrossings/Directional/ThreeTailBridge.lean)
uses [truncated moments](../../lean/GrossCrossings/Directional/ThreeHeightMoment.lean).
The [one-sided argument](../../lean/GrossCrossings/Directional/ThreeUpperTail.lean)
only needs domination for the upper estimate. It drops the minimum-product,
uniqueness and unit-region mass hypotheses. The plane intensity is needed
on the full range of rectangles in this argument. A probability law
restricted to the unit region alone would not suffice.
[Summing derivatives](../../lean/GrossCrossings/Directional/ThreeSobolevSum.lean)
bounds the Sobolev norm from pointwise derivative bounds and supplies
a smooth comparison under the stated invariance and support conditions.

[Differentiating the kernel](../../lean/GrossCrossings/Directional/ThreeKernelDerivative.lean)
uses convergence of kernel difference quotients in $L^1$.
[Stationarity on the quotient](../../lean/GrossCrossings/Directional/ThreeStationary.lean)
allows the averaged perturbation to preserve the distribution. The two
tests are the lower approximation and the complement of the upper one.
This avoids assuming that each individual perturbation acts by a
measure-preserving map on the rotation quotient.

### What the Lean theorem for marked boxes says

Start with [`lattice_discrepancy`](../../lean/GrossCrossings/Directional/ThreeBoxLattice.lean). For the application take $m=b^6/(2\zeta(3))$, $\eta=\eta_p$ and $\delta=(\eta/m)^{(d+1)/(3d+1)}$. Under the hypotheses below, for $\delta\le1/10$ and $(320+K)\delta\le1/2$, the theorem proves that the conditioning event has positive probability and that the error in Theorem 4.3 is at most $7(320+K)\delta$ for every box. Here $K$ is a common upper bound for the two error constants in the hypotheses.

* The three margins cost at most $80\delta$, $80\delta$ and $160\delta$ in the uniform cube. The proof allows empty slices. Its inner intervals include the upper endpoint. The strict distortion estimates still place the image inside the open box.
* `reselect` proves that **every** minimizing frame after transport gives the same two lines. The observation uses zero for an ambiguous angle. Arithmetic mass on faces is allowed. Six open boxes outside the closed box and the bound of the numerator by the total mass give the factor seven.
* The inputs include a measurable statistic on the lattice family, the reference law on the locus of unique lines, a small linear distortion carrying one lattice onto the other, the ball comparison, and the cutoff, invariance and error estimates. The smooth-test estimate is needed only for the indicated eroded events. No estimate for an arbitrary non-invariant test is required.

The primitive-frame mean theorem and Pham's equidistribution theorem
are external. The concrete Haar space and its projection, the construction
and analytic estimates for the smoothing kernel, and the specialization to actual Gross samples
still need paper arguments. The Lean results do not yet give an
end-to-end proof of Theorems 1.1–1.3 or 4.3.

## Rebuild the manuscript

From this directory run `tectonic gross-minima.tex` or use a standard LaTeX installation with two passes of `pdflatex`. The bibliography is included.
