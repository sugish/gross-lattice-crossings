# What changes when a third independent direction fits?

Let $F_j(b)$ be the probability that the $j$-th successive **length**
of a Haar random lattice of covolume one is at most $b$. In dimension
three the expected number of qualifying primitive planes is
$b^6/(2\zeta(3))$. When three independent short vectors fit, this
mean may count a single lattice several times.

For $b>0$ the first correction has an exact endpoint.

$$
 F_2(b)=\frac{b^6}{2\zeta(3)}-2F_3(b)
 \quad\Longleftrightarrow\quad b^3\le 2/\sqrt3.
$$

Three short directions spanning the space give three planes, hence
the factor two. A fourth direction can first enter when two short
vectors and their difference form a hexagonal configuration. Exactly at
the endpoint this can happen on an individual lattice but has probability
zero. At **every** larger radius the right side strictly exceeds $F_2(b)$.
For $b^3\le3\sqrt3/4$ the excess is exactly the probability of a spanning
configuration with at least four short directions.

## Six results and their proof status

Each row links the paper argument to a specific Lean statement. All
references to a probability in the first five rows concern Haar
lattices. The last row specifies which arithmetic samples have that law
as a limit. See the [comparison with earlier work](window-prior-v17.md).

| Question | Result | Lean entry and remaining inputs |
|---|---|---|
| 1. When can a plane count be corrected exactly? | [First window](window-geometry-v17.md) and the identity above. For $0<a\le b$ see also the [rectangular identity](#two-different-thresholds). | [WindowSpace.diagonal_iff](../../lean/GrossCrossings/Directional/WindowSpace.lean) constructs the space from integral spans. Supply an invariant complete probability and the ordered primitive-pair mean. Full support and openness of the frame projection are proved. |
| 2. What is the next change in dimension $n$? | [Two windows](window-geometry-v17.md#4-the-next-window-and-the-tetrahedral-configuration) with sharp endpoints in $b^n$ of $2/\sqrt3$ and $3\sqrt3/4$ for $n\ge3$. The second is $2$ for $n=2$. | [Rigidity](../../lean/GrossCrossings/Directional/WindowRigidity.lean), [the signed bound](../../lean/GrossCrossings/Directional/WindowSupport.lean) and the support obstructions are proved. The product description of the one-extra-line configuration and the general Haar averages use the paper proof. |
| 3. How large is the correction? | [Full-rank probability](window-density-v17.md) of order $(b^n-1)^{(n-1)(n+4)/4}$, with explicit constant and next term. | [Haar mean and density](haar-slice-v18.md) from the matrix measure, including the fundamental volume. [HaarLaw.expansion](../../lean/GrossCrossings/Directional/HaarExpansion.lean) proves the quadratic remainder after scaling. |
| 4. What does a short basis look like? | [Joint fluctuations](window-angles-v17.md) for fixed dimension. In random order with random signs, length deficits and squared angular deviations share a Dirichlet law in the limit. | [WindowAngle.weak_chart](../../lean/GrossCrossings/Directional/WindowAngleMeasure.lean) gives weak convergence in explicit coordinates. Passing from Haar measure to the chart and the Dirichlet interpretation use the paper proof. |
| 5. Which triples are possible without a radius restriction? | [Joint density](window-full-v17.md) of two length ratios and three cosines. | [Necessity](../../lean/GrossCrossings/Directional/WindowVoronoiGram.lean) and [realization](../../lean/GrossCrossings/Directional/WindowAngularRealization.lean) include the boundary. The density calculation on the domain uses two paper derivations. |
| 6. What passes to Gross lattices? | [Fixed thresholds and shrinking windows](window-transfer-v17.md) for geometric classes with equal weights or normalized inverse automorphism weights. | [Chart.six_thresholds](../../lean/GrossCrossings/Directional/WindowTransferBoxes.lean) uses a shape chart, its projection, a frame mean and weak convergence. [Moving boxes](../../lean/GrossCrossings/Directional/WindowTransfer.lean) need effective bounds as well. The arithmetic inputs, actual chart estimates and reference Haar formulas are identified in the note. |

## Two different thresholds

For $0<a\le b$ and $b^3\le2/\sqrt3$ set $F_{ij}(a,b)=
\Pr(\lambda_i\le a,\lambda_j\le b)$. Then

$$
 F_{12}(a,b)+F_{13}(a,b)+F_{23}(a,b)
   =\frac{a^4(3b^2-2a^2)}{2\zeta(3)}.
$$

For a spanning triple the left side counts precisely the qualifying
pairs of lines. At rank two there is at most one qualifying plane.
[WindowFinalThree.rectangle](../../lean/GrossCrossings/Directional/WindowFinalThree.lean)
proves this with the primitive-pair mean. Its converse concerns the
family of all $a$ at fixed $b$, since $a=b$ already detects failure.
For a single pair $(a,b)$ there is no such converse here.

## How the first moment is proved in Lean

For $z=b^n-1>0$ small, let $N_b^+$ count ordered short bases of
determinant $+1$. Let $g_n$ be the density of minus the logarithm of
the squared determinant for $n$ independent uniform unit-ball columns.
With $Z_n=\prod_{j=2}^n\zeta(j)$ and $\kappa_n$ the unit-ball volume,
the required first moment is

$$
 \mathbb E N_b^+=\kappa_n^n(1+z)^n\,g_n(2\log(1+z))/Z_n.
$$

In Lean the right side uses the explicit simplex integral
$\mathrm{sliceDensity}$. [HaarLaw.mean](../../lean/GrossCrossings/Directional/HaarLaw.lean)
proves the identity for every $b>1$. The [proof guide](haar-slice-v18.md)
traces the density at a specified level, the cone measure, its arithmetic
normalization and the averaging over integral changes of basis.
The [multiplicity](../../lean/GrossCrossings/Directional/WindowMultiplicity.lean)
$N_b^+=2^{n-1}n!\,\mathbf 1_{\{\lambda_n\le b\}}$ in the open first
window is proved for individual lattices. In particular the factor in
dimension three is 24. For $z=b^3-1$ the result reads

$$
 F_3(b)=\frac{64\sqrt2\pi}{105\zeta(3)}
 z^{7/2}\left(1-\frac{41}{36}z+O(z^2)\right).
$$

The [independent angular computation](window-angle-check-v17.md)
checks the coefficient, using the same Haar normalization.
[HaarLaw.three_exists](../../lean/GrossCrossings/Directional/HaarExpansion.lean)
constructs a fundamental domain and proves the displayed expansion,
including the quadratic error after dividing by $z^{7/2}$.

## Reproduction

Run the following from the repository root with Python 3 and then in
the Lean package using its pinned toolchain.

~~~sh
python -B -O paper/gross-minima/check_window_v17.py
python -B -O paper/directional/pairs/check_three_minima.py
cd lean
lake build
lake env lean -DwarningAsError=true Audit.lean
~~~

The [finite replay](check_window_v17.py) checks 1,298 three-dimensional
configurations in three rank groups (704, 489 and 105), plus an endpoint
witness. It checks dimensions 2 through 16, 480 angle cases and two
quadrature orders for the mass of the full law. The numerical integrations
are diagnostics. The exact identities rely on the indicated mathematical
and formal proofs. The [audit](../../lean/Audit.lean) rejects dependencies
outside the three standard axioms for the selected declarations. Hypotheses
in a theorem's type remain hypotheses after a successful audit.
