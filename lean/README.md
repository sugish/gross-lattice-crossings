# Lean proofs for Gross lattice crossings

This package verifies the exact first crossings in Proposition 6.1, the local classification of their quaternion algebra, and the amplification of ordinary representation counts in Lemma 5.2. For the $400p$ bound in Theorem 5.3, it verifies the deduction of both signs from the finite, geometric and analytic inputs listed below. The paper constructs the common radial weight and proves the Poisson estimates for each lattice. [Paper, Sections 5–6](../paper/gross-lattice-crossings.pdf)

## Directional first differences

### Marked minima and exact delay ratios

The [stage-by-stage proof guide](../paper/directional/pairs/marked-results.md#lean-coverage)
links the checks for the exact ratios, area integrals, Farey descent,
strict gap below 25, and mean versus typical behavior. It lists the
geometric and distributional inputs that remain on paper.

### Correlations between rows

[CrossQuartic](GrossCrossings/Directional/CrossQuartic.lean) checks
the rescaled quartic over the integers and the exponent margin.
[CrossColour](GrossCrossings/Directional/CrossColour.lean) checks the
finite colouring and the square inequality.
[CrossSeparation](GrossCrossings/Directional/CrossSeparation.lean)
connects both windows to separation and uniqueness of the ordered row pair.
[CrossCollisions](GrossCrossings/Directional/CrossCollisions.lean)
checks the two shifts, the collision inequality and the difference
congruences. The [guide](../paper/directional/pairs/CHECKS.md#correlations-between-rows)
separates the analytic arguments from the formal results.

[CrossBands](GrossCrossings/Directional/CrossBands.lean) checks the
finite passage from maximal errors to a moving interval comparison.
[CrossHybrid](GrossCrossings/Directional/CrossHybrid.lean) checks
the exponents in the hybrid character estimate. The maximal mean
square and the analytic large-values estimates are proved or invoked
in [the notes](../paper/directional/pairs/CHECKS.md#signed-comparisons).

[CrossLocal](GrossCrossings/Directional/CrossLocal.lean) checks
finite collisions and the quadratic and Pell identities used for
the two masks. [CrossFrequency](GrossCrossings/Directional/CrossFrequency.lean)
checks the finite reductions and exponents for near-rational frequencies.
[CrossCMPrime](GrossCrossings/Directional/CrossCMPrime.lean),
[CrossWeightedPrime](GrossCrossings/Directional/CrossWeightedPrime.lean)
and [CrossRough](GrossCrossings/Directional/CrossRough.lean) check finite
implications for [tests on composites](../paper/directional/pairs/CHECKS.md#tests-using-only-composites).
The first moments and the sieve are paper arguments. The proposed
second-moment bounds are open.

For [the two signed tests](../paper/directional/pairs/CHECKS.md#which-signed-sum-is-bounded),
[CrossTies](GrossCrossings/Directional/CrossTies.lean) proves the exact
least-cell multiplicity identity on distinct factors.
[CrossReceiver](GrossCrossings/Directional/CrossReceiver.lean) checks
the local divisor balance, logarithmic cuts and sign changes in a
four-prime example. [CrossBudget](GrossCrossings/Directional/CrossBudget.lean)
bounds the limiting logarithmic cost by $11.88536$ and derives the
two lower bounds and the prime threshold from explicit inequalities.
The prime supply for the example, the sieve, the limiting cost
approximation and the signed errors remain paper inputs.

[CrossFrequencyExtra](GrossCrossings/Directional/CrossFrequencyExtra.lean)
checks the integer identities and exponents for the extended rational
frequencies. In [the cofactor comparison](../paper/directional/pairs/CHECKS.md#cancellation-in-the-cofactor-comparison),
[CrossDual](GrossCrossings/Directional/CrossDual.lean) proves the
Kloosterman product rule for coprime coefficient pairs and the
full-period second moment.
[CrossJacobi](GrossCrossings/Directional/CrossJacobi.lean) identifies
the signed difference of two Jacobi grids, including nonunits.
[CrossBin](GrossCrossings/Directional/CrossBin.lean) checks the
exponents and the last inequality for the rounded entries.
[CrossRowMass](GrossCrossings/Directional/CrossRowMass.lean) and
[CrossDilates](GrossCrossings/Directional/CrossDilates.lean) check
the finite row-group inequalities, Möbius expansion and the prime
correction with explicit error inputs. Poisson summation, Burgess,
the sieves and the limiting estimates are outside these proofs.

[CrossWidth](GrossCrossings/Directional/CrossWidth.lean) proves
the finite numerical margins, the heavy-bin count and the conditional
liminf implication on primes. The hypothesis `remaining` in
`prime_liminf` is open.
[CrossClique](GrossCrossings/Directional/CrossClique.lean) proves the
one-bin selection and positivity from the collision recurrence.
The estimates on the quartic rows and the geometric application are
given in [the fixed-width notes](../paper/directional/pairs/CHECKS.md#fixed-widths-and-the-liminf).

### Large conductors

For the [signed reduction](../paper/directional/pairs/high-conductors.md),
[HighGram](GrossCrossings/Directional/HighGram.lean) and
[HighPacket](GrossCrossings/Directional/HighPacket.lean)
verify the dyadic loss estimates and the exponent thresholds.
[HighKernel](GrossCrossings/Directional/HighKernel.lean) proves the
finite-group multiplicity bounds, including `packet_lower`, and the
transform formula for the nonnegative kernel.
[HighCRT](GrossCrossings/Directional/HighCRT.lean) checks the small
and large conductor exponents for the plane sums.
[HighOverlap](GrossCrossings/Directional/HighOverlap.lean)
checks the two intersection exponents for characters and Poisson frequencies.
[HighCredit](GrossCrossings/Directional/HighCredit.lean)
proves the revised band inequalities, logarithm bounds and the transfer
to the constant 12.817 from the sieve and signed comparison hypotheses.
[HighLower](GrossCrossings/Directional/HighLower.lean)
checks discrete credits and the two implications from the signed
comparison with its stated error budget.
The mean squares of character sums, Burgess shifts, Poisson and
Selberg estimates are paper inputs. The target inequality remains open.

[HighMellin](GrossCrossings/Directional/HighMellin.lean) and
[HighEnergy](GrossCrossings/Directional/HighEnergy.lean)
check the moment exponents, including the extension to height bands
of length $P^{0.023}$ and the overlap in the simultaneous reduction.
[HighMajor](GrossCrossings/Directional/HighMajor.lean) checks the
four ranges of the alternative additive estimate.
[HighPrime](GrossCrossings/Directional/HighPrime.lean) checks
exponents in the direct prime argument and the square-multiplier bound.
[HighRotation](GrossCrossings/Directional/HighRotation.lean) and
[HighPooled](GrossCrossings/Directional/HighPooled.lean) check the
spacing and moment exponents and finite divisor identities for the
[comparison problems](../paper/directional/pairs/high-comparisons.md).
The character estimates and duality arguments are on paper.

[HighCollision](GrossCrossings/Directional/HighCollision.lean)
checks the fixed-pair collision count used in the short-interval mean square.
[HighDivisor](GrossCrossings/Directional/HighDivisor.lean)
checks the row congruence reduction, differencing and grouping by product
in the [individual modulus estimate](../paper/directional/pairs/high-count.md).
The geometric sum estimate and the smooth weights are analytic inputs.

[StripShift](GrossCrossings/Directional/StripShift.lean)
checks the exponent expansion, strict threshold and margin
in the [shifted-interval mean square](../paper/directional/pairs/strip-character-shift.md).
The character estimates and the summation over intervals are on paper.

[StripSwitch](GrossCrossings/Directional/StripSwitch.lean) proves
the changes of finite weighted tests under transport, both
orientations of a semiprime, preservation on triple products and
eventual support restrictions for the
[prime-mass construction](../paper/directional/pairs/strip-least-switch.md).
The existence of enough semiprimes and the probabilistic estimates
are on paper.

[StripConductor](GrossCrossings/Directional/StripConductor.lean)
checks the powers of $P$ and thresholds in the
[conductor estimate](../paper/directional/pairs/strip-balanced-characters.md#4-the-conductor-of-the-square).
The analytic character estimates are on paper.

[StripLeast](GrossCrossings/Directional/StripLeast.lean) pairs terms
of the truncated Möbius sum and identifies the three primes and
the sign of a term crossing the upper cutoff.
[StripLeastLoss](GrossCrossings/Directional/StripLeastLoss.lean) checks
the reciprocal inequality and the numerical margins in the
[one-sided test](../paper/directional/pairs/strip-least.md). The integral,
sieve estimates and passage to primes are on paper. The required
signed estimate remains open.

[StripHarmonic](GrossCrossings/Directional/StripHarmonic.lean) proves
the phase identities and several exponent bounds in the
[nonconstant rounding calculation](../paper/directional/pairs/strip-harmonic.md).
The analytic second moment is proved on paper.

[StripBalanced](GrossCrossings/Directional/StripBalanced.lean) classifies
the normalized factor lists in the [balanced sieve](../paper/directional/pairs/strip-balanced-transfer.md)
after the small factors have been removed. It also checks the product
bound on the triangle and the numerical inequality at $\theta=19/50$.
The transfer to primes and its analytic inputs are outside this file.

[StripBeyond](GrossCrossings/Directional/StripBeyond.lean) proves
the finite convolution identity and sign for vectors with middle
coordinates, a bound for small-coordinate sums, and the exponent
constraints in [the improved count](../paper/directional/pairs/strip-beyond-primes.md).
The all-large sign, integrals and analytic transfer are separate.

[StripEdge](GrossCrossings/Directional/StripEdge.lean) checks
the [23/40 argument](../paper/directional/pairs/strip-edge.md) through
its exponent comparisons and the deduction from an assumed prime count.
[StripAlmost](GrossCrossings/Directional/StripAlmost.lean) verifies the
row arithmetic and numerical implications in the separate [almost-prime construction](../paper/directional/pairs/strip-cubic.md).
The analytic estimates are outside both modules.

[StripDouble](GrossCrossings/Directional/StripDouble.lean) checks
the exponent comparisons for the [two-interval argument](../paper/directional/pairs/strip-double.md),
including the choice of cutoff for one and two short vectors.
[StripWindow](GrossCrossings/Directional/StripWindow.lean) and
[StripPower](GrossCrossings/Directional/StripPower.lean) verify the
exponent constraints in the [prime count](../paper/directional/pairs/strip-primes.md)
and the logarithmic limit used to discard multiple witnesses. The sieve
and bilinear estimates are proved on paper.

The [directional modules](GrossCrossings/Directional/) use the namespace
`GrossCrossings.Directional`. The [plane bound](GrossCrossings/Directional/PlaneBound.lean)
proves the determinant lower bound $24p$ in coordinates extending a common
plane, and [SharpExample](GrossCrossings/Directional/SharpExample.lean)
gives equality for every prime congruent to 23 modulo 24. This is equality
in the plane bound, a separate question from equality in the first-excess bound.

Start with the [matrix verification guide](../paper/directional/limits/matrix.md).
[MatrixSpectrum](GrossCrossings/Directional/MatrixSpectrum.lean) defines the least
common cutoff and derives the maximizing pair, the exact progressions and
the infinite upper spectrum. [MatrixSharp](GrossCrossings/Directional/MatrixSharp.lean)
proves the sharp upper limit and
[MatrixTop](GrossCrossings/Directional/MatrixTop.lean) the eleven corrections.
[MatrixLower](GrossCrossings/Directional/MatrixLower.lean) proves the
lower limit $1/6$ by a dichotomy modulo 31, with no class-number or
least-prime assumption. [GrossLimits](GrossCrossings/Directional/GrossLimits.lean)
proves the lower limit for intrinsic primitive counts of Hamilton subrings
admitting a trace basis of determinant $p^2$.
[GrossTypeMaximum](GrossCrossings/Directional/GrossTypeMaximum.lean) treats
nonconjugate subrings and [OrderMaximal](GrossCrossings/Directional/OrderMaximal.lean)
proves their maximality in their rational span for prime $p$.

[RamifiedLimit](GrossCrossings/Directional/RamifiedLimit.lean) proves
`GrossBridge.maximal_order_liminf`. It constructs a family of rational
algebras with the required ramification, verifies the exact maximum over
all ordered nonconjugate pairs of maximal orders, and proves its normalized
lower limit $1/6$. The [proof map](../paper/directional/limits/ramified.md)
explains why one marked pair suffices without a global classification theorem.

[DelayInverse](GrossCrossings/Directional/DelayInverse.lean)
checks the inverse identity and denominator estimates for the
[prime-weighted second moment](../paper/directional/pairs/delay-prime-sieve.md#3-comparison-of-close-frequencies).
The [local amplification verification map](../paper/directional/pairs/CHECKS.md#the-critical-scale-for-unequal-minima)
lists the CRT, sieve and zero-set lemmas separately. The analytic
estimates and final prime counts are on paper.

The earlier reduction in [Limits](GrossCrossings/Directional/Limits.lean) proves the exact progression
formula and deduces a lower limit of $1/6$ and infinitely many cluster
values from **three inputs**. `PlaneSupply` requires suitable reduced binary
forms for all large primes. `Covers` connects even polar matrices to the
maximum of the first excesses. `ExtremalData` records the local symbol and
the geometric alternatives for a maximizing direction. These inputs for
actual maximal orders remain on paper. There is no hypothesis about the
limiting values themselves.

[SlopeConnection](GrossCrossings/Directional/SlopeConnection.lean) proves
`shape_of_geometry`. The set of cluster values is countably infinite, finite
above each fixed cutoff greater than $1/6$, and has just one accumulation
point, $1/6$. It retains `PlaneSupply` and `Covers` and strengthens
`ExtremalData` to `RefinedExtremal`. This asks for reduced lift data at
every axis length, a lower bound off the axis, and one off the shared
plane at indices 6 and 7. [SlopeCutoff](GrossCrossings/Directional/SlopeCutoff.lean)
and [ClusterShape](GrossCrossings/Directional/ClusterShape.lean) handle
the finite sets of slopes and passage to limits.

For the [shrinking-target results](../paper/directional/spectrum/windows.md),
Lean checks a finite [Gram estimate](GrossCrossings/Directional/DensityGram.lean),
a [cutoff](GrossCrossings/Directional/RateCutoff.lean), a
[series criterion](GrossCrossings/Directional/Reciprocal.lean) and the
[discrete crossing lemma](GrossCrossings/Directional/WindowCrossing.lean).
[FejerInfinite](GrossCrossings/Directional/FejerInfinite.lean) and
[DHNumeric](GrossCrossings/Directional/DHNumeric.lean) check the
power-sum argument under the analytic bounds. [GapTransfer](GrossCrossings/Directional/GapTransfer.lean)
takes the external zero statements as inputs. [CountInterval](GrossCrossings/Directional/CountInterval.lean)
checks interpolation. See the [geometry checks](../paper/directional/limits/README.md#scope-of-verification)
and the [full list of inputs](../paper/directional/spectrum/CHECKS.md).
The [typical-pair checks](../paper/directional/pairs/CHECKS.md) include
the exact first excesses of a family with many completions, three-norm
rigidity, saturation, the support calculation and a finite Fourier estimate.
The analytic character sums, estimates on zeros and counts of primes
remain paper proofs. [LargePrimes](GrossCrossings/Directional/LargePrimes.lean)
verifies primality for the [two exact examples](../paper/directional/spectrum/effective.md).

Several separate checks support the distribution calculation.
[PowerSign](GrossCrossings/Directional/PowerSign.lean) treats common
planes of prime-power index prime to the characteristic.
[HighSlope](GrossCrossings/Directional/HighSlope.lean) enumerates candidate
blocks above $1/4$. [UpperMass](GrossCrossings/Directional/UpperMass.lean)
counts the 256 sign patterns given eight eligibility tests.
[TailLocal](GrossCrossings/Directional/TailLocal.lean) and
[TailDivisor](GrossCrossings/Directional/TailDivisor.lean) verify the
residue and cofactor restrictions at the lower end. The determination
of the eligibility tests from actual types, the finite certificates and
the distribution of the primes are outside these Lean proofs.

* [GlueExistence](GrossCrossings/Directional/GlueExistence.lean) constructs
  the two inequivalent completions from a reduced form and verifies agreement
  of their shells below $p/6$.
* [AxisCounts](GrossCrossings/Directional/AxisCounts.lean) proves a first
  excess of exactly two for the explicit pair, including shell finiteness.
* [LocalSieve](GrossCrossings/Directional/LocalSieve.lean) proves the local
  obstruction and isolates the possible short minimum. [ExactAxis](GrossCrossings/Directional/ExactAxis.lean)
  bounds all the alternatives given the reduced data.
* [LimitPoints](GrossCrossings/Directional/LimitPoints.lean) proves the
  prime progression and limit arguments, using Dirichlet's theorem from mathlib.

## Build and check

Run the following commands from the repository root with Git and elan installed.

~~~sh
cd lean
lake exe cache get
lake build
lake env lean -DwarningAsError=true Audit.lean
~~~

The project pins Lean 4.33.1 and the mathlib revision. The cache command downloads precompiled mathlib files. The CI workflow shows how to fetch only the imports this package uses. The audit checks the transitive axiom dependencies of its listed theorems and allows only `propext`, `Classical.choice` and `Quot.sound`. [Toolchain](lean-toolchain) · [Dependency manifest](lake-manifest.json) · [CI workflow](../.github/workflows/lean.yml) · [Audit](Audit.lean)

## Where to read the statements

All names below start with the namespace `GrossCrossings`.

| Lean declaration | Mathematical statement |
| --- | --- |
| `AllPairsReduction.both_primitive_signs_400` | Conditional deduction of both primitive signs by $400p$. The inputs specify the two trace bases and their geometric and counting properties, a discrepancy by $6p$, and a common nonnegative shell weight equal to one through $7p$ with the revised Fourier error. The proof derives $d\ge3$ for each realized minimum, checks the error comparisons, and uses amplification when the minima agree. `kernelEstimate400_of_lattice_errors` obtains the common estimate from two inequalities with the same weight and center and per-lattice coefficient $51975/131072$. [Deduction and exact hypotheses](GrossCrossings/AllPairsReduction.lean) · [Positive Gross norms](GrossCrossings/MinimumThree.lean) · [Error estimates](GrossCrossings/KernelErrorBudget400.lean) · [Paper proof of the analytic inputs](../paper/proof-review.md) |
| `AllPairsReduction.both_primitive_signs` | Conditional deduction of both primitive signs by $1369p$ for two subrings. The inputs include the common shell-weight estimate from the earlier version of Lemma 5.1, the discrepancy by $6p$, the geometric minimum and area bounds, and the relation between ordinary and primitive counts. The proof uses the formal amplification lemma and covers every ordering of the two minima. [Exact assumptions](GrossCrossings/AllPairsReduction.lean) · [Earlier analytic proof check](https://github.com/sugish/gross-lattice-crossings/blob/a96d56fded2f1bbb7b0202ab2dd95ebd38d40feb/paper/proof-review.md) |
| `Family.first_crossings_at_residue14` and `Family.first_crossings_at_residue11` | Exact counts for the four ternary forms. The signed difference is the count for $A$ minus the count for $B$. Its first positive value is $+2$, and its first negative value is $-2$, at the respective indices in the paper. The flag selects ordinary counts (`false`) or primitive counts (`true`), with both signs of each vector counted. [Coordinate proofs](GrossCrossings/Family.lean) |
| `Proposition61.proposition_6_1` | For each prime $p\ge59$ with $p\equiv14$ or $11\pmod {15}$, two nonconjugate maximal orders in $(-15,-p)_{\mathbb Q}$ have reduced discriminant $p$, common Gross minimum $15$, and those exact first crossings. `ExactOrderPair` collects these conclusions. [Order statement](GrossCrossings/Proposition61.lean) · [Intrinsic shell counts](GrossCrossings/GrossShells.lean) |
| `LocalClassification.all_places` | The scalar extensions to $\mathbb R$ and $\mathbb Q_p$ are division algebras. At every other finite prime $q$ the scalar extension is isomorphic to $M_2(\mathbb Q_q)$. [Local classification](GrossCrossings/LocalClassification.lean) |
| `Proposition61.arbitrarily_large_equal_range` | Each residue class supplies arbitrarily large primes with pairs having equal ordinary and primitive counts at every positive norm $n$ with $15n<4p$. [Linear lower bound](GrossCrossings/LinearLowerBound.lean) |
| `OrderSubring.amplify_subrings` | Given trace bases of discriminant $p^2$, prime $p>100$, a common represented norm $0<d\le p^{1/4}$, and $r_L(n_0)>r_{L'}(n_0)$ for some $n_0\le6p$, **strictly more** than $\tfrac12\sqrt{p/d}$ integers $1\le n\le7p$ satisfy $r_L(n)>r_{L'}(n)$. These are ordinary counts of distinct Gross lattice vectors. [Intrinsic form of Lemma 5.2](GrossCrossings/OrderSubring.lean) · [Amplification argument](GrossCrossings/Amplification.lean) |
