# Verification guide for typical pairs

## The ratio of the two delays

[Sharp bounds, exceptional pairs and the finite certificate](ratio-extremes.md#reproduction-and-formal-scope)
· [The classification above 25](ratio-auxiliary.md)
· [The infinite family at 49](ratio-exception.md)

From the repository root, run

~~~sh
python -B -O paper/directional/pairs/check_ratio25.py
~~~

Expected counts of exact equalities among the retained planes are
4/25 at 65537 and 1038/7448 across the first ten primes above ten
million. Only the smaller test enumerates the primitive ternary
shells. The larger test minimizes both binary cosets and checks the
determinant inequality. [Scope of the Lean proofs](ratio25.md#4-reproduction-and-scope)
· [Paper proof of the distribution of the marked planes](marked-planes.md).

For the laws at higher layers, the sharp gap below 25, the marked
plane formula and its higher-dimensional extension, see the
[five additional checks](marked-results.md#reproduction) and
[Lean coverage](marked-results.md#lean-coverage).

## Typical pairs and moments

Use Python 3.10 or later, with the standard library only. From
`paper/directional/pairs` run the following.

```sh
python -B -O check_plane_layers.py
python -B -O check_completed_pairs.py
python -B -O check_mean.py
```

These scripts use explicit failure checks that remain active under
`-O`. No generated table is required. The second script uses the
[recognition code](../../recognition/verify.py) for the two censuses.

## Testing the cubic and fourth coefficients

* [Two consecutive inputs](delay-cubic-order.md#4-two-consecutive-inputs-below-the-sufficient-index-bound)
  use independent enumerations through $ke$ at $r=17$. Run
  `python -B -O check_cubic_order.py`. The two inputs have a prime
  and a semiprime reduced discriminant. Both give counts $(2,0)$.
  [DelayCubicCollision](../../../lean/GrossCrossings/Directional/DelayCubicCollision.lean)
  proves the competing plane cannot hit $L$ under the numerical
  hypotheses at $r\ge24$. The $r=17$ examples are separate checks.
* [The fixed-branch sieve](delay-kao.md#4-a-rational-check-below-twelve)
  uses `python -B -O check_delay_kao.py` for the rational inequality
  below 12. Neither the integration bounds nor these examples prove
  the infinitude of prime values. The [almost-prime conclusions](delay-cubic-attainment.md)
  use sieve theorems on paper.
* [Progression and sign counts](delay-signs.md#2-where-the-bias-arises)
  use `python -B -O check_delay_signs.py`. It verifies the image and
  multiplicities for 2,304 pairs $(r,B)$, then the local factor and
  its mean for all sign vectors at $B=385,1547,1147,355$.
  [DelayProgression](../../../lean/GrossCrossings/Directional/DelayProgression.lean)
  proves the index congruence, exact interval count, primitivity
  implication and forced square. The analytic estimates in the
  [growing-modulus argument](delay-growing.md) are on paper.
* [The exact correction and the fourth coefficient](delay-residue23.md)
  use `python -B -O check_delay_residue23.py` to verify the local tables
  for 88 residue pairs, the expansion through the constant term on
  the sample labels and both Pocklington certificates. The script
  bounds $J(p,L)$ for each pair. It does not assume $U(p)=L$.
  [DelayResidue23](../../../lean/GrossCrossings/Directional/DelayResidue23.lean)
  proves the coefficient bound from the integer identities and the
  allowed-label constraints. The exhaustion argument is on paper.

## The square-root scale

In the [reduction](strip-balanced.md), (R) is proved through
$\theta=0.376$, so (B) alone there would suffice for the optimal
square-root coefficient. Read [the second moment](strip-harmonic.md)
alongside [the reduction to it](strip-typei-nonzero.md).
Together they cover the rounding frequencies omitted by the constant mode.

Run `python -B -O check_strip_harmonic.py` in this directory.
It checks 71,232 phase and CRT identities with integer arithmetic,
including the constant phase in the conjugate product. For the
local identity (4), it compares coefficients in the ring of
$p$-th roots of unity for 14,772 triples at primes $3$ through $19$.
There are 1,828 cases with $s=0$ or $v=0$ modulo $p$.
[StripHarmonic](../../../lean/GrossCrossings/Directional/StripHarmonic.lean)
checks the phase split, both congruences, the paired phase,
and preliminary exponent bounds. These checks do not prove the
oscillatory estimates or the final summation.

For [the least-prime test](strip-least.md), run
`python -B -O check_strip_least.py` here. This compares the direct
divisor sum with the factorization sum and its upper tail on every
one of the 182,015 composite integers up to 200,000 for each cutoff.
For $47/125$, 19,639 summands have the same least prime on both
sides. The triple region contains 16 cubes, 186 products of two
distinct primes with one repeated, and 364 squarefree triples.
The auxiliary cutoff $2/5$ also tests ten integral thresholds.
[StripLeast](../../../lean/GrossCrossings/Directional/StripLeast.lean)
proves the truncated Möbius pairing, the upper crossing criterion
and its sign. [StripLeastLoss](../../../lean/GrossCrossings/Directional/StripLeastLoss.lean)
checks the reciprocal bound and loss arithmetic at $0.376$ and
$0.3759$. The integral and the estimates for [small least primes](strip-least-small.md)
and [fixed rectangles](strip-least-boxes.md) are on paper.
The required one-sided estimate at unbounded scales is open.

Run `python -B -O check_strip_projection.py` for the
[congruence projection](strip-balanced-characters.md#5-a-test-using-only-congruences).
It squares the kernel of reduction modulo each divisor $d$ directly,
checks its index and its membership rule, and verifies inversion
and full orthogonality. It covers 84,784 triples $(q,d,t)$ for
the odd moduli from 3 to 255 and $q(5),q(7),q(11)$.
These small indices test arithmetic only.
[StripConductor](../../../lean/GrossCrossings/Directional/StripConductor.lean)
checks the exponent bounds of Section 4, including the margin
$31/80000$ before subpower losses at the uniform cutoff $0.312$.
The projection estimates, [cubefree reduction](strip-cubefree.md)
and [mixed character bound](strip-character-order.md) are paper proofs.
The estimate for all remaining terms is open.

For the last bound, `python -B -O check_strip_mixed.py` checks 370
periods and four exponent calculations exactly. Its 30,750 complete-sum
tests use binary64 arithmetic without a certified roundoff bound.
They include repeated characters and serve as a numerical diagnostic.

For the [mean square over interval positions](strip-character-shift.md),
run `python -B -O check_strip_shift.py`. The integer checks include
1,008 blocks, both signs of the shift, prime powers, and the diagonal
of $ut^2\equiv u't'^2\bmod g$. [StripShift](../../../lean/GrossCrossings/Directional/StripShift.lean)
checks the exponent expansion and the strict upper endpoint
$1199/3200=0.3746875$. At $0.3745$ the saving for the added range
is $3/16000$ before subpower losses. The character average and
the extension to the actual signed test are paper arguments.

### Correlations between rows

Start with [the square before any deletions](high-delay-rectangles.md#3-exact-scope-in-the-bilinear-problem)
and [what the literature covers](cross-literature.md). Use the version
with $u$ shared for the following combined reduction.

1. Choose [rougher moduli](cross-quartic.md) with $\kappa=0.24$.
   For $U\le P^{0.404}$ remove the same row and all [pairs with a
   common prime](cross-upper.md) at a power saving.
2. Each remaining $v,v'$ determines at most one ordered pair of rows.
   [Repeated actual neighbours](cross-limit.md#5-removing-every-repeated-neighbour-between-rows)
   can be removed through $U=P^{0.41661}$. Pairs with no actual
   neighbour can still have nonzero comparison terms.
3. [Small reduced ratios](cross-limit.md) and
   [clusters of offsets](cross-count.md) have absolute estimates.
   Use the bounds for a single orientation when taking unions.

The [Lean index](../../../lean/README.md#correlations-between-rows)
identifies the finite identities. Prime distribution, sieve estimates,
asymptotic counts and the remaining signed inequality are outside
these Lean checks.

The [local count and two masks](cross-count-local.md#5-removing-all-same-row-terms-after-a-split)
give a separate way to remove all same-row terms **throughout**
the balanced range, including the endpoint. Section 7 localizes the
remaining tests using matching labels. One has to pay for the labels.
Estimates in the unmasked version need not hold after splitting.
For $0.3754\le a<0.4059375$ [intervals and colouring](cross-near.md)
also impose coprimality on all surviving pairs. With strict slack the
resultant argument dispenses with colouring.

### Signed comparisons

* [Moving bands](cross-bdh.md) keeps the square in the Type I
  argument. Through $U\le(2P)^{0.376}$ with $u$ truncated at that
  level, it compares any two rows against interval and divisor tests
  on one side. Section 4 gives the stronger version on rough factors
  with a fixed power of slack.
* [The mixed term](cross-cm.md) reduces the comparison side for
  fixed rough rectangles to a single divisor marginal in both
  orientations. Section 5 gives a power saving for individual pairs
  at the Type I level.
* [Hybrid Mellin bands](cross-delay.md) uses the Heath-Brown double
  sum separately in each row. The interval lengths are powers of $P$
  with exponent $0.0273$ throughout or $0.02765$ in the signed range.
  These are single bands. Adding the bounds over all bands does not
  give a saving.

[Near-rational additive frequencies](cross-lower.md) can also be
removed from the unshifted different-row term. Equation (2) gives
the cost including all mixed terms, in terms of the total energy.
[Averaging the rational witnesses](cross-lower-extended.md)
reaches denominator $P^{.2498}$ at residual $1$ for the signed
off-diagonal estimate. For $U\le P^{.49}$ the bilinear estimate
alone reaches $P^{.2515}$. The mixed same-row term in the latter
range remains outside that argument.

### Which signed sum is bounded?

For the [original test](cross-right.md) the lower bound is
$-12.8111 B_P$. The [extra rectangles](cross-right-ties.md) share
weight according to how many factors on each side are in the
lowest occupied prime cell. Their addition gives a different sum
with lower bound $-11.5641 B_P$. Both targets of $-0.925 B_P$
remain open. The [four-prime redistribution](cross-right-switch.md)
keeps all tested divisor totals on whole cells, all prime and triple
weights (at $\rho=0$), and changes the original test by order $B_P$.
This is a comparison sequence outside the quadratic parametrization.

Run `python -B -O cross-right.py` and `python -B -O cross-right-ties.py`
here for the rational enclosures and profile costs. The optimality
arguments apply to separate pricing of prime bands. See the
[Lean coverage](../../../lean/README.md#correlations-between-rows)
for the exact finite counts, logarithms and conditional inequalities.

### Tests using only composites

The original high-conductor inequality is sufficient for prime inputs.
The following are **alternative** sufficient conditions for the same
prime supply. The upper bounds in the last column remain open.
Each normalization is local to its note.

| Inputs to inspect | What is already proved | Upper bound still needed |
| --- | --- | --- |
| [Prime columns with a shared cofactor](cross-cm-prime.md) | First moment with the endpoint correction, prime powers removed | (2) with a fixed gap |
| [Weighted columns](cross-weighted-prime.md) | First moment on multiples and the harmonic norm of the Selberg weight | (1) below 9998 by a fixed margin |
| [Distinct rows](cross-distinct.md) | First moment $12+o(1)$ and the negligible cost of the four exclusions | (2) strictly below $144/5$ by a fixed margin |
| [Pairwise coprime inputs and moduli](cross-rough-sieve.md) | [Sifted mass including primes](cross-cm-rough.md) at least $14.93-o(1)$ | (2) below $222.9049$ by a fixed margin |
| [Signed projection to large cofactors](cross-upper-tail.md) | Möbius cancellation of all small cofactors and the norm (4) | (2), for example with $C=1.67$ at the stated cutoffs |
| [Moving endpoints](cross-one-row.md) | Mixed harmonic norm and its optimal limit within the given family | (5) with $C=2.4$ for the 256 specified intervals and suitable smooth weights |
| [Low prime labels removed](cross-limit-band.md#3-continuing-to-the-quarter-power) | All bins touching $[X^{.75}/2,X^{.924}]$ cost at most $3.531+o(1)$ in mass | (2) with 163.4 on the remaining bins |

Run `python -B -O check_cross_rough.py` for the lower sum
`14930538 millionths`. The sieve and the distribution estimates
are paper arguments. [A comparison with no prime mass](cross-upper-tail.md#what-the-first-moments-on-multiples-cannot-detect)
satisfies the first moments on multiples at every endpoint.

The cofactor $v=1$ carries the primes. None of the proposed upper
bounds uses it. In particular, a first moment that **includes** this
cofactor is insufficient to prove that it has positive mass.

### Cancellation in the cofactor comparison

For the original positive bins start with
[Poisson summation in both factors](cross-ratio-poisson.md) and
then [combine the rows before squaring](cross-upper-poisson.md).
For coprime moduli the difference of two Jacobi grids has a single
character on the product modulus. Burgess then gives cancellation
unless both moduli are squares. After counting exceptional pairs
and restoring the moving bins, all nonzero first frequencies of
the **smooth majorant** cost $O(\delta P^{-.006})$ in normalized
squared norm. Returning to the rounded entries still loses
$P^{.000125+o(1)}$ over the desired scale. This calculation drops
the restrictions on the two factors using positivity.

A second route compares [two sums of composite pairs](cross-right-dilates.md#4-calibrating-a-prime-cutoff-for-a-power-saving).
Their normalized difference recovers the prime mass $d_1$ to
a power-saving error. The part depending on the particular first
entry is controlled. A positive lower bound for the common part
is open. In [the row partition](cross-right-columns.md) an upper
and lower sieve can also be made close by varying the cutoff.
This gives no strict gap in the required direction.

From this directory run `python -B -O check_cross_bins.py` and
`python -B -O check_cross_phases.py`. The first checks the
interval costs and remaining margins with rational arithmetic.
The second checks 18,754 Gauss completions, 41,055 translations
and 19,233 pairs on the Jacobi grids by exact integer arithmetic.
For the finite identities verified in Lean see
[the audit index](../../../lean/README.md#correlations-between-rows).

### Fixed widths and the liminf

[Two Selberg squares](cross-limit-sift.md) recover the logarithms
at the **actual** bin width. For every allowed rounding width
$\omega$, the normalized good-pair sum $G$ obeys
$$
                    18.4<G\le K/\omega
$$
for sufficiently large blocks, with $K$ independent of the width.
[Simultaneous coprime selections](cross-limit-sift.md#4-coprime-selections-in-many-bins-simultaneously)
are possible across all heavy bins. Here the inputs are composites.
The [geometric argument](cross-cm-width.md) only needs one prime
on arbitrarily large blocks for each of arbitrarily small fixed
widths. A bound of $G\le222.905$ on such blocks would suffice.
This is the open hypothesis in
[`CrossWidth.prime_liminf`](../../../lean/GrossCrossings/Directional/CrossWidth.lean).
The constant-order estimate at fixed width leaves that hypothesis
unresolved.

### Large conductors

Read [the simultaneous reduction](high-conductors.md) first.
The estimates on the original sum use the same signed boxes and
normalization throughout.

For the [individual modulus bound and factor deletion](high-count.md),
run `python -B -O check_high_count.py`. The 687,225 congruence tests
include 25,823 with noncoprime `g` and `f`. They test the arithmetic
reduction in (2). The sum estimates and the passage to (6) are on paper.

Run the other checks in this directory with Python 3.

```sh
python -B -O check_high_kernel.py
python -B -O high-lower-check.py
python -B -O high-upper-credit.py
```

The [kernel test](check_high_kernel.py) checks multiplicities, coverage
and packing in 21 finite abelian groups (4,646 normalized sets and
306 target sizes). The [first credit test](high-lower-check.py)
checks 20 and 48 multiplicity patterns and cuts, then the constant
12.87 and the sufficient and necessary margins 0.00074 and 0.00057.
The [refinement](high-upper-credit.py) checks the new cutoffs, cost
below 11.8908 and final constant 12.817 by rational arithmetic.
For the division between formal and analytic arguments see the
[Lean guide](../../../lean/README.md#large-conductors).

For the [additive expansion](high-top-major.md#4-reproducing-two-finite-checks)
and [divisor-test counterexample](high-cm-switch.md), run

```sh
python -B high-top-check.py
python -B -O high-cm-switch-check.py
```

Keep assertions enabled for the first script. It checks 7,043 Gauss
sum squares and 15,140 frequency tuples. The second checks the rational
capacity bounds and an example with prime change $-2$, total change
zero and two nonzero divisor discrepancies, $-1$ at 3287 and $+1$
at 3289. See [the comparison guide](high-comparisons.md) for what
changes in the examples and in the multiplier averages.

### Limits of the divisor tests

For limits on deductions from Type I, read the
[Liouville example](strip-least-parity.md), the
[localized construction](strip-least-switch.md) with its
[semiprime supply](strip-least-products.md), and the
[support lower bound](strip-support.md).
[StripSwitch](../../../lean/GrossCrossings/Directional/StripSwitch.lean)
proves the finite transport identities, the divisibility and orientation
arguments, preservation on products of at least three factors and the
cell-length condition in the all-interval approach. The short-interval
prime estimates, existence of the redistribution, random thinning
and optimal size bounds are paper arguments.

The [row supply](strip-balanced-supply.md),
[comparison](strip-balanced-model.md), [low range](strip-balanced-i.md)
and [constant rounding mode](strip-typei-zero.md) are paper proofs.
The [lower](strip-balanced-transfer.md#5-the-optimal-constant-under-the-original-fm-hypotheses)
and [upper](strip-balanced-upper.md) constants under the standard
Ford–Maynard hypotheses are separate from establishing those hypotheses
for an arithmetic sequence.

In this directory run `python -B -O check_strip_balanced.py`. It checks
all 18 unit classes modulo 27, the [rational integral enclosures](strip-balanced-upper.md#5-rational-enclosures-at-1950),
and the [greedy divisor test](strip-balanced-transfer.md#3-detecting-a-central-divisor-by-blocks)
on $2\le n\le 50000$ at $\theta=19/50,2/5,7/20$.
For every squarefree $d\mid n$ up to $n^\theta$ it compares the
subset test with the actual divisors. It also checks the Möbius sum
on noncentral integers, including repeated primes. The final line
is `all central-divisor tests passed: 493851`.
[StripBalanced](../../../lean/GrossCrossings/Directional/StripBalanced.lean)
checks the two- and three-coordinate cases, excludes longer lists,
bounds the product on the triangle and checks the rational margin.
The integral and the sieve transfer use separate proofs.

## Primes below the transition

Start with [the prime count below 23/40](strip-beyond-primes.md).
The [change of weight](strip-beyond.md) cancels the entire contribution
with exactly one middle coordinate. Inspect [the comparison and repeated
factors](strip-beyond-inputs.md) for the new analytic inputs.
Run `python -B -O check_strip_beyond.py` for the two rational lower
bounds $53/5000$ and $23/2500$. [StripBeyond](../../../lean/GrossCrossings/Directional/StripBeyond.lean)
checks both sets of exponent inequalities, the finite convolution
and the sign with at least one middle coordinate. The all-large sign,
analytic estimates and prime count are paper proofs.

For the underlying [equal-threshold argument](strip-edge.md), check the
[long Type I range](strip-mean-sharp.md) or [an independent version](strip-energy.md),
and the two Type II estimates [for small factors](strip-small.md) and
[for larger factors](strip-bdh.md). The scale of the larger factor
is used to recover individual terms in the [three- and four-prime losses](strip-edge-margin.md).
Run `python -B -O check_strip_edge.py`. The last line is
`edge integral margin > 0.0156`. The method stops at $t=7/40$
under its stated interval constraints. [StripEdge](../../../lean/GrossCrossings/Directional/StripEdge.lean)
proves these constraints, the small-coordinate argument and the
implication from the counting lower bound to the theorem with
$\varepsilon$. The count itself is an analytic input.

The earlier bounds below give the steps of the argument separately.

For [the two-interval bound](strip-double.md), run
`python -B -O check_strip_double.py`. The final line should read
`double-strip integral margin > 0.0486`. Inspect the [five integrals](strip-double-margin.md#1-three-factors-without-overlap)
for the exact part recovered by [the larger factors](strip-bdh.md).
[StripDouble](../../../lean/GrossCrossings/Directional/StripDouble.lean)
checks the new inequalities for exponents, including the common cutoff
for the two short-vector estimates. The proof that this yields many
primes with any [permitted limiting slope](strip-slope.md) is on paper.

[The count for distinct primes](strip-primes.md) uses a modified step
in the Ford–Maynard sieve. In particular the original pointwise hypothesis
is too strong for the immediate bound on the normalized negative part.
See [the boundary estimate](strip-mean.md#6-the-pointwise-hypothesis-in-the-polytope-argument)
and [the treatment of repeated large factors](strip-primes.md#2-applying-the-sieve).
Run `python -B -O check_strip_margin.py` for the rational bounds in
[the integral calculation](strip-transfer.md#4-a-rational-margin).
It should print `strip margin > 0.0013`. The script checks upper sums
and tails. The reduction to the integrals and the prime estimates are
paper proofs. [StripWindow](../../../lean/GrossCrossings/Directional/StripWindow.lean)
and [StripPower](../../../lean/GrossCrossings/Directional/StripPower.lean)
verify the exponent inequalities and the logarithmic limit.

## The critical scale for unequal minima

[Going below the transition](delay-amplified.md) and
[the sparse relative bound](delay-sparse-critical.md) are analytic proofs.
Build the [Lean package and audit](../limits/CHECKS.md#lean) to check the
following finite or abstract steps.

| Files under `GrossCrossings/Directional` | Scope |
|---|---|
| [DelayInverse](../../../lean/GrossCrossings/Directional/DelayInverse.lean) | Signed inverse identity, reduced denominator and approximation in the [off-diagonal estimate](delay-prime-sieve.md#3-comparison-of-close-frequencies). |
| [DelayLocalProduct](../../../lean/GrossCrossings/Directional/DelayLocalProduct.lean) and [DelayLocalInteger](../../../lean/GrossCrossings/Directional/DelayLocalInteger.lean) | Exact CRT average $V/F$ with the extra divisibility constraint and an invertible affine change. |
| [DelaySieveMass](../../../lean/GrossCrossings/Directional/DelaySieveMass.lean) and [DelaySieveBound](../../../lean/GrossCrossings/Directional/DelaySieveBound.lean) | Comparison of masses, bounds on the transformed coefficients, and the conditional estimate assuming a finite period identity. |
| [DelayZeroChain](../../../lean/GrossCrossings/Directional/DelayZeroChain.lean) | A run of good indices under nesting, the wider uniqueness region and growth of the log moduli. |

The correspondence of zero sets with Dirichlet characters, the prime
estimates, the passage from finite periods to interval estimates, and
the final prime counts have no end-to-end Lean claim.

## Finite arithmetic

1. [Plane classes](check_plane_layers.py). Enumerate reduced proper
   classes directly and compare with a divisor count for class numbers.
   Test the congruences and completion labels in
   [Sections 1–2](fixed-planes.md#1-completion-labels). Expected totals
   are 577 parameter pairs, 54,816 proper classes, 4,733 completable
   classes of content one and 860 of content four, and 8,927 labels up
   to simultaneous sign. Use `--case 15 101 --rows` to inspect a single
   layer. This step counts labels before lattice isometries.
2. [Completed lattices](check_completed_pairs.py). Reconstruct all
   2,811 and 5,140 types for $p=65537$ and $p=120011$, respectively.
   Compare the relevant completions by explicit basis changes and check
   both first differences for the selected planes, 306 unordered pairs
   in total. At $p=39346847$, check all 28 pairs of the eight constructed
   types. This last example does not enumerate all types at that prime.
   Use `--details` for the witnesses. See [the breakdown by plane
   and first norm](many-completions.md#an-eight-type-example-and-a-finite-check).
3. [Mean](check_mean.py). Enclose two products, their infinite tails
   and $\pi$ by rational intervals. Compare the [expected bounds](mean.md).
   This evaluates a limiting constant. No convergence rate from a finite
   prime sample is inferred.

## Dependence

From the same directory run

```sh
python -B -O check_shift_covariance.py
python -B -O check_edge_shift.py
```

The [covariance check](check_shift_covariance.py) uses 148 disjoint
cells from the slope law and treats the remaining terms by bounds.
It gives $3070<10^9\cdot 8\operatorname{Cov}(Z,\mathcal S)/(9\pi)<3162$.
The [edge check](check_edge_shift.py) uses rational enclosures through
$k=256$ and bounds the infinite remainder. It gives
$1604<10^7\cdot24\pi(\mathbb E Y_+-\mathbb E Y_-)/63<5481$.
See [the reduction to these intervals](joint-extreme-shift.md). The
probabilistic and analytic arguments, including the two moving
threshold results, are on paper.

## Unequal minima

The [theorem and proof map](unequal.md) use the following finite checks.
From `paper/directional/pairs` run

```sh
python -B -O check_unequal.py
python -B -O check_hexagon.py
python -B -O check_unequal_limit.py
python -B -O check_unequal_second.py
python -B -O check_unequal_sieve.py
python -B -O check_unequal_third.py
python -B -O check_unequal_fourth.py
python -B -O check_unequal_irreducible.py
python -B -O check_degree_intersections.py
python -B -O check_unequal_parity.py
python -B -O check_parity_cubic.py
python -B -O check_slope_fibres.py
```

* [All pairs below 4096](check_unequal.py). The type representatives
  come from the [recognition audit](../../recognition/independent-audit/results/type-signatures.csv.gz).
  The program recomputes the shells and counts for 564 primes, 50,682
  types and 6,228,362 ordered pairs. It tests the [plane formula](unequal-examples.md)
  in 8,078 directions with two shared short norms. The largest ratio
  with unequal minima occurs at 883, types 22 and 18.
* [Binary forms](check_hexagon.py). At the 563 odd primes below 4096,
  the negative component contains 17,901 of 35,802 proper classes,
  exactly half at each prime. This checks the [component convention](hexagon.md).
* [Large witness](check_unequal_limit.py). A prime certificate and two
  matrices give $1.68592401558<h_X/p^{3/4}<C<1.68592401572$.
  [Why the bounded arithmetic suffices](unequal-bdh.md#4-a-numerical-witness-with-a-short-prime-certificate).
* [Polynomial family](check_unequal_second.py). The example
  $r=41$, $p=28118980481843$ gives $h_X=20585665523$, with the first
  vector outside the plane at 20585847044. The program also checks
  irreducibility and absence of a fixed prime divisor. The assertion
  about [infinitely many simultaneous prime values](unequal-second.md)
  requires a separate hypothesis.

* [Short root intervals](check_unequal_sieve.py). At all odd primes
  through 19, 6,138 residue checks and 387,072 differences of
  frequencies are exact. The 6,096 nonconstant Fourier checks use
  a tolerance of $10^{-9}$. See [the estimate and scope](unequal-sieve.md#4-small-arithmetic-checks).

* [Upper curve](check_unequal_third.py) and [next family](check_unequal_fourth.py).
  The pairs at $p=20420627$ and $24587585807$ first lead at
  510695 and 104645679. Neither finite calculation asserts a
  maximum over all types at that prime.
* [Irreducibility](check_unequal_irreducible.py). Of 14,998 branches
  below $D=30000$, 14,997 have irreducible reductions at some prime
  through 421. A [second test](check_degree_intersections.py) includes
  $D=30000$ and intersects possible factor degrees at primes through
  83. The exceptional polynomial has the factor $T-1$.
  [The argument for all larger parameters](unequal-irreducible.md)
  uses a resultant. None of these checks proves infinitely many
  simultaneous prime values.

* [Four residue classes](check_unequal_parity.py) and
  [the next coefficient](check_parity_cubic.py). These test
  primality certificates, labels, primitive shells, polynomial
  identities and local conditions at $r=16361$ and $111043$.
* [Slope table](check_slope_fibres.py). The arithmetic tests give
  [119 possible combinations](slope-fibres.md) of a residue modulo
  24 and a slope at least $7/40$. The table also accounts for
  the tail below $7/40$.

The index obstruction and the sharp real inequality are Lean theorems
with explicit geometric inputs. The CM equidistribution, analytic sieves,
the counting limit and the endpoint expansion are paper arguments.

## Prime and almost-prime discriminants

For [the three-factor strips](strip-quadratic.md) and
[the averaged eight-factor result](strip-cubic.md), the integer
$N$ can be composite. These do not establish a prime value.
Run `python -B -O check_strip_cubic.py` for the rational enclosures
giving $7.9971<8$. [StripAlmost](../../../lean/GrossCrossings/Directional/StripAlmost.lean)
checks the polynomial, residue and coprimality identities for the
two rows and the exponent and threshold arithmetic. The trace bound
is quoted from Löffel's doctoral thesis, Theorem 2.6.3.

From this directory use the standard library only.

~~~sh
python -B -O check_parity_almost.py
python -B -O check_sieve_shells.py
python -B -O check_cubic_order.py
python -B -O check_delay_kao.py
python -B -O check_delay_signs.py
python -B -O check_delay_residue23.py
python -B -O check_small_fourth_example.py
~~~

* The [label and plane checks](unequal-parity-almost.md#6-exact-examples)
  use the earlier parity helpers. The [independent enumerator](sieve-shells.md)
  constructs both ternary Gram matrices for six cases and visits every
  primitive vector through $2ke$. In all six the first excess has counts
  $(2,0)$ and the cumulative counts through that norm are $(328,58588)$.
* The [larger prime example](small-fourth-example.md) checks the primality
  chain, the first excess and three rational enclosures. Each finite prime
  example concerns an ordered pair. No full enumeration of order types
  at those primes is needed or asserted.
* [DelayParityAlmost](../../../lean/GrossCrossings/Directional/DelayParityAlmost.lean)
  verifies the nonsquare, uniqueness and norm identities used in the
  collision analysis. The sieve, asymptotic estimates and the
  [progression criterion](unequal-prime-routes.md) are paper arguments.
  The uniform prime estimate in that note is a hypothesis.

## The joint cluster set

The [quadrant proof](elementary-clusters.md) uses
[the finite covering argument](long-gap-centres.md#1-counting-distinct-left-endpoints).
The two files [LongGapShift](../../../lean/GrossCrossings/Directional/LongGapShift.lean)
and [LongGapCentres](../../../lean/GrossCrossings/Directional/LongGapCentres.lean)
verify the translate, the choice of the preceding prime and the multiplicity
bound. The covering construction, the analytic estimates and the limiting
argument are on paper. The [relative lower proportion](joint-clusters.md)
and the [two larger growth scales](long-gap-growth.md) use additional results.

## Short intervals

The [comparison of hypotheses and lengths](simultaneous-all.md#extensions-beyond-eighth-powers)
distinguishes sparse powers from well distributed centers.
For the analytic argument check [the possible real zero](near-one.md),
then the [three groups](general-windows.md#6-three-groups-up-to-the-exponent-1330)
or [the two polynomials](spaced-centers.md#two-polynomials).
The [Lean audit](../limits/CHECKS.md#lean) includes
[WindowExponents](../../../lean/GrossCrossings/Directional/WindowExponents.lean),
[OptimalWindow](../../../lean/GrossCrossings/Directional/OptimalWindow.lean)
and [SpacedCenters](../../../lean/GrossCrossings/Directional/SpacedCenters.lean).
They prove inequalities for real exponents from moment and large-value
bounds and check the endpoint examples. The character estimates,
large-value theorems and passage to prime sums are paper arguments.

## Formal results

For the two length transitions see [the scope of the Lean proofs and the finite checks](window-verification.md). For the separate prime-value question see [the eight-factor computation](prime-values-status-v09.md#what-can-be-checked-independently).

Use the [pinned Lean project](../../../lean/README.md) and
[axiom audit](../../../lean/Audit.lean). In `GrossCrossings.Directional`
the following provide several independent entry points.

| Module | Checked implication |
|---|---|
| [ManyCompletions](../../../lean/GrossCrossings/Directional/ManyCompletions.lean) | `Many.first_excess` gives the least norm and both counts, `Many.inequivalent` excludes an integral isometry, and `Many.infinitely_many` uses Dirichlet's theorem for fixed $6\le k<a$. The prime examples 1663 and 133853 include every direction between the displayed labels. |
| [CompletionLabels](../../../lean/GrossCrossings/Directional/CompletionLabels.lean) | `Many.label_card` counts the labels as $2^{\omega(k)-1}$, including even and nonsquarefree $k>1$, by counting idempotents modulo $k$. |
| [Rigidity](../../../lean/GrossCrossings/Directional/Rigidity.lean) | `short_basis_rigidity` recovers the isometry from the three represented basis norms under the shortness conditions. See [sign consistency](../../../lean/GrossCrossings/Directional/RigiditySign.lean) and [transport](../../../lean/GrossCrossings/Directional/RigidityTransport.lean). |
| [SaturatedExtension](../../../lean/GrossCrossings/Directional/SaturatedExtension.lean) | Basis extension and polar transport for saturated pairs, using [the integer minors](../../../lean/GrossCrossings/Directional/SaturatedBasis.lean). |
| [PairTail](../../../lean/GrossCrossings/Directional/PairTail.lean) | Given projection and basis data, three-norm rigidity and no earlier excess, the geometric alternatives for $H^3\ge27p^2$ and $H<\min(h_X,p)$. |
| [DelayIndex](../../../lean/GrossCrossings/Directional/DelayIndex.lean) | Given the transferred plane and a shorter vector of norm $e$ in its saturation, the order $m$ of that vector gives $2\le m$, $m\mid r$ and $h_X\le m^2e\le r^2e$ in the stated range. |
| [DelayOpt](../../../lean/GrossCrossings/Directional/DelayOpt.lean) | The continuous upper bound $C$, its optimizer and [quantitative stability](../../../lean/GrossCrossings/Directional/DelayStability.lean). |
| [DelayPrimeGap](../../../lean/GrossCrossings/Directional/DelayPrimeGap.lean) | Transfer from an interval without candidate prime indices to a bound on the deficit, under the real constraints. |
| [EdgeSimplex](../../../lean/GrossCrossings/Directional/EdgeSimplex.lean) | The linear change of variables, coefficient identity and $5/13$ slice in the [endpoint proof](unequal-edge.md). |
| [EdgeVolume](../../../lean/GrossCrossings/Directional/EdgeVolume.lean) | The fourfold linearized volume and the two mechanisms in the [endpoint integral](unequal-edge.md). |
| [EdgeMarks](../../../lean/GrossCrossings/Directional/EdgeMarks.lean) | The four joint volume fractions with a gap cutoff in the [marked endpoint calculation](unequal-moving.md#the-four-cells). |
| [DelayProfile](../../../lean/GrossCrossings/Directional/DelayProfile.lean) | The fixed-index real optimum near the maximum and the ratio $7/19$ of the absolute slopes in the [neighboring prime calculation](delay-window.md). |
| [GapTransform](../../../lean/GrossCrossings/Directional/GapTransform.lean) | The right derivative of the truncated mean and its [exponential characterization](gap-inversion.md). No prime-gap law is assumed or proved in this module. |
| [PrimeWindow](../../../lean/GrossCrossings/Directional/PrimeWindow.lean) | Finite asymmetric distance tests and emptiness of a union of intervals in the [Poisson criterion](gap-process.md). |
| [DelayCorrection](../../../lean/GrossCrossings/Directional/DelayCorrection.lean) | Arithmetic optimization, forced polynomial and [rounded norm](unequal-third.md) under explicit constraints. |
| [DelayFourth](../../../lean/GrossCrossings/Directional/DelayFourth.lean) | The [two candidate progressions](unequal-fourth.md), general rounded identity and absence of a fixed prime divisor. |
| [ResultantGap](../../../lean/GrossCrossings/Directional/ResultantGap.lean) | The rational root bounds and separation of 637 possible divisors from the [limiting centers](unequal-irreducible.md). |
| [DelayParity](../../../lean/GrossCrossings/Directional/DelayParity.lean) | For $p\equiv1\bmod4$, a determinant congruence restricts the integer shift. The corresponding two linear constraints have minimum $29/24$. |
| [DelayParityCubic](../../../lean/GrossCrossings/Directional/DelayParityCubic.lean) | The discrete minimum $23/16$ for the [next coefficient](unequal-parity-cubic.md), given the two inequalities. |
| [SlopeFibres](../../../lean/GrossCrossings/Directional/SlopeFibres.lean) | [Which residues support each slope](slope-fibres.md), the 23 and 16 counts, and their mass calculation, starting from the finite sign tests in HeadMass. |
| [ShiftCore](../../../lean/GrossCrossings/Directional/ShiftCore.lean) | [Periodic shifts](twisted.md), iteration given a terminal bound, and [control of the exceptional set](simultaneous-all.md) given a fourth moment, including the integral error and the use of complex phases. |
| [JointWindow](../../../lean/GrossCrossings/Directional/JointWindow.lean) | [Both widths and the final coefficient](joint-windows.md), with finite summation of the conditional estimates and the relative limit given the errors. |
| [MovingTransfer](../../../lean/GrossCrossings/Directional/MovingTransfer.lean) | [Moving cutoffs](moving-law.md). One switch for a monotone test, avoiding switches with two and three intervals, and a uniform estimate under dyadic bounds. |
| [WeightedPrefix](../../../lean/GrossCrossings/Directional/WeightedPrefix.lean) | [Transfer to sparse samples](joint-clusters.md) for signed sequences and events given initial-segment estimates and decreasing weights. |
| [EarlySaturation](../../../lean/GrossCrossings/Directional/EarlySaturation.lean) | A saturated transfer is forced if $4kg\le H$ under the stated comparison hypotheses. Here $g$ is the squared norm of a centered projected lift. |
| [DeepPair](../../../lean/GrossCrossings/Directional/DeepPair.lean) | For $p>2^{30}$, $d>p^{1/6}$ and $h_X>2p^{29/30}$, the projected data and first excess imply a shared saturated plane with $6\le k<p^{1/30}$. The rigidity and extension inputs are proved in the modules above. |
| [HaarSupport](../../../lean/GrossCrossings/Directional/HaarSupport.lean) | The support bound, equality configuration and quantitative localization under the projected area and shift conditions. |
| [WalshPhase](../../../lean/GrossCrossings/Directional/WalshPhase.lean) | For a finite block of signs, the factorization, cosine and Gaussian bounds, including arbitrary powers of a finite Walsh polynomial. |

The Lean theorems use explicit matrices. The correspondence with
maximal orders, the class numbers and their distribution, equidistribution
of shapes, the Haar integration and the infinite-product Fourier argument
are paper inputs or paper proofs. Neither the scripts nor the Lean checks
certify the full asymptotic law.
