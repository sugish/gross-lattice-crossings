# The first four completions, fixed-maximum Frobenius tails and multiple labels

## Which four arrive first?

Choose **a plane**, uniformly among the eligible unoriented classes in
[the sampling rule](poisson-planes.md#1-sample-and-result), then take its
first four completions in order of first strict excess. With
$m=\omega(k)$ and $M=2^{m-1}$ there are $M$ completions. Let $E$ mean
that two of these four sign rows have the same sum as the other two.

| Selection rule | Probability of $E$ as $m\to\infty$ |
|---|---|
| Four distinct labels chosen uniformly | $\sim 3(3/8)^{m-1}$ |
| First four in order of excess | $\sim (3J/4)(3/4)^{m-1}$, where $J=1-16/(3\pi^2)$ |

The ratio is asymptotic to $JM/4$. Both probabilities vanish. This
explains how a large *relative* effect can survive convergence of the
label law in total variation. [Four early Gross completions](poisson-gross-top4.md)
also treats relations on the torus. When $k\equiv2\pmod4$, among the
first four **conditional on a torus relation**, the probability of
rank four tends to $1/4$. In the other cases the two tests agree.
[An eight-label example](poisson-top4.md#1-result) exhibits the difference.

* Start with [a single plane at $k=30$](poisson-planes.md#5-a-family-of-four-by-hand)
  and the [iterated Poisson limit](poisson-planes.md). The delay is
  measured from $p/k$. Fix the content row of the plane throughout.
* The [signed torsion model](poisson-signs.md) yields the
  [first four theorem](poisson-top4.md). See also
  [quantitative bounds](poisson-rates.md), [the growing moment range](poisson-dual.md),
  [logarithmically many moments and a divergence example](poisson-multiscale.md),
  [higher corrections on compact shape sets](poisson-expansion.md)
  and [averaging over the cusp](poisson-haar-remainder.md).
* For actual Gross planes, the simultaneous limit requires the
  [uniform estimate](poisson-level.md#1-result-and-external-input).
  Using Venkatesh's Theorem 7.1 **as stated** covers $k=p^{o(1)}$
  and a sufficiently small positive power of $p$, with $\omega(k)\to\infty$.
  The source omits its proof. The [spectral audit](poisson-spectrum.md)
  examines a separate route to explicit exponents. No particular
  numerical exponent from that audit is needed here.

### How many moments look Poisson?

Let $r$ be the order of the factorial moment and put
$x_m=2^{r-1}/(m\log m)$. Over the full Haar distribution of shapes
there is a [strict threshold](poisson-threshold.md) at the unique
positive root
$$
 (1+d_*)\log(1+d_*)-d_*\log d_*=\log 2,\qquad d_*\approx0.29381537 .
$$
* If $\limsup x_m<d_*$ the factorial moment in the unit window
  tends to one **uniformly** over pairwise coprime input orders
  at least three. There is also an exponentially accurate weighted
  interval estimate.
* If $\liminf x_m>d_*$ and $r=O(\log m)$ the moment
  [diverges for the first $m$ odd primes](poisson-second-order.md).
  This is an example.
* With the [same rounding rule](poisson-threshold.md#9-the-limiting-ratio-alone-does-not-determine-the-answer)
  and the same odd-prime family, two subsequences with $x_m\to d_*$
  give limits one and infinity. The speed of approach matters.
* [Inside the critical window](poisson-inner-window.md#8-approaching-the-critical-ratio),
  the sign change of an explicit prime product locates a center $m_0(r)$.
  For each large order $r$, the estimates leave at most
  $O(\log m_0\log\log m_0)$ integer positions near that center undecided.
  The finite product alone does not decide the moment at the center.

See [the leading term](poisson-critical.md) for the different compact
range and [the second logarithmic term](poisson-subcritical.md) for
the preliminary estimate. For Gross planes use
[the transfer conditions](poisson-threshold.md#8-moving-gross-levels).
The [marking argument](poisson-mark-level.md) needs principal level
$4k$ for content one and $2k$ for content four. It is specific to
functions of the marked shape.

## What changes if the largest coin is fixed?

Choose an ordered vector $(a_1,\ldots,a_n,q)$ uniformly, with
$1\le a_i\le q$ and joint gcd one. Take $n\ge2$. The largest integer
missing with **strictly positive** coefficients is $f$, and
$Z=f/(q\prod_i a_i)^{1/n}$. The [fixed-modulus theorem](frobenius-tail.md#theorem-a)
measures the worst $R^n\Pr_q(Z>R)$ in terms of the prime divisors of $q$.

The [critical moment](frobenius-critical-constant.md) satisfies
$$
  \mathbf E_q Z^n\sim\frac{n^2-1}{2\zeta(n)}\log q .
$$
This holds through all moduli, even though the limiting tail constant
can fail at moving thresholds. For instance the coefficient for three
coins is $9/\pi^2$. The comparison with Ustinov and Strömbergsson in
that note describes the overlap with earlier work.

| Question | Argument |
|---|---|
| When is the limiting tail constant valid? | [Criterion](frobenius-uniform.md#criterion), [relative formula](frobenius-profile.md#main-term) |
| How large can the worst tail be? | [All accumulation values](frobenius-variational.md#all-limits) |
| What gives the first extra term in the critical moment? | [Finite counts](frobenius-critical.md), [the divisor correction](frobenius-remainder.md) |
| What happens as the exponent moves? | [Fixed exponent above the critical order](frobenius-supercritical.md), [two-sided transition](frobenius-moment-transform.md), [optimization argument](frobenius-optimization.md) |

The optimization of a moment above the critical order and the
optimization of the tail are separate problems. Their constants
$\mathcal M_n$ and $M_n$ are defined by different functionals.

[Finite thresholds](frobenius-endpoints.md) compute all three suprema
in Theorem A. In particular the strict tail uses a **left limit** at
each observed value. [Counting strips](frobenius-critical-strips.md)
and [summing supported boxes](frobenius-critical-upper.md) give
matching logarithmic bounds by finite arguments. See also
[below the critical order](frobenius-subcritical.md) and
[five families of moduli](frobenius-families.md).

### Four denominations

With three variable coordinates, $C_3(q)=\sup_{R>0}R^3\Pr_q(Z>R)$.
The [unique extremal profile](frobenius-cutoff.md) gives the following
test along any sequence $q\to\infty$.
$$
 \frac{C_3(q)}{\log\log q}\longrightarrow M_3
 \quad\Longleftrightarrow\quad
 \sum_{p\mid q,\ p\text{ prime}}\frac{\log p}{p}\sim\log\log q,
 \qquad M_3\approx0.36329475067749 .
$$
Products of the first primes attain this value. The
[four-endpoint argument](frobenius-cutoff-short.md) checks the key
algebraic exclusion in Lean. The variational reduction, properties
of the Dickman law and identification of the maximizing profile use
paper arguments. See also [sharpness after the second term](frobenius-sharp-remainder.md)
for the critical moment when $n\ge4$.

The [stability calculation](frobenius-stability.md) locates the most
and least damaging small shortages of primes. In the most damaging
case, [moving the threshold](frobenius-second-variation.md) changes
the sign of the second-order term.

### More denominations

For small fixed shortages, [the optimal location](frobenius-reversal.md)
changes with the number of denominations. In [large dimension](frobenius-global.md),
full prime density is the unique tail maximizer. Given any fixed
$\eta>0$, for $n$ sufficiently large depending on $\eta$, a prescribed
mass at least $\eta$ maximizes the tail when placed at the right end
and minimizes it at the left end. The Gaussian approximation has
uniform **absolute** error on its stated scale. These are statements
about the limiting profiles after taking the modulus limit at fixed $n$.

## Several multiples of one point

In [the prime-order experiment](multiple-atoms.md), retain all
$r-1$ distance ratios. When the torus dimension equals $r$, the
typical contribution is $1/r$ of the mean atomic mass. After
conditioning on an atom, the chosen shortest relation contributes
with limiting probability $(r-1)/r$. This experiment samples a Haar
lattice and a point of prime order. It has its own probability law.

## Proof status and reproduction

The asymptotic theorems above are **paper arguments**. The following
Lean results and exact finite tests check specific steps. They do
not certify the analytic inputs or establish priority.

* [SignCube](../../../lean/GrossCrossings/Directional/SignCube.lean)
  treats dense sections of the sign cube, including the sharp $5/8$
  bound. [MarkedDeterminant](../../../lean/GrossCrossings/Directional/MarkedDeterminant.lean)
  proves divisibility of minors and a height bound.
  [SignTorsion](../../../lean/GrossCrossings/Directional/SignTorsion.lean)
  counts relations in a commutative group and
  [SignUniform](../../../lean/GrossCrossings/Directional/SignUniform.lean)
  computes the uniform probability and limit.
  [SignSelection](../../../lean/GrossCrossings/Directional/SignSelection.lean)
  deduces the amplification and the quarter share **assuming** the
  selected-label asymptotics.
* [FrobeniusShort](../../../lean/GrossCrossings/Directional/FrobeniusShort.lean)
  discharges the finite Fourier hypothesis. For $q>1$, positive
  $a_i\le q$ and joint primitivity, `gap_comparison` gives
  $q/3\le fD\le 200n(n+2)q$ for the actual minimum $D$ in
  [Lemma 1](frobenius-tail.md#2-a-short-relation-from-a-missing-residue).
  `at_threshold` produces the witness for every $0<L\le f$.
  [FrobeniusComparison.fixed_modulus](../../../lean/GrossCrossings/Directional/FrobeniusComparison.lean)
  proves **both** bounds comparing the worst tail with the gcd
  statistic in (A) for $n\ge2$ and every $q>1$. The threshold in
  the Frobenius tail is strict, while the gcd tail includes equality.
  [FrobeniusMoments](../../../lean/GrossCrossings/Directional/FrobeniusMoments.lean)
  bounds the finite moment by a sum over geometric thresholds.
* [FrobeniusClassification.fixed_maximum](../../../lean/GrossCrossings/Directional/FrobeniusClassification.lean)
  completes Theorem A through the prime-divisor criterion.
  [Consequences](../../../lean/GrossCrossings/Directional/FrobeniusClassificationFamilies.lean)
  include comparison for equal radicals, with constants depending
  only on dimension. [FrobeniusOrdinary](../../../lean/GrossCrossings/Directional/FrobeniusOrdinary.lean)
  relates the two conventions for the Frobenius number, including
  the case of a unit coin.
  [FrobeniusMomentLower.lower](../../../lean/GrossCrossings/Directional/FrobeniusMomentLower.lean)
  proves the logarithmic lower bound for every modulus greater than one.
* Start from [the finite sample](../../../lean/GrossCrossings/Directional/FrobeniusWitness.lean).
  [FrobeniusMomentAll.all_moduli](../../../lean/GrossCrossings/Directional/FrobeniusMomentAll.lean)
  proves $\mathbf E_q Z^n\asymp_n\log q$ for all $q\ge2$,
  with constants chosen before the modulus. The exact asymptotic
  coefficient remains a paper result.
  [FrobeniusSubcritical.uniform](../../../lean/GrossCrossings/Directional/FrobeniusSubcritical.lean)
  and [FrobeniusTruncated.uniform_cutoff](../../../lean/GrossCrossings/Directional/FrobeniusTruncated.lean)
  give uniform bounds and a common cutoff for integer orders $0\le s<n$.
* [SignTransition.root](../../../lean/GrossCrossings/Directional/SignTransition.lean)
  proves existence, uniqueness and $0.29381<d_*<0.29382$.
  The sharper numerical bracket is a rational computation.
  The matching asymptotic estimates are paper arguments.
* [MultipleLabels](../../../lean/GrossCrossings/Directional/MultipleLabels.lean)
  treats recovery of absolute labels.
  [MultipleTypical](../../../lean/GrossCrossings/Directional/MultipleTypical.lean)
  derives the conditional shares and three total variation limits
  from the mean, clipped shortest weight and residual estimates.
  The lattice estimates and Hecke input are paper arguments. See
  [the exact input table](multiple-lean.md).

Run from the repository root with standard Python. The checks use
integer and rational arithmetic and retain their checks under `-O`.

```sh
python3 -B -O paper/directional/pairs/check_poisson_planes.py
python3 -B -O paper/directional/pairs/check_poisson_signs.py
python3 -B -O paper/directional/pairs/check_frobenius_tail.py
python3 -B -O paper/directional/pairs/check_frobenius_directions.py
python3 -B -O paper/directional/pairs/check_multiple_atoms.py
python3 -B -O paper/directional/pairs/check_frobenius_cutoff.py
python3 -B -O paper/directional/pairs/check_frobenius_scale.py
python3 -B -O paper/directional/pairs/check_frobenius_endpoints.py
python3 -B -O paper/directional/pairs/check_frobenius_strips.py
python3 -B -O paper/directional/pairs/check_frobenius_variation.py
python3 -B -O paper/directional/pairs/check_frobenius_reversal.py
python3 -B -O paper/directional/pairs/check_frobenius_truncation.py
python3 -B -O paper/directional/pairs/check_poisson_mark_level.py
python3 -B -O paper/directional/pairs/check_poisson_transition.py
python3 -B -O paper/directional/pairs/check_poisson_cuts.py
python3 -B -O paper/directional/pairs/check_poisson_score.py
python3 -B -O paper/directional/pairs/check_poisson_critical_coefficient.py
```

Expected checkpoints include 1,003 planes and 3,452 delays, 2,172
modular-only outcomes in the skew four-order experiment (552 ties at
the cutoff are separated), 154,005 primitive Frobenius samples, 98,822
signed sample-direction pairs and 103,764 parallel hits. The finite
frequencies depend on the chosen grids. They are not estimates of the
asymptotic constants.

For the formal checks use the repository toolchain in [lean](../../../lean/),
build `GrossCrossings` and run [the axiom audit](../../../lean/Audit.lean).

```sh
cd lean
lake build GrossCrossings
lake env lean -DwarningAsError=true Audit.lean
```
