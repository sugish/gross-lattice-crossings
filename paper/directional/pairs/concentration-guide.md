# When many signed sums hit the same ball

Choose an area-one planar lattice and independent points of the first
$m$ odd prime orders on its torus. Among $M=2^{m-1}$ choices of signs
modulo reversal, let $Y$ count those whose sum hits a small disk of area
$x/M$. There are two different questions. How likely is one large count?
How much does such a count contribute to the number of ordered tuples
of hits? A sample with $Y=M$ can be extremely rare and still account for
almost every tuple.

## Four results in fixed dimension

For these results take **zero shift**, a Haar unimodular lattice of
fixed dimension $d\ge2$ and a ball of volume $\kappa_d u^d=x/M$, $x>0$.
The prime orders are distinct. Write
$$
 A_m=u^{d(d-1)}\prod_{i=1}^m\frac{p_i^{d-1}-1}{p_i^d-1}.
$$

1. **What produces a large count?** For each fixed $0<a<1$,
   [the probability of more than a fraction $a$](poisson-fixed-fraction.md)
   is asymptotic to $C_{a,d}A_m$. With conditional probability tending
   to one, every input lies in one short hyperplane subtorus.
   The constant is a negative moment of a quantile of torus distance
   in dimension $d-1$. In dimension two it is $12/(\pi a^2)$.
2. **When does this mechanism cease to suffice?** Let $a=a_m\to0$
   and $c_m=\lceil\log_2(1/a_m)\rceil\log p_m/m\to c<\infty$.
   [The two tests and the rate](poisson-moving-threshold.md#6-the-logarithmic-rate)
   give
   $$
   \lim_{m\to\infty}\frac1m\log
      \frac{\Pr(Y>a_m M)}{A_m a_m^{-d}}=(c-\log 2)_+ .
   $$
   Below $\log 2$ there is also an asymptotic equivalent. Above it,
   inputs outside the hyperplane can cancel in the normal direction.
   The logarithmic rate at equality does not specify the leading term.
3. **What happens inside the boundary?** Set $s=\lceil\log_2(1/a_m)\rceil$
   with $s\sim(\log 2)m/\log m$. When
   $m(s\log p_m-\log M)/s^2\to B$, the same log ratio divided by
   $s$ tends to $[H(B)-(d-1)\log 2]_+$. The
   [restricted partition formula](poisson-partition-boundary.md)
   locates a dimension-dependent boundary. Numerically, in the plane
   $B=0.55$ retains the leading term, while $B=0.60$ changes the
   probability exponentially in $s$.
4. **When do perfect scores carry the entire moment?** If
   $r-\log_2 m-2\log_2\log m\to+\infty$ and $r\le M$,
   [the full factorial moment](poisson-high-moments.md) satisfies
   $\mathbb E[(Y)_r]/(M)_r\sim\Pr(Y=M)$. In particular a perfect
   score has probability tending to one when sampling proportionally
   to $(Y)_r$. The condition on $r$ is sufficient. The leading
   logarithmic scale leaves a smaller window to investigate.

These are paper proofs. The hyperplane integral uses the standard
[Haar coordinates of Strömbergsson, (2.12)](https://arxiv.org/pdf/1104.0108#page=7).
The question here couples the lattice to a growing family of torsion
points, with each sign sum formed from the same inputs. Compare
[Ordentlich, Theorem II.3](https://arxiv.org/pdf/2506.19791#page=5)
on the mean covered fraction at a fixed radius and
[Ma and Tang, Lemma 3.3](https://arxiv.org/pdf/2602.05768#page=9)
on rank-deficient tuples of subsets. The moving-threshold argument
controls projections onto disjoint blocks with different prime orders.
The moment argument tracks the loss at each successive minimum.
Priority for these results has not been established.

## A planar result checked in Lean

Return to [equation (5)](poisson-dyadic-tail.md#1-experiment-and-result).
Here $k$ denotes the number of inputs with second coordinate zero
in a shortest-vector basis. The statistic integrates the joint event
of exactly $k$ such inputs and at least $n$ hits. The shortest length
$s$ is integrated with density $6s/\pi$ up to $uZ$, with $0\le Z\le4$.
Call this integral $P(Z)$. It already includes the probability of
the $k$-th layer. The primitive inputs have the full uniform product law.
The shift has order dividing two and is shared by all labels.

Fix $\delta>0$. For all sufficiently large $m$, uniformly for
$\delta m\le k\le(1-\delta)m$, $2^k\le2n$, $n\le2^k$,
$1/2\le x\le2$ and $a\ge0$, put
$$
 \tau=n/2^k,\quad
 L=\frac{x^2}{\tau^3}\frac{6}{\pi^2 M2^k}
     [t^k]\prod_{i=1}^m\frac{p_i+t}{p_i+1},\quad
 E=4e^{-\delta m/512},\quad Z_a=\min(4,a/\tau).
$$
[The path theorem](../../../lean/GrossCrossings/Directional/SignFiberGateLaw.lean)
and [the mixture theorem](../../../lean/GrossCrossings/Directional/SignFiberGateMixture.lean)
give $4u\le1$, $P(4)>0$, and
$$
 \left|\frac{P(4)}L-1\right|\le E,\qquad
 \left|\frac{P(Z_a)}L-F(a)\right|\le E,\qquad
 \left|\frac{P(Z_a)}{P(4)}-F(a)\right|\le4E.
$$
Here $F$ is the [clipped disk integral](../../../lean/GrossCrossings/Directional/SignFiberClipped.lean),
equivalently $\int_0^{\min(a,2)}(2/\pi)v^2\sqrt{1-v^2/4}\,dv$.
The error remains additive at $F(0)=0$. At $n=2^{k-1}$ the statement
still concerns exactly $k$ free inputs. An unrestricted tail at this
threshold can receive its main contribution from a different layer.

| Step | Lean proof |
|---|---|
| Actual count and zero vertical coordinate | [Identity](../../../lean/GrossCrossings/Directional/SignFiberGateIdentity.lean), [splitting](../../../lean/GrossCrossings/Directional/SignFiberGateSplit.lean) |
| Inclusive disk test on one row | [Arc endpoint](../../../lean/GrossCrossings/Directional/SignFiberGateArc.lean), [conditional frequency](../../../lean/GrossCrossings/Directional/SignFiberGateRow.lean), [integration](../../../lean/GrossCrossings/Directional/SignFiberGateApplication.lean) |
| Count overlaps once and combine every pattern | [Overlap](../../../lean/GrossCrossings/Directional/SignFiberGateOverlap.lean), [conditional estimate](../../../lean/GrossCrossings/Directional/SignFiberGateConditional.lean), [layer sum](../../../lean/GrossCrossings/Directional/SignFiberGateFixed.lean) |
| Uniformity in area, layer and measurable paths | [Scaling](../../../lean/GrossCrossings/Directional/SignFiberGateArea.lean), [exponential estimate](../../../lean/GrossCrossings/Directional/SignFiberGateExponential.lean), [random paths](../../../lean/GrossCrossings/Directional/SignFiberGateRandom.lean) |

The mixture uses an auxiliary probability space and jointly measurable
shear and shift paths. These paths may depend on $s$ and the auxiliary
sample. The integral is specified in coordinates. Deriving this
parametrization from abstract marked Haar measure, the contributions
outside the restriction in (5), and the transfer from arithmetic
Gross planes remain separate steps. None of the four fixed-dimensional
paper theorems above is a theorem about sampling arbitrary maximal orders.

## Checks

For the higher-dimensional results, the [short differences](../../../lean/GrossCrossings/Directional/SignFiberShortFlips.lean),
[Hamming packing](../../../lean/GrossCrossings/Directional/SignFiberShortPacking.lean),
[projection bound](../../../lean/GrossCrossings/Directional/SignFiberShortProjection.lean)
and [column inequalities](../../../lean/GrossCrossings/Directional/SignFiberColumnCut.lean)
are in Lean. The geometric reduction, frequency sums and asymptotic
arguments still require the paper proofs.

Run from the repository root.

~~~sh
python3 -B -O paper/directional/pairs/check_short_projection.py
python3 -B -O paper/directional/pairs/check_partition_threshold.py
cd lean
lake build
lake env lean -DwarningAsError=true Audit.lean
~~~

The [finite check](check_short_projection.py) covers 262,938 combinations of
nonempty sign sets and distance thresholds in dimensions one to four,
624 choices of blocks and coefficients, and 865 tests of witness lists
against arcs. The [threshold replay](check_partition_threshold.py) compares
two truncations of a convergent series, without certified floating-point error.
These checks only address finite steps. The existing
[dyadic replay](dyadic-verification.md#replay) tests the planar disk counts.
