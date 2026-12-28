# A finite certificate for nonconcentration at the critical width

This note records the Lean scope of [the critical-width argument](critical-width-v21.md#3-positive-source-mass-with-a-small-partner-mean).
Fix $\beta=6/7$, $X\asymp R^{8/7}$ and any **fixed** interval of
length $\ell>0$. The level $1/2$ applies to the mean for a selected
set of sources. There is no upper restriction on the fixed length.

## Normalization

In [CriticalDensityLimit](../../lean/GrossCrossings/Directional/CriticalDensityLimit.lean)
use the finite set of occurring determinants and the following data.

| Lean field | Value |
|---|---|
| `m D` | $m_D/T$ |
| `G D` | $G_D/(TU^2)$, counting each graph pair once |
| `w D j` | $W_{D,j}/(TU^2)$, zero for nonunits |
| `scale` | $XT$ |
| `K D j` | The nonnegative integer partner count |

Thus the Lean mean is exactly
$\ell(XT/D)\sum_{(D,E)=1}(m_E/T)\varphi(E)/E$.
Both parts of the relative error are divided by $TU^2$, so its
value is unchanged. All grid sums include the full range $0\le j<D$.
Only integrality and nonnegativity of the counts are used.

## Finite losses

[CriticalDensity](../../lean/GrossCrossings/Directional/CriticalDensity.lean)
proves the Euler product identity for every positive determinant.
For a set of primes $Z$, write $\pi_Z=\prod_{p\in Z}(1-1/p)$,
$u_Z(E)=\sum_{p\mid E,\ p\notin Z}1/p$, and let $B_Z$ be the normalized
mass of blocks whose determinants avoid $Z$. Write $m(E)=m_E/T$.
For a source divisible by every prime in $Y$, the partner mass
$J_D=\sum_{(D,E)=1}m(E)\varphi(E)/E$ satisfies

$$
 B_Z-\sum_E m(E)u_Z(E)
 -\sum_{\substack{p\mid D\\p\notin Z}}\sum_{p\mid E}m(E)
 \ \le\ J_D\ \le\ B_Y.
$$

The lower estimate charges each lost common prime separately. The
remaining Euler factors cost at most the reciprocal-prime tail. This
allows repeated charges for the same block, all in the safe direction.
For sources the proof gives $\varphi(D)/D\ge\pi_Z(1-u_Z(D))$.

[CriticalDensityMass](../../lean/GrossCrossings/Directional/CriticalDensityMass.lean)
selects the sources containing $Y$ with $u_Z(D)\le\tau\le1/2$.
If the mass containing $Y$ is at least $\mu$ and the global tail
is at most $\mu\tau/2$, at least $\mu/2$ remains. If each normalized
graph weight is at least $g m(D)$ and the aggregate absolute error
in [the graph approximation](critical-width-v21.md#1-full-denominator-energy-on-arbitrary-sets-of-source-minors)
is at most $v=\pi_Zg\mu/8$, then the retained normalized source
weight is at least $v$. No pointwise error estimate is needed.

## Choosing cutoffs for an arbitrary width

In [CriticalDensityPrimes](../../lean/GrossCrossings/Directional/CriticalDensityPrimes.lean),
let $\pi_n$ denote the product over odd primes at most $2n+1$. The
formal bounds are

$$
 (2n+1)\pi_n^2\ge1,\qquad \pi_n\log(2n+2)\le3 .
$$

The first follows by induction over odd integers. For the second,
every odd squarefree integer up to $2n+1$ divides the prime product.
The [squarefree reciprocal sum](../../lean/GrossCrossings/Directional/ArrivalLog.lean)
and the [finite divisor identity](../../lean/GrossCrossings/Directional/DelaySieveMass.lean)
then suffice. Thus one can make the first product small and, after
fixing the source density, make $1/(2n+1)$ small compared with the
second product.

[CriticalDensityFamily](../../lean/GrossCrossings/Directional/CriticalDensityFamily.lean)
chooses both cutoffs from width-independent hypotheses in `Estimates`.
The order is the interval length, first cutoff, lower source density,
tail threshold coefficient, second cutoff, then the radius. The theorem
`intervals` permits arbitrary counts depending on both endpoints.
The positive lower bound can depend on the fixed interval.

## Conclusion and dependencies

In [CriticalDensityLimit](../../lean/GrossCrossings/Directional/CriticalDensityLimit.lean),
the structure `Bounds` specifies the finite comparisons. For example,
the two-root estimate is used as $\sum_{p\mid E}m(E)\le C/p+\delta$
with $\omega(D)\delta\le b/4$, where $b$ is a lower bound for $B_Z$.
Combined with $C\tau\le b/8$ and global tail at most $b/8$, this gives
$J_D\ge b/2$ on every retained source. The theorem `means` gives
$\ell\,c_- b/2\le L_D\le 1/2$. The theorem `finite` proves a positive
denominator and an explicit lower bound for the relative error.
The theorem `positive_liminf` uses an extended-real lower limit so it
needs no upper bound on the errors.

The first tail estimate is used by `intervals_of_roots` in
[CriticalDensityTail](../../lean/GrossCrossings/Directional/CriticalDensityTail.lean).
For odd determinants bounded by $Q$, given the divisibility bound
$C/p+\delta$ for each prime, `tail_sum` proves

$$
 \sum_D m(D) u_Z(D)\le \frac{C}{2n+1}+\delta(1+\log Q),
 \qquad Z=\{p\text{ odd prime}:p\le 2n+1\}.
$$

This follows by summing the reciprocal squares and harmonic series.
This intermediate theorem uses the individual prime bound, with
$\delta(1+\log Q)$ and $\delta\omega(D)$ uniformly small, but no
separate tail assumption. In the paper take $Q$ of order $R^2$ and
$\delta$ of order $1/U$.

For integer blocks with coordinate spans $H_1,H_2,U$, the
[prime-by-prime bound](../../lean/GrossCrossings/Directional/CriticalDensityRoot.lean)
is $2(H_1+1)(H_2+1)(U/p+1)/T$. This includes negative off-diagonal
entries, repeated roots and the prime two. The stronger entry point
`intervals_of_spans` in [CriticalDensityRootLimit](../../lean/GrossCrossings/Directional/CriticalDensityRootLimit.lean)
uses this calculation. Identifying the blocks with the normalized
weights, the span bounds, fixed-cutoff primitive box counts, scale
and graph comparisons and the total graph approximation still
require inputs from [the paper proof](critical-width-v21.md). The estimate
concerns the number of partners, including their block multiplicities.
It makes no assertion about the phases of their Fourier coefficients.
