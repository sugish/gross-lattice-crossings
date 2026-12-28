# Literature checks for the distinct-minor sum

Checked 28 December 2026, including preprints. This is a comparison of
hypotheses and parameters, not a priority claim. The target is
[(8)–(9)](diagonal-v20.md#6-what-remains), or an alternative sufficient
bound on the original integer count. No external conjecture is used in
the diagonal theorem or the obstruction to the unweighted mixed moment.

## What a cancellation estimate must see

For coprime full minors $D,E\asymp R^2$ the gap runs over
$|k|\ll DE/N\asymp R/h$. The inverse phase has modulus $DE$, a Jacobi
factor and a numerator involving **both** moving dual norms and minors.
There is also a linear twist from the center of the interval. Proper
divisors and noncoprime denominators are needed. See the
[small-modulus formula](reciprocal-v20.md), [common factors](cross-v20.md)
and [general lifting formula](lifts-v20.md). At $\beta=6/7$ the gap length
is of order $R^{13/7}$, still below the square root $R^2$ of the full
modulus. A completion bound of size $(DE)^{1/2+o(1)}$ alone would not
even beat the length. If both factors are primes of this scale there
is no nontrivial factor small enough for the elementary differencing
step of [Wu and Xi, Lemma 3.1](https://arxiv.org/pdf/1603.07060#page=16).
This is a parameter test, without any assertion on how many such pairs occur.

### Short sums and average results

* [Baier, Hypothesis 1.1](https://arxiv.org/pdf/2609.21195#page=2)
  states precisely the square-root cancellation input used here, in
  greater generality. Our condition (S) retains the symbol for odd
  squarefree moduli, arbitrary subintervals, a linear twist and the
  square root of the gcd loss. The theorem on the large sieve in that
  paper is conditional. [Ebadi, v2](https://arxiv.org/abs/2612.16798v2)
  treats short Kloosterman sums and marks the square-root result as
  conditional. Removing the quadratic twist would also change our sum.
* [Louvel, Theorem 1.1](https://arxiv.org/pdf/1107.5282#page=2)
  averages complete Salié sums in progressions of moduli with fixed
  parameters. [Shparlinski and Xiao](https://arxiv.org/abs/2601.10113)
  treat shifted bilinear sums at prime modulus. Here restricting the
  gap to an interval and tying the numerator to the two factors
  prevents a direct substitution in either estimate.
* [Blomer and Pascadi](https://arxiv.org/abs/2607.24311) and
  [El-Baz, Strömbergsson and Wu, Theorem 1.2](https://arxiv.org/pdf/2612.39726#page=3)
  give bilinear estimates involving complete Kloosterman sums.
  Allowing composite moduli is relevant. It still leaves the change
  from a complete kernel with one fixed modulus to a short twisted
  sum with a different modulus for each pair.
* [Bettin and Chandee](https://arxiv.org/abs/1502.00769),
  [Wright](https://arxiv.org/abs/2608.27732) and
  [Pascadi](https://arxiv.org/abs/2611.34917) suggest grouping variables
  after reciprocity. In our ratio $z=E/D\bmod |k|$ the phase has both
  $Mz$ and $M'/z$. The two norm weights and the continuous phase
  depend on the original blocks. A decomposition with controlled costs
  into the separated weights of a Kloosterman-fraction estimate is
  missing.

Even granting (S), the bound obtained by summing over the positive dual
norms in absolute value is $R^{-3/2+5\beta/2+o(1)}$ up to removable
small powers. It stops saving a power at $\beta=3/5$. At $\beta=6/7$
the exponent is $9/14$. This quantifies the additional cancellation
needed **in this argument**. It is not a lower bound on the true sum.

## Three other points of comparison

1. [Baker, Munsch and Shparlinski](https://arxiv.org/abs/2103.12659)
   bound sparse large sieves by energies. [Baier, Corrigan, Lynch and
   Zhao](https://arxiv.org/abs/2611.38704) treat moduli from a univariate
   polynomial and the effect of clustering. The moving family $ab-u^2$
   has three short parameters. There is a [direct obstruction](return-v19.md#6-why-an-estimate-uniform-in-the-coefficients-cannot-save-the-factor-r)
   to coefficient-uniform bounds here in the dense range. The
   [different obstruction](mixed-v20.md) uses the actual coefficients.
2. [Pham, Theorems A and B](https://arxiv.org/pdf/2611.18167#page=4)
   give the distributional starting point. [The Sobolev test](sobolev-v20.md)
   distinguishes a uniform discrepancy estimate from a bound tailored
   to one cubic window. [Tang](https://arxiv.org/abs/2611.23465) obtains
   upper bounds for fixed determinant in slant boxes. Counting at
   prescribed growing determinant near a scalar matrix here requires a
   lower bound or an asymptotic with a specified leading constant.
3. [Arala, Bernert and Glas, Theorem 2.2](https://arxiv.org/pdf/2612.37568#page=3)
   is a close comparison for a mean square attached to one quadratic
   and one cubic. It requires at least twelve variables and a smooth
   complete intersection. In [the scalar-translation method](circle-v20.md)
   fixing one trace leaves five variables. Even pairing the two forms
   with a common trace gives only eleven. On the trace-zero space the
   complex matrix $vv^t$ with $v=(1,i,0)^t$ has rank one and square
   zero. The determinant gradient vanishes there and the quadratic
   also vanishes. The smoothness issue is independent of dimension.

The remaining tests that preserve the leading constant are the
[signed sum](diagonal-v20.md#6-what-remains) and the excess over the
[explicit major boxes](circle-v20.md). The second route addresses
existence near the threshold. It does not supply the parity-resolved
Haar constant automatically.
