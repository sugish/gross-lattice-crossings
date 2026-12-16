# A deficit exponent of 23/40 for prime discriminants

For a prime $p$ let $U(p)$ be the largest first strict primitive
excess over ordered pairs of Gross lattice types with unequal minima.
Write $C=\sqrt{64/(13\sqrt3)}$ and $\Delta(p)=Cp^{3/4}-U(p)$.
The [geometric estimate](unequal-sharp.md) gives
$\liminf_p\Delta(p)/\sqrt p\ge 4/(13\sqrt3)$.

**Theorem.** For every fixed reduced residue class $a\bmod Q$, every
fixed $\varepsilon>0$ and all sufficiently large real $P$, at least
$P^{37/40}$ distinct primes $p$ satisfy

$$
 P<p\le 2P,\qquad p\equiv a\bmod Q,\qquad
 \Delta(p)\le p^{23/40+\varepsilon}.
$$

More precisely, for fixed $23/40<\alpha<7/12$, $c>0$ and $L=\log P$,

$$
 \frac{P^{4\alpha-11/8}}{L^3}
 \ll_{\alpha,c,Q}
 \#\{P<p\le2P:\ p\text{ prime},\quad p\equiv a\bmod Q,\quad
                       \Delta(p)\le cP^\alpha\}
 \ll_{\alpha,c}\frac{P^{4\alpha-11/8}}{L^2}.            \tag{1}
$$

This saves every fixed power less than $1/120$ relative to the
$7/12$ transition. A [change to the weight](strip-beyond-primes.md) gives a fixed
multiplier at $23/40$ and extends (1) below this exponent.
The fixed-class form gives [joint realization of logarithmic sizes
and limiting slopes](strip-slope.md). Both the index and the discriminant are prime here.

## 1. The two ranges at their limiting parameters

Use the construction of [the first count](strip-primes.md#1-positive-weights-on-witnesses)
and the proof of [the two-interval bound](strip-double.md).
Here are all changes to its inputs and to the removal of losses.
Put $t=3/4-\alpha$, so $1/6<t<7/40$, $h=P^{-t}$, and use

$$
 x=2P,\qquad \gamma=23/40,\qquad \theta=\nu=3/40,\qquad
 b=\theta+\nu=3/20,\qquad I=[7/20,3/8].
$$

The number of candidate moduli before the roughness test has scale
$D=h^2\sqrt P$, and $J=hP^{1/4}\gg P^{1/14}$ still suffices for the
supply estimate. The windows remain disjoint. Use the same sequences
$a_n,b_n$ restricted to the fixed class, and $w_n=a_n-b_n$.

* [The Type I estimate](strip-mean-sharp.md) applies since
  $\gamma<1-2t$. We use its maximal interval version with the
  congruence, using $(Q,d)=1$ by roughness for large $P$ and
  summing over the labels as in [the normalization](strip-mean.md#5-arbitrary-intervals-and-divisor-weights).
  There is also [a second proof for these parameters](strip-energy.md).
* The [small-factor estimate](strip-small.md) covers $[\theta,b]$,
  since $4t-5/8<\theta$ and $b<1/2-2t$. The
  [larger-factor estimate](strip-bdh.md) covers $I$, since
  $2t<7/20$ and $3/8<(2-5t)/3$. Each holds on a slightly
  enlarged interval for fixed $t$. Restrict $mn$ to a fixed unit
  class by splitting into classes for $m,n$ separately. Within a
  centre the two coefficients and the cutoff on the product are
  independent of the modulus $d$.
* The [comparison estimate](strip-regular-plus.md) extends to
  $\theta=\nu$ and $b=0.15$ here. Every test coordinate is at
  least $\nu=\theta$ and avoids the closed interval $[\theta,b]$,
  hence is strictly above $b$. Start the dyadic boxes at $P^{0.15}$
  or use $M_i\ge P^{0.14}$ throughout the prime-sum estimates.
  The two groups in the proof still have length at least $P^{0.24}$
  each, since two factors give at least $P^{0.28}$. This proves
  (b.2) of [Ford–Maynard, Section 4](https://arxiv.org/pdf/2407.14368#page=12)
  (FM), and $\sum_p b_p\sim P/(\varphi(Q)L)$.
* The divisor moment of (w) is unchanged. We have
  $w_n\ge-b_n\ge-x^{1/20}$ since $t-1/8<1/20$. The
  [localized boundary estimate](strip-mean.md#6-the-pointwise-hypothesis-in-the-polytope-argument)
  with $\sigma=\nu$ and $\rho=1/20$ gives exponent $39/40<1-\nu/10$.
  For [condition (S)](strip-transfer.md#1-inputs-and-conclusion)
  use the same Cauchy argument as in [the two-interval proof](strip-double.md#1-analytic-inputs).
  In detail,
  $\sum_n(a_n+b_n)^2\ll P^{1+\max(4t-5/8,1/20)+o(1)}$
  by [the unweighted second moment](strip-small.md#5-forgetting-multiplicities)
  and the normalization. As $4t-5/8<\nu$ and $1/20<\nu$,
  restriction to the $O(P^{1-\nu})$ possible multiples of large
  squares saves a power. Replacing ordinary large-part divisors
  by subsets of indices therefore has negligible cost.

These are inputs to the proof of FM Proposition 7.19 with the
modified boundary estimate, as in [the first transfer](strip-transfer.md).
The [weight calculation](strip-edge-margin.md#1-regions-and-weight)
checks both equalities at the support boundaries. In particular a first
partial sum of coordinates below $\theta$ reaching $\theta$ would be
**strictly** below $2\theta=b$, and a coordinate split in half is
**strictly** below $(1-b)/2=1-\gamma$ after splitting. Thus the
composite region that survives consists of ordered normalized log
vectors $\mathbf u$ of length $2\le k\le 6$ with all entries above
$b$ and sum one. With $F$ from the weight calculation we get, as in
[(3) of the two-interval proof](strip-double.md#2-one-sieve-weight-and-a-second-cancellation),

$$
 \sum_p w_p=\sum_{\mathbf v(n)\in\mathcal H}
                    w_n(-F(\mathbf v(n)))+o(P/L).       \tag{2}
$$

Here $\mathbf v(n)$ lists the ordered logarithms of the prime factors
with multiplicity divided by $\log n$.

## 2. Removing individual terms from the loss

On the right of (2) the loss $-F$ is nonnegative. We replace it by
a smaller nonnegative weight. Each subtracted term has negligible
signed sum against $w_n$, by the second bilinear estimate.

* For three factors, remove the loss 2 when $u_3\le1/2$ and either
  $u_3$ or $u_2$ is in $I$, giving priority to $u_3$. Also remove
  the loss 1 when $u_1+u_2\in I$. These two cases are disjoint.
* For four factors, each pair of positions of sum $s\le17/40$
  contributes 1. Remove that contribution if $s\in I$. If not,
  remove it when one of the complementary coordinates belongs to $I$.
  At most one can qualify since their sum is $1-s<7/10$.
  We count each qualifying pair once, including when a tuple has
  several different qualifying pairs. Leave the face contributions
  and all other losses untouched.

In each term choose as $m$ the prime or product of two primes tested
against $I$. The other variable is the product of the complementary
prime factors. We explain the separation since a test on two positions
need not pick adjacent primes. For each choice of positions sort
the primes **within each side**. Unique factorization recovers those
two ordered lists from the two integers, including repeats. Put the
lists into the prescribed positions, then impose the full ordering
and the remaining cuts. This counts precisely one factorization for
that choice of positions. Each side's number of factors is an
independent restriction on its coefficient. Keep
$P^{7/20}\le m\le x^{3/8}$ and use [the rational separation in (4)](strip-double.md#2-one-sieve-weight-and-a-second-cancellation)
on the mixed cuts. After clearing denominators each compares two
integer monomials bounded by $x^{O(1)}$, so either endpoint convention
costs only a fixed power of $\log x$ in the Fourier separation.
A complement of an interval is split into two disjoint inequalities.
The two coefficient sequences are bounded and independent of $d$.
There are boundedly many position choices. This proves the asserted
negligible signed sums with a power saving.

If the residual weight is $G\ge0$, (2) now gives
$\sum_p a_p\ge\sum_p b_p-\sum_{\mathbf v(n)\in\mathcal H}
 b_n G(\mathbf v(n))+o(P/L)$.
Apply (b.2) on the finite polytope partition. The
[rational upper sums](strip-edge-margin.md) give a remaining
integral margin above $0.0156$, hence
$\sum_p a_p\ge0.015\sum_p b_p$ for large $P$.
By [the collision estimate](strip-small.md#5-forgetting-multiplicities)
and [the passage to fixed multipliers](strip-primes.md#3-distinct-primes-and-fixed-multipliers)
we obtain (1), using $13/8-4t=4\alpha-11/8$ and the
[uniform geometric upper bound (3)](unequal-sharp.md).
For the first assertion take
$23/40<\alpha<\min(23/40+\varepsilon,7/12)$.
Then $4\alpha-11/8>37/40$ absorbs the logarithm and constant.

## 3. Where the equal-threshold argument stops

For the small-factor interval to end below $1/2-2t$, start above
$4t-5/8$ and satisfy $\theta\le\nu$, we need

$$
 2(4t-5/8)<2\theta\le\theta+\nu<1/2-2t.
$$

This forces $t<7/40$. The larger-factor interval itself collapses
at $t=2/11$. These are constraints of these estimates. Neither is
a lower bound on what can occur for Gross lattices. In particular,
reaching the [optimal square-root coefficient](unequal-secondary-sieve.md)
would require substantially different information about primes.
At the [fourth term](unequal-fourth.md) the exact criterion for any
fixed branch still requires simultaneous prime values of a linear
and an octic polynomial.

[StripEdge.lean](../../../lean/GrossCrossings/Directional/StripEdge.lean)
checks exponents, the small-coordinate sum, and the final passage
from the counting lower bounds to the assertion with $\varepsilon$.
Its counting input is a hypothesis. The analytic estimates and the
sieve argument above are paper proofs. Run
`python -B -O check_strip_edge.py` for the integral bounds.
