# A typical pair and the pairs that determine its high moments

At one prime $p$, choose two distinct maximal-order types $X,Y$ in
$B_{p,\infty}$ uniformly, in order. How long must we count primitive
vectors in their Gross lattices before each side leads?

Write $h_X$ for the first squared norm where $X$ has more primitive
vectors than $Y$, counting both signs. Write $h_Y$ for the reverse
direction. The [maximum over pairs](../spectrum/) grows linearly in
$p$. Here the **typical scale is $(2p)^{2/3}$**. Even after this
normalization the fifth moment tends to infinity, while the fourth
moment converges. The transition is at **nine halves**.

## What if neither side leads below one sixth?

On this much smaller population of unordered pairs, subtract $p/6$
from both first leads. Their larger-to-smaller ratio has a single
atom at 25, of limiting mass $\arcsin\sqrt{3/5}/(2\pi)$.
[Exact equality and the continuous part](ratio25.md)
· [Equidistribution with the kernel marked](marked-planes.md)
· [Reproduction](CHECKS.md)

[From the sharp gap below 25 to two atoms at the next layer](marked-results.md)
gives a guide to the higher layers, the formula for arbitrary planar
marks, and the distribution of their atomic mass in higher dimensions.

For $p>647$ at most one pair exceeds 25. It has ratio 49 and
occurs precisely at $p\equiv41\bmod48$. Including small primes,
the largest ratio is 175, attained only at $p=281$.
[Sharp bounds and the effect of a single exceptional pair](ratio-extremes.md)

## What if the two minima differ?

The [maximum for unequal minima](unequal.md) grows as
$\sqrt{64/(13\sqrt3)}\,p^{3/4}$, between the typical scale and
the unrestricted maximum. At $p=883$ the pair with minima 71 and 67
matches at 71 and 199. The first lead for the left lattice comes at 259.
[Exact example](unequal-examples.md) · [Counting pairs at the upper end](unequal-integral.md)
· [Why the two mechanisms occur in the ratio five to eight](unequal-edge.md)

The distance from this upper endpoint is governed, for almost all
primes, by the primes on either side of a multiple of $p^{1/8}$.
[Neighboring primes](delay-window.md) · [Recovering a prime gap distribution](gap-inversion.md)

The [two maxima near opposite endpoints](joint-windows.md) can occur
at the same prime. After selecting primes close to the lower limit
$1/6$, the [distribution comparison](regular-blocks.md) still recovers
the prime-gap question for a cutoff fixed within each block.

## An example of the mechanism

In characteristic $133853$ four types have the same short plane.
Each first beats all three others at the same norm, with count 2
against 0. Each column below gives the answer against **every** other
column.

| Completion label | 1 | 11 | 19 | 29 |
|---|---:|---:|---:|---:|
| First excess | 4464 | 4732 | 5268 | 6340 |

[Lean example and general theorem](../../../lean/GrossCrossings/Directional/ManyCompletions.lean)
· [Arbitrarily large families and an eight-type example](many-completions.md)
· [Verification guide](CHECKS.md)

## Two different limits

**Pairs at a fixed prime.** Put $D_p=(2p)^{2/3}$.
As $p$ grows, $(h_X,h_Y)/D_p$ converges in distribution to two
independent copies $U,V$ of the squared shortest length of a Haar
random unimodular ternary lattice. The probability that either first
excess differs from its own minimum is $p^{-2/3+o(1)}$.
The probability that both exceed $p/6$ is $p^{-3/2+o(1)}$.
On these latter pairs the normalized variables have size $p^{1/3}$.
Their contribution to a moment of total degree $s$ therefore has
size $p^{s/3-3/2+o(1)}$. A uniform tail estimate controls the
intermediate scales.

**The moments as the prime varies.** Let $\Phi$ be a monomial with
nonnegative exponents of total degree $s>0$, or the $s$-th power
of the minimum or maximum. Set $M_p=\mathbb E_p\Phi(h_X/D_p,h_Y/D_p)$
and $\mu=\mathbb E\Phi(U,V)$. In the table, prime sampling can be
restricted to any fixed reduced residue class.

| Total degree | Asymptotics at individual primes | Distribution over primes |
|---|---|---|
| $s<9/2$ | $M_p\to\mu$ | Point mass at $\mu$ |
| $s=9/2$ | $\liminf M_p=\mu$, $\limsup M_p=\infty$ | $M_p-\mu$ has a limiting density positive on $(0,\infty)$ |
| $s>9/2$ | $M_p=p^{s/3-3/2+o(1)}$ | $p^{3/2-s/3}M_p$ has a limiting density positive on $(0,\infty)$ |

At the critical degree **all the centered moments differ by $o(1)$**.
They have the same random shift in the limit. Its mean over unrestricted
primes is [about 0.0129493](mean.md). Different degrees have a
[joint smooth density](joint-smooth.md). In two dimensions its
[positive region is an explicit wedge](joint-support.md#5-two-distinct-degrees-give-an-explicit-wedge).

These results also apply to the two geometric sampling laws specified
in [the statement](typical-pairs.md). For the first unequal
endomorphism degree use $4\lceil\min(h_X,h_Y)/4\rceil/D_p$.

## What do the slowest pair and the average tell us about each other?

[Their covariance is positive](joint-extreme-shift.md). More precisely, take
the limiting joint law of $B(p)/p$ and the critical moment shift. Every
atom of the first coordinate still allows the second to range over the
whole positive half-line. But as the atoms approach $1/6$ the conditional
laws have **two distinct limits**, separated by a sign at 7.
The prime limit is taken first. [Exact arithmetic](CHECKS.md#dependence)

The two tails of the shift involve different parts of the same Euler sum.

* [Large shifts](critical-right.md) in a reduced class modulo 24 arise from
  the family $k=6r^2$. The other terms enter the leading asymptotic
  through a bounded translation.
* [Small shifts](critical-left.md) require simultaneous suppression of many
  terms. At degree $9/2$, $\log_3(1/\Pr(\mathcal S\le x))=x^{-1/6+o(1)}$
  as $x\downarrow0$, with three iterated logarithms.
  The [moving lower threshold](critical-left-primes.md) at actual primes
  concerns the contribution from $\max(h_X,h_Y)>2D_p$ at that degree.

## How the argument fits together

1. [First differences and the tail estimate](typical-pairs.md).
   [One-lattice input](genus-transfer.md) and
   [explicit distribution, including the upper tail](haar.md).
2. [Counting planes of determinant $4kp$](fixed-planes.md).
   A transferred plane that fails to be saturated gives an early
   difference. The surviving planes contribute class numbers. The
   content-four term matters already at $k=15$.
3. [Joint convergence at a fixed total degree](critical-law.md).
   [Large values and the prime average lemma](critical-max.md) and
   [a separate lower-limit argument](critical-min.md) can also be
   checked without the full distribution theorem.
4. [Smoothness](critical-smooth.md), [strict positivity](critical-positive.md)
   and [different degrees together](joint-smooth.md). The random
   Euler products use shared quadratic signs. No independence across
   the indices $k$ is assumed.

## Relation to earlier work

[Love and Boneh, Appendix B](https://arxiv.org/pdf/1910.03180#page=21)
bound the number of curves with small nonscalar endomorphisms.
[Goren and Love, Theorems 1.3 and 1.4](https://arxiv.org/pdf/2307.16828#page=2)
address determination by theta data and successive minima.
[Pham, Theorem B](https://arxiv.org/pdf/2611.18167#page=4)
gives the one-lattice distribution. After controlling collisions of
a minimum, the weak limit for two sampled types is a short consequence.
The additional geometric work here concerns how long a collision can
persist and its contribution to unbounded moments.

For the analytic comparison, [Lamzouri, Theorem 1.2](https://arxiv.org/pdf/1701.05267#page=3)
studies complex moments of quadratic $L$-values at prime discriminants.
[Hussain and Lamzouri, Theorem 1.2](https://numdam.org/item/10.5802/jep.260.pdf#page=5)
obtain a process limit for Legendre paths. Our variables are weighted
sums over the plane indices, including nonfundamental discriminants.
We give a direct proof by finite residue approximations, then study
the common shift and its density. We do not claim priority for general
random Euler product methods.

These are research notes. They have not been externally refereed.
The [checks](CHECKS.md) separate paper proofs, finite certificates
and the parts formalized in Lean.
