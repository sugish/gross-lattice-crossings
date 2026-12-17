# How long can the first excess take when the minima differ?

At $p=883$, one Gross lattice has minimum 71 and the other 67.
They both represent **71** and **199**, each time with exactly two
primitive vectors. The first lattice has to wait until **259** to
lead. The second already led at **67**.
[Reproduce the pair](unequal-examples.md).

For an ordered pair $X,Y$ of distinct maximal-order types in
$B_{p,\infty}$, let $d_X,d_Y$ be the least positive squared norms in
their Gross lattices. Count both signs. Let $h_X$ be the first norm
where the primitive count of $X$ strictly exceeds that of $Y$.
Define $U(p)=\max_{d_X\ne d_Y} h_X$, taking zero for an empty set.

## Three scales for one question

| Choice of pairs | Scale of the first excess |
|---|---|
| A [uniformly chosen pair](README.md) | $(2p)^{2/3}$, with a limiting distribution |
| Maximum over pairs with **different minima** | $U(p)\sim C p^{3/4}$ |
| [Maximum over all pairs](../limits/) | Linear in $p$, with lower and upper limiting ratios $1/6$ and $8/23$ |

**Theorem.** Through the primes,

$$
 \lim_{p\to\infty}\frac{U(p)}{p^{3/4}}
 = C=\sqrt{\frac{64}{13\sqrt3}}=1.6859240157\ldots .
$$

In particular, every pair realizing the unrestricted maximum has
equal minima once $p$ is sufficiently large. The limit for unequal
minima uses [an upper bound](unequal-sharp.md) and a
[matching construction for every sufficiently large prime](unequal-bdh.md).
Both are unconditional paper arguments.

A [certified example](unequal-bdh.md#4-a-numerical-witness-with-a-short-prime-certificate)
at $p=35216784231471853689472719518168688018371$ has
$1.68592401558<h_X/p^{3/4}<C<1.68592401572$.
It establishes one large value of $h_X$ at this prime. Its construction
does not require enumerating the other types.

## Can the two extremes occur at the same prime?

Restrict to $(B(p)/p-1/6)\log p<c$ for **any** fixed $c>0$.
Within this sparse set the gap $\Delta(p)=Cp^{3/4}-U(p)$ can still
be small. In every large block $(P,2P]$ the number with
$\Delta(p)\le P^\theta$ is $P^{\theta+3/8-o(1)}$ for
$7/12<\theta<5/8$. The [joint count](joint-windows.md) gives the
leading factor relative to the selected primes. At a finer scale,
[the residue obstruction](unequal-parity.md) raises the lower bound
on the gap divided by $\sqrt p$ by a factor of $29/8$.

| Question | Argument |
|---|---|
| How does the lower bound depend on the slope? | [The residues for each slope](slope-fibres.md) and [the next term](unequal-parity-cubic.md) |
| How can we count two rare events simultaneously? | [Short intervals around eighth powers](simultaneous-all.md) and [the joint count](joint-windows.md) |
| Does the distribution survive sparse sampling? | [Comparison over all thresholds](regular-blocks.md) and [large windows](large-window.md) |
| Which pairs of values occur as limits after rescaling? | [The full quadrant](elementary-clusters.md), [growth rates](long-gap-growth.md) and [the relative frequency](joint-clusters.md) |
| Can two sparse samples recover a gap law? | [The moving-cutoff theorem](moving-law.md) |
| Which predictions about prime gaps are equivalent? | [One observation](gap-inversion.md) and [several observations](gap-process.md) |

## Why the exponent changes

When $d_Y<d_X$ the first lead for $Y$ occurs at $d_Y$. If $Y$ also
represents $d_X$, the two corresponding vectors in $Y$ are independent.
Their Gram determinant is a positive multiple of $4p$. In particular
$d_X>2\sqrt p$. Reducing perpendicular to an axis of norm $d_X$ in
$X$ then gives a second primitive norm at most
$(4/\sqrt6)p^{3/4}+O(p^{2/3})$.

To wait substantially longer, $X$ and $Y$ must share a binary plane.
The plane transferred from $X$ sits in a larger plane in $Y$ of
determinant $4p$. Its index $r$ is a prime of order $p^{1/8}$.
There are now two ways to get the first excess.

* A primitive vector in $X$ becomes divisible in $Y$.
* A vector in $X$ leaves the plane before this happens.

The smaller of the two thresholds wins. [An exact finite formula](unequal-examples.md)
also applies to composite indices under the stated shortness conditions.
Balancing the two thresholds near a hexagonal plane gives $C$.
The [stability estimate](delay-stability.md) forces an almost optimal
pair to be close to this configuration. To obtain such a pair at every
large prime, the [CM point argument](hexagon.md) supplies many planes
and the [large sieve](unequal-bdh.md#2-varying-the-index-at-a-fixed-prime)
selects suitable prime indices. A separate
[mean-square proof](unequal-bdh.md#3-an-independent-construction-with-the-characteristic-varying)
gives an independent route along a subsequence.

## How many pairs get close?

Let $N_p(c)$ count the ordered pairs with $d_X\ne d_Y$ and
$h_X>c p^{3/4}$. Put $c_0=4/\sqrt6=1.63299\ldots$.
For each fixed $c>0$ we get the following [change of exponent](unequal-transition.md).

| Threshold | Number of pairs as $p$ grows |
|---|---|
| $0<c<c_0$ | $p^{3/4+o(1)}$ |
| $c_0\le c<C$ | $p^{5/8+o(1)}$, with [an explicit asymptotic](unequal-integral.md) |
| $c\ge C$ | Zero for all sufficiently large primes |

The [endpoint calculation](unequal-edge.md) gives more. First let
$p$ grow, then take a threshold $C-\epsilon$ approaching $C$ from below.
The normalized count decays as a constant times $\epsilon^4$.
Of the remaining pairs, **$5/13$** get their first excess through
loss of primitivity and **$8/13$** through escape from the plane.

The [moving threshold theorem](unequal-moving.md) holds for
$p^{-\delta}\le\epsilon=o(1)$ with [any fixed $0<\delta<1/24$](unequal-sieve.md).
In the same sample, the minimum
of $X$ is the **second** primitive norm of $Y$ in a limiting fraction
$16/23$ of cases, and the **third** in $7/23$. This distinction,
the mechanism of the first excess and its normalized distance from
the endpoint are independent in the limit. For an order-of-magnitude
estimate alone there is a [shorter proof](unequal-rate.md).

[Delays and moments](unequal-delay.md) treats the wider range from
$p^{2/3}$ to $p^{3/4}$. The critical moment is 15 after conditioning
on different minima, and 7 after conditioning on $d_Y<d_X<h_X$.
For [unrestricted pairs](fixed-planes.md) the critical moment is $9/2$.

## The deficit at an individual prime

Put $\Delta(p)=Cp^{3/4}-U(p)$. For every $\epsilon>0$ and all
sufficiently large primes,

$$
 0<\Delta(p)\ll_\epsilon p^{17/24+\epsilon}.
$$

This combines a [spectral moment estimate](cm-hybrid.md) with
[an arithmetic second moment](unequal-sieve.md). The threshold can
be ineffective because of the class number lower bound.

In the other direction, the
[upper argument](unequal-sharp.md#4-loss-from-the-integer-lift) gives
$\liminf\Delta(p)/\sqrt p\ge4/(13\sqrt3)$. [A polynomial family](unequal-second.md)
gives equality **conditional on Schinzel's Hypothesis H** for the two
specified polynomials. Whether this lower bound is attained infinitely
often to leading order without a prime-values hypothesis remains open
here. Independently, [large prime gaps](delay-prime-gaps.md) force long
runs where the deficit is much larger.

[Isolation at the square-root scale](unequal-isolation.md) shows
that for some fixed $\epsilon>0$, at most one ordered pair comes
within $(4/(13\sqrt3)+\epsilon)\sqrt p$ of $Cp^{3/4}$ at a
sufficiently large prime. The assertion of uniqueness **if such a
pair exists** needs no prime-values conjecture.

## What if the unrestricted slope approaches one sixth?

Along every sequence of primes where $B(p)/p\to1/6$, the lower bound
for the lower limit of $\Delta(p)/\sqrt p$ increases by a
factor of $29/8$. Indeed such primes must eventually be one modulo
four. [The parity proof](unequal-parity.md) gives the stronger
bound on that whole class. Under Hypothesis H one sequence attains
both limits, even with [the next coefficient](unequal-parity-cubic.md)
prescribed at its smallest possible value.

The [full table](slope-fibres.md) identifies which other slopes force
the stronger bound. The residue classification and both bounds are
unconditional. The question of attainment in infinitely many
characteristics is where the hypothesis enters.

## The exact upper curve

Put $M=4/\sqrt3$, $\lambda=\sqrt{C/M}$ and $x=\lambda p^{1/8}$.
There is an [explicit upper bound](unequal-third.md) on $U(p)$
defined by a polynomial of degree eight. For every sufficiently
large prime, it is attained exactly when the large positive root
$R(p)$ of the specified equation is a prime congruent to three
modulo four. Equivalently the deficit is bounded below by the
difference between the main term and that curve, whose expansion is

$$
 \frac{4}{13\sqrt3}\sqrt p+\frac{11}{6}x^3+\frac{37}{156}x^2+O(x).
$$

Subtract the first two displayed terms from $\Delta(p)$ and divide
by $x^2$. Its only possible finite cluster values are

$$
 \frac{37}{156}+\frac{4j}3,\qquad
 \frac{89}{156}+\frac{4j}3,\qquad j=0,1,2,\ldots .
$$

The [classification](unequal-fourth.md) identifies exactly which
simultaneous prime values each candidate needs. Every admissible
[degree-eight polynomial is irreducible](unequal-irreducible.md).
**Under Schinzel's Hypothesis H** all candidates occur. Unconditionally
[the count](unequal-rare.md) of primes up to $P$ where this normalized
remainder stays below any fixed threshold is $O(P^{1/8}/(\log P)^2)$
with a threshold-dependent constant.

[Exact equality in the directional bound](delay-residue23.md)
forces the fourth coefficient for unequal minima up from $37/156$
to at least $245/156$ in the limit. A finite test gives upper curves
and equality criteria in any fixed residue class with $p\equiv3\bmod4$.

## How close can we get without a prime-values hypothesis?

At the transition, [a sieve on a squared error](delay-prime-sieve.md)
and [local amplification](delay-amplified.md) give, for every fixed $k>0$,

$$
 \#\{P<p\le2P:\ p\ {\rm prime},\ \Delta(p)\le kP^{7/12}\}
 \asymp_k P^{23/24}/(\log P)^2.
$$

Even $Z_p=B(p)/p\to s$ and $\Delta(p)/p^{7/12}\to0$ can hold
[along the same primes for every allowed slope](delay-amplified.md#4-every-slope-survives).

For every fixed $0.5749875\le b<7/12$ the [two-interval sieve](strip-beyond-primes.md)
counts distinct primes with $\Delta(p)\le P^b$ in any fixed reduced
class. The count is between constant multiples of
$P^{4b-11/8}/(\log P)^3$ and $P^{4b-11/8}/(\log P)^2$.
For sufficiently large fixed $c$, see also [the relative cost](delay-sparse-critical.md)
of requiring $(Z_p-1/6)\log p<c$.

For the optimal square-root coefficient, a
[direct reduction](strip-balanced.md) shows that a bilinear estimate
on balanced products would suffice. The [rounded divisor sums](strip-typei-nonzero.md)
are controlled through exponent $0.376$. Alternatively, it is enough
to prove a lower bound for [one signed sum](strip-least.md), which
can be tested on [fixed rectangles of rough factors](strip-least-boxes.md).
The prime counts above do
not require the remaining bilinear estimate. See also the exact [lower](strip-balanced-transfer.md#5-the-optimal-constant-under-the-original-fm-hypotheses)
and [upper](strip-balanced-upper.md) constants for the corresponding
general sieve under the Ford–Maynard hypotheses.

There are three distinct questions. Write $D_0=4/(13\sqrt3)$ and
$E_p=\Delta(p)-D_0\sqrt p$.

| Target | What follows unconditionally | Remaining prime input |
|---|---|---|
| $\liminf\Delta(p)/\sqrt p=D_0$ | [An exact criterion with two parameters](unequal-secondary-sieve.md#1-a-criterion-using-two-varying-parameters) and a squarefree construction with at most three prime factors | Prime values with both the size and rounding constraints |
| $\liminf E_p/x^3=11/6$ | [Equivalence with $\liminf g_r/r=0$](unequal-prime-routes.md#1-one-progression-for-the-third-coefficient), where $g_r$ is the first positive step to a prime in one specified progression for each prime $r$ | A prime within $o(r)$ steps along an unbounded sequence of prime indices |
| The $29/8$ penalty and the next coefficient $23/16$ for $p\equiv1\bmod4$ | [A second criterion and constructions](unequal-parity-almost.md) with at most three and nine prime factors respectively | Infinitely many prime discriminants satisfying the respective constraints |

In both classes modulo four the [thinner squarefree construction](strip-quadratic.md)
gives at most three prime factors and error $O(r^{-1/10})$ after
normalization by $\sqrt N$. [Averaging over prime indices](strip-cubic.md)
gives the cubic coefficient $11/6$ with at most **eight** prime factors,
counted with multiplicity. The per-index conclusion below has different
quantifiers.

At the next two scales, [orders with almost-prime discriminant](delay-cubic-attainment.md)
realize the cubic coefficient $11/6$ with at most **nine** prime factors
and each listed fourth coefficient with at most **twelve**, counted with
multiplicity. The index stays prime. The [geometric argument](delay-cubic-order.md)
excludes collisions on the entire competing shell, with no primality
assumption on the discriminant.
[Growing residue classes](delay-growing.md) give matching orders for
a prime upper bound and an almost-prime count in a shrinking window.
[Prescribing quadratic signs](delay-signs.md) gives a ratio of order
$(\log\log R)^2$ between opposite patterns in the almost-prime family,
where $R=P^{1/8}$.

The almost-prime results count actual pairs of orders in a common
definite rational algebra. At composite reduced discriminant $N$
the statistic is the first excess $h_X$ of the constructed pair.
No assertion about $U(N)$ or maximality is made. The
[conditional counts](unequal-prime-routes.md#2-conditional-counts)
use Martin's uniform hypothesis for arithmetic progressions.
The [obstruction to one approach](unequal-prime-routes.md#a-support-obstruction-to-a-dense-type-ii-comparison)
explains why even replacing a thin sequence by a dense model
requires care.

[Six full shell enumerations](sieve-shells.md) compare primes and
composites at the same index. The [prime index 63703](small-fourth-example.md)
gives a fourth normalized coefficient between $0.23718703373677$
and $0.23718703373678$ for a single pair, close to $37/156$.
These finite certificates establish lower bounds on $U(p)$ at
the prime examples.

## How neighboring primes enter

Let $q_-,q_+$ bracket $x$ among primes. On a set of primes $p$ of
relative density one,

$$
 \Delta(p)=(2M\lambda+o(1))p^{5/8}
 \min\{x-q_-,\,\tfrac7{19}(q_+-x)\}.
$$

The right neighbor can win even when it is farther away.
[Optimizing at a fixed prime index](delay-window.md) explains
the two slopes. [Counting small deficits](delay-prime-sieve.md)
requires a separate estimate because the density-one conclusion
alone gives no control on a shrinking target.

The formula can be [inverted](gap-inversion.md). Over the primes,
$\frac{26}7\Delta(p)/(2M\lambda p^{5/8}\log x)$ has a limiting
exponential law of mean one **if and only if** normalized gaps
between consecutive primes do. Whether either law holds remains open.

[Frequencies in fixed intervals](gap-frequency.md) give information
even without knowing that the distribution has a limit. Multiple
observations of the deficit give a
[criterion for Poisson counts in disjoint intervals](gap-process.md).
The criterion is proved on paper. The Poisson prediction remains open.

This deficit is also [asymptotically independent](delay-independence.md)
of the unrestricted slope $B(p)/p$ and the critical shift taken together.
This includes a joint law conditional on a small deficit, with the
window restrictions specified there.

## Verification and scope

[Run the checks](CHECKS.md#unequal-minima) for 6,228,362 ordered pairs,
the large examples, the binary forms and the irreducibility tests. The Lean files verify
several steps, including the index obstruction, the real optimization
and the linearized endpoint calculation. The arithmetic correspondence,
the analytic distribution estimates and the full asymptotic theorems
remain on paper. These research notes have been checked internally.
They have not been externally refereed.
