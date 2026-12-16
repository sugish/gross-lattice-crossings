# When the two maxima approach opposite endpoints

For a prime $p$, let $B(p)$ be the maximum first strict excess in
primitive representation numbers over ordered pairs of distinct
maximal-order types. Let $U(p)$ be the same maximum restricted to
unequal minima. Put

$$
 M=4/\sqrt3,\quad C=\sqrt{16M/13},\quad \lambda=\sqrt{C/M},
 \quad \Delta(p)=Cp^{3/4}-U(p),\quad K=\frac{104\lambda}{7C}.
$$

The [lower endpoint](../limits/) for $B(p)/p$ is $1/6$.
How often can we get close to it **and** close to the upper endpoint
for $U(p)/p^{3/4}$ at the same prime?

## A relative frequency on a sparse set

Fix any $c>0$. Write $L=\log P$, $R=P^{1/8}$ and

$$
 \mathcal A=\{P<p\le 2P:\ p\text{ prime},\
                  (B(p)/p-1/6)\log p<c\},\qquad
 \alpha=\frac{L}{P}|\mathcal A|.
$$

**Theorem.** Fix $g>0$ continuous on $[1,2]$. Suppose $w=w(P)>0$,
$w=o(L)$ and $w^3 R\alpha/L^4\to\infty$. Then

$$
 \#\{p\in\mathcal A:\ \Delta(p)\le w p^{5/8}g(p/P)\}
 \sim K\frac{w}{L}\sum_{p\in\mathcal A}g(p/P).                      \tag{1}
$$

In particular the fraction with $\Delta(p)\le w p^{5/8}$ is
asymptotic to $Kw/L$. This is the same first-order frequency as
among all primes, even though $\mathcal A$ has density zero.
All claims here are unconditional, with ineffective thresholds.
Neither a limiting law of prime gaps nor a zero exclusion conjecture
is required.

The [all-interval result](../spectrum/all-primes.md) gives
$\alpha=P^{-o(1)}$. In particular every fixed $7/12<\theta<5/8$
is covered, by taking $w=P^{\theta-5/8}$ and $g(y)=y^{-5/8}$.
Thus, in every sufficiently large dyadic interval,

$$
 \#\{p\in\mathcal A:\Delta(p)\le P^\theta\}
 \sim K\frac{P^\theta}{L}\sum_{p\in\mathcal A}p^{-5/8}
 =P^{\theta+3/8-o(1)}.                                             \tag{2}
$$

One can choose increasing primes with
$(B(p)/p-1/6)\log p\to0$ and $\Delta(p)\le p^{7/12+o(1)}$
by taking $c\downarrow0$ and $\theta\downarrow7/12$ in steps.
The endpoint power with a bounded multiplier does not follow from
this argument. For sufficiently large fixed $c$ the
[critical-scale bound](delay-sparse-critical.md) gives the order of
magnitude at the endpoint on arbitrarily long runs of dyadic blocks.
A [relative upper bound](delay-sparse-critical.md#4-a-relative-upper-bound-on-every-block)
holds on all large blocks for every fixed $c>0$.
In the other direction, [large windows](large-window.md) show that
for $\theta>77/120$ the corresponding fraction tends to one.

## 1. Holding the residue conditions fixed

Write $v(t)=\log t/(6c)$. The [moving cutoff test](../spectrum/windows.md#moving-the-cutoff-between-integers)
sandwiches membership at $p$ between the two sign tests at $v(p)$
and $v(p)+O_c(L^4/P)$, by taking $n=\lceil v(2P)\rceil+1$.
The [five cutoff families](../spectrum/tail.md) use the thresholds
$q/3,q,q/5,q/25,7q/25$ for auxiliary primes $q$. Only $O_c(1)$
thresholds are crossed in this block. Discarding intervals of total
length $O_c(L^4)$ around the crossings (including the endpoint bands), split the block into
$O_c(1)$ intervals on each of which the test is constant as a
function of the cutoff.

On each interval the test is a disjoint union of two cosets as in
[the residue criterion](../spectrum/windows.md#uniform-residue-criterion).
Each is specified by $p\bmod24$ and local square signs. Thus for
each branch the quotient by the underlying subgroup has exponent
two, the index is $P^{o(1)}$, and its modulus $Q$ is eight times
an odd squarefree integer with $P^+(Q)\ll_c L$. Moreover
$Q=P^{a+o(1)}$ for fixed $a>0$ by the prime number theorem in fixed
progressions. For the first branch $a=17/(24c)$, by
[the modulus calculation](../spectrum/all-primes.md#1-which-zeros-can-decrease-the-count).
For the second add $(25/7-1)/(8\cdot6c)$ for the extra primes
in the class $17\bmod24$.

We only compare counts for the **same** coset. For a branch $E$ of
index $h$ put

$$
 d_E=\frac{1-s_E P^{-\delta_1}}{h}=P^{-o(1)}
$$

with the [real-zero convention](broad-cosets.md), omitting the
second term of the numerator in the absence of an exception.
Both the [single-interval estimate](broad-cosets.md) and the
[average over prime centers](simultaneous-all.md) use this factor.
Indeed even for the decreasing sign, when $P\le X_r\le2P$,

$$
 \frac{|P^{-\delta_1}-X_r^{-\delta_1}|}{1-P^{-\delta_1}}
 \le\frac{\delta_1\log 2}{P^{\delta_1}-1}\le\frac{\log 2}{L}.
$$

The exceptional region can be chosen the same in both estimates,
by first taking the larger fixed height exponent in the
[near-one bound](near-one.md) and then restricting the list.
An exceptional real zero in the difference of two such regions
would in any event have $\delta_1 L\to\infty$.
We never freeze $d_E$ across a change of modulus.

## 2. Windows centered at prime eighth powers

Put $b=w/R$. Use the prime centers $X_r=(r/\lambda)^8$.
For any fixed small $\epsilon>0$ define windows, with $y_r=X_r/P$,

$$
 \frac{p-X_r}{bX_r}\in
 (1\pm\epsilon)\left[-\frac{a(y_r)}{\rho},\,a(y_r)\right],
 \qquad a(y)=\frac{4g(y)}{M\lambda^2 y^{1/8}},\qquad \rho=\frac7{19}.
                                                                    \tag{3}
$$

The plus sign gives an outer cover for the primes in (1).
Indeed, by [the gap lower bound (4)](delay-window.md#1-fixing-the-index-before-optimizing-the-shape)
we must have, for $x=\lambda p^{1/8}$,

$$
 \min_{r\ \mathrm{prime}}
 \big((x-r)_+ + \rho(r-x)_+\big)
 \le (1+o(1))w g(p/P)/(2M\lambda).
$$

Here $t_+=\max(t,0)$ and $P^{-1/8}=o(w)$. Use
$x-r=(r/8)((p-X_r)/X_r)(1+O(b))$ for $|x-r|=O(w)$.
Windows crossing block or partition endpoints can be discarded
on both sides. There are $O(1+w)$ possible centers per endpoint
and they cost $O((1+w)bP)$ integers, negligible compared to
$w|\mathcal A|/L=wP^{1-o(1)}$. This convention also handles centers
just outside the block.

For the minus sign we use
[the local construction (6)](delay-window.md#2-a-local-construction).
Choose $s=b/D$ with $D\to\infty$ sufficiently slowly that
$s^3\sqrt P\,\alpha/L^4\to\infty$. This is possible by the
hypothesis on $w$. In fact $\alpha\ll_A L^{-A}$ for every fixed
$A>0$, by applying the single-interval estimate to the necessary
common square conditions at $\lfloor v(P)\rfloor$, of index
$\exp(\gg_c L/\log L)$ by the modulus calculation. Hence
$s\ge P^{-1/6}L^{3/2}$ eventually. Partition each inner window
into $O(b/s)$ pieces of length at most $sP$. Throughout the window
$r^2/p^{1/4}=\lambda^2+O(b)$. By the
[mean-square estimate before simplification](delay-window.md#4-mean-square-on-the-window),
the number of failures per piece divided by $sP$ is

$$
 \ll P^{-\sigma}+(Ns)^{-1}+\frac{L^3}{s^3\sqrt P}
 =o(\alpha/L),
 \qquad N\gg s^2\sqrt P/L
$$

for a fixed $\sigma>0$. The number of centers is $O(R/L)$,
so all failures together cost $o(w|\mathcal A|/L)$.
For all remaining primes, (6) and the two profile slopes in
[formula (3)](delay-window.md#1-fixing-the-index-before-optimizing-the-shape)
give $\Delta(p)/p^{5/8}\le(1-\epsilon+o(1))w g(p/P)+O(sR)$,
as needed.

## 3. Counting without assuming a uniform distribution inside the block

Further divide $[P,2P]$ at a fixed mesh in $p/P$, chosen so that
$y,g(y),a(y)$ each vary by a ratio at most $1+\epsilon$ per cell.
In any sequence $P\to\infty$ we may pass to a subsequence where
the number of cells is fixed and for each remaining cell of length
$H$ the ratio $\log(1+H)/L$ has a limit. If this limit is less than
one we can discard the cell. It has at most $1+H$ integers and
$O(1+RH/P)$ centers, each costing $O(bP)$ integers. The two errors
are respectively $o(|\mathcal A|)$ and $o(w|\mathcal A|/L)$.

In a cell $I$ of length $H=P^{1-o(1)}$, choose any $y$ in $I/P$.
The number of prime centers with $X_r\in I$ is

$$
 (1+O(\epsilon)+o(1))\,\frac{\lambda R y^{-7/8}H}{PL}.
$$

Indeed the derivative of $\lambda t^{1/8}$ is
$\lambda (t/P)^{-7/8}R/(8P)$, and the interval in $r$ has length
$J=R^{1-o(1)}$. Apply the
[short-interval prime number theorem](https://arxiv.org/pdf/2108.10878#page=1)
at fixed modulus two, since $\log r\sim L/8$.

The fraction of centers having a second prime within $O(w)$ is
$o(1)$. For clarity, the [prime-pair upper bound](delay-window.md#7-exact-frequency-of-small-deficits)
works on this interval. Sieve up to $R^\nu$ with fixed small $\nu$.
For each positive shift $m\ll w$ the product bound is unchanged,
and the main term now has length $J$. The rounding error in the
same divisor expansion remains $O(R^{1/2})$, independently of the
starting point. Thus, after summing over shifts, the count is
$O(wJ/L^2+wR^{1/2})=o(J/L)$. For $w=o(1)$ the windows are
eventually disjoint anyway. We can therefore use all centers for
an upper bound and just isolated centers for a lower bound, retaining
the same center asymptotic in both cases. In particular no bound
per discarded window relative to the sparse set is needed.

Fix one of the two branches in the cell. The single-interval
estimate gives $(1+o(1))d_E H/L$ primes on this branch.
For the windows (3), majorize and minorize their indicators in the
displayed coordinate by fixed smooth nonnegative functions with
integrals $(1+O(\epsilon))a(y)(1+1/\rho)$. These can be chosen
from a fixed finite list using the original mesh before any cuts.
Apply [the averaged estimate](simultaneous-all.md) to the two
sets of centers just described. It applies since $b=P^{-u}$ with
$1/8-o(1)\le u\le1/6$. Undoing the weights $1/X_r$ and $\log p$
costs a factor $(1+O(\epsilon)+o(1))yP/L$. Consequently the upper
and lower window counts, before the local exceptions, are both
within relative $O(\epsilon)+o(1)$ of

$$
 \frac{d_E H}{L}
 \cdot\frac{\lambda w}{L}y^{1/8}a(y)(1+1/\rho)
 =\frac{d_E H}{L}\cdot K\frac wL g(y).
$$

This is the desired comparison on this cell and branch. Sum, use
the global error bounds of Section 2, and let $\epsilon\downarrow0$.
The argument gives the same bounds on a further subsequence of every
sequence, so (1) holds on the full limit.

For comparison, omitting the residue restriction gives the same
calculation with $d_E=1$ using the fixed-modulus prime number theorem
on each window of length $\asymp bP$. In particular for $g(y)=y^{-5/8}$
the ordinary coefficient is
$K\int_1^2 y^{-5/8}\,dy=(832\lambda/(21C))(2^{3/8}-1)$,
agreeing with [the unrestricted count](delay-smoothing.md).

## Further consequences

* [The full distribution on sparse samples](regular-blocks.md).
* [Two moving cutoffs and the prime gap prediction](moving-law.md).
* [Joint cluster points at the lower endpoint](joint-clusters.md), including
  the external input needed for the full vertical range.

## What is formalized?

[JointWindow](../../../lean/GrossCrossings/Directional/JointWindow.lean)
checks the two edge normalizations in (3), the coefficient after
multiplication by the center density, and assembly of relative errors
from finite cells with discarded remainders. The input estimates for
the primes in those cells and the construction of the lattice pairs
remain paper proofs. [Verification map](CHECKS.md)
