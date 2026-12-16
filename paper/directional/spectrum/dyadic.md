# A moving interval samples the jumps

Assume RH for the Riemann zeta function and GRH for primitive quadratic
Dirichlet characters. Fix $C\ge C_*=17\log 2/12$ and let $X$ run
through positive integers tending to infinity. Put

$$
 \begin{aligned}
 D(X)&=\#\{X<p\le2X:(B(p)/p-1/6)\log p\log\log p<C\},\\
 v(y)&=\log y\log\log y/(6C),\qquad F(u)=F_{\rm open}(u),\\
 I(X)&=\int_X^{2X}\frac{dy}{\log y},\\
 L(X)&=\frac{D(X)}{I(X)F(v(X))},\qquad
 R(X)=\frac{D(X)}{I(X)F(v(2X))}.
 \end{aligned}
$$

Only large arguments are used. In the [open formula](windows.md#moving-the-cutoff-between-integers)
the prime cutoffs are inclusive.

**Corollary.** The set of subsequential limits of $L(X)$ is $[0,1]$.
For $R(X)$ the finite limits form $[1,\infty)$ and $+\infty$ is
also attained as an extended limit. Yet for every fixed tolerance
$\epsilon>0$ the integers where **both** ratios are within $\epsilon$
of one have lower logarithmic density at least

$$
 1-\frac{17\log2}{24C}\ge\frac12.
$$

These are limits of normalized **counts in intervals**, distinct
from the discrete set of [limits of the individual ratios](README.md).

## Proof

By [the conditional count, equation (3)](windows.md#2-counting-at-a-smaller-scale-under-grh),

$$
 D(X)=(1+o(1))\int_X^{2X}F(v(y))\frac{dy}{\log y}.
$$

Both denominators tend to infinity by the same estimates, including at
$C=C_*$. The function $F$ is nonincreasing, so $L(X)\le1+o(1)$ and
$R(X)\ge1-o(1)$.

**Intervals with little change.** In the notation of the open formula,
$F(u)=2^{-9-N_u}(1+o(1))$ uniformly as $u\to\infty$, because
$M_u\to\infty$ by the prime number theorem modulo 24. Thus both
ratios tend to one on intervals with no change of $N$ between their
endpoints. A jump of $N$ at $u=v(w)$ can affect integers $X$ only
in $[w/2,w)$. Their total harmonic weight is $\log2+O(1/w)$.
The number of jumps with $w\le 2T$ is

$$
 N_{v(2T)}+O(1)\sim \frac{17}{24C}\log T.
$$

The sum of $1/w$ over the jumps converges by partial summation.
Even counting overlaps repeatedly, the affected integers up to $T$
therefore have total harmonic weight at most
$(17\log2/(24C)+o(1))\log T$. This proves the density bound and
gives the common limit point one.

**Intervals with large changes.** Fix any integer $k\ge2$. By
[Banks, Freiberg and Turnage-Butterbaugh, Corollary 3](https://arxiv.org/pdf/1311.7003#page=3)
with residue 23 modulo 24 there are arbitrarily large clusters
$q_1<\cdots<q_k$ of primes of that residue with $q_k-q_1=O_k(1)$.
Each jump at $q_i/25$ halves both terms of $F$.

Choose $X$ nearest to the solution of $v(X)=q_1/25-1$.
Rounding changes $v$ by $o(1)$. Since
$v'(y)\asymp_C(\log\log X)/X$ on the interval, the last of the
$k$ jumps is passed within length $O_{C,k}(X/\log\log X)$ of
the left endpoint. The integral then gives $L(X)\le 2^{-k}+o(1)$.
Instead choose $X$ nearest to the solution of $v(2X)=q_k/25+1$.
The jumps then occur within the same order of length of the right
endpoint, giving $R(X)\ge2^k(1-o(1))$. In each case first let the
cluster move to infinity at fixed $k$, then choose a diagonal sequence
as $k$ increases.

**Intermediate values.** Write $W(X)$ for either denominator. We have

$$
 D(X+1)\ge D(X)-1,\qquad W(X+1)\le(1+O(1/X))W(X).
$$

Only $X+1$ can leave the interval, and the test on a retained prime
does not depend on $X$. The second inequality follows from monotonicity
of $F$ and $I(X+1)/I(X)=1+O(1/X)$. For any fixed interior value $r$
there are arbitrarily late downward crossings of that level. At such
a crossing,

$$
 r\ge\frac{D(X+1)}{W(X+1)}
 \ge\frac{r}{1+O(1/X)}-\frac1{W(X+1)}.
$$

This proves the corollary. The
[Lean crossing argument](../../../lean/GrossCrossings/Directional/WindowCrossing.lean)
uses just these one-sided step bounds, divergence of the denominator
and the occurrence of values on both sides of $r$. The analytic and
prime-cluster inputs are outside that proof.
