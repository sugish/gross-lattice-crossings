# A second moment for the permitted roots

**Theorem.** All conclusions of
[the moving endpoint theorem](unequal-moving.md), including the
three independent observations, hold for **every fixed**
$0<\delta<1/24$ and $p^{-\delta}\le\eta=o(1)$. In particular, for the
maximum $U(p)$ of $h_X$ over ordered pairs with different minima,

$$
 0<Cp^{3/4}-U(p)\ll_\epsilon p^{17/24+\epsilon}
 \qquad(\epsilon>0)
$$

for all sufficiently large primes. The constants can be ineffective.

Use the [hybrid CM estimate](cm-hybrid.md) for the shape count (3) of
the moving endpoint theorem. It remains to establish the box count
(4) in that theorem for the enlarged range. Write $Q=p^{1/8}$. The
prime interval has length comparable to $\eta Q$ for every fixed
nondegenerate interval in the scaled $q$ coordinate. Its exponent
in $Q$ is at least $1-8\delta>2/3$, so the same
[short-interval prime theorem](https://arxiv.org/pdf/2405.20552#page=2)
applies, partitioning longer intervals as in
[the rate proof](unequal-rate.md#3-the-two-remaining-small-intervals).
The root mean has error $O(1/Q)=o(\eta)$. The first-coordinate
rounding error $O(p^{-1/4})$ is still $o(\eta)$.

The ordinary additive large sieve used there would suffice for
$\delta<1/32$. Here the coefficients come from intervals of square
roots. Their second moment admits a stronger direct estimate.

## 1. A short interval of marked norms

Fix a scaled shape rectangle, a marking, one of $i=0,3$ and write
$d=4n+i$ for the marked norm. Let $a_n$ be the multiplicity of
this norm in the rectangle. The scaled coordinate
$b=(d/\sqrt p-M)/\eta$ is bounded. Thus all $n$ lie in **one**
interval $\mathcal N$ of consecutive integers of length
$N\asymp\eta Q^4$, enlarging it if necessary. By the shape count and
the [root multiplicity estimate](unequal-integral.md#3-the-root-and-prime-measures),

$$
 \sum_n a_n^2\le p^{1/2+o(1)}\eta^2.                          \tag{1}
$$

Let $\mathcal R$ be the eligible primes $r\asymp Q$ in the scaled
index interval. In particular $|\mathcal R|\ll\eta Q$. Fix a bounded
interval $I\subset[0,\infty)$ in the scaled $l$ coordinate. For each
$r$, write $F_r(n)$ for the indicator of the classes modulo $r^2$
with

$$
 W^2\equiv-(4n+i)\pmod{4r^2},\quad
 0<W<r^2,\quad r\nmid W,\quad (1-W/r^2)/\eta\in I .
$$

Let $m_r$ be the mean of $F_r$ and $G_r=F_r-m_r$. We prove

$$
 \sum_{n\in\mathcal N}\left|\sum_{r\in\mathcal R}G_r(n)\right|^2
 \ll \eta^3 Q^5 .                                            \tag{2}
$$

Each allowed $W$ has prescribed parity and gives a different class
of $n$, as in the fixed-threshold count. Hence
$m_r=\eta |I|/2+O(1/r)\ll\eta$. By periodicity and nonnegativity,

$$
 \sum_{n\in\mathcal N}|G_r(n)|^2
 \le (N+r^2)m_r(1-m_r)\ll N\eta .
$$

This gives the required bound for the diagonal part of (2).

## 2. The cross terms

Use $e(x)=\exp(2\pi i x)$ and the expansion

$$
 G_r(n)=\sum_{j=1}^{r^2-1} b_r(j)e(jn/r^2).
$$

Put $g=\gcd(j,r^2)\in\{1,r\}$. Then

$$
 |b_r(j)|\ll\frac{\sqrt g}{r}\log Q.                         \tag{3}
$$

Indeed, with $\bar4$ the inverse of four modulo $r^2$, the coefficient
is $r^{-2}$ times the sum of
$e(j\bar4(W^2+i)/r^2)$ over the allowed $W$. Temporarily include
the multiples of $r$, at a cost $O(r)$ in the unnormalized sum.
Substituting $W=2v+\varepsilon$ for its prescribed parity gives
a quadratic phase in an interval of at most $r^2$ consecutive $v$,
with leading coefficient $j$ modulo $r^2$. Every complete sum with
this leading coefficient and arbitrary linear part has modulus at
most $r\sqrt g$. To see this, square its absolute value and sum first
at fixed difference $h$ of the two variables. The inner geometric
sum vanishes unless $r^2\mid 2jh$, leaving $g$ differences, each
contributing at most $r^2$. The normalized Fourier coefficients of
the interval have absolute sum $O(\log Q)$ by the geometric sum bound
and the harmonic series. Completing the interval proves (3).

For distinct primes $r,s$ put $P=r^2s^2$ and $h=\gcd(k,s^2)$,
where $1\le k<s^2$. For fixed $g,h$ the differences

$$
 \frac{j}{r^2}-\frac{k}{s^2}
 =\frac{j s^2-k r^2}{P}
$$

have distinct nonzero numerators modulo $P$, each divisible by $gh$.
This follows by reduction modulo the two coprime squares. Therefore
the sum over these $j,k$ of the absolute values of the geometric sums
on $\mathcal N$ is at most

$$
 \sum_{a=1}^{P/(gh)-1}
 \left|\sum_{n\in\mathcal N}e\left(\frac{an}{P/(gh)}\right)\right|
 \ll \frac{P}{gh}\log Q.
$$

Multiplying by the two bounds in (3) gives at most
$O(rs(\log Q)^3/\sqrt{gh})$. This includes the frequencies with a
prime factor in the numerator. There are only four choices of $g,h$.
The sum over all off-diagonal prime pairs is consequently
$O(\eta^2 Q^4(\log Q)^3)=o(\eta^3 Q^5)$ since $\eta Q$ grows as
a positive power of $Q$ or faster. This proves (2).

## 3. Returning to the pairs

By (1), (2) and Cauchy–Schwarz the nonconstant part of the count in
each box is

$$
 \left|\sum_n a_n\sum_{r\in\mathcal R}G_r(n)\right|
 \le p^{9/16+o(1)}\eta^{5/2}
 =o\left(h_F\frac{p^{1/8}}{\log p}\eta^4\right).
$$

The relative error is at most $p^{-1/16+o(1)}\eta^{-3/2}$, which
tends to zero because $3\delta/2<1/16$. Sum the constant terms
over both parities before using the shape asymptotic. This proves
the same limiting measure (4) in the moving endpoint theorem.
The simplex calculation is unchanged. For ratios at $x\eta$ with
fixed $0<x<1$, increase $\delta$ slightly within $(0,1/24)$.

The main term tends to infinity, since
$h_F=p^{1/2+o(1)}$ and $5/8-4\delta>0$. Taking $\delta$ arbitrarily
close to $1/24$ proves the upper estimate for the gap. Its eventual
positivity follows from the [geometric upper bound](unequal-sharp.md).

## 4. Small arithmetic checks

From this directory run the [standard-library checker](check_unequal_sieve.py)
with Python 3.8 or later.

~~~text
python check_unequal_sieve.py
6138 residue checks, 6096 nonconstant Fourier checks, 387072 CRT frequency differences
~~~

For each odd prime through 19, the script checks both parities and
three intervals of $W$. The residue, mean-error and CRT checks are
exact. Parseval and the Fourier size bound are numerical checks with
absolute tolerance $10^{-9}$. The general estimates are proved above.
