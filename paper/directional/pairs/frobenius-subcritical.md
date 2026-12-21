# Uniform bounds below the critical moment

Fix $n\ge2$ and $q\ge2$. Choose $(a_1,\ldots,a_n,q)$ uniformly from
the ordered tuples with $1\le a_i\le q$ and joint gcd one, allowing
repetitions. Let $f$ be the largest integer missing when **every**
coefficient must be positive. Equivalently, $f=g+q+\sum_i a_i$ for
the [ordinary Frobenius number](../../../lean/GrossCrossings/Directional/FrobeniusOrdinary.lean) $g$.
Set $Z=f/(q\prod_i a_i)^{1/n}$.

There is an explicit $K_n>0$ depending only on $n$ such that

$$
 R^n\Pr_q(Z>R)\le K_n(1+\log R)\qquad(R\ge1).                 \tag{1}
$$

For every integer $s=0,\ldots,n-1$ the same constant gives

$$
 \mathbf E_q Z^s\le 1+4(2^s-1)K_n .                         \tag{2}
$$

These unconditional inequalities concern finite samples.
[Theorem B, (B2)](frobenius-tail.md#theorem-b) gives a sharper
threshold dependence on paper. The [discussion of distributional
limits and real moments](frobenius-tail.md#8-real-moments) uses
additional results. Neither a limiting law nor convergence of
moments is needed here.

## Removing the dependence on the modulus

For $t$ uniform on $0,\ldots,q-1$, let $G=\gcd(t,q)$, including $G=q$
at zero. The [finite box count](../../../lean/GrossCrossings/Directional/FrobeniusMomentAll.lean)
and [support bound](../../../lean/GrossCrossings/Directional/FrobeniusSupport.lean)
give an estimate of the form (8) in [§3](frobenius-tail.md#3-the-upper-bound-at-fixed-q)

$$
 R^n\Pr_q(Z>R)\ll_n 1+
 \mathbf E_t\!\left[(1+\log G)^{n-2}
            \mathbf1_{\{\sqrt Y\le G\le Y^n\}}\right],
 \qquad Y=c_n q^{1-1/n}/R .
$$

Here the Lean normalization takes $c_n=400n(n+2)$. Only $c_n\ge1$
matters below. On the indicated event,

$$
 \log q\le (n-1)\log q
 = n(\log R+\log Y-\log c_n)
 \le 2n(1+\log R)(1+\log G).
$$

Multiply the box estimate by $\log q$. The event term now costs
at most a constant times $(1+\log R)\mathbf E_t(1+\log G)^{n-1}$.
The [gcd moment estimate](../../../lean/GrossCrossings/Directional/FrobeniusGcdMoment.lean)
and [logarithmic bound](../../../lean/GrossCrossings/Directional/FrobeniusGcdLog.lean) give

$$
 \mathbf E_t(1+\log G)^{n-1}
 \ll_n 1+\sup_{u\ge1}u^{n+1}\Pr_t(\log G\ge u)\ll_n\log q.
$$

On $j\le\log G<j+1$ with $j\ge1$, bound $1+\log G$ by $3j$ and
use the gcd tail at $j$. This leaves the summable weights $j^{-2}$.
The [prime-band comparison](../../../lean/GrossCrossings/Directional/FrobeniusClassification.lean)
at order $n+1$ bounds the supremum up to constants and an additive one.
Each prime in a band with $\log p\ge u$ contributes at most
$u^{n+1}e^{-u}\le(n+1)!$, and there are at most $\log q/\log 2$
distinct primes dividing $q$. Divide by $\log q>0$ to obtain
[(1) in Lean](../../../lean/GrossCrossings/Directional/FrobeniusUniformTail.lean)
by `FrobeniusUniformTail.upper`, with the constant defined there as `K n`.

## Summing strict tails

Take $N=1+\lfloor\log_2(nq^2)\rfloor$, so that
[$1\le Z<2^N$](../../../lean/GrossCrossings/Directional/FrobeniusMoments.lean).
For $j\ge0$ write $L_j=2^{js}\Pr_q(Z>2^j)$. Rounding $Z$ up to
the next power of two, keeping exact powers unchanged, gives

$$
 \mathbf E_q Z^s\le 1+(2^s-1)\sum_{j=0}^{N-1}L_j,\qquad
 L_j\le K_n(1+j)2^{-j}.
$$

The latter estimate uses (1), $\log 2\le1$ and $n-s\ge1$.
The finite identity

$$
 \sum_{j=0}^{N-1}(1+j)2^{-j}=4-(2N+4)2^{-N}
$$

proves [(2) in Lean](../../../lean/GrossCrossings/Directional/FrobeniusSubcritical.lean)
by `FrobeniusSubcritical.upper`.
At $s=0$ the average is exactly one. At $s=n-1$ a full factor
$2^{-j}$ remains. At $s=n$ this argument loses that factor.

## A uniform cutoff

For the same orders $0\le s<n$ and each integer $J\ge0$, the
contribution of the observations strictly above $2^J$ satisfies

$$
 \mathbf E_q[Z^s\mathbf1_{\{Z>2^J\}}]
 \le K_n\,\frac{1+J+(2^s-1)(2J+4)}{2^J}.                   \tag{3}
$$

For $J<N$ start the rounding at $2^J$. The initial contribution
is $L_J$ and the remaining sum is $(2^s-1)\sum_{j=J}^{N-1}L_j$.
The same finite identity proves (3). In Lean the shifted sum runs
through $J+N-1$, with all terms from $N$ onward equal to zero.
For $J\ge N$ the left side vanishes. The [truncation estimate](../../../lean/GrossCrossings/Directional/FrobeniusTruncated.lean)
in `FrobeniusTruncated.upper` uses the full sample size as denominator.
For each $\varepsilon>0$, `FrobeniusTruncated.uniform_cutoff` gives
one $J_0$ such that the left side of (3) is less than $\varepsilon$
for every $q\ge2$ and every $J\ge J_0$. This implies uniform
integrability of $Z^s$.

## Real orders (paper argument)

For fixed $0<b<n$ put $a=n-b$. Integrating (1) on $[H,\infty)$,
with $H\ge1$, gives
$$
 \mathbf E_q[Z^b\mathbf1_{\{Z>H\}}]
 = H^b\Pr_q(Z>H)+b\int_H^\infty t^{b-1}\Pr_q(Z>t)\,dt
 \le K_n H^{-a}\left(\frac{n(1+\log H)}a+\frac b{a^2}\right).
$$
The initial term accounts for the strict cutoff, including when $H$
is an atom. Given weak convergence of the laws, one can first test
against the bounded continuous function
$\min(\max(x,0),H)^b$, then let $H\to\infty$ using the uniform bound
and monotone convergence for the limit law. This step needs no rate
or condition on atoms. The Lean truncation theorem uses integer orders.
