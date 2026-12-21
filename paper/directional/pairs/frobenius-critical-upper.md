# A finite sum proof of the critical moment upper bound

Use the ordered primitive sample $\mathcal F_q$ and $Z$ from
[the tail note](frobenius-tail.md), with $n\ge2$ and $q\ge2$.
We prove $\mathbf E_q Z^n\ll_n\log q$ for every modulus. Together with
[the strip count](frobenius-critical-strips.md) this gives the order of
the moment. The point is to sum over scales **before** bounding the
contribution of a residue by its worst case.

## The finite sample

Set $N_*=1+\lfloor\log_2(nq^2)\rfloor$ and $U_i=2^{in}\Pr_q(Z>2^i)$.
We have $1\le Z\le nq^2<2^{N_*}$. Indeed the lower bound is Lemma 1 of the
tail note. A positive representative of $f\bmod q$ with its first
$n$ coefficients reduced to $[1,q]$ costs at most $q\sum_j a_j$.
A smaller cost than $f$ would leave a positive multiple of $q$ and
represent $f$. Thus $f\le q\sum_j a_j$, which suffices.

For every integer $N\ge0$ and $x\ge1$, put
$K_N(x)=1+(2^n-1)\sum_{0\le i<N,\ 2^i<x}2^{in}$.
When $x\le2^N$, this is the $n$th power of the least power of two
at least $x$, including equality at a grid point. Hence for $N=N_*$

$$
 \frac1{|\mathcal F_q|}\sum_{a\in\mathcal F_q}\frac{f(a)^n}{q\prod_j a_j}
 =\mathbf E_q Z^n\le\mathbf E_q K_N(Z)
 =1+(2^n-1)\sum_{i<N} U_i\le 2^n\mathbf E_q Z^n .
 \tag{1}
$$

In the [finite dyadic sandwich](../../../lean/GrossCrossings/Directional/FrobeniusMoments.lean),
`layers n N 2` is $K_N$, `weak (Fin n) q (2^i)` is $U_i$, and
`grid (Fin n) q N 2` is the sample average of $K_N(Z)$.

## A residue contributes at only a few expensive scales

Write $c=200n(n+2)$, $Y=2c\,q^{1-1/n}$ and $Y_i=Y/2^i$. For each box
$A_j/2<a_j\le A_j$, $A_j=q2^{-b_j}$, let $s=\sum_j b_j$ and
$J=Y_i2^{s/n}$. We use the [box budget](../../../lean/GrossCrossings/Directional/FrobeniusBudget.lean)
$2^i(q\prod_j A_j/2^n)^{1/n}<f$ on the strict tail, using the open
lower edges directly. Formula (3) of the tail note takes the smaller
budget with $2^{n+1}$ in place of $2^n$. For $k=\gcd(t,q)$ define

$$
 W(Y_i,k,b)=\frac{k}{J}
 \mathbf1_{\{\forall j,\ 2^{b_j}\le k\}}
 \mathbf1_{\{\exists j,\ k2^{b_j}\le J\}},
 \qquad b\in\{0,\ldots,\lfloor\log_2 q\rfloor\}^n .
$$

By the [two counts in a box](../../../lean/GrossCrossings/Directional/FrobeniusUnion.lean)
from §3 of the tail note, the tail count there is at most
$10^nY_i^n(2q\,2^{-\max b_j}+\sum_{t<q}W(Y_i,\gcd(t,q),b))$.
Including $t=0$ in this upper bound is harmless. Use
$2^{in}Y_i^n=(2c)^n q^{n-1}$, $|\mathcal F_q|\ge q^n/4$, and
the [box sum](../../../lean/GrossCrossings/Directional/FrobeniusBoxSum.lean)
$\sum_b 2^{-\max b_j}\le(2n)^n$. The
[normalized estimate](../../../lean/GrossCrossings/Directional/FrobeniusMomentAll.lean)
has prefactor $D_n=4(2c)^n10^n$. Summing it gives, for every $N$,

$$
 \sum_{i<N}U_i\le D_n\left(2(2n)^nN+
 \frac1q\sum_{i<N}\sum_{t=0}^{q-1}\sum_b W(Y_i,\gcd(t,q),b)\right).
 \tag{2}
$$

For fixed $k$, nonzero weight requires $k\le J\le Y_i k$, so $Y_i\ge1$.
For $Y_i>k^2$, summing $(k/Y_i)2^{-s/n}$ over all boxes costs $O_n(1)$.
In the remaining range, at fixed $s$ one coordinate has
$b_j\le\log_2(J/k)$. Choose it and its exponent, then $n-2$ other
exponents at most $\log_2 k$. The sum fixes the last one. Summing
$(1+\log(J/k))k/J$ over $s$ with $J\ge k$ costs $O_n(1)$ by geometric
growth. These are the [supported weight estimates](../../../lean/GrossCrossings/Directional/FrobeniusSupport.lean).
If $i_-,i_+$ are the first and last indices with $1\le Y_i\le k^2$,
then $2^{i_+-i_-}=Y_{i_-}/Y_{i_+}\le k^2$. The inclusive interval contains
at most $1+2\log k/\log 2$ indices, also for $k=1$. This gives the
[sum over moving thresholds](../../../lean/GrossCrossings/Directional/FrobeniusMovingSupport.lean)
with a constant $B_n$ depending only on $n$,

$$
 \sum_{i<N}\sum_b W(Y_i,k,b)\le N(2n)^n+B_n(1+\log k)^{n-1}.
 \tag{3}
$$

## The arithmetic average

Put $r=n-1$ and $G=\gcd(t,q)$ for $t$ uniform modulo $q$. Write
$H_m=\sup_{u\ge1}u^m\Pr(\log G\ge u)$.
On $j\le\log G<j+1$ for integers $j\ge1$, the moment weight is at most
$(3j)^r$ and the probability at most $H_{r+2}/j^{r+2}$. Since
$\log G\le q$ and $j^{-2}\le2(1/j-1/(j+1))$, the
[finite moment bound](../../../lean/GrossCrossings/Directional/FrobeniusGcdMoment.lean) is

$$
 \mathbf E_t(1+\log G)^r\le 2^r+3^r H_{r+2}\sum_{j=1}^{q}j^{-2}
 \le 2\cdot 3^r(1+H_{r+2})\ll_n\log q .
$$

For the last step apply §5 of the tail note with exponent $m=r+2$.
Each prime in a band contributes $u^m/p\le u^m e^{-u}\le m!$,
and there are at most $\log q/\log 2$ distinct prime divisors.
This [logarithmic estimate](../../../lean/GrossCrossings/Directional/FrobeniusGcdLog.lean)
also absorbs the constant for $q\ge2$. Interchange $i$ and $t$ in (2)
and apply (3) to each residue. The [triple sum](../../../lean/GrossCrossings/Directional/FrobeniusAverageMoment.lean)
is therefore at most $q\kappa_n(N+\log q)$ with $\kappa_n$ given by
`FrobeniusAverageMoment.K n`. Divide by $q$ in (2) and use
$1\le\log q/\log 2$. For every $N$, including zero,

$$
 1+(2^n-1)\sum_{i<N}U_i\le C_n^{\rm grid}(N+\log q),\qquad
 C_n^{\rm grid}=\frac1{\log 2}+2^n D_n\bigl(2(2n)^n+\kappa_n\bigr).
$$

This is `FrobeniusMomentAll.grid_le` with `factor n` equal to
$C_n^{\rm grid}$. Finally
$2^{N_*}\le2nq^2\le q^{n+3}$. The [terminal estimate](../../../lean/GrossCrossings/Directional/FrobeniusMomentFinish.lean)
uses (1) at $N=N_*$ to give
$\mathbf E_q Z^n\le C_n^{\rm grid}((n+3)/\log 2+1)\log q$.
The [two-sided theorem](../../../lean/GrossCrossings/Directional/FrobeniusMomentAll.lean)
`FrobeniusMomentAll.all_moduli` chooses both positive constants for
each $n\ge2$ before quantifying over every $q\ge2$.
