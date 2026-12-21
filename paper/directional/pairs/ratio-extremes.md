# The atom at 25 and the exceptional ratios 49 and 175

For each prime $p$, keep the $N(p)$ unordered pairs of distinct
maximal-order types with equal primitive Gross counts at every
$0<n<p/6$. For each such pair put

$$
 D_X=6h_X-p,\quad D_Y=6h_Y-p,\quad
 R=\frac{\max(D_X,D_Y)}{\min(D_X,D_Y)},
$$

where $h_X$ is the first strict excess for $X$ over $Y$, and $h_Y$
the reverse. Only primes with $N(p)>0$ enter a probability or maximum.

**Theorem.**

1. For every prime $p>647$, the number of pairs with $R>25$ is
   $[p\equiv41\pmod{48}]$. The exceptional pair has common minimum
   96, and its two first leads are $(p+1)/6$ and $(p+49)/6$. Its
   ratio is exactly **49**.
2. For every prime $p>353$ the bound $R\le49$ holds. For all primes
   the sharp uniform bound is **175**. Equality occurs just once at
   $p=281$, with first leads 47 and 76.
3. For all sufficiently large primes the maximum is 49 in the class
   $41\bmod48$ and 25 elsewhere. The maximum and the limiting law
   therefore see different parts of the same population.

For instance, at $p=617$ the two leads of the exceptional pair are
103 and 111. Their difference is only eight. Their distances from
$p/6$ are $1/6$ and $49/6$.

## Proof

First take $p\ge4096$. By [the short-vector dichotomy](../spectrum/correction.md#1-two-ways-to-agree)
either the pair shares a plane or the two short spans are lines.
In the first case the two primitive delays are proportional to the
minima of two cosets exchanged by multiplication by five. Hence
$R\le25$ by [the plane argument](ratio25.md#1-two-cosets-in-one-plane).

In the line case both reduced blocks have $d\le24a$ in the notation
of [the single-axis classification](../spectrum/correction.md#3-counting-the-single-axis-classes).
If either inequality is strict, the [positive gap lemma](ratio-auxiliary.md)
gives $R\le25$. Otherwise the only minima are $24,96,120$.
At 24 and 120 the ratio is 25. At 96 the two possible ratios
are $121/25$ and 49, the latter occurring once precisely when
$p\equiv41\bmod48$. See the [classification of the lifts](ratio-exception.md#3-gap-zero-and-the-exceptional-pair).
This proves the first two bounds in the large range.

For the remaining primes, the [finite computation](check_ratio_small.py)
uses the [complete type certificate](../../recognition/independent-audit/enumeration.md).
A shell of positive norm below $p$ is empty or consists of one
primitive sign pair when counted primitively, by
[the pairing argument](../limits/README.md). Thus equality of the
stored supports below $p/6$ is exactly the selection rule. Within
each matching group the program enumerates the primitive supports
through $\min(p-1,\lfloor(8p+121)/23\rfloor)$, checks the stored
prefix and requires both directional differences to be nonempty.
Taking their least set bits computes the two first leads. No tie
at a later shell can change these witnesses.

| Range | Primes | Types | Retained pairs | $R=25$ | $R>25$ | $R>49$ |
|---|---:|---:|---:|---:|---:|---:|
| $p<4096$ | 564 | 50,682 | 5,544 | 733 | 60 | 9 |

Among the 60 pairs there are 29 with short vectors, exactly one
for each $576<p<4096$ in the indicated class. The other 31 have
no positive norm below $p/6$. The last such exception is at 647
(ratios 43 and 49). At 353 the maximum is 121, and every larger
prime in the table satisfies the bound 49. The unique maximum in
the table is attained by types 14 and 17 at 281, using one-based
indices in the certificate. Up through 76 the supports are
$\{47,52,71\}$ and $\{71,76\}$. Thus $D_X=1$ and $D_Y=175$.

Finally the [exact equality theorem](ratio25.md) gives
$\Pr(R=25)\to\rho=\arcsin\sqrt{3/5}/(2\pi)>0$. In particular a
pair at 25 exists for every sufficiently large prime. This proves
the last assertion. It does not identify the first such threshold.

## How high moments detect the single pair

**Corollary.** For arbitrary real $k=k(p)\to+\infty$, the uniform
average over the retained pairs satisfies

$$
 \mathbb E_p[(R/25)^k]=\rho+
  [p\equiv41\bmod48]\frac{(49/25)^k}{N(p)}+o(1).
$$

The error is additive, even when the second term diverges.
The exceptional term is exact by the theorem. The contribution
from equality tends to $\rho$. For $0<\delta<25$ the contribution
from $R<25$ is bounded by

$$
 (1-\delta/25)^k+\Pr_p(25-\delta\le R\le25)-\Pr_p(R=25).
$$

By weak convergence, the upper limit is at most the mass of
$[25-\delta,25]$ under the limiting law minus $\rho$. Send
$\delta$ down to zero. This proves the formula.

For example, for fixed real $z$ take
$k=\log N(p)/\log(49/25)+z$, which tends to infinity by the
[pair count](marked-planes.md#5-from-proper-classes-to-unordered-pairs).
The limit on the exceptional progression is $\rho+(49/25)^z$.
Along all the other prime classes it is $\rho$.

## Reproduction and formal scope

Run from the repository root with Python 3.10 or later.

~~~sh
python -B -O paper/directional/pairs/check_ratio_small.py --details
python -B -O paper/directional/pairs/check_ratio_exception.py
python -B -O paper/directional/pairs/check_ratio_bound.py
~~~

The second check counts the signed shells directly in the exceptional
construction for all 394 applicable primes between 576 and 65,536.
The third independently checks the fixed-axis profiles up to $d=1000$
in their own range $p\ge\max(4096,d^3)$, over 1,709,016 unordered
pairs of profiles counted by residue. It is a cross-check of the
large-prime argument and does not supply the cutoff 4096.

[RatioFortyNine](../../../lean/GrossCrossings/Directional/RatioFortyNine.lean)
proves the explicit family, through-shell counts and infinitude.
[Ratio175](../../../lean/GrossCrossings/Directional/Ratio175.lean)
proves the two concrete shell lists and first leads at 281.
The [plane proof](ratio25.md#4-reproduction-and-scope) lists its
separate Lean checks. Exhaustion of the types, the single-axis
classification and the measure arguments still use paper proofs
and finite checks. Lean does not certify the universal maximum here.
