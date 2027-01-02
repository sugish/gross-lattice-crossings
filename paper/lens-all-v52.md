# The digit threshold for every exponent

Fix an odd prime $p$ and an integer $A\ge0$. Put $Q=p^A$, $w=p-1$,
$P=pw$, $W=p^2-1$. With $s_p$ denoting digit sum in base $p$, set
$$
e(k)=s_p(wk)/w,\quad K=\min\{k\ge0:k+e(k)+1\ge A\},\quad
d_*=WK+w(A-K-e(K)).
$$

**Theorem.** The [initial and full coefficient tests](minowa-digits-v46.md#1-the-complete-presentation) both succeed exactly
when $d\ge d_*$. For $0\le d<Q$ this is also equivalent to nonvanishing
of the [direct binomial vector](lens-vandermonde-v51.md#statement) in the
full localized presentation. A witness with $0\le d<Q-1$ exists if and
only if $A\ge3$. In that case the largest detected power is $2Q-2-d_*$.
Indeed $d_*\le WA$ and $WA+2\le p^A$ for $A\ge3$, by induction from $A=3$.

## The endpoint matters

| $A$ | $Q$ | $d_*$ | Initial witnessing index $i$ | Witness with $d<Q-1$ |
|---:|---:|---:|---:|:---|
| $0$ | $1$ | $0$ | $0$ | No admissible $d$ |
| $1$ | $p$ | $p-1$ | $p-1$ | None |
| $2$ | $p^2$ | $p^2-1$ | $p(p-1)$ | None |
| $3$ | $p^3$ | $p^2+p-2$ | $p^2-1$ | Yes |

For $A\le2$ the arithmetic threshold is exactly the excluded endpoint.
Below it the full test has $\min(\lfloor i/P\rfloor,\lfloor(d-i)/w\rfloor)=0$
because a positive minimum would force $d\ge P+w=W$. Each reflected index
$R$ satisfies $1\le R\le i+1<Q$, so $v_p(B_R)=A-v_p(R)\ge1$ for
$B_R=\binom{2Q-R-1}{Q-R}$. At the endpoint the displayed witness gives
a single term $1$ for $A=0,1$. For $A=2$ its indices are $R=p+wj$,
$0\le j\le w$. Only $j=0$ has valuation one in $B_R$ and its multiplier
is one. See the [endpoint proof](../lean/GrossCrossings/Directional/LensDirect46LowEnds.lean).

## Closing the small-exponent gap

The [large-exponent proof](../lean/GrossCrossings/Directional/LensArithmetic46.lean)
applies for $A\ge7$. For $A=k+2$ with $1\le k\le p$, the digits of $wk$
give $e(k)=1$, hence $K=k$ and $d_*=Wk+w$. Below $d_*$ the only indices
that could detect are $i=Pk+b$ with $0\le b<w$. Indeed $d_*<p^3$, so every
term has valuation at least $k$ and the two ends require $Pk\le i\le d-wk$.

In this block, including $b=w$, the terms are
$(-1)^j\binom{wk}{j}B_{wk+b+1+wj}$ for $0\le j\le wk$.
Only multiples of $p^2$ in the subscript can contribute modulo $p^{k+1}$.
For $b<w$ such a multiple satisfies $cp^2\le Pk+w<kp^2$.
Reducing modulo $w$ gives $c=b+1$, since both are between $1$ and $w$.
Thus $j=c(p+1)-k$. Its units digit $p-k+c$ exceeds the units digit $p-k$
of $wk$, so Lucas's theorem kills the multiplier. At $b=w$ the same
congruence gives $c=1$. Only $j=p-k$ survives, with a unit
multiplier and subscript $p^2$. This proves [both thresholds](../lean/GrossCrossings/Directional/LensDirect46LowTest.lean).
The remaining [case $(p,A)=(3,6)$](../lean/GrossCrossings/Directional/LensDirect46LowSix.lean)
has $d_*=32$. For $i\ge26$ and $d<32$ the tail requires at most three
powers of $3$, supplied by every term. For $i\le25$ the [valuation criterion](../lean/GrossCrossings/Directional/LensThreshold46.lean)
applies with $L=2$. At $d=32$ the first detecting
coordinate is $18$ for the direct vector and $24$ for the reflected vector.
Their respective residues are $54\bmod 81$ and $162\bmod 243$.
The [integer check](lens-low-check-v52.py) verifies these residues and
compares elimination with differences on 417 rows for $A\le2$ and
407 rows for $3\le A\le6$. Run `python3 paper/lens-low-check-v52.py`
from the repository root.

The [combined Lean statements](../lean/GrossCrossings/Directional/LensDirect46All.lean)
cover the finite presentations. The [comparison with topological complexity](lens-direct-bp-v49.md)
uses additional geometric arguments. Failure to detect gives no existence theorem for axial maps.
