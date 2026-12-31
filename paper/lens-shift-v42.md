# The first nonzero binomial shift at a composite order

For $N>1$ and $m\ge0$ define
$$
 \delta_N(m)=\min\{\ell\ge1:N\nmid\binom{m+\ell}{m}\}.
$$
The minimum is over all positive shifts, before imposing $\ell\le m$
in the [sequential lens-space test](lens-sylow-sequential-v37.md).
A nonzero coefficient of a free basis vector suffices, even if it is
not invertible. For example $N=4$ and $m=3$ give $\ell=2$ with
$\binom{5}{3}=10\equiv2\pmod4$.
This distinction matters at prime orders. The results here are
arithmetic theorems. They measure the first witness in that test,
not the value of topological complexity.

## Periods of the tail events

Write $p^a\parallel N$ for an exact prime-power factor. Then
$$
 \delta_N(m)=\min_{p^a\parallel N}
 p^{\max(0,\nu_p(m+1)+1-a)} .
$$
Indeed, if $v=\nu_p(m+1)$ then for $1\le\ell\le p^v$ the valuation
of the binomial is $v-\nu_p(\ell)$. In the product of its numerator
factors the first contributes $v$, and $m+1+i$ has the valuation
of $i$ for $1\le i<\ell$. The first shift at which the valuation drops
below $a$ is therefore the indicated power. Take the minimum over
the factors. See [the local proof](../lean/GrossCrossings/Directional/LensSylow39.lean)
and [the full order](../lean/GrossCrossings/Directional/LensSylowShift39.lean).
The shift divides $m+1$. For $m>0$ it exceeds $m$ precisely if $N$
is prime and $m+1$ is a positive power of $N$.

For $k\ge2$ put
$$
 D_N(k)=\prod_{p^a\parallel N}p^{a-1+\lceil\log_p k\rceil}.
$$
The ceiling is the least integer $j$ with $p^j\ge k$. It is positive,
so truncation at exponent zero causes no extra cases. By the minimum
formula and coprimality,
$$
 \delta_N(m)\ge k\quad\Longleftrightarrow\quad D_N(k)\mid m+1.
$$
Thus the event is one residue class, with the **exact finite count**
$$
 \#\{0\le m<M:\delta_N(m)\ge k\}
 =\left\lfloor\frac{M}{D_N(k)}\right\rfloor .
$$
At $k=1$ the count is $M$ without any divisibility condition. See
[the threshold](../lean/GrossCrossings/Directional/LensSylowTail42.lean),
[its period](../lean/GrossCrossings/Directional/LensSylowPeriod42.lean)
and [the count](../lean/GrossCrossings/Directional/LensSylowCount42.lean).

## A dichotomy for the mean

If $N$ has at least two distinct prime divisors then $D_N(k)\ge k^2$.
Consequently
$$
 \sum_{m=0}^{M-1}\delta_N(m)\le 2M
$$
for every $M$. A proof using only integers bounds the tail count $a_k$
by $a_k k^2\le M$. Thus
$a_k+\lfloor M/k\rfloor\le\lfloor M/(k-1)\rfloor$ for $k\ge2$.
Sum over $k$ and add the $M$ contributions at $k=1$.
See [the sum lemma](../lean/GrossCrossings/Directional/LensTailMean42.lean)
and [the application](../lean/GrossCrossings/Directional/LensShiftMean42.lean).

In contrast, at $N=p^a$ and $t\ge a\ge1$ the sum is
$$
 \sum_{m=0}^{p^t-1}\delta_{p^a}(m)
 =p^t+(p-1)p^{t-a}(t-a+1).
$$
Expand a shift as one plus $(p-1)p^{j-a}$ for every $j\ge a$
with $p^j\mid m+1$. Each $j=a,\ldots,t$ contributes the same
amount after summation. The mean along these lengths grows linearly
in $t$. This proves that the means are uniformly bounded **if and
only if** the order has at least two distinct prime divisors.
See [the prime-power sum](../lean/GrossCrossings/Directional/LensShiftPrime42.lean)
and [the classification](../lean/GrossCrossings/Directional/LensShiftClass42.lean).

For example $\delta_4(m)$ has mean $1+9/4=3.25$ over $0\le m<1024$.
At $N=6$ the mean is at most two for every prefix, although there
are arbitrarily large individual shifts. For a shift of at least $k$
take $m=D_6(k)-1$.

## Independent arithmetic checks

Run `node paper/check-lens-tails-v42.mjs`. The script generates the
binomial residues directly by Pascal addition. For $2\le N\le256$
and $0\le m<512$ it computes 130,560 shifts and checks 130,305 tail counts,
94,720 prefix bounds and 126 prime-power sums. The
[larger shift regression](check-lens-sylow-v39.mjs) uses exact integer
coefficients. See the [proof guide](lens-geometry-v42.md) for the
remaining topological inputs.
