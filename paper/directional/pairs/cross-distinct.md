# A sufficient bound involving only distinct, coprime rows

The [one-sided inequality](strip-balanced-characters.md#5-a-test-using-only-congruences)
is still open. Here is another route to the **prime inputs** needed for
[the lattice limit](strip-balanced.md#3-transfer-to-primes-and-to-lattices).
It tests a nonnegative sum over pairs of composite integers in different
rows. The threshold is a fixed number, independent of all logarithms.
No hypothesis about polynomial prime values is used in the reduction.

## 1. Statement

Use the [dimension-one row choice](cross-quartic.md) with $\kappa=0.24$.
Use [the weighted first moment](cross-weighted-prime.md) with
$$
 X=2P,\qquad \delta=312/875,\qquad Z=X^\delta,\qquad
 Y'=X^{0.624+\delta},\qquad z=\sqrt Z .
$$
Write $h$ for its nonnegative Selberg square. Use only odd $v$.
Partition $3\le v\le Y'$ into consecutive multiplicative intervals $I$
of ratio $1+P^{-0.012}$, clipping the last one. For each interval use
$$
 w_I=P^{-0.016}+\sum_{v\in I}\frac{h(v)}v .
$$
An entry $e=(r,p,v)$ has $p$ prime, $n=pv$, $(n,q(r))=1$ and weight
$$
 t_e=\frac{h(v)\log p}{\mathcal M}A_{r,n},
$$
where $A_{r,n}$ is the original unnormalized input of
[the comparison model](strip-balanced-model.md). Write $e\in I$ for
$v\in I$. For $e'=(s,p',v')$ put $n'=p'v'$. Retain ordered pairs with
$$
 r\ne s,\quad (q(r),q(s))=1,\quad (n,q(s))=(n',q(r))=1,\quad
 (n,n')<P^{0.018}.                                             \tag{1}
$$
In particular $p\nmid n'$ and $p'\nmid n$, since both primes are
greater than $X^{0.376-\delta}/2>P^{0.0194}$ for large $P$.

**Proposition.** If for some fixed $\eta>0$, on an unbounded sequence,
$$
 \boxed{\displaystyle
 \sum_I \frac1{w_I}
 \sum_{\substack{e,e'\in I\\ \text{conditions (1)}}} t_e t_{e'}
                 \le \frac{144}{5}-\eta,}                       \tag{2}
$$
then $d_1\ge 5\eta/24-o(1)$ on this sequence, where
$d_1=\mathcal M^{-1}\sum_{r,p}(\log p)A_{r,p}\mathbf1_{(p,q(r))=1}$.
In particular there are $\gg_\eta\mathcal M/\log P$ prime inputs.
**The upper bound (2) itself has not been proved.** It would give the
prime supply directly. No implication for the value of the original
signed sum is asserted.

## 2. Removing the other pairs

The number of intervals is $O(P^{0.012}\log P)$, so the added weights
total $o(1)$ and $1/w_I\le P^{0.016}$ even for an empty interval.
The total entry mass in any one row is at most
$P^{o(1)}M_r/\mathcal M$, since $h(v)\le P^{o(1)}$ and the sum of the
logarithms of distinct prime divisors of $n$ is at most $\log n$.
Consequently, for each fixed first entry, partners in its own row or
sharing a prime of the row modulus have mass at most
$P^{-0.03+o(1)}$ by [the row count](cross-quartic.md#cost-in-the-unshifted-square).

For every $1\le m\le 2P$, the total mass of entries with $m\mid n$
is at most
$$
    P^{o(1)}(1/m+P^{-0.3746875}).
$$
Indeed each contributing row has $(m,2q(r))=1$, so sum
[the individual divisor bound](high-count.md#1-a-square-root-error-at-each-modulus)
over the rows and use $\sqrt H/M_r\asymp P^{-0.3746875}$.
For fixed $e'$ the unwanted condition $(n,q(s))>1$ uses only
$O(1)$ possible primes $m>P^{0.03}$. Interchange the entries for
the reverse condition. If $(n,n')\ge P^{0.018}$, sum over the
$P^{o(1)}$ possible divisors $m\ge P^{0.018}$ of $n'$.
Dropping the interval constraint in these nonnegative estimates,
all deletions together cost at most $P^{-0.002+o(1)}$ including $1/w_I$.

## 3. Why the threshold is 28.8

Set $x_I=\sum_{e\in I}t_e$. Equations (2)–(5) of
[the weighted calculation](cross-weighted-prime.md) give
$$
 1+\sum_I w_I=\frac{\log Y'}{\log z}+\frac12+o(1)=6+o(1),
 \qquad d_1+\sum_I x_I=12+o(1).
$$
The 1 in the first expression is the harmonic weight of the excluded
cofactor $v=1$. By Section 2, (2) implies
$\sum_I x_I^2/w_I\le 144/5-\eta+o(1)$.
Expand the nonnegative sum
$$
             \sum_I (x_I-(12/5)w_I)^2/w_I .
$$
It is at most $(24/5)d_1-\eta+o(1)$, proving the claim. If the prime
column had zero mass, Cauchy's inequality alone would force at least
$12^2/5-o(1)$ in (2). A genuine saving below this value is essential.

[CrossWeightedPrime.lean](../../../lean/GrossCrossings/Directional/CrossWeightedPrime.lean)
checks the weighted square, the grouped deduction with explicit errors
and the rational constants. The first moment, the divisibility estimates
and the removal of exceptional pairs are paper arguments.
