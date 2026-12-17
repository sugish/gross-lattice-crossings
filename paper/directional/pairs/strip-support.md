# A lower bound for bilinear discrepancies on sparse supports

Let $b$ be the [moving comparison weights](strip-balanced-model.md),
$L=\log P$, $K=P/\mathcal M=P^{0.375375+o(1)}$ and $x=2P$.
Use $P^{0.37}\le U\le\sqrt x/2$. For a nonnegative sequence $a$
supported on $(P,x]$ let
$$
 D_U(a)=\sup_{|\xi_u|,|\kappa_v|\le1}
     \left|\sum_{\substack{U<u\le2U\\ u\ {\rm prime}}}
              \sum_v \xi_u\kappa_v(a_{uv}-b_{uv})\right|.
$$

**Proposition.** Whenever $|\operatorname{supp}(a)|\ll\mathcal M$,
$$
 D_U(a)\gg\frac P L\min\left(1,\sqrt{K/U}\right).
                                                               \tag{1}
$$
For the actual quadratic rows, when $2U\le x^{0.376}$, we have
the stronger bound
$$
 D_U(a)\gg\frac P L\min\left(1,\sqrt{KL/U}\right).
                                                               \tag{2}
$$
The order in (2) is best possible among sparse sequences with at most
$O(\mathcal M/L)$ nonzero entries in the displayed matrix. This is
a worst-case bound for arbitrary coefficients. It gives no obstruction
to cancellation for a particular signed test.

## 1. How much mass can one column carry?

Put $B_v=\sum_u b_{uv}$ with the above restriction on $u$.
Uniformly,
$$
 \sum_v B_v\asymp P/L,\qquad B_v\ll U/L .
$$
Indeed at each odd $u$ the condition modulo four selects one class
of $v$. In every row the window length divided by $u$ grows by
a power. Summing the smooth profile on the progression therefore
gives $\sum_v b_{uv}\asymp P/u$. Sum over primes by the prime
number theorem. For the column bound, $v\asymp P/U$ on the support.
Each row permits an interval of length $O(Y_r/v)$ for the primes $u$,
with $Y_r/v\gg P^{0.119875}$. The
[upper sieve](strip-least-small.md#1-the-sieve-estimate-used-here)
on odd integers, with level $(Y_r/v)^{1/2}$ and a prime cutoff
between $(Y_r/v)^{1/50}$ and twice that, bounds the count by
$O(Y_r/(vL))$. Multiplication by $O(K M_r/Y_r)$ and summation
gives $O(P/(vL))$.

## 2. Choosing signs

Let $d_v$ count the nonzero entries of $a$ in column $v$.
Each $n\le2P$ has at most two distinct prime divisors above
$P^{0.37}$, so $\sum_v d_v\ll\mathcal M$. More generally, assume
$\sum_v d_v\ll\mathcal M/J$, with $J=1$ or $L$.
Discard columns with $d_v>C\max(1,U/(KJ))$ for sufficiently large
fixed $C$. By Section 1 the discarded $b$ mass is $O(P/(CL))$.
Consequently the retained columns carry $\gg P/L$ comparison mass.
If their $a$ mass is below half of that, take all signs positive
and put zero on discarded columns. Otherwise the total absolute
discrepancy on the retained **nonzero entries of $a$** is $\gg P/L$,
since their comparison mass is at most
$O(\mathcal M\max b_n)=o(P/L)$ by $\max b_n\le P^{0.13}$.
Columnwise Cauchy on these entries yields
$$
 \sum_{v\ {\rm retained}}\left(\sum_u|a_{uv}-b_{uv}|^2\right)^{1/2}
 \gg \frac{P/L}{\sqrt{\max(1,U/(KJ))}} .
$$
Choose independent fair signs on the primes $u$. For each column
the expected absolute signed sum is at least its Euclidean norm
divided by $\sqrt3$. This follows by expanding the fourth moment,
which is at most three times the squared second moment, then
interpolating between the first and fourth moments. Sum expectations
and choose the column signs to align the resulting real sums.
This proves (1) and the strengthening when $J=L$.

For the actual rows the support bound follows by counting $j,l$
with $C_r(j)=1$ in the original box, $O(M_r)$ choices per row.
For (2), take smooth densities in the **same open intervals**
bounded below by a positive constant on the compact supports of
the original densities. Their normalizing mass is comparable to
$\mathcal M$. Each nonzero entry for the original sequence now
carries at least a constant times $K$ in the enlarged one.
By [maximal Type I](strip-typei-nonzero.md) for the enlarged
densities, the sum over prime moduli $U<u\le2U$ of the enlarged
mass on multiples is $O(P/L)$, by Section 1 for their comparison
and $2U\le x^{0.376}$. Hence $\sum_v d_v\ll\mathcal M/L$ as required.

## 3. Sharpness for the support constraint

Independently set $a_n=K$ with probability $b_n/K$ and zero
otherwise. The support has size $O(\mathcal M)$ with high probability.
The total mass on the tested entries is $O(P/L)$ with high probability,
so $\sum_v d_v\ll\mathcal M/L$. Indeed each integer occurs at most
twice, and the variance of the total is $O(KP/L)$.
If $U\le KL$ the corresponding upper bound in (2) follows by
absolute values. Otherwise use the
[sign-vector argument](strip-least-switch.md#4-simultaneous-bilinear-control-after-thinning).
For fixed signs each centered term after grouping by integer
has size at most $2K$, and the variance sum is $O(KP/L)$.
Taking threshold $T=C P\sqrt{K/(UL)}$ with $C$ sufficiently large
gives a tail $\le2\exp(-c C P/U)$ since $U\ge KL$.
This beats the $\exp(O(P/U))$ sign choices. This proves sharpness
for each $U$ and makes no assertion about the upper bound for the
original quadratic rows.

In particular the actual support has $K\gg P^{0.375375}L$ since
the row indices are primes and each row has mass $O(R^{3.997})$.
Thus [test (B)](strip-balanced.md#1-the-two-tests) cannot start
at exponent $0.375375$ even with its strict lower cutoff.
The [switch construction](strip-least-switch.md) separately explains
why a test above this threshold must still see products of two primes.
