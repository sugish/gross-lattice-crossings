# Six complete shell counts at index 163

Keep the prime plane index $r=163$ fixed. Changing only $D$ in each
row gives a **prime** reduced discriminant $p$ and a **composite**
reduced discriminant $N$. We check the
[two parity-restricted constructions](unequal-parity-almost.md#6-exact-examples)
and the [other square-root box](unequal-secondary-sieve.md#3-a-large-box-respecting-the-rounding-condition).
The last row uses $j=105991$ and $l=26056,26051$, respectively.

| Discriminant mod 4 | $m$ | $D$ for prime | $D$ for composite | Factorization of composite |
|---|---:|---:|---:|---|
| 1 | 129750 | 25 | 97 | $11\cdot647\cdot4409\cdot11261\cdot4964797$ |
| 1 | 543982 | 104385 | 104281 | $6197\cdot16921\cdot16732724809$ |
| 3 | 423964 | 104224 | 104204 | $18211\cdot324161\cdot297246869$ |

The [standalone checker](check_sieve_shells.py) uses integer arithmetic
and the Python 3.8+ standard library. For each prime row the Lucas
base is respectively $5,6,2$. The code factors $p-1$ by verifying
a supplied product of trial-certified primes, checks $a^{p-1}=1\bmod p$
and $\gcd(a^{(p-1)/f}-1,p)=1$ for every prime $f\mid p-1$.
Thus $a$ has order $p-1$ modulo every prime divisor of $p$.
Each such divisor must be at least $p$. The composite factorizations
are also checked by multiplication and trial division.

For either input $N$ (including $N=p$) the code constructs the
[even completion matrices](unequal-secondary-sieve.md#2-actual-orders)
of determinant $2N$, solving for the label by exhaustive search.
It checks positivity and takes the adjugates $G$ for the two Gram
matrices. With $e=d-D$, the cutoff is $K=2r^2 e$, independent of
the expected first excess. For every vector of norm at most $K$,
Cauchy–Schwarz gives

$$
 v_i^2\le K(G^{-1})_{ii}=K\frac{\det G_{\widehat i,\widehat i}}{\det G}.
$$

Loop over the full integer box given by these bounds, retaining all
triples of gcd one with $v^tGv\le K$. Count both signs. The first
norm $h$ with a larger left count is found directly from these two
tables. The first left norm $L$ with last coordinate nonzero is
also read off directly, since any shortest such vector is primitive.
This does not assume the formula $h=\min(L,r^2e)$.

From this directory run

~~~sh
python -B -O check_sieve_shells.py
~~~

Expected output follows, with $k=r^2$.

~~~text
prime N=1754347137470937733 L=81268090208868 ke=81268090794331 h=81268090208868
composite N=1754347082413327501 L=81268087658412 ke=81268088881363 h=81268087658412
prime N=1754584023420013309 L=81278368684468 ke=81265318053491 h=81265318053491
composite N=1754584102947672533 L=81278372368460 ke=81265320816667 h=81265320816667
prime N=1754736228865221419 L=81285038499219 ke=81270969625188 h=81270969625188
composite N=1754736244160064799 L=81285039207719 ke=81270970156568 h=81270970156568
All six: counts at h = (2, 0), totals through h = (328, 58588)
~~~

Only the prime cases invoke [maximality at prime discriminant](../limits/README.md#1-matrices-short-norms-and-a-common-plane).
These finite tests concern the displayed pairs. They give neither
a maximum over all pairs nor infinitely many prime inputs.
