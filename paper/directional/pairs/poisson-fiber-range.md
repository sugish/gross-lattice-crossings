# Prescribing the excess by replacing terminal primes

Use the [unit-window moment formula](poisson-fiber-law.md). Put
$w=2^{r-1}$, $M=2^{m-1}$, $C_r=6r/(\pi^2(r-3))$ and $D=d_*$.
Along integer pairs with $w/(m\log m)\to D$, the excess is
$$
 \mathbb E(Y)_r-1=C_r T+O(e^{-cm}),\qquad
 T=P/M,\qquad P=\prod_i(1+(w-1)\alpha_i).
$$
Take $q_1,\ldots,q_m$ to be the first primes, or the first odd
primes. Use orders $q_i$, replacing the order 2 by 4 when present.
In both lists $\alpha_i=1/(q_i+1)$. Write
$$
 U=U(m,r)=\frac{C_r}{M}\prod_{i=1}^m\frac{q_i+w}{q_i+1}.
$$
This maximizes the main term in the respective classes of pairwise
coprime orders and odd pairwise coprime orders. Indeed an odd prime
divisor $q$ forces the vertical coordinate to vanish modulo $q$ in
the defining event for $\alpha_i$, giving at most $1/(q+1)$.
For order $2^j$, $j\ge2$, the probability is $4/(3\cdot2^j)\le1/3$.
Distinct orders use disjoint primes.

## A fixed positive target

For every $y>0$ and each sufficiently large $r$, take the last
$m$ with $U(m,r)\ge y$. Replacing at most two terminal primes
gives $\mathbb E(Y)_r\to1+y$ as $r\to\infty$.

Indeed the successive factors $(q_i+w)/(2(q_i+1))$ decrease to
$1/2$. At fixed limiting ratio $w/(m\log m)\to d>0$ the
[prime sum](poisson-second-order.md#3-summing-the-subsets) gives
$m^{-1}\log U\to f(d)-\log2$ for either list. Bracket the last
crossing by rounding the real solutions of $m\log m=w/(D\pm\epsilon)$.
Thus the crossing exists and its ratio tends to $D$. Set
$$
 \lambda=\log(1+D),\qquad \theta=\log 2-\lambda.
$$
By the prime number theorem $q_{m+1}\sim q_m\sim m\log m$, so
$0\le h=\log(U/y)\le\theta+o(1)$ by the next factor.
Replacing one terminal prime by a prime asymptotic to $bq_m$
reduces $\log U$ by
$$
 g(b)+o(1),\qquad g(b)=\lambda-\log(1+D/b),
$$
uniformly for $b$ in a fixed compact subinterval of $[1,\infty)$.
One such change can remove at most $\lambda+o(1)$ even without an
upper bound on the new prime. But $2\lambda>\theta$ since
$(1+D)^3>2$ by $D>0.29$. Choose $b=D/(\exp(\lambda-h/2)-1)$,
which stays bounded and is at least one. Use the first two primes
strictly above $bq_m$ in place of $q_{m-1},q_m$. The prime number
theorem ensures a total reduction $h+o(1)$. This proves sufficiency
of two changes without assuming any distribution of the overshoot.

## Keeping both integers fixed

Along any critical sequence of pairs $(m,r)$ one has $\log U=o(m)$.
Given $0<y_m\le U$ with $h_m=\log(U/y_m)=o(m)$, one can replace
$o(m)$ terminal primes so that
$$
             \mathbb E(Y)_r-1=(1+o(1))y_m .
$$
Starting at $q_m$ and working backwards, try successive fresh
primes above $2q_m$. Each of the first
$\lceil 2h_m/g(2)\rceil+1=o(m)$ proposed changes has log loss
$g(2)+o(1)$ uniformly, since both blocks have length $o(m)$.
Accept a change only while its **exact** loss fits the remaining
budget. At the first overshoot the remainder is in $[0,g(2)+o(1)]$.
Invert $g$ at that remainder and take the next unused prime above
$bq_m$ for this last change. Skipping $o(m)$ used primes still
allows relative error $o(1)$ by the prime number theorem. Only
this last error enters the final budget. Since $\log y_m=o(m)$,
the exponential error in the moment formula is negligible as well.

Consequently the attainable finite limits of the excess along
these pairs are exactly $[0,\liminf U]$, restricted to finite values.
For $y>0$ in this interval take $y_m=\min(y,U)$, and for zero
take $y_m=e^{-\sqrt m}\min(1,U)$. Necessity follows from maximality.
The [Gross transfer](poisson-fiber-law.md) applies with its stated
hypotheses checked for the **modified** level $k=\prod_i q_i$.
For example one may choose a prime $p>k^m$ after the changes,
with $k$ odd and $kp\equiv3\bmod4$ required for content four.
