# Finite thresholds in Theorem A

Use the notation of [Theorem A](frobenius-tail.md#theorem-a). Put $S=Z^n$,
$r=n-2$, $N=|\mathcal F_q|$, and sort the observations with repetitions as
$S_1\ge\cdots\ge S_N$. With zero for an empty maximum, the three
suprema, before adding one to the last two, are

$$
\begin{aligned}
 C_n(q)&=\max_{1\le i\le N}i S_i/N,\\
 \mathrm{gcdWeak}(r,q)&=\max_{d\mid q,\ d\ge3}
   (\log d)^r\,q^{-1}\sum_{k\mid q,\ k\ge d}\varphi(q/k),\\
 P(r,q)&=\max_{p\mid q,\ p\ge3\ \mathrm{prime}}
   (\log p)^r\sum_{\ell\mid q,\ \ell\ \mathrm{prime},\ p\le\ell<p^2}1/\ell .
\end{aligned}
$$

**Endpoints.** At an atom $s$ the left limit of $v\Pr(S>v)$ is
$s\Pr(S\ge s)$, using the last rank of a tie. Between atoms the tail
is constant. For $n=q=2$ the sample is $9/2,4,4$. The supremum is $4$,
while the value at $v=4$ is $4/3$.

For the inclusive gcd tail, raise $e^u$ to the least surviving divisor.
The count at $k$ is $\varphi(q/k)$, including $t=0$ at $k=q$.
For a nonempty band $[x,x^2)$, raise $x$ to the least prime divisor
$p$ in that band. Every previously included prime remains in $[p,p^2)$.
Both weights are nondecreasing, even for $r=0$. Thus these two maxima
use actual thresholds. In particular the entrance of $\ell$ at
$x>\sqrt\ell$ needs no extra limiting candidate.

**Reproduction.** Run
`python -B -O paper/directional/pairs/check_frobenius_endpoints.py`
from the repository root. The [script](check_frobenius_endpoints.py)
reuses the [recurrence](check_frobenius_tail.py) and checks descending
ranks against ascending left limits on 154,005 tuples
($q=2$ through $36,24,12$ for $n=2,3,4$ respectively).
For $2\le q\le36$ it extracts 86 divisor and 35 prime candidates.
`--table` prints exact rational weights keyed by the integer inside
the logarithm. It does not rank logarithmic products.
For $j=\lceil x^2\rceil$, membership is exactly $\ell<j\le\ell^2$.
At $q=33$, the four successive sets for $j=9,10,11,12$ are
$\{3\},\varnothing,\varnothing,\{11\}$.
