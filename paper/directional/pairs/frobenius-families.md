# Which prime factors matter?

For $n\ge2$ put $r=n-2$ and let $P_r(q)$ be the supremum over $u\ge1$
of $u^r M_q(u)$, where $M_q(u)$ sums $1/p$ over distinct primes
$p\mid q$ in $[e^u,e^{2u})$.
[Theorem A](frobenius-tail.md#theorem-a) gives
$C_n(q)\asymp_n 1+P_r(q)$. Thus a bound on each single band can suffice
even when the total number of distinct prime factors grows.

| Moduli | Prime bands | Consequence |
|---|---|---|
| $q=p^a$, $a\ge1$ | $P_r(q)=0$ for $p=2$, and $(\log p)^r/p$ for odd $p$ | $C_n(q)\ll_n 1$ |
| At most $b$ distinct primes in each band | $P_r(q)\le b\,r!$ | $C_n(q)\ll_n 1+b$ |
| $Q_1=2,Q_2=10,Q_3=1010,\ldots$ below | $k$ distinct primes in $Q_k$, at most one per band | $C_n(Q_k)\ll_n 1$ and $\mathbf E_{Q_k}Z^n\ll_n\log Q_k$ |
| All primes in $[e^u,e^{Bu})$ multiplied together, for large fixed $B$ and $u\to\infty$ | Some band at scale $u$ has reciprocal sum bounded below | $C_n(q)\gg_n u^r$, divergent for $n\ge3$ |
| Selected blocks from [§5](frobenius-tail.md#why-the-supremum-in-a-matters), $n\ge3$ | $P_r(q_j)$ stays bounded while $P_{r+1}(q_j)$ grows | $C_n(q_j)$ stays bounded while $C_{n+1}(q_j)\to\infty$ |

The per-band estimate follows from $u^r/p\le u^r e^{-u}\le r!$.
For the fourth row, (12) of the [tail proof](frobenius-tail.md)
gives a positive lower bound on the reciprocal sum in the full interval.
Cover it by at most $\lceil\log_2 B\rceil$ bands starting at logarithmic
thresholds $u,2u,4u,\ldots$.

## A single sequence for every dimension

Set $Q_0=1$. Multiply $Q_k$ by the least prime greater than $Q_k^2$
to obtain $Q_{k+1}$. Every previous prime factor is at most $Q_k$.
Hence $Q_k$ is squarefree with exactly $k$ prime factors, and any two
of them with $p<\ell$ satisfy $p^2\le\ell$. If $x\le p$ with $x\ge0$,
then $\ell\ge x^2$, outside the half-open band.
[The Lean construction](../../../lean/GrossCrossings/Directional/FrobeniusSparseFamily.lean)
proves these facts and both estimates in the third row for $k\ge1$
by applying the [sparse bounds](../../../lean/GrossCrossings/Directional/FrobeniusSparse.lean).

## What the blocks rule out

In the last row the selected primes from block $i$ have
$u_i\le\log p<Bu_i$ and reciprocal sum between $u_i^{-r}$ and
$2u_i^{-r}$, where $u_i=B^i$ and $B>2$. Each band meets at most two
blocks. Yet for $G=\gcd(t,q_j)$ with $t$ uniform modulo $q_j$,

$$
 \mathbf E(\log G)^r \ge \sum_{p\mid q_j}(\log p)^r/p \ge j-i_0+1.
$$

Thus bounded $C_n$ implies neither a bounded ordinary logarithmic
moment of $G$ of order $r$ nor bounded $C_{n+1}$. This construction
uses $r\ge1$. The last two rows use the paper proof.

## A finite check with the ordinary gap

For each ordered primitive triple $(a,b,q)$ with $1\le a,b\le q$,
take the shortest distances from $0$ in the residue graph modulo $q$.
The two directed steps add $a$ or $b$ and cost that same integer.
If $w_j$ is the distance to residue $j$, then $w_j-q$ is the last
ordinary gap in that residue, since adding $q$ fills every later value.
Use $g=\max_j w_j-q$ and $f=g+a+b+q$ as in the
[Lean identity](../../../lean/GrossCrossings/Directional/FrobeniusOrdinary.lean).
Apply the [finite threshold formula](frobenius-endpoints.md) to
$S=f^2/(abq)$, counting all ties.

| $q$ | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---|---|---|---|---|---|---|---|
| Sample size | 3 | 8 | 12 | 24 | 24 | 48 | 48 | 72 |
| Triples with $g=-1$ | 3 | 5 | 7 | 9 | 11 | 13 | 15 | 17 |
| $C_2(q)$ | $4$ | $4$ | $4$ | $11/3$ | $4$ | $7/2$ | $7/2$ | $32/9$ |

In particular $2$ and $8$ have the same radical and different constants.
At $q=4$, $P_0(4)=0$ while the gcd supremum is $1/4$ from $t=0$.
This illustrates the role of the additive one in Theorem A.
