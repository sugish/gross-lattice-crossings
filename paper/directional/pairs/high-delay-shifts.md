# Simultaneous cancellation with one translation per row

Use the [additive expansion](high-delay-additive.md), including
$Q=P^{1/2}$, $K=P^{1/8+o(1)}$ rows, $T=P^{0.250125}$,
$H=P^{0.249875}$ and $J_0=P^{0.24975}$. Each row has
$M_r\asymp HJ_0$, and $\mathcal M=\sum_r M_r$.
Translate the residue condition by **one** parameter $t_r\bmod q(r)$
per row. Thus set
$$
 a_n(\mathbf t)=\frac P{\mathcal M}\mathbf1_{n\equiv3\bmod4}
  \sum_r\sum_j V_{r,j}((n-Z_r)/Y_r)
                     \mathbf1_{n+4j^2\equiv t_r\bmod q}.
$$
The weights, row centres, rounding tests and moduli stay fixed.
At $\mathbf t=0$ this is the original sequence. In the additive
expansion each frequency $b$ acquires the factor $e(-bt_r/q)$.
In particular the factors within one row are completely dependent.

**Proposition.** Suppose that $t_r$ are independent uniform residues.
For $P^{0.3754}\le U\le\sqrt{2P}$, $V=P/U$, with probability
tending to one, simultaneously for all $|\alpha_u|,|\beta_v|\le1$,
$$
 \frac1P\left|\sum_{U\le u<2U}\sum_v\alpha_u\beta_v
                  (a_{uv}(\mathbf t)-b_{uv})\right|
 \ll P^{o(1)}
    \left(\sqrt{\frac{Q}{K X J_0}+\frac Q{K J_0^2}}+P^{-0.009}\right),
 \qquad X=U/T,\quad Y=V/T.                                  \tag{1}
$$
The bound is $P^{-0.0000125+o(1)}$ throughout the range. One may
take $O(\log P)$ prescribed dyadic blocks simultaneously. The result
also holds with the square root in (1) multiplied by $P^{\delta/2}$
and the last error replaced by $P^{-0.0009}$
if each $t_r$ is the difference of two independent uniform integers
in $[1,\lfloor q P^{-\delta}\rfloor]$, independently across rows,
for any fixed $0<\delta<0.000025$. Thus even shifts restricted to a
shrinking fraction of the circle give a power saving.

The proposition treats all nonzero additive frequencies together.
It does not imply cancellation for the original, unshifted sequence.
At the lower endpoint its exponent for uniform translations matches
the [support obstruction](strip-support.md#4-what-survives-in-the-large-conductors)
for the original sequence up to $P^{o(1)}$.

## 1. The two Gram matrices

Write $\delta=0$ for uniform residues. In either case each atom of
the translation law has probability $\ll P^\delta/q$. For fixed $r$
let $A$ denote the matrix with rows $U\le u<2U$ and columns
$V/2\le v\le2V$ given by the summand of $a_{uv}(\mathbf t)$ before
multiplication by $P/\mathcal M$. These ranges cover the support.
It is nonnegative. Each row has at most $O(Y)$ candidate columns,
each column at most $O(X)$ candidate rows, by the window length
$Y_r\asymp P/T$. For fixed $u,u',v$,
$$
 \mathbb E(A_{uv} A_{u'v})
 \ll \frac{P^{\delta+o(1)}}q
       (1+J_0\mathbf1_{q\mid(u-u')v}).                       \tag{2}
$$
Indeed, before averaging, a contributing pair must satisfy
$4(j'^2-j^2)\equiv (u-u')v\bmod q$. There are $O(J_0)$ possible
$j$ by the rounding condition. As $H^2=o(q)$, a zero residue forces
$j'=j$, and a nonzero residue fixes the nonzero integer difference
of the squares uniquely if it occurs. Its factorizations give only
$P^{o(1)}$ choices. Each such pair requires one particular translation.
There is no restriction to units.

For fixed $u$, sum (2) over $v$ and $|u-u'|\ll X$. The zero
differences cost $O(Y)$ pairs before inserting $J_0$. For positive
differences $h\ll X$ and their negatives use
$$
 \sum_{1\le h\ll X} (1+Y(h,q)/q)
     \ll P^{o(1)}(X+XY/q)
$$
by summing divisors. Here $X\ll Y$ and $XY=H^2$. Interchanging the
two sides gives the same upper bound with $X+Y$ in place of $Y$.
The absolute row sums of both expected Gram matrices are therefore
$$
 \ll \frac{P^{\delta+o(1)}}Q\,Y(J_0+X).                        \tag{3}
$$

## 2. Truncating degrees and summing the rows

Let $d_u=\sum_v A_{uv}$ and $e_v=\sum_u A_{uv}$. We also have
$$
 \sum_u\mathbb E d_u^2\ll P^{\delta+o(1)} UY(J_0+Y)/Q,\qquad
 \sum_v\mathbb E e_v^2\ll P^{\delta+o(1)} VX(J_0+X)/Q .
$$
For the first estimate apply (2) with $u,v$ interchanged. For
fixed $u$ and $v$ there are $O(1+Y(u,q)/q)$ choices of $v'$ in
the window with $q\mid u(v-v')$. Use $\sum_{u\sim U}(u,q)
\ll UP^{o(1)}$ and $Y=o(q)$. The proof for $e_v$ is identical.

Form $A'$ by zeroing rows where $d_u>P^{0.02}(1+Y/J_0)$ and
columns where $e_v>P^{0.02}(1+X/J_0)$. The expected sum of the
deleted entries is at most $M_r P^{-0.02+\delta+o(1)}$ by the
last estimates, since $UY=VX=QH$. After summing over $r$ and
centering, the entrywise absolute loss is
$O(\mathcal M P^{-0.009})$ outside an event of probability
$O(P^{-0.01})$ by Markov. The operator norm satisfies
$$
 \|A'\|\le P^{0.02}\sqrt{(1+Y/J_0)(1+X/J_0)}\ll P^{0.083}
$$
by the maximum row and column sums, since $Y\le P^{0.374475}$
and $X\ll H$. Also (3) still bounds the expected Gram norms of
$A'$ by entrywise domination. Centering can only decrease the
expected Gram matrices in the positive semidefinite order.

The matrices $A'_r-\mathbb E A'_r$ are independent, centered,
bounded in norm by $O(P^{0.083})$, with both matrix variance norms
bounded by $K$ times (3). Hence
[Tropp, Theorem 1.6](https://arxiv.org/pdf/1004.4389#page=5)
gives, except with probability $O(P^{-10})$,
$$
 \left\|\sum_r(A'_r-\mathbb E A'_r)\right\|
 \ll P^{o(1)}\left(
    \sqrt{K P^\delta Y(J_0+X)/Q}+P^{0.083}\right).
$$
The dimensions cost only logarithmic factors. The two coefficient
norms have product $O(\sqrt P)$, so multiply this estimate by
$\sqrt P/\mathcal M\asymp Q/(KHJ_0)$. The second term now costs
$P^{-0.041625+o(1)}$, and the first gives the asserted square root
using $XY=H^2$. This proves the estimate with $\mathbb E a$ in
place of $b$. The failure probabilities allow the indicated union
over blocks.

## 3. Centering and the unshifted problem

For uniform residues the expectation is precisely the zero mode.
Its discrepancy from $b$ costs $O(P^{-0.1})$ in (1), by the
[period estimate](strip-balanced-characters.md#1-a-projection-identity)
without removing any $j$ (relative errors $O(R/J_0+H/Q)$), and
the divisor bound on the number of factorizations. For the shorter
translations each nonzero mode has expectation multiplier
$O(\min(1,P^{2\delta}/|b|^2))$, by the geometric series. Up to
$P^{0.001}$ apply the small-$W$ estimate of
[the additive cutoff](high-delay-additive.md#2-counting-frequencies),
which costs $P^{-0.061+o(1)}$ in (1).
Above it the absolute sum of the multipliers in each row is
$O(P^{2\delta-0.001})$. Each mode costs at most $O(M_r P^{o(1)})$
before normalization by counting $O(QH)$ integer arguments,
$O(J_0)$ choices of $j$ and using the factor $1/q$. This proves (1).

At $t_r=0$ the difference of squares argument still bounds the
number of compatible input pairs at each *nonzero* difference by
$P^{o(1)}$. The total squared mass $\sum_{u,v} A_{uv}^2$ in a row
is also $O(M_rP^{o(1)})$ for every translation. Indeed at most one
$j$ occurs per integer, and each of $O(J_0)$ inputs admits $O(H)$
integers in its progression and window. What is missing in (2)
at a specified translation is the factor $1/q$ for the surviving
pairs. Nor does independence apply to a prescribed tuple of zeros.
Even an unshifted bound on both sums of Gram matrices of the
individual centered rows would still need control of cross terms
between rows. Thus (1) is a comparison theorem, not a bound for
$F_{\rm high}$ at the origin.
