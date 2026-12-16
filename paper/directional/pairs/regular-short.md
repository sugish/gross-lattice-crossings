# Short prime intervals on the regular blocks

Use the notation of [the regular-block theorem](regular-blocks.md).
For primes $P<p\le 2P$ let $Z_p=B(p)/p$ and
$\Delta(p)=Cp^{3/4}-U(p)$, where $B(p)$ is the largest first
primitive excess and $U(p)$ restricts to ordered pairs with unequal
minima. Fix $c>0$ and put $L=\log P$, $R=P^{1/8}$.

**Corollary.** For every fixed $\theta>101/160$,

$$
 \frac{\#\{p\in\mathcal S:\Delta(p)\le P^\theta\}}{|\mathcal S|}
 \longrightarrow 1
 \tag{1}
$$

in each of these settings.

* Take $\mathcal S=\mathcal A'=\{p:Z_p<1/6+1/(6n)\}$ for any
  integer $n=n(P)\sim L/(6c)$ fixed within the block. Here $P$
  tends to infinity through all positive real values.
* Take $\mathcal S=\mathcal A=\{p:(Z_p-1/6)\log p<c\}$ along
  $P=2^k$ passing the [regularity test](regular-blocks.md#1-keeping-the-two-branches-fixed).
  At most $O_c(K/\log K)$ indices $k\le K$ are omitted.

Both sets are taken within the indicated prime interval and have
size $P^{1-o(1)}$ in their respective ranges. The stated exponent
uses the published theorem of Jia. We give separate implications of
three preprint statements below.

## 1. The input and its consequences

Suppose that for every sufficiently small fixed $\epsilon>0$, all
but $o(X)$ integers $m\in[X,2X]$ have some prime $q$ with

$$
 |q-m|\le m^{\beta+\epsilon}.
 \tag{2}
$$

Then (1) holds for every fixed $\theta>5/8+\beta/8$.
Only one side of $m$ is needed. Here are the inputs separately.

| Short-interval statement | Side | $\beta$ | Strict lower threshold for $\theta$ |
|---|---|---|---|
| [Jia, Theorem, p. 21](https://matwbn.icm.edu.pl/ksiazki/aa/aa76/aa7613.pdf#page=1), [Acta Arithmetica 76 (1996)](https://doi.org/10.4064/aa-76-1-21-84) | right | $1/20$ | $101/160$ |
| [R. Li, arXiv:2407.05651v6, Theorem 1.1](https://arxiv.org/pdf/2407.05651v6#page=2) | right | $2/43$ | $217/344$ |
| [R. Li, Part II, Theorem 1.1](https://runbolicarey.com/assets/downloads/Primes_in_almost_all_short_intervals_II.pdf#page=2), [working paper](https://www.cambridge.org/engage/coe/article-details/68f12b20bc2ac3a0e0635f11) | left | $1/22$ | $111/176$ |
| [R. Li, Part III, Theorem 1.1](https://runbolicarey.com/assets/downloads/Primes_in_almost_all_short_intervals_III.pdf#page=2), [working paper](https://www.cambridge.org/engage/coe/article-details/6ab6dc334770e67d9232ce45) | left | $1/24$ | $121/192$ |

The last three rows are **conditional on the cited preprint
statements**. We checked their stated hypotheses and exponents
and have not verified the sieve proofs. Each row uses just its own
short-interval input. Each source states a positive lower bound of
order $m^{\beta+\epsilon}/\log m$ outside $O(X(\log X)^{-B})$
exceptions for sufficiently large fixed $B$. This implies (2).
In the second row $1/21.5=2/43$ and $5/8+1/172=217/344$.
Part III discusses $1/25$ under a further conjecture. We use only
the $1/24$ statement in its Theorem 1.1.

## 2. Proof of the transfer

Fix $\epsilon>0$ small enough for (2) with
$0<\alpha=\beta+\epsilon<8\theta-5$. For
$x_p=\lambda p^{1/8}$ use the integer cells

$$
 J_m=\big((m/\lambda)^8,((m+1)/\lambda)^8\big]\cap(P,2P].
$$

The relevant $m$ lie in a fixed positive multiple range of $R$.
Finitely many dyadic applications of (2) leave $o(R)$ bad indices.
Each cell has length $O(P/R)$, so the bad cells together have
length $o(P)$. By [Section 2 of the regular-block proof](regular-blocks.md#2-an-integer-grid-and-arbitrary-unions-of-cells),
the relative probability of any union of these cells in $\mathcal S$
differs from its relative length by $o(1)$ uniformly. Thus only
$o(|\mathcal S|)$ sampled primes lie in bad cells.

In a good cell, the prime $q$ in (2) satisfies
$|q-x_p|\le 1+m^\alpha\ll R^\alpha$. Consequently the weighted
distance $D(x_p)$ to the neighboring primes is $O(R^\alpha)$,
since the two weights are $1$ and $7/19$. By
[the profile approximation, equation (4)](regular-blocks.md#3-comparing-all-thresholds),
outside a further $o(|\mathcal S|)$ exceptions we have

$$
 \frac{\Delta(p)}{p^{5/8}L}\le (1+o(1))\frac{2M\lambda D(x_p)}L+o(1).
$$

It follows that $\Delta(p)\ll P^{5/8}(R^\alpha+L)=o(P^\theta)$,
as required. The uniform comparison on unions of cells is why the
$o(X)$ input suffices even on these sparse samples. The separate
[power-saving argument](large-window.md) gives a different range
of blocks for the moving cutoff.
