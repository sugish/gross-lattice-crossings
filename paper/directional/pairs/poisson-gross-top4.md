# Four early Gross completions and a rank split at two

Among the four earliest completions of a plane, a signed relation
is asymptotically $JM/4$ times as likely as among four completions
drawn uniformly without replacement. When $k\equiv2\bmod4$, a quarter
of the torus relations detected in this way have four linearly
independent sign rows.

## 1. Population and statement

Use the [Gross plane sample](poisson-planes.md#1-sample-and-result).
Take $p>3$ prime, $p\nmid k$, $m=\omega(k)\to\infty$ and
$M=2^{m-1}$. Fix one available content, either $g=1$ or $g=4$
(the latter requires $k$ odd and $kp\equiv3\bmod4$). Choose uniformly
one unoriented isometry class of saturated Gross planes of determinant
$4kp$ and second squared minimum $e<p/k$ in that row.

Assume the support-independent estimate of
[the level argument, §5](poisson-level.md#5-transferring-comparisons-over-the-whole-surface)
with $\mathcal E\ll p^{-\delta} k^A$ and take
$k\le p^\eta$ with $0<\eta<1/3$ and $\eta A<\delta$.
In particular, [using Venkatesh's Theorem 7.1 as stated](poisson-level.md#1-result-and-external-input)
covers $k=p^{o(1)}$ and some fixed positive power range. This use of
the cited theorem, whose proof is omitted in the source, requires no GRH.

For a completion $X$ let $h_X$ be its first strict excess in primitive
representations over any other completion of the plane. Order the $M$
completions by the distinct values
$$
 Z_X=\frac{\pi M}{2\sqrt{kp}}(h_X-p/k).
$$
For the first four write $\Sigma^a$ for their sign rows, one sign per
prime of $k$ with first sign positive. Choose a uniform reference
completion to name individual labels. The following events do not
depend on that choice.

* $E_{\mathbb Z}$ requires some $\beta_a\in\{\pm1\}$ such that
  $\sum_{a=1}^4\beta_a\Sigma^a_i=0$ for each column $i$.
* $E_T$ requires the same equations modulo the respective local orders
  $N_i$. Equivalently the four marks have a signed sum zero on the
  plane torus. The [primary decomposition](poisson-planes.md#3-the-full-orbit-and-the-second-limit)
  gives $N_i=\ell^{v_\ell(k)}$ at odd $\ell\mid k$, and
  $N_i=2^{1+v_2(k)}$ at $2\mid k$. A common two-torsion shift cancels.

Put $q_m=(3/4)^{m-1}$, $J=1-16/(3\pi^2)$, $C_{\mathbb Z}=3$ and
$C_T=3+\mathbf1_{\{k\equiv2\bmod4\}}$.

**Proposition.** In either case $a\in\{\mathbb Z,T\}$,
$$
 \Pr(E_a)\sim \frac{C_aJ}{4}q_m,\qquad
 \Pr(Z_{(4)}\le x\mid E_a)\longrightarrow
 G(x)=1-e^{-x}(1+x+x^2/2)\quad(x\ge0).
$$
The comparison probability for four uniformly sampled distinct
completions is asymptotic to $C_a(3/8)^{m-1}$.

If $k\equiv2\bmod4$, then
$$
 \Pr(E_T\setminus E_{\mathbb Z})\sim Jq_m/4,\qquad
 \Pr(\operatorname{rank}_{\mathbb Q}(\Sigma^1,\ldots,\Sigma^4)=4
        \mid E_T)\longrightarrow1/4 .
$$
The remaining conditional mass tends to $3/4$ at rank three.
The conditional fourth arrival has limiting distribution $G$ in
both ranks. For all other $k$, $E_T=E_{\mathbb Z}$ exactly.

## 2. Relative error and proof

The [whole-surface comparison (3)](poisson-level.md#5-transferring-comparisons-over-the-whole-surface)
costs $o(M^{-1})$ for the ordering and one threshold. Indeed $M$ and
the conditioning index are $k^{o(1)}$, and the choices of height and
smoothing there save a fixed power of $k$. This includes discarding
the planes failing the cutoff. Since $M^{-1}=o(q_m)$, the error is
negligible **before** division by the rare event probability.
Apply the [four-arrival theorem (2)–(3)](poisson-top4.md#1-result)
in its full Haar version to get
$$
 \Pr(E_a,\ Z_{(4)}\le x)=q_m\big(C_aJG(x)/4+o(1)\big),
 \qquad 0\le x\le\infty,
$$
where $G(\infty)=1$. The same transfer works for the bounded label
tests in (3) there. The uniform comparison uses only the sign cube.
Dividing the two probabilities gives the factor $JM/4$.

A signed sum in one column lies in $\{0,\pm2,\pm4\}$. The sole
possible difference is an order-four component, present exactly
when $v_2(k)=1$. In that case subtract the nested event probabilities
at both $x$ and $\infty$. If the rank were $j\le2$, projection onto
$j$ independent rows would give at most $2^{j-1}\le2$ antipodal
pairs of columns. Each row up to sign is determined by its values
on one column per pair, giving at most two row classes instead of
four. In dimension
three the [four-row cube classification](poisson-expansion.md#6-the-first-terms-and-checks)
gives a relation with all four coefficients in $\{\pm1\}$.
Conversely such a relation forces rank below four. This proves the
rank split and the conditional laws.

For an explicit sequence let $k$ be the product of the first $m$
primes and $p$ the least prime above $k^m$. Then $g=1$, $k=p^{o(1)}$
and $v_2(k)=1$. In particular for all sufficiently large $m$ there
are actual planes with $E_T$ and rank four in this family.

## 3. Check via the averaged expansion

There is also a route through [the averaged remainder (H), §7](poisson-haar-remainder.md#7-gross-planes).
For each fixed $r$, the factor $M^r$ bounding a factorial sum and its
$2r$ thresholds still cost $o(M^{-1})$ in the comparison. On
$[0,2v]$ with $1\le v\le M^{1/16}/2$, the error in (H) is
$o_r(v^{r-1}(5/8)^m)$ since $v^2/M\ll M^{-7/8}$.
In the finite sum the full space and the four-row hyperplanes give
exactly [the two terms in (G)](poisson-rates.md#fixed-order-on-larger-windows).
Indeed dividing by $2^r$ removes row orientations, permuting the
signed equations in the hyperplane sum, and the saturated basis
eliminates one coordinate with coefficient one up to sign.
All other spaces have
[vertex fraction at most $5/8$](poisson-signs.md#which-column-spaces-contribute)
relative to their dimension and rank at most $r-1$. Only bounded
local orders can enlarge their column sets. They therefore contribute
$O_r(v^{r-1}(5/8)^m)$ in total.

This recovers (G) for the actual sample on the indicated windows.
The [relative tail proof](poisson-top4.md#4-a-relative-tail-bound)
uses orders only through $4+16=20$ there. End the dyadic comparison
at $v=M^{1/16}/2$, for which $v^{-8}+q_m/v=o(q_m)$ still holds.
Thus the smaller window in (H) suffices as well.
