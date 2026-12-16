# Many prime centers with a long gap to their right

Let $J$ be a nonempty open interval with compact closure in $(0,\infty)$.
For a prime $r$ write $r^+$ for the next prime and put

$$
 K_J(R,H)=\#\{r\text{ prime}:r/R\in J,\ r^+-r>H\}.
$$

Throughout, $\log_j$ denotes the $j$-fold iterated natural logarithm.

**Lemma.** For every fixed $C>0$ and all sufficiently large real $R$,

$$
 K_J(R,C\log R)=R^{1-o(1)}.                                      \tag{1}
$$

This is the input to the [joint cluster argument](elementary-clusters.md#3-windows-to-the-right-of-the-centers).
We give the elementary Erdős–Rankin construction needed for (1), then
record a stronger scale using a published covering theorem.

## 1. Counting distinct left endpoints

Suppose that every prime $q$ with $q/R\in J'$ admits an integer $m$
with $q\le m\le q+M$ for which $m+1,\ldots,m+H$ are composite.
Here $H$ is an integer, $M=o(R)$, and $J'$ is any fixed open interval
of positive length with closure inside $J$. Take the largest prime $r\le m$.
Then $q\le r\le q+M$, so $r/R\in J$ for large $R$. Also $r^+>m+H$.
A given $r$ can come from at most $\lfloor M\rfloor+1$ distinct primes
$q$, since all lie in $[r-M,r]$. The prime number theorem gives

$$
 K_J(R,H)\gg_{J'} \frac{R}{(M+1)\log R}.                         \tag{2}
$$

The same argument counts at least this many distinct starts $m$.
There is no assumption on the number or the maximum length of
exceptionally large gaps.

In particular, suppose one residue $a_\ell$ for each prime $\ell\le z$
covers $[1,H]\cap\mathbb Z$. Put $Q=\prod_{\ell\le z}\ell$.
By the Chinese remainder theorem we can take the first $m\ge q$
such that $m\equiv-a_\ell\bmod\ell$ for every $\ell\le z$.
Thus $M=Q=\exp((1+o(1))z)$ as $z\to\infty$ by the prime number theorem.
Whenever $Q=o(R)$, each covered $m+i$ exceeds its divisor $\ell$.

In the finite version take $M=Q-1$. For any finite set of starting
primes $A$ above the covering primes and any finite set $I$ containing
each $[q,q+Q)\cap\mathbb Z$ for $q\in A$, both the number of distinct
gap centers in $I$ and the number of starts of prime-free runs in
$I$ are at least $|A|/Q$.
[`covered_shift`](../../../lean/GrossCrossings/Directional/LongGapShift.lean)
supplies the translate.
[`count_of_residue_cover`](../../../lean/GrossCrossings/Directional/LongGapCentres.lean)
proves both counts from a finite covering. The size of the covering
and the asymptotic estimates are proved on paper.

## 2. An elementary covering

For all sufficiently large $z$ there is such a covering with

$$
 H=\left\lfloor c z\frac{\log z\,\log_3 z}{(\log_2 z)^2}\right\rfloor
$$

for an absolute $c>0$. This is the classical Rankin scale
([Ford, Green, Konyagin, Maynard and Tao, §1](https://arxiv.org/pdf/1412.5029#page=4)).
Here are details to specify the uniformity we use. Set

$$
 w=(\log z)^2,\qquad
 y=\exp\left(\frac{\log z\,\log_3 z}{12\log_2 z}\right).
$$

Use residue zero for $\ell\le w$ and $y<\ell\le z/2$.
Any uncovered integer $i$ either has all prime factors at most $y$,
or is itself a prime greater than $z/2$. Indeed in the second case
a prime factor exceeding $z/2$ has cofactor at most $2H/z<w$,
and a cofactor greater than one was already excluded.

To bound the first set put
$\delta=6\log_2 z/\log z$, so that $y^\delta=\sqrt{\log_2 z}$.
The number of such integers is at most

$$
 H^{1-\delta}\prod_{\ell\le y}(1-\ell^{-1+\delta})^{-1}.
$$

The product is
$\ll(\log y)\exp(O(\delta y^\delta\log y))=(\log z)^{1+o(1)}$
as an upper bound. Indeed the prime powers of order at least two
in its logarithm contribute $O(1)$ once $\delta<1/4$.
Use Mertens' estimate for $\sum_{\ell\le y}1/\ell$ and
$\ell^\delta-1\le\delta y^\delta\log\ell$ with
$\sum_{\ell\le y}(\log\ell)/\ell\ll\log y$.
Here $\delta y^\delta\log y=\tfrac12\sqrt{\log_2 z}\log_3 z=o(\log_2 z)$.
Since $H\ge z$ eventually, $H^{-\delta}\le(\log z)^{-6}$.
This gives $o(z/\log z)$ integers in the first set.

The other set has size $O(H/\log z)$. For each prime $w<\ell\le y$
in turn, cover a most frequent residue among the remaining integers.
The fraction left after these steps is at most

$$
 \prod_{w<\ell\le y}(1-1/\ell)
 \ll\frac{\log w}{\log y}
 \ll\frac{(\log_2 z)^2}{\log z\,\log_3 z}.
$$

Thus at most $O(c z/\log z)+o(z/\log z)$ remain, with absolute implied
constants for $0<c\le1$ fixed. Choose $c$ sufficiently small.
There are $\sim z/(2\log z)$ unused primes in $(z/2,z]$, so each
remaining integer can be assigned its own prime and covered by its
residue. This proves the covering claim.

Taking $z=\log R/\sqrt{\log_2 R}$ gives $Q=R^{o(1)}$ and

$$
 \frac{H}{\log R}\asymp
 \frac{\sqrt{\log_2 R}\,\log_4 R}{(\log_3 R)^2}\longrightarrow\infty .
$$

Equation (2) proves (1). A second choice gives a quantitative variant.
Put $\Phi(R)=\log_2 R\,\log_4 R/(\log_3 R)^2$. With any fixed
$0<\kappa<1$, take $z=\kappa\log R$. Now $Q=R^{\kappa+o(1)}$ and
$H\sim c\kappa\log R\,\Phi(R)$. Hence

$$
 K_J(R,(c/2)\kappa\log R\,\Phi(R))\ge R^{1-\kappa-o(1)}.
$$

This gives the first scale in [the growth corollary](long-gap-growth.md)
using only the covering proved here.

## 3. A larger scale from the published covering bound

Write $\Lambda(R)=\log_2 R\,\log_4 R/\log_3 R$.
For every fixed $0<\kappa<1$ there is an absolute $c_0>0$ such that

$$
 K_J(R,c_0\kappa\log R\,\Lambda(R))\ge R^{1-\kappa-o(1)}.           \tag{3}
$$

Indeed [Ford, Green, Konyagin, Maynard and Tao, equation (1.2)](https://arxiv.org/pdf/1412.5029#page=3)
give a covering by one residue for every prime $\ell\le z$ of length
$\gg z\log z\,\log_3 z/\log_2 z$. Apply (2) with $z=\kappa\log R$
and take $c_0$ smaller than the covering constant to allow for integer
parts. For any positive $T(R)=o(\Lambda(R))$ one obtains

$$
 K_J(R,T(R)\log R)=R^{1-o(1)}
$$

by first fixing $\kappa$ arbitrarily small and then taking $R$ large.
The lower bound on a single maximal gap would not by itself imply
this count. It is the covering assertion that supplies translates
near each starting prime.
