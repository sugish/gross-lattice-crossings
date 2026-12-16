# Small values of the common Euler shift

Let $Y_s$ be the random shift of [critical-law](critical-law.md) at a
fixed degree $s\ge9/2$, in any fixed reduced progression modulo $m$.
At $s=9/2$ this is $\mathcal S$. Write $a=s-3/2$ and use natural logs,
with $\log_j$ denoting $j$ iterations.

**Theorem.** Put $T=\log_2 r$. As $r\to\infty$,

$$
 T^{2a}\exp\!\left(-C\sqrt{\log T\log_2 T}\right)
 \ \le\ \|Y_s^{-1}\|_r
 \ \ll\ \frac{T^{2a}}{(\log T)^{\log 2}}.
 \tag{1}
$$

Consequently

$$
 \log_3\frac1{\Pr(Y_s\le x)}=x^{-1/(2a)+o(1)}
 \qquad(x\downarrow0).
 \tag{2}
$$

In particular the critical exponent in (2) is $1/6$. These are
bounds on the iterated logarithmic scale. They leave open the sharp
secondary factors. Constants may depend on $m,s$. Section 4 gives
a shrinking threshold for a related statistic at actual primes.
A [separate argument](critical-left-primes.md) transfers (2) to
moving thresholds for the contribution above two.

The Mellin transform $\mathbb E Y_s^z$ is entire. On $|\Re z|\le R$
the integrand is dominated by $Y_s^R+Y_s^{-R}$, integrable by
[the positive moments](critical-law.md) and (1). On the negative
real axis, (1) gives $\log\mathbb E Y_s^{-r}\sim 2a r\log_3 r$.

For context, [Granville and Soundararajan](https://arxiv.org/abs/math/0206031)
study the extremes of individual quadratic $L$-values using Euler
products. [Lamzouri](https://arxiv.org/abs/0810.2292) treats more
general random Euler products and automorphic twists.
[Inoue and Li](https://doi.org/10.1112/jlms.70322) and
[Sourmelidis](https://arxiv.org/abs/2605.03665) study simultaneous
extremes of $L$-functions. Here a positive sum involves infinitely
many twists of the **same** signs. Suppressing one fixed twist does
not suffice. We give the argument directly and make no priority claim.

## 1. A geometric mean over many twists

Fix a lift of the given progression modulo $\operatorname{lcm}(8,m)$.
As in [the smoothness proof](critical-smooth.md#1-random-signs-and-moment-bounds),
absorb the factors at primes dividing $2m$ into the coefficients.
For $q\nmid 2m$ prime let $Z_q$ be independent uniform signs. Then

$$
 Y_s=\sum_{k\ge2} c_k P_k,\qquad
 P_k=\prod_{q\nmid 2m}\left(1-\chi_k(q)Z_q/q\right)^{-1},
 \qquad\chi_k(q)=\left(\frac{-k}{q}\right).
$$

The formula for $b_{k,s}$ gives $c_k=0$ at prime powers and
$c_k\asymp 2^{\omega(k)}k^{-a-1}$ otherwise. In particular
$\sum_{k>K} c_k\ll K^{-a}\log(2K)$ by $2^{\omega(k)}\le\tau(k)$
and the divisor sum bound. All bounds below are uniform over the
finitely many lifts, so averaging probabilities or moments over
these lifts gives the bounds in the original progression.

Take $K=\lfloor T^2\rfloor$. Let $\mathcal A$ be the squarefree
multiples of 6 in $(K,2K]$, $N=|\mathcal A|$. We have $N\asymp K$ and

$$
 N^{-1}\sum_{k\in\mathcal A}\omega(k)=\log_2 K+O(1).
$$

Indeed $N=cK+O(\sqrt K)$ for a positive constant $c$. For primes
$5\le\ell\le K/6$ the count divisible by $\ell$ is
$cK/(\ell+1)+O(\sqrt{K/\ell})$. In both formulas write $k=hn$ with
$h=6$ or $6\ell$, insert $\mu^2(n)=\sum_{d^2\mid n}\mu(d)$ and
require $(n,h)=1$. The density is
$\varphi(h)h^{-2}\prod_{q\nmid h}(1-q^{-2})$, with error
$O(\tau(h)\sqrt{K/h})$ from rounding and the tail. Sum these errors
and use Mertens' theorem. Each $k$ has at most one larger prime factor.

For positive odd $n$ put $A(n)=N^{-1}\sum_{k\in\mathcal A}(-k/n)$
using the Jacobi symbol. The arithmetic-geometric mean inequality
and $-\log(1-z)\ge z$ give almost surely

$$
 Y_s\gg K^{-a}(\log K)^{\log 2}
 \exp\left(\sum_{q\nmid 2m} A(q) Z_q/q\right).
$$

We claim $\sum_{2<q\le r}|A(q)|/q\ll1$ over primes.

* For $5\le q\le\sqrt K$, the same squarefree expansion bounds
  $N|A(q)|$ by $O(\sum_{d\le\sqrt{2K}}\min(K/d^2,q))=O(\sqrt{Kq})$,
  since each inner character sum cancels over a period $6q$.
  At $q=3$ the sum is zero. Between $\sqrt K$ and $K^3$ use Mertens.
* From $K^3$ to $U=\exp(\sqrt K)$, expand $A(n)^2$ over all odd
  integers. Each off-diagonal product is a nonprincipal character
  modulo $8kk'\ll K^2$ since $kk'$ is nonsquare. Periodicity and
  partial summation give
  $\sum_{K^3<n\le U,\ n\ {\rm odd}}A(n)^2/n\ll (\log U)/N+K^{-1}$.
  Cauchy–Schwarz on the primes costs at most a further factor
  $O(\sqrt{\log K})$ after taking the square root.
* From $U$ to $r$, apply [Siegel–Walfisz, (11.37)](https://personal.science.psu.edu/rcv4/personal/Publications/MNTI/15.0_pp_358_396_Primes_in_arithmetic_progressions_II.pdf#page=25)
  to the same off-diagonal characters. We use the following consequence
  twice. For fixed $B,D>0$, $w\ge z$ and any nonprincipal character
  $\chi$ modulo $h\le(\log z)^B$,
  $\sum_{z<q\le w}\chi(q)/q\ll_{B,D}(\log z)^{-D}$
  over primes. Sum the prime counting errors over at most $h$ classes,
  then use partial summation. Here $8kk'\le(\log U)^6$ for large $K$,
  so $\sum_{U<q\le r} A(q)^2/q\ll T/N+K^{-2}$. Cauchy–Schwarz
  again gives the claim.

For $q>r$ the $L^r$ norm of the inverse exponential is bounded by
$\exp((r/2)\sum_{q>r} q^{-2})\ll1$ using $\cosh z\le e^{z^2/2}$
and Fatou. This proves the upper bound of (1).

## 2. Prescribing a small bias for every short twist

Now take any sufficiently large $K$. Put $L=\log K$, $j=\lfloor
\sqrt{L/\log L}\rfloor$ and

$$
 \lambda=K^{-1/2}\exp(-10\sqrt{L\log L}),\quad
 H=(a+2)L/\lambda,\qquad U=\exp(e^H),\quad V=\exp(e^{2H}).
$$

Use the primes $U<q\le V$, all prime to $2m$. Write
$F(q)=\sum_{d\le K,\ d\ {\rm squarefree}}\chi_d(q)$ including $d=1$,
and $f(q)=\max(-1,\min(1,\lambda F(q)))$. We prove, uniformly in
$1\le k\le e^{4H}$,

$$
 B_k:=\sum_{U<q\le V}\frac{\chi_k(q)f(q)}q
 =\lambda H\,{\bf1}_{\operatorname{sf}(k)\le K}+o(1),
 \tag{3}
$$

where $\operatorname{sf}(k)$ is the squarefree part after removing
the largest square divisor.

With $\lambda F$ in place of $f$, this follows from Section 1 and
Mertens since $8kd\le(\log U)^5$ and $kd$ is a square for precisely
the matching twist, if present. For the clipping error use
$|f-\lambda F|\le|\lambda F|^{2j}$. On expanding $F^{2j}$, only
tuples with square product have nonzero main term. Indeed the other
characters have modulus at most $8K^{2j}\le\log U$, and their total
error is $O(K^{2j}e^{-2H})$ by Section 1. The number of square tuples
is at most

$$
 K^j\prod_{\ell\le K}
 \frac{(1+\ell^{-1/2})^{2j}+(1-\ell^{-1/2})^{2j}}{2}
 \ \le\ K^j\exp\big(2j^2(\log_2 K+O(1))\big).
$$

Here $\ell$ runs over primes. Weight each tuple by $K^j$ divided by
the square root of its product, then allow all squarefree factors
supported on these primes, retaining even total multiplicity at each.
Use $1+z\le e^z$ and the cosh bound. Thus the clipping error in (3)
is at most

$$
 (H+O(1))\lambda^{2j} K^j\exp\big(2j^2(\log L+O(1))\big)+o(1)
 =o(1),
$$

since the logarithm of the first term is $(-20+2+1/2+o(1))L$.

## 3. Change of measure and small probabilities

On this finite block keep the signs independent but give $Z_q$
mean $-f(q)$, leaving all other signs unchanged. Denote expectation
under this law by $\mathbb E_*$. Then

$$
 \mathbb E_*P_k\ll \exp(-B_k).
$$

In fact a changed factor has expectation
$(1-\chi_k(q)f(q)/q)/(1-\chi_k(q)^2/q^2)$ and the unchanged factors
have bounded product of means. Apply Fatou to nonnegative finite
products, whose almost sure limit persists under this finite change
of law.
For $k\le K$ the bound is $O(K^{-a-2})$ by (3), for
$K<k\le e^{4H}$ it is $O(1)$ and for $k>e^{4H}$ it is $O(e^H)$
by Mertens. Hence $\mathbb E_*Y_s\ll K^{-a}\log K$. The density
relative to the original law is at most $2^V$, since only finitely
many signs are changed. Markov's inequality therefore yields

$$
 \Pr(Y_s\le C K^{-a}\log K)\ge 2^{-V-1}.
 \tag{4}
$$

For (1) take $K=\lfloor T^2\exp(-C_1\sqrt{\log T\log_2 T})\rfloor$
with $C_1$ sufficiently large. Then $2H\le T/2$, hence $V\le r$.
Taking inverse moments in (4) proves the lower bound.

For (2), take $K$ of order $(x^{-1}\log(1/x))^{1/a}$ with sufficiently
large constant in (4). This gives the upper bound $2H+O(1)$ for
the triple logarithm. In the other direction choose $r=\exp(e^T)$
with $T=c_1x^{-1/(2a)}(\log(1/x))^{(\log 2)/(2a)}$ and $c_1$
small. By (1) the probability is at most
$(x\|Y_s^{-1}\|_r)^r\le 2^{-r}$, which proves (2).
At the critical degree this also describes the limiting proportion
of primes with $A_p(\Phi)\le\mu_\Phi+x$, taking the prime limit
**first** by [weak convergence](critical-law.md) and
[absence of atoms](critical-smooth.md).

## 4. A shrinking threshold at actual primes

Let $R_p$ denote the [critical contribution above two](critical-min.md)
in any of the three sampling laws. For every $\epsilon>0$ and all
sufficiently large $X$, a proportion at least $(\log X)^{-\epsilon}$
of primes of the given class in $(X,2X]$ satisfy, simultaneously,

$$
 R_p\le(\log_4 X)^{-6+\epsilon}.
$$

Indeed use the choice of $K$ after (4) with $T=\log_4 X$ and $a=3$.
Then $V\le\exp(\sqrt{\log_3 X})=o(\log_2 X)$. Thus
$M=\operatorname{lcm}(8,m)\prod_{U<q\le V}q=(\log X)^{o(1)}$,
where the product is over primes. Fix a lift modulo $\operatorname{lcm}(8,m)$
and sample a residue above it by choosing the block signs as in
Section 3, taking any one compatible reduced class for each sign pattern.

Average the common majorant in [critical-min, (2)](critical-min.md#1-keep-the-dependence-on-the-plane-determinant)
on each such progression. Terms $k>\log X$ cost $O((\log X)^{-3/2})$
pointwise by (3) there. For the remaining terms apply the
[uniform prime average lemma](critical-max.md#prime-average)
with both modulus $M$ and parameter $A=16k/f^2\le16\log X$ below
$(\log X)^2$. Validity of $-Ap$ as a discriminant is fixed by the
lift. The error $O((\log X)^{-2})$ is summable with the weights
$k^{-4}\tau(k)^4\sum_{f^2\mid16k}1/f$. Averaging the main term over
the signs works as in Section 3. When $k\le e^{4H}$ every block
prime exceeds $16k$, so $(-A/q)=(-k/q)$
and the average is $O_m(\exp(-B_k))$.
For larger $k$ we use the crude $O_m(e^H)$ bound from Mertens
regardless of any square factors removed.

Summing in the three ranges of Section 3 gives $O(K^{-3+o(1)})$
using $\tau(k)^4\tau(16k)=k^{o(1)}$. One of the progressions
therefore has a common mean bound of this size. Markov's inequality
retains at least half its primes, and Siegel–Walfisz gives this
progression relative frequency $(1+o(1))\varphi(m)/\varphi(M)$.
Since $K=(\log_4 X)^{2-o(1)}$, the assertion follows. This estimates
the large-norm contribution only. No rate of Haar equidistribution
for the bounded contribution is used.
