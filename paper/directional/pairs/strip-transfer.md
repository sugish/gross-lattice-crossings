# A positive lower sieve bound on a shifted Type II interval

This note verifies the **combinatorial step** in the prime sieve. The reference
is [Ford–Maynard, *On the theory of prime-producing sieves*, v1](https://arxiv.org/pdf/2407.14368v1)
(FM). We use their Theorem 7.3(a) with a restriction of the weight in
(8.5). We check positivity by rational inequalities below.

## 1. Inputs and conclusion

Write

$$
1/6<t<0.1668,\quad \theta=0.04225,\quad \beta=0.1664,\quad
\nu=\beta-\theta=0.12415,\quad \gamma=0.545,\quad
P=(\gamma,\theta,\nu).
$$

Fix the external parameter $t$. Then
$4t-5/8<0.0422<\theta$, $\beta<1/2-2t$ and $\gamma<0.55$.
Thus the required exponents lie strictly inside a Type II strip
$(4t-5/8,1/2-2t)$ and a Type I range through $0.55$.
The factor $2^{-\theta}$ at the left endpoint below fits inside this
slack for large $X$. We need no uniformity as $t$ approaches $0.1668$.

**Proposition.** The integral lower bound in FM Theorem 7.3(a) exceeds
$0.0013$. For its application, fix $\varpi>1$ and $\delta>0$.
For sufficiently large $B$ and then sufficiently large
$X$, take nonnegative $a_n,b_n$ supported on $X/2<n\le X$. Put
$w_n=a_n-b_n$. In addition to FM (w), (b.1), (b.2) assume

$$
\sum_{m\le X^\gamma}\tau(m)^B
\max_{I\ \mathrm{interval}}\left|\sum_{n\in I} w_{mn}\right|
\le X(\log X)^{-B},
$$

$$
\left|\sum_{(X/2)^\theta<m\le X^\beta}\sum_n
\xi_m\kappa_n w_{mn}\right|\le X(\log X)^{-B}
$$

for arbitrary complex coefficients bounded in modulus by $\tau(m)^B$
and $\tau(n)^B$, respectively. Assume also that

$$
\sum_{\substack{n:\ q^2\mid n\ \mathrm{for\ some\ prime}\\
q\ge (X/2)^\nu}}(a_n+b_n)\ll X^{1-\delta}. \tag{S}
$$

Then

$$
\sum_{p\ \mathrm{prime}} a_p\ \ge\ 0.0013 \sum_{p\ \mathrm{prime}} b_p.
$$

Apart from (S) these are FM (I), (II) and Definitions 4.7–4.8. A power saving
uniform on slightly enlarged dyadic ranges absorbs the logarithmic
losses and fixed divisor powers, since $\tau(n)^B=X^{o(1)}$ for
$n\le X$. The Type I maximum allows an independent interval for each
$m$. This proposition does not establish the analytic estimates for a
particular sequence. If the application replaces FM (w) by a localized
hypothesis, one must check the corresponding steps in the proof of
Theorem 7.3(a) separately. The lower bound for its integral below is
unchanged. No bounded-sequence variant (4.1) is used.

## 2. Support and transfer

The inequalities (6.1) hold, so $P\in\mathcal Q_0$. The vector
$(1/3,1/3,1/3)$ lies in the fundamental region $\mathcal R(P)$ of
Definition 4.3. In any such vector, coordinates are either below
$\theta$ or above $\beta$. The small coordinates together have mass
less than $\theta$. Indeed the first partial sum of small coordinates
reaching $\theta$ would be a proper subsum in
$[\theta,2\theta)\subset[\theta,\beta]$.

Use FM (7.1), with $\mathcal Z$ formed from subvectors of all
coagulations of $\mathcal R$. A coagulation groups coordinates into
blocks and records their sums. Every block of size less than $\nu$ uses
only small coordinates. Thus $\psi(\mathbf y)\le\theta$ on $\mathcal Z$.
Every block of size at least $\nu$ contains a large coordinate, so its
size exceeds $\beta$. In particular every member of $\mathcal H(P)$ is
in the region

$$
D_k=\{(x_1,\ldots,x_k): x_i>\beta,\ \sum x_i=1\},\qquad 2\le k\le 6.
$$

In fact $\mathcal H(P)=\mathcal H(1/2,0,\beta)=\bigcup_{k=2}^6 D_k$.
For the reverse inclusion, split each coordinate at least
$1-\gamma=0.455$ into two equal parts. Each half lies between
$0.2275$ and $(1-\beta)/2=0.4168$, so every resulting coordinate
is in $(\beta,0.455)$. This fragmentation belongs to both fundamental
regions. The forward inclusion for $(1/2,0,\beta)$ follows immediately
from its forbidden interval $[0,\beta]$.

Put $b=\beta$ and $c=(1-b)/2$. Take $g(\varnothing)=1$, and on
$\mathcal Z(P)$ with all entries at least $\nu$ set, for $s=\sum_i y_i$,

$$
g(\mathbf y)=
\begin{cases}
-{\bf1}_{s\le1/2}&\dim\mathbf y=1,3,\\
{\bf1}_{c<s<1/2}&\dim\mathbf y=2,\\
0&\text{otherwise}.
\end{cases}
$$

Set $g=0$ elsewhere. Its support lies in $\mathcal G_1(P)$ because
$1/2+\theta<\gamma$. The function is symmetric and a finite sum of
piecewise constant polytope weights on the ordered chambers by FM
Lemma 7.6, with values on each face as specified. This is the class
in Definition 7.2.

Every subvector of a point of $\mathcal H(P)$ belongs to $\mathcal Z(P)$.
Consequently the convolution $\mathbf 1\star g$ there equals the
following unrestricted sum over the empty set, singles, pairs and triples
of coordinate indices on $D_k$,

$$
F(\mathbf x)=1-\#\{i:x_i\le1/2\}
+\#\{i<j:c<x_i+x_j<1/2\}
-\#\{i<j<l:x_i+x_j+x_l\le1/2\}.
$$

## 3. Pointwise sign, including endpoints

Order the coordinates increasingly. Write $M$ for the number of pairs
with sum $\le c$, and $N$ for the number with sum $\ge1/2$.

- For $k=2$ the value is zero except at equality, where it is $-1$.
- For $k=3$ the loss $-F$ is
  $2{\bf1}_{x_3\le1/2}+{\bf1}_{x_1+x_2\le c}$.
- For $k=4$ singles and complementary triples together contribute at
  most $-4$. Of the three complementary pair partitions, each gives
  at most one positive pair. Thus $F\le0$ and $-F=M$ off the
  hyperplanes where a single or pair equals $1/2$.
- For $k=5$ all singles contribute, and complementary triples give
  $-F=M+2N-6$. At least one of $x_2+x_5,x_3+x_4$ is $\le c$ since
  their sum is $1-x_1<2c$. In the first case all seven pairs meeting
  $\{1,2\}$ qualify for $M$. In the second all six pairs among the
  first four qualify. Thus $M\ge6$.
- For $k=6$ all singles contribute and all pairs have sum
  $\le1-4b<c$. Hence $0\le-F\le25$.

These checks verify all weight hypotheses of FM Theorem 7.3(a).
By symmetry, the integral bound in that theorem is

$$
C_g=1-\sum_{k=3}^6 d_k,\qquad
d_k=\frac{1}{k!}\int_{D_k}\frac{-F(\mathbf x)}{\prod_i x_i}\,d\mathbf x.
$$

Here and below we use projection onto the first $k-1$ coordinates as in
FM §4.2. The $k=2$ loss has measure zero.

For clarity about multiplicities, use the ordinary divisor sum $H(n)$
of FM (7.13)–(7.14). In Lemma 7.18 and at the start of the proof of
Proposition 7.22 ($\sigma=\nu$), a sum over subsets of indices of the
large prime factors counts each large-part divisor once when those
primes are distinct. We apply this identification only off the set
in (S). Small primes may repeat, as the small part is summed over
ordinary divisors throughout. Also $\nu=2483/20000$ in lowest terms,
so $n^\nu$ cannot be prime. On the set in (S), the divisor sums and
the index sums are both $O(X^{o(1)})$ by the divisor bound and the
bounded number of large factors. Thus replacing one expansion by the
other costs $O(X^{1-\delta+o(1)})$ after summation, including in the
sign inequality. This permits the same unrestricted analytic sums
in Proposition 7.22, with no extra squarefree condition in (I) or (II).

In detail, the Type I contribution of Lemma 7.21 and the complementary
sum of Proposition 7.19 (from Proposition 7.22) together cost
$O(X(\log X)^{-A})$ up to the preceding error, for $A>\varpi+1$ and
then $B$ sufficiently large. The composite contribution against
$b_n$ is evaluated by Lemma 7.20. As in FM (7.15) and the preceding
sign inequality this gives

$$
\sum_p a_p\ \ge\
(C_g-O(1/B))\sum_p b_p-O(X(\log X)^{-A}+X^{1-\delta+o(1)}).
$$

Now (b.1) and the strict margin below give the proposition.

## 4. A rational margin

For $k=3$, order the coordinates and fix $s=x_3$. Integrating over
$\max(b,1-2s)<x_1\le(1-s)/2$ gives

$$
d_3=2\int_{1/3}^c\frac{\log(s/(1-2s))}{s(1-s)}\,ds
+2\int_c^{1/2}\frac{\log((1-s-b)/b)}{s(1-s)}\,ds
+\int_{1-c}^{1-2b}\frac{\log((1-s-b)/b)}{s(1-s)}\,ds.
$$

For $k=4$ use the six equal integrals for the pairs in $M$. For a pair
of sum $s$ the reciprocal-product integral is
$2\log((s-b)/b)/s$. Multiplying by the complementary pair integral and
$6/4!$ gives

$$
d_4=\int_{2b}^{c}
\frac{\log((s-b)/b)\log((1-s-b)/b)}{s(1-s)}\,ds.
$$

For $k=5$ put $u=1-5b$, $v=(1/2-3b)/u$. The simplex has volume
$u^4/4!$ and $\prod x_i\ge b^4(1-4b)$ by expanding in $x_i-b\ge0$.
Under uniform measure the sum of two of the coordinates
$(x_i-b)/u$ has density $12z(1-z)^2$ on $[0,1]$ by slicing the
simplex. Since $(c-2b)/u=1/2$, the probability of a given pair counting
towards $M$ is $11/16$. The probability it counts towards $N$ is
at most $4v^3$ by integration from $1-v$. As $M+2N-6\ge0$, this yields

$$
d_5\le\frac{u^4(7/8+80v^3)}{4!\,5!\,b^4(1-4b)},\qquad
d_6\le\frac{25(1-6b)^5}{5!\,6!\,b^6}.
$$

The following Python check uses exact fractions. On each of 512 cells
$[x,y]$ the increasing logarithm uses $y$, the decreasing one $x$,
and the denominator uses its endpoint minimum. For $r\ge1$, truncate
$\log r=2\operatorname{arctanh}((r-1)/(r+1))$ after exponent 21 and
bound the tail geometrically. Each integrand bound is rounded **up**
to a multiple of $10^{-12}$ before summation.

Run [the checker](check_strip_margin.py) with `python -B -O check_strip_margin.py`.


Expected output is `strip margin > 0.0013`.
